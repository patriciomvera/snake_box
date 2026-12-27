import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17046683683) (lf 57349) (lf 57349)) (lf 11289668610479358230546) (lf 6510288981) (lf 2072701)) (node (node (lf 10109185075051814354963) (lf 13422649416) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 1564735) (lf 69825364418639) (lf 3162395)) (node (lf 35736342732817) (lf 56630687948871) (lf 57731273498697) (lf 3539285)) (node (lf 368675) (lf 7449731143) (lf 129757943038128) (lf 3539327))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 1098977826827436180) (lf 14967070931) (lf 1139544861982818492)) (node (node (lf 99516339626117) (lf 1925206) (lf 99516339626117) (lf 99516339626117)) (lf 4362592317) (lf 123710025212121) (lf 3522857)) (node (lf 319523) (lf 99135754527527676485877768) (lf 15638012073) (lf 3490145)) (node (lf 4094009381) (lf 12396576851988690042896) (lf 2007267) (lf 139647641436176))) (node (node (node (lf 9731907717) (lf 12885606464) (lf 9731907717) (lf 9731907717)) (lf 12819325083) (lf 68725718491165) (lf 70927023841377)) (node (node (lf 12483526811) (lf 138553901154406) (lf 12483526811) (lf 12483526811)) (lf 565315) (lf 59930162520133) (lf 3309885)) (node (lf 125906229436549) (lf 876623) (lf 13429788191944845393964) (lf 3260781)) (node (lf 7449468967) (lf 5839151123) (lf 8389566549) (lf 138548935098396))) (node (node (node (lf 918828892453732493) (lf 15301640259) (lf 918828892453732493) (lf 918828892453732493)) (lf 103916399665309) (lf 121510330736797) (lf 3350935)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 1892455) (lf 3490121)) (node (lf 2751782949) (lf 7315497029) (lf 16040911055) (lf 3473785)) (node (lf 106114751783081) (lf 9002984002601856041108) (lf 958553) (lf 16912449566)))) (node (node (node (node (lf 286739) (lf 13087604776) (lf 286739) (lf 286739)) (lf 1482805) (lf 15101272277) (lf 114852675792889672658419804)) (node (node (lf 46732801122323) (lf 14227783764) (lf 46732801122323) (lf 46732801122323)) (lf 69823350956063) (lf 140202833862863) (lf 3440927)) (node (lf 10625612834976808796176) (lf 127007486189767) (lf 7047258185) (lf 3473751)) (node (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 958547) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 12080300084) (lf 13221798021) (lf 13221798021)) (lf 1564839) (lf 1810525) (lf 115457138711704186634747998)) (node (node (lf 1319061) (lf 126458870415456) (lf 1319061) (lf 1319061)) (lf 96718788228421268288176160) (lf 123709890896033) (lf 3309867)) (node (lf 55528357437477) (lf 119311039013063) (lf 909419) (lf 3342691)) (node (lf 90673421238059478307602444) (lf 15101206735) (lf 2056403) (lf 98966515908636))) (node (node (node (lf 110512261111941) (lf 12885778496) (lf 110512261111941) (lf 110512261111941)) (lf 68723839311931) (lf 139103322218715) (lf 70927023611969)) (node (node (lf 33537319477275) (lf 17046683755) (lf 33537319477275) (lf 33537319477275)) (lf 1614019) (lf 107598678076773038304280644) (lf 3408193)) (node (lf 1026919682631049348) (lf 1794253) (lf 16980484301) (lf 3244399)) (node (lf 11879702671) (lf 51132995510293) (lf 16980549861) (lf 12080021534))) (node (node (node (lf 43432789811215) (lf 1925187) (lf 43432789811215) (lf 43432789811215)) (lf 106115557138589) (lf 8265136760400524181660) (lf 3547567)) (node (lf 34636831121435) (lf 125907571875973) (lf 108203214755541699262988326) (lf 3260747)) (node (lf 92919941079177) (lf 14832771277) (lf 16040714415) (lf 3219847)) (node (lf 12953460911) (lf 12617996333166656897094) (lf 2056315) (lf 12885426211)))) (node (node (node (node (lf 1589380) (lf 123156577386536) (lf 1589380) (lf 1589380)) (lf 3557072917) (lf 6376104027) (lf 114852565098911132447113276)) (node (node (lf 10182836931262867980292) (lf 14227955796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 140200686117051) (lf 139652943790286) (lf 3260709)) (node (lf 15100813469) (lf 1646665) (lf 128108608659657) (lf 3440987)) (node (lf 1532079) (lf 14027448463) (lf 1007715) (lf 13087408144))) (node (node (node (lf 4764803079) (lf 12080472116) (lf 4764803079) (lf 4764803079)) (lf 532521) (lf 51133398294557) (lf 115457138711701987074490430)) (node (node (lf 1777825) (lf 139653010145376) (lf 1777825) (lf 1777825)) (lf 106115557105825) (lf 1013431976446263456) (lf 3309875)) (node (lf 99517413531813) (lf 114912455598217) (lf 1958123) (lf 3457381)) (node (lf 12684992677) (lf 15101206729) (lf 1728691) (lf 109961632350236))) (node (node (node (lf 13490266249) (lf 13422362691) (lf 13490266249) (lf 13490266249)) (lf 68723839311901) (lf 139103053766813) (lf 8657838145)) (node (lf 51129505521685) (lf 1613893) (lf 128108474179749) (lf 3227973)) (node (lf 10846892702916925472774) (lf 1925327) (lf 139104127590573) (lf 3359091)) (node (lf 16040452263) (lf 102762974708232082422267924) (lf 16443547829) (lf 13422362654))) (node (node (node (lf 44532435656713) (lf 16913031292) (lf 44532435656713) (lf 44532435656713)) (lf 139101174472861) (lf 53332690034775) (lf 3522833)) (node (lf 10551960982613844549646) (lf 7822338331541218279556) (lf 131407143297191) (lf 3178833)) (node (lf 128104984289445) (lf 13758931085) (lf 16040960209) (lf 3441021)) (node (lf 106114751766673) (lf 1777753) (lf 8523833435) (lf 14227767331)))) (node (node (node (node (lf 9463472261) (lf 15771959336) (lf 9463472261) (lf 9463472261)) (lf 134702322458773) (lf 14967087323) (lf 1139548161054703836)) (node (node (lf 14295474325) (lf 15033172054) (lf 14295474325) (lf 14295474325)) (lf 17114325179) (lf 106390194929471084095537184) (lf 3227943)) (node (lf 15100813457) (lf 57729796874311) (lf 128108608430249) (lf 3318163)) (node (lf 1417261) (lf 16040845519) (lf 811059) (lf 123154966773776))) (node (node (node (lf 22541129293831) (lf 12885450816) (lf 22541129293831) (lf 22541129293831)) (lf 12819341499) (lf 68725987057693) (lf 140204511576254)) (node (node (lf 17044376608787) (lf 138553766936676) (lf 17044376608787) (lf 17044376608787)) (lf 869299194305052832) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 125906229469349) (lf 8560262138234951729288) (lf 68726792429645) (lf 3424615)) (node (lf 15906349229) (lf 1728595) (lf 958565) (lf 125354795368476))) (node (node (node (lf 86321394720901) (lf 704579) (lf 86321394720901) (lf 86321394720901)) (lf 95507501207548606221221916) (lf 139103322218701) (lf 3195139)) (node (lf 88521223397525) (lf 46734143692805) (lf 8707908163813707907236) (lf 3375433)) (node (lf 15503532199) (lf 5436448837) (lf 69826438291503) (lf 3375481)) (node (lf 1450033) (lf 121510330671253) (lf 974935) (lf 15301640222))) (node (node (node (lf 7674638256168252850312) (lf 13422477384) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 139100905906333) (lf 53332690001951) (lf 3227925)) (node (lf 53328528793629) (lf 1630279) (lf 1071984270166769830) (lf 3391829)) (node (lf 1044928033423917192) (lf 5436465223) (lf 130857723297968) (lf 3383707)) (node (lf 12953460881) (lf 53332287348809) (lf 16980598971) (lf 15435874339))))) (node (node (node (node (node (lf 286725) (lf 98967321215016) (lf 286725) (lf 286725)) (lf 1482931) (lf 5973385289) (lf 70926889607277)) (node (node (lf 1220629) (lf 15772221512) (lf 1220629) (lf 1220629)) (lf 69823350956091) (lf 52232641437727) (lf 3440925)) (node (lf 53328528777233) (lf 47834057990151) (lf 57731273498665) (lf 3359063)) (node (lf 876589) (lf 5302181903) (lf 974965) (lf 3309953))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 9002857884217955877012) (lf 16846151899) (lf 2089087)) (node (node (lf 117108525670533) (lf 16912449622) (lf 117108525670533) (lf 117108525670533)) (lf 35738356260897) (lf 123710025212065) (lf 3162411)) (node (lf 417827) (lf 99135754527527676485861384) (lf 1049465172316979368) (lf 3514795)) (node (lf 7315234853) (lf 12396644407632502292496) (lf 2007251) (lf 10469228572))) (node (node (node (lf 110510650499205) (lf 123158187999296) (lf 110510650499205) (lf 110510650499205)) (lf 16845856923) (lf 105180088500219139439820828) (lf 70927023841345)) (node (node (lf 14631010459) (lf 139653412798566) (lf 14631010459) (lf 14631010459)) (lf 581699) (lf 59930162520101) (lf 3326269)) (node (lf 810742502202318980) (lf 12175328519692063703106) (lf 16980484325) (lf 3309933)) (node (lf 7449600047) (lf 14698586323) (lf 8389566517) (lf 139648446742556))) (node (node (node (lf 918828892453707908) (lf 15302418532) (lf 918828892453707908) (lf 918828892453707908)) (lf 139100906021045) (lf 139103053717661) (lf 3416479)) (node (lf 8117414157133615939732) (lf 125907840344261) (lf 61029942616135) (lf 3162443)) (node (lf 3288670247) (lf 5167947789) (lf 16040911023) (lf 3506553)) (node (lf 97318524493969) (lf 9003002017000365523092) (lf 1056873) (lf 17046683678)))) (node (node (node (node (lf 548883) (lf 109962437656616) (lf 548883) (lf 548883)) (lf 3557187621) (lf 14564368585) (lf 114852675792889672658419772)) (node (node (lf 46731190509573) (lf 123159530176596) (lf 46731190509573) (lf 46731190509573)) (lf 69823216705567) (lf 123160269373646) (lf 3522847)) (node (lf 10625756967207516209168) (lf 113263121064130) (lf 7047258153) (lf 3490135)) (node (lf 1433773) (lf 14027448519) (lf 1007735) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 123157382692916) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12752142502) (lf 68725987057755) (lf 115457138711704186634747966)) (node (node (lf 1220745) (lf 15033262176) (lf 1220745) (lf 1220745)) (lf 106115691421873) (lf 1013431976714764496) (lf 3326251)) (node (lf 55528894341157) (lf 114912455614601) (lf 876643) (lf 3375461)) (node (lf 11879686309) (lf 123709085556937) (lf 2056371) (lf 105563585773596))) (node (node (node (lf 11342585993) (lf 15772155968) (lf 11342585993) (lf 11342585993)) (lf 68723570860061) (lf 123709890977949) (lf 8658067553)) (node (node (lf 51129237069845) (lf 17047576702) (lf 51129237069845) (lf 51129237069845)) (lf 1630403) (lf 107598678076773038304280612) (lf 3522881)) (node (lf 1368103) (lf 1925325) (lf 16980484269) (lf 3285391)) (node (lf 16040468655) (lf 102762974726248130400632900) (lf 16980549845) (lf 12885426206))) (node (node (node (lf 9961593105864873598982) (lf 1597547) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 139101174472885) (lf 9298167940976811278492) (lf 3383707)) (node (lf 10551816850933027127310) (lf 117111747289221) (lf 108203214782563847118569510) (lf 3293515)) (node (lf 128104447402149) (lf 15906513101) (lf 140203773452463) (lf 3375485)) (node (lf 106114751766697) (lf 12618104422856315822162) (lf 8523849851) (lf 548899)))) (node (node (node (node (lf 1089541) (lf 125355600674856) (lf 1089541) (lf 1089541)) (lf 93091568025196665124454420) (lf 6241869851) (lf 114852675792886373586534460)) (node (node (lf 10182981046450943836164) (lf 15772319828) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12953575599) (lf 1843297) (lf 3309861)) (node (lf 106113677893777) (lf 44535120453701) (lf 128108608659625) (lf 3178845)) (node (lf 1925295) (lf 14966972615) (lf 1007699) (lf 109960827043856))) (node (node (node (lf 2617368583) (lf 15772057652) (lf 2617368583) (lf 2617368583)) (lf 1531963) (lf 68725987057749) (lf 115457101795695841518534718)) (node (node (lf 1777801) (lf 126459138850916) (lf 1777801) (lf 1777801)) (lf 869299194305052832) (lf 1013430876934635680) (lf 3326259)) (node (lf 95119098552453) (lf 8560262142083443769540) (lf 1925347) (lf 3506533)) (node (lf 11611185293) (lf 14027399313) (lf 1126034062429536434) (lf 116558702215196))) (node (node (node (lf 15944059559941) (lf 13423370312) (lf 15944059559941) (lf 15944059559941)) (lf 68723570810925) (lf 123709890928845) (lf 14167680482238421270592)) (node (lf 51131384602653) (lf 46734412161093) (lf 130307497435301) (lf 3211591)) (node (lf 10847144907794593103878) (lf 1794243) (lf 9298226494919463764140) (lf 3391859)) (node (lf 12819226767) (lf 102762974726246480931749908) (lf 16443416757) (lf 14227767326))) (node (node (node (lf 82209907429028706310520840) (lf 17046683715) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 103915996946589) (lf 69825498701915) (lf 3358995)) (node (lf 1318945) (lf 8412634141899923931268) (lf 1071984270166999238) (lf 3293521)) (node (lf 792726454291169416) (lf 15906611405) (lf 16040960177) (lf 3506557)) (node (lf 12953460909) (lf 53332287348821) (lf 8523833403) (lf 704547)))) (node (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 846776247694688404) (lf 14832853203) (lf 1139548161054703804)) (node (node (lf 12147925125) (lf 15301640278) (lf 12147925125) (lf 12147925125)) (lf 17114325167) (lf 106390194929471084095471648) (lf 3260711)) (node (lf 15101075617) (lf 57729796874309) (lf 15638241481) (lf 3375457)) (node (lf 3288703013) (lf 1712209) (lf 679987) (lf 126453501706256))) (node (node (node (lf 40133315338247) (lf 13087801408) (lf 40133315338247) (lf 40133315338247)) (lf 12685107379) (lf 68725718556749) (lf 140203706269886)) (node (node (lf 32437673631771) (lf 139653278580836) (lf 32437673631771) (lf 32437673631771)) (lf 106115624206496) (lf 15504023779) (lf 3522869)) (node (lf 125905424130181) (lf 8560262142083443769480) (lf 68726792429613) (lf 3457383)) (node (lf 1433647) (lf 5839167571) (lf 958549) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 1597526) (lf 95118293082253) (lf 95118293082253)) (lf 106115557187765) (lf 123709890863261) (lf 3227907)) (node (lf 121506840682645) (lf 55531042086981) (lf 9003056068993060733092) (lf 3408201)) (node (lf 15503581351) (lf 6241787981) (lf 13503516619794991923246) (lf 3408249)) (node (lf 26941189333009) (lf 9003002018649834406084) (lf 8523800679) (lf 15435874334))) (node (node (node (lf 7674638256168252833928) (lf 123158724870216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084401006900703232156) (lf 69825498701855) (lf 3277077)) (node (lf 35736342749201) (lf 47834058006599) (lf 1071983720075411622) (lf 3424597)) (node (lf 1044931881915957384) (lf 6376005711) (lf 1071986469257216176) (lf 3408255)) (node (lf 7084346957107568115856) (lf 6510288983) (lf 17114816731) (lf 876579))))) (node (node (node (node (node (lf 548869) (lf 105564391079976) (lf 548869) (lf 548869)) (lf 12550840499) (lf 6510288969) (lf 70926889607261)) (node (node (lf 29139004465171) (lf 138551887888456) (lf 29139004465171) (lf 29139004465171)) (lf 35738356146207) (lf 69825364418591) (lf 3522845)) (node (lf 53330676293661) (lf 56630687883271) (lf 7047274569) (lf 3408215)) (node (lf 876591) (lf 7449862223) (lf 1007733) (lf 85771570872336))) (node (node (node (lf 11074183301) (lf 109963242962996) (lf 11074183301) (lf 11074183301)) (lf 1098981675319459988) (lf 14967070875) (lf 70927023726655)) (node (node (lf 117110136348821) (lf 17046683734) (lf 117110136348821) (lf 117110136348821)) (lf 8657575999) (lf 123710025113761) (lf 3195179)) (node (lf 811043) (lf 114912455614661) (lf 1925227) (lf 3539297)) (node (lf 4094009357) (lf 123709085573321) (lf 2007219) (lf 10469269532))) (node (node (node (lf 11342520453) (lf 125357211287616) (lf 11342520453) (lf 11342520453)) (lf 9224227824150620029082) (lf 105181121531399715726917660) (lf 8658083937)) (node (node (lf 14631256219) (lf 16912449643) (lf 14631256219) (lf 14631256219)) (lf 680003) (lf 59930430971973) (lf 3350935)) (node (lf 1026915284316102788) (lf 1695949) (lf 15906676941) (lf 3342701)) (node (lf 11879702695) (lf 119860996235458) (lf 7852564565) (lf 286750))) (node (node (node (lf 17043571204103) (lf 15435874371) (lf 17043571204103) (lf 17043571204103)) (lf 139100906021021) (lf 139103053652125) (lf 3449251)) (node (lf 8117414155484147122316) (lf 125908377215173) (lf 108203214782563847118798918) (lf 3195211)) (node (lf 89464347790445215167578120) (lf 7315628109) (lf 17114718415) (lf 3539321)) (node (lf 11879702697) (lf 9003002018649834291348) (lf 860249) (lf 11274616867)))) (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3557187605) (lf 15101272265) (lf 114852675792889672658288700)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 69823216607263) (lf 139653010940122) (lf 3244321)) (node (lf 10805813393) (lf 126457260597442) (lf 7047028777) (lf 3539287)) (node (lf 1532077) (lf 14966989007) (lf 974947) (lf 105562780467216))) (node (node (node (lf 1006706695) (lf 125356405981236) (lf 1006706695) (lf 1006706695)) (lf 532533) (lf 53332555816989) (lf 115457138711704186634616894)) (node (node (lf 1777813) (lf 15772418144) (lf 1777813) (lf 1777813)) (lf 106115691421857) (lf 1013431976714764448) (lf 3375405)) (node (lf 88253503491431971867082756) (lf 128106595147913) (lf 1007723) (lf 3391845)) (node (lf 12685025453) (lf 14027432137) (lf 1859795) (lf 10469531676))) (node (node (node (lf 13490069641) (lf 138551351017536) (lf 13490069641) (lf 13490069641)) (lf 68723839311925) (lf 139103053766869) (lf 8658067521)) (node (node (lf 51131384569883) (lf 139654889193596) (lf 51131384569883) (lf 51131384569883)) (lf 1728707) (lf 107598678058756990325784612) (lf 3547567)) (node (lf 25841275035655) (lf 1695939) (lf 15906480301) (lf 3342703)) (node (lf 12819226791) (lf 102762089264516544363790356) (lf 16980549813) (lf 548894))) (node (node (node (lf 13825851535) (lf 1925315) (lf 13825851535) (lf 13825851535)) (lf 106115557073053) (lf 9298154428528259072156) (lf 3211529)) (node (lf 10551960966121102983182) (lf 125908377182341) (lf 131407277777063) (lf 3342667)) (node (lf 97318121824393) (lf 14832738501) (lf 9372022478413690945710) (lf 3391869)) (node (lf 97318390276241) (lf 12618104419557713788998) (lf 8389615707) (lf 1597475)))) (node (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 103915996881045) (lf 8255168603) (lf 139104664395965)) (node (node (lf 10537312389) (lf 138552693194836) (lf 10537312389) (lf 10537312389)) (lf 17114341567) (lf 106390194929471084095537232) (lf 3326245)) (node (lf 123708011454621) (lf 57729259987013) (lf 15638257865) (lf 3277149)) (node (lf 1925307) (lf 16040714439) (lf 1007667) (lf 116557896908816))) (node (node (node (lf 4764852231) (lf 138550545711156) (lf 4764852231) (lf 4764852231)) (lf 4228358203) (lf 53332555767837) (lf 140204511707358)) (node (node (lf 10805747849) (lf 15301697636) (lf 10805747849) (lf 10805747849)) (lf 106115624304816) (lf 1859683) (lf 3391797)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 2056427) (lf 3359079)) (node (lf 15906218149) (lf 15101206673) (lf 2007157) (lf 10469687324))) (node (node (node (lf 24740957921293) (lf 14227767363) (lf 24740957921293) (lf 24740957921293)) (lf 68723570810909) (lf 139103322218709) (lf 3162371)) (node (lf 85837127663781805736280084) (lf 55530505183301) (lf 9003074085041039229124) (lf 3227975)) (node (lf 11745435815) (lf 1925339) (lf 1957999) (lf 3506547)) (node (lf 16040583343) (lf 102762974726248130400518164) (lf 1040503) (lf 704542))) (node (node (node (lf 6493974569610265067656) (lf 17047249022) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 139100905971885) (lf 53332690001999) (lf 3522835)) (node (lf 18144022470673) (lf 8412670170696942895236) (lf 1071984270166999206) (lf 3342673)) (node (lf 1044931881915957412) (lf 14832738445) (lf 15906709713) (lf 3539325)) (node (lf 12953460905) (lf 48934106603593) (lf 17114833147) (lf 15033172003)))) (node (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 1098981675319574692) (lf 16846135515) (lf 1139548161054572732)) (node (node (lf 14295408773) (lf 15435874390) (lf 14295408773) (lf 14295408773)) (lf 1144019871287689390) (lf 106390194929471083827036192) (lf 3326247)) (node (lf 1008911880453062800) (lf 99135754527527676485877828) (lf 15638241449) (lf 3408225)) (node (lf 4094042157) (lf 53331750412361) (lf 111830139851395718072385586) (lf 15771762704))) (node (node (node (lf 40134926016521) (lf 109964048269376) (lf 40134926016521) (lf 40134926016521)) (lf 12685107355) (lf 51132995575837) (lf 1148555359906676926)) (node (node (lf 50029859676187) (lf 15435915366) (lf 50029859676187) (lf 50029859676187)) (lf 106115489988768) (lf 1053968771944571074) (lf 3178813)) (node (lf 99517413499013) (lf 8560262142083443753096) (lf 68726792233005) (lf 3506535)) (node (lf 3288719399) (lf 6107603027) (lf 958517) (lf 10469859356))) (node (node (node (lf 112710479093893) (lf 15033172035) (lf 112710479093893) (lf 112710479093893)) (lf 106115557187741) (lf 139103322218653) (lf 3252619)) (node (lf 121508719763613) (lf 55531042021381) (lf 9003074083391570215076) (lf 3424585)) (node (lf 126455515512999) (lf 7315529805) (lf 13503584176538449985582) (lf 3424633)) (node (lf 35737416622097) (lf 8117540287063797563540) (lf 8523800663) (lf 876574))) (node (node (node (lf 1812111379) (lf 125357748158536) (lf 1812111379) (lf 1812111379)) (lf 9298023808194401632412) (lf 69825364451415) (lf 3293461)) (node (lf 53328528793617) (lf 56630687899719) (lf 1908841) (lf 3473749)) (node (lf 1044931881915941000) (lf 7449747535) (lf 130857723101360) (lf 3441023)) (node (lf 1466419) (lf 5973401673) (lf 17114816699) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 11274838056) (lf 155655) (lf 155655)) (lf 1532083) (lf 123709622493385) (lf 68726792364093)) (node (node (lf 46731190509587) (lf 139651399532616) (lf 46731190509587) (lf 46731190509587)) (lf 69823350956079) (lf 140202833862875) (lf 3408159)) (node (lf 53330676293649) (lf 98531217785703672605851654) (lf 7047274537) (lf 3424599)) (node (lf 876603) (lf 7449731087) (lf 958563) (lf 9663922192))) (node (node (node (lf 13221666949) (lf 116560312827956) (lf 13221666949) (lf 13221666949)) (lf 1466535) (lf 9224371956933029675162) (lf 69826438225983)) (node (node (lf 117110136283269) (lf 125359358771296) (lf 117110136283269) (lf 117110136283269)) (lf 8657575969) (lf 123709890961617) (lf 3244331)) (node (lf 1351717) (lf 110514274869385) (lf 893035) (lf 3228003)) (node (lf 7315365933) (lf 14027448521) (lf 2056419) (lf 92369446043676))) (node (node (node (lf 13490004101) (lf 126456722931776) (lf 13490004101) (lf 13490004101)) (lf 1548349) (lf 123709890978005) (lf 8658083905)) (node (node (lf 1286173) (lf 16913358972) (lf 1286173) (lf 1286173)) (lf 811075) (lf 59930162274341) (lf 3375425)) (node (lf 1026919682362613892) (lf 1679555) (lf 15906676909) (lf 3211631)) (node (lf 12819243183) (lf 1744981) (lf 7852433461) (lf 11274616862))) (node (node (node (lf 25840603766799) (lf 15436636262) (lf 25840603766799) (lf 25840603766799)) (lf 106115557138605) (lf 9298167940976811344076) (lf 3514795)) (node (lf 8117414157133615890572) (lf 117111478853765) (lf 108203214782563847118798886) (lf 3244363)) (node (lf 97318121824421) (lf 14027432133) (lf 17114718383) (lf 3187075)) (node (lf 106114751783057) (lf 103367511432038939215151174) (lf 13872528069060857757784) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 11274993704) (lf 1597573) (lf 1597573)) (lf 4094074901) (lf 123159866671304) (lf 114852675792889672121417788)) (node (node (lf 46732801122309) (lf 126458065109076) (lf 46732801122309) (lf 46732801122309)) (lf 12953575611) (lf 139653010940110) (lf 3326241)) (node (lf 12953329821) (lf 126457663250626) (lf 15638257893) (lf 3391835)) (node (lf 1925293) (lf 16040730831) (lf 974931) (lf 9664225296))) (node (node (node (lf 2617319431) (lf 126455917625396) (lf 2617319431) (lf 2617319431)) (lf 434217) (lf 68725718605909) (lf 115457138711704186097745982)) (node (node (lf 1319049) (lf 138553498501216) (lf 1319049) (lf 1319049)) (lf 106115691323553) (lf 1013431976714698912) (lf 3277107)) (node (lf 88255274414894044026257412) (lf 119311039013061) (lf 1941739) (lf 3424613)) (node (lf 15906250925) (lf 15101206733) (lf 1859763) (lf 13087506460))) (node (node (node (lf 110512261177481) (lf 139650862661696) (lf 110512261177481) (lf 110512261177481)) (lf 68723839311917) (lf 121510733455517) (lf 70926889394241)) (node (lf 33537319477269) (lf 1859779) (lf 107598678076773038304034852) (lf 3178821)) (node (lf 56628003282983) (lf 1794255) (lf 139104127590605) (lf 3482023)) (node (lf 11745419407) (lf 102762974726248130400632852) (lf 16443547861) (lf 1597470))) (node (node (node (lf 44531361898505) (lf 16912449603) (lf 44531361898505) (lf 44531361898505)) (lf 139101174472877) (lf 1826911) (lf 3326223)) (node (lf 10551960982613844549658) (lf 8412670172896167502018) (lf 128108608413863) (lf 3359055)) (node (lf 128104984289447) (lf 15906480325) (lf 16040960233) (lf 3416479)) (node (lf 11879686313) (lf 12618104422856315822150) (lf 8389615675) (lf 13422362659)))) (node (node (node (node (lf 4630683653) (lf 11275165736) (lf 4630683653) (lf 4630683653)) (lf 134702859460773) (lf 104576584825608357357961242) (lf 139104127525053)) (node (node (lf 12147990677) (lf 139652204838996) (lf 12147990677) (lf 12147990677)) (lf 140200686117039) (lf 106389051217826615441096736) (lf 3211559)) (node (lf 12953329809) (lf 40136939708425) (lf 15638257833) (lf 3342685)) (node (lf 128655344124076) (lf 13893165199) (lf 811091) (lf 9664380944))) (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 4228341787) (lf 68725987057741) (lf 140204511707326)) (node (node (lf 118757994430600) (lf 15772450916) (lf 118757994430600) (lf 118757994430600)) (lf 106115624304800) (lf 6913040483) (lf 3424565)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 1941613) (lf 3408231)) (node (lf 12684992653) (lf 8265082710607389065360) (lf 1024117) (lf 123155772080156))) (node (node (node (lf 42333143965709) (lf 14228676692) (lf 42333143965709) (lf 42333143965709)) (lf 68723570745373) (lf 123709890928797) (lf 3187075)) (node (lf 85837127663781805736230924) (lf 55531042054213) (lf 9003074085041039229092) (lf 3260743)) (node (lf 127005338443943) (lf 1053962173398220994) (lf 69826438291535) (lf 3252619)) (node (lf 8781505959783715618958) (lf 121510599237829) (lf 974951) (lf 15033171998))) (node (node (node (lf 7674566190327676371080) (lf 116561655005256) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 139100905971869) (lf 69825498701911) (lf 3178773)) (node (lf 35736342749213) (lf 8412670172895966150788) (lf 1044962122311188646) (lf 3375445)) (node (lf 8560081976655523119240) (lf 1695823) (lf 130857723298000) (lf 3359103)) (node (lf 11879653521) (lf 5973401685) (lf 16980599003) (lf 15301640227)))) (node (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 1098981675319574676) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 14295670933) (lf 876630) (lf 14295670933) (lf 14295670933)) (lf 1581121) (lf 106390194929469984315408416) (lf 3375401)) (node (lf 303139) (lf 99135754527523827993837576) (lf 128108474212521) (lf 3440993)) (node (lf 7315267629) (lf 53331750363153) (lf 2056437) (lf 138548129792016))) (node (node (node (lf 9740061023700435124228) (lf 116561118134336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16845873339) (lf 68725718556701) (lf 8658083965)) (node (node (lf 10404369013426366930962) (lf 15772467302) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1597507) (lf 1876069) (lf 3195197)) (node (lf 125906229502117) (lf 745551) (lf 13429720636300764741676) (lf 3178861)) (node (lf 7449485359) (lf 6107619411) (lf 8389566565) (lf 15771861020))) (node (node (node (lf 774704907479523460) (lf 15033983072) (lf 774704907479523460) (lf 774704907479523460)) (lf 139101174472891) (lf 139103053717709) (lf 3326211)) (node (lf 6936696433977169445004) (lf 97926681079912863791333380) (lf 9003074085041038983332) (lf 3457353)) (node (lf 1384489) (lf 6241755205) (lf 17114718439) (lf 3449251)) (node (lf 26941055115281) (lf 9003002018649834406036) (lf 7986798679) (lf 1925150))) (node (node (node (lf 3422724115) (lf 126457259802696) (lf 3422724115) (lf 3422724115)) (lf 9298010295745849426076) (lf 52232909938719) (lf 3326229)) (node (lf 53330676293663) (lf 47833655336967) (lf 7047274597) (lf 3490133)) (node (lf 385069) (lf 6375989319) (lf 130857454665904) (lf 3506559)) (node (lf 3557187603) (lf 53332287332425) (lf 9372081034554964132026) (lf 16912449571))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233e202840110ed 0x234617e83f907cd 0x234e42083fb1085 0x2356180847507cd) (w 0x235e44483fb1115 0x235c20083f71131 0x86c2d2822491af 0x28409e82730437)) (q (w 0x28409b821a91b3 0x23762f5862c91b7 0xf2a46fc3bb07d5 0x65a470c6090b26) (w 0x18b2471c291052e 0x42472c58f0b26 0x1dbc39648e7808e 0xfbc2c783e891d3))) (q (q (w 0x18842cf861e87d3 0x187e134821e87df 0x1b64310c7790e05 0x23b63b7876c91d7) (w 0x126430488ef8e3a 0x23ce29c843711e3 0x136626c85a109bd 0xbca26fc5af09e9)) (q (w 0xf6c1ef8543004e 0xf0c2e585f70c32 0x36606c80c091eb 0x384073823d0189) (w 0xf942d183dc847b 0x18642d483de87bb 0x17d430c43e58b96 0xfd41e748f78b96)))) (q (q (q (w 0x26c00848f98776 0x23f63bc877691f7 0x1214306862d0ed6 0xf8247fc5eb0bba) (w 0x167c480c0a705ce 0x1d2c34d49038b52 0x20d42a1882c8d37 0x241e25b84e4920b)) (q (w 0x2426412840b104d 0x242e3bb87790eb1 0xf7a486c5f50c39 0x1de437b490f813e) (w 0x150c47b49118e06 0x20fc426884f108a 0x24563b486e49227 0x1f5a3a0c74b0e81))) (q (q (w 0xec425549178236 0x203420488109233 0x24762e6890c9237 0x1de438d491f84d6) (w 0xf423bbc7771243 0x16ec1fb83e71222 0x1d442ce49238776 0x191c31647518cd6)) (q (w 0x17d413a861c924b 0x21ec205888a924f 0x103420488769253 0x103443c49299252) (w 0x1d3c384492b9132 0x18da497c73b125b 0x24c62fa82950abe 0x1be2499c5970999))))) (q (q (q (q (w 0x24de38e89358ede 0x24e641e840b107d 0x1c0a49dc51f09a9 0x24f61f389219242) (w 0x1c8249fc15909ed 0x1d7c37d47218e46 0x35c1e986830df7 0x25062c986288d07)) (q (w 0x1034421494387ce 0x10343eb4945907a 0x17d430d49478fa2 0x252e2e9890e9293) (w 0x4c409c88b7032d 0x248e2ec8922929b 0x1e8a4a7c4ff114d 0x27c3d94951821e))) (q (q (w 0x7ac0cb49538f52 0x255e17083dc92ab 0x12ca4acc1f50579 0x27c401495b8762) (w 0x27c412495d901a 0x150c1f7495f90ee 0x258e2e5882692c3 0x259641b809f112d)) (q (w 0x1baa4b1c5cd12c5 0x6241a186a90e32 0x25a62b3819692cf 0xe0e1c183871285) (w 0x86a1c3c1f50569 0x159c2bc49438262 0x18724b6c54312d7 0xf524b7c5cd04d6)))) (q (q (q (w 0x1aaa1e6c3cd0b12 0x207a1eac1890cc2 0x1f0a355c10f012e 0x1ea44b8c7c1123e) (w 0x1872355c6ab0f56 0x65a4b9c2770b9a 0x26441349758bf2 0x87a4a9c953012e)) (q (w 0x6ac0cb49778406 0x1ad63b786b492f3 0x25ee398874f0df9 0x87a4bec4cd07a2) (w 0xa640cb497f84ee 0x260e39186fe9303 0x20ac4c2c11b103d 0x222c08d883e930f))) (q (q (w 0x226408d88409313 0x44408788429317 0x263e08887d6931b 0x1d6a4c8c75f0eb9) (w 0x1de439a4993926a 0x1aa635481888e6b 0x15da4cac3950ad9 0xdb41ab499786de)) (q (w 0x12c425983930832 0x266e4c985e69333 0x5f24cec1ef02f9 0xaea4cfc1eb0262) (w 0x7bc2c049a183ea 0x25c05b49a38a96 0x1f3c00849a5821e 0x5f40da85788f9f)))))) (q (q (q (q (q (w 0x17344bf49a78a42 0xfec1f4497f8406 0x26ae0fa817a9353 0x21d400849ad8a42) (w 0x43c13882bc90eb 0x26c63af8770935f 0x18324d9c4390c19 0x25405b49b58b16)) (q (w 0x26e600888e7136f 0x1d1a4ddc2e509b5 0x24562ad8343122a 0x26f63be875f0e0d) (w 0x1d7c36e49bf87ce 0x270619086dd8e3e 0x196a4e1c5f50c69 0x271600686a70eae))) (q (q (w 0x65a2ffc5ff0b65 0x18324e3c26304ea 0x18324e4c6630eda 0x273624f89cb91de) (w 0x1b9a4e7c13d0441 0x164426549d18eae 0x177423b83e693a7 0x1be43b786da93ab)) (q (w 0x275e123821e8db7 0x9961328279032d 0x197a4ecc7770c59 0x165c264465f8cc2) (w 0x198c37c872d0796 0x1cb6391870a8cc3 0x276e14085e90c59 0x2372050c0a112fd)))) (q (q (q (w 0x1df424c860d0546 0x19ac332871b0ed6 0x17741f387030e0e 0x10cc2e085eb0776) (w 0x10d404683ce8547 0x23bc24f466b8b8e 0x277614782b691df 0x20f249ec93d0931)) (q (w 0x12624efc84505ae 0x15341ab49e1926e 0xb2c2bf85790716 0x272e4e5849893c7) (w 0x27962bf81af0aed 0x154a4f3c9210931 0x65a4f4c57713ca 0x1c8c37049eb8bfa))) (q (q (w 0x27b616b83ca8dc3 0xf3a37dc6fb0ee1 0x1dc437f860d0b26 0x1adc35c86650cce) (w 0x197432d800c8ccb 0x19762e086648cb7 0x19960e681c50569 0x15e42bf836b0aa5)) (q (w 0x209416b882c8ccf 0x1ae61b086088d6f 0x8724f7c02905e9 0x80c41949f18406) (w 0x1a8633486a093e7 0x18aa4fac157032d 0x19a435d49f78502 0x1aee4e281888cd3))))) (q (q (q (q (w 0x6224e2c13f13e1 0x1bec1e746a78d4e 0x1b9e373834293f3 0x86a4fdc25b032d) (w 0x65a4fec4cd024e 0x1eac130c27304c2 0x164c30649ff9096 0x1be43b68a018796)) (q (w 0x165c4fe46638cc6 0x280e012821e93fb 0x1b7a502c1b1043d 0x154426b4a078e9e) (w 0x195c32a800c9413 0x195e21a84988cab 0xa8a505c2950c6d 0x14d44f542a388ee))) (q (q (w 0x2836050801093d7 0x279e23b89e713a9 0x136a507c5f50c6d 0xa40084a1185da) (w 0x1a063b386809427 0x28561f489210939 0x285e40784771039 0x50a50cc1591009)) (q (w 0x3fc3e34a1b803a 0x287e00c80e6943b 0x170c12a80f91395 0x288e0e780749443) (w 0x1eaa512c051016d 0x1b6418e4a2784aa 0x28ae13389fa9453 0x6c413e4a2d843e)))) (q (q (q (w 0x28c61e285b2945f 0x18b2519c7790e55 0x183251ac4850512 0x10fc47c8a378df6) (w 0x28e62e18255011a 0x28ee2bf836b0af1 0x27ea51ec1cf00d9 0x28c24fdc21f139e)) (q (w 0x14d41aa853310da 0x28fe079807a9463 0x29061f6859709c9 0x186c2d581ab0439) (w 0x7a415d4a43835e 0x291e101822a948b 0x15f2524c43f079d 0x2f44b34a4b8762))) (q (q (w 0xec419a40bd8176 0x293e3af877c949b 0x8aa528c4bb09ed 0x15ac0cb4a538b4a) (w 0x1b6e36d832294ab 0x295e15d811504fd 0x86a501ca0313e1 0x160252cc2bd0356)) (q (w 0xf3a52dc57d09da 0x28aa52ec8df1222 0x65a52fc26b118e 0x65a12ec25d04da) (w 0x7cc15e4a6183e6 0x277c2e283d094c7 0x27e43064a65908a 0x13ac49783ec93f3))))))) (q (q (q (q (q (q (w 0x8140a2821c925f 0x24b41f64a67831a 0x1dbc39b46df8dbe 0x155c2ac8966925b) (w 0x292e29b8a4a8ab3 0xcf2534c59709d1 0xa40a24a6b8762 0x277c36f831e94db)) (q (w 0x13d236fc3110776 0x24441f64a6f8976 0x2dc00e822094e3 0xa4c12e4a738136) (w 0x277253ac2bb057a 0x7cc0f4819704ba 0x99c5314a7794ea 0x11641d584b294c7))) (q (q (w 0x1bee37d86108757 0x1d7c3974a7987a6 0x18cc52787388e5f 0x1cee3a7873a949f) (w 0xf42496c92d0df1 0xc441dd86b707ea 0x29f60e2815c94f7 0x11c4db4a7f8456)) (q (w 0x2a0e03380bc9503 0x2a1612a843f11fd 0x2e403280670d75 0x3d407780f10176) (w 0x155417c84fa8d77 0x18dc276822a950f 0x12143f04a89852a 0x1cc2545c8a3119a)))) (q (q (q (w 0x10a41ee47318e9e 0x87c11c8a2e8e9f 0x71415d4a2f8442 0x2a3e2d5821e951b) (w 0xaf4147829314c1 0x7a412e4a61856e 0x56c1154a9194ea 0x1dc437c8a009527)) (q (w 0x1d743ad875f0ede 0x26c43ae4a018bce 0x18fc3aec5e70c1a 0x1d624d8c5b70bd6) (w 0x179c1f48a958c42 0x139a54bc3fd05fa 0x26c20b0c4cd02c2 0x2a662ea83f7087e))) (q (q (w 0x179a509ca1307b9 0x2a541f5490b9216 0xfdc1dd8a958bce 0x2a7614781969537) (w 0x237254fc2950455 0x2a862ea863f1216 0x86a551c2d10999 0x13ca552c01b003a)) (q (w 0x264c1e74aa78aaa 0x46c15b49938bce 0xb3c1a985fe9553 0x141c43f45ff859a) (w 0x46c5464aab8a1a 0x442048a72955b 0x2ab4515886d1462 0x2252556c2030236))))) (q (q (q (q (w 0x2aa2557c5b70b76 0x150c30d4aa9955a 0x14bc30d88c6955b 0xaf40d581970a6a) (w 0x2aa2558ca5f13e2 0x28cc3814aa98452 0xbf416b83ed099a 0x28c45164a33896e)) (q (w 0x80c1158293015a 0x25e2516c4091552 0x8941028979838e 0x42112c2bd043e) (w 0x1804558485b90b6 0x2922559c293051e 0x1d6c3d1876f0df2 0xfdc55085e7090a))) (q (q (w 0x18fc2ec85bb0776 0x4443685fe956b 0x29cc54f828f1566 0x2a6a2ffc11b0406) (w 0x27c1f04a9b8bb2 0x80c2ff822a9567 0x2ade2428a9a8bff 0x87255cc8e31489)) (q (w 0x18d255dc5a10b5e 0x16bc1104abd8abe 0x72c31b4abf8b42 0x32560c8e30576) (w 0x15405e465f8cbe 0x2f607a80d501ae 0x8aa561c03d0645 0x28ac562c293151a)))) (q (q (q (w 0x80c05b8011154a 0x2b265158a60958f 0x25e2565c203158a 0xadc15e821b051e) (w 0x80c08d8ac51456 0x17fe55485fe959b 0x215c431850b1569 0xa54008885b10ea)) (q (w 0x25c04d82b70502 0x17445668a2b0106 0x80c2ff8ac50ba6 0x167c5054aa98236) (w 0x1f7c55b88a0956b 0x2ad4465863f156f 0x14c444988b70a16 0x17442db8aa9159b))) (q (q (w 0x2b22554c5ff0ba6 0x16dc1018ac5159a 0x2aa42048a2d0ba2 0x23ec5634aa98236) (w 0x17fc2e68871118e 0x29822ffc11b1552 0x173456288c714be 0x2aa410185ff145a)) (q (w 0x2a6c45145ff8236 0x12143e94a2d9516 0x2b1e17e84ea9553 0x572564c5dd1469) (w 0x18dc11585670abe 0x2b3e14c823f159b 0x23fa568c59f0c69 0x2602569c6430512)))))) (q (q (q (q (q (w 0x2b5656689818536 0x183256bc01d0289 0x64413e4ad9887e 0x8820fdc1ad03f6) (w 0x18da56dc5d10282 0x190c51b4add8aaa 0x32c0774a378bd6 0x1bdc34483d10796)) (q (w 0x1c0c38387790ebe 0xeec1fa82d707d6 0x11545094adf8b8a 0x2b8e0e8822a95c3) (w 0x17d414d8ae58c6e 0x2ba6054821e95cf 0x174c4268a99107d 0xc2419a4aeb8b9a))) (q (q (w 0x26c40ae83fd107a 0x10a425483570456 0x8e45098453088e 0x2a6413e883f0322) (w 0x1764425883b0c02 0x2932509c2470f56 0x12dc41e84e905f2 0x56c0b28847007a)) (q (w 0x6a2526c8450296 0x2b7c02a883d1496 0xa044bc81d50d76 0x212441c87e91096) (w 0x1cf4526822b024e 0x1c8c34f86ad0d12 0x1c1c38587790ebe 0x20fc1fb88df0e06)))) (q (q (q (w 0x21341318ae1032e 0x273c09380291426 0x57c1238aeb0442 0x1764009884b1076) (w 0x80c56d88450a16 0x210424287ab01e6 0x1a7e31f8a9a8353 0x17342e9884d107e)) (q (w 0x12140d486ad843e 0x21142dc850b1082 0x5820d4c20315b6 0x15542af8847096e) (w 0x1ccc35d846f0c6a 0x1dbc39186870e6e 0xb441e586f90dfe 0xa040cc81b70056))) (q (q (w 0x57c5678acd04fa 0x1f2c42488390fd2 0x1eac426843f0026 0x85c41f83bb07ee) (w 0x17642cf85cd0ba6 0x2b6c42285b90a16 0x9f20b0c2310406 0x2b9c0cb4217959e)) (q (w 0x5844e7821704c6 0x8c4101884b02be 0x167c09e8ad4842f 0x57c10b821f0436) (w 0x85e11882031096 0x211a343c4b709cd 0x189434386f99526 0x1a2439e86bb0502))))) (q (q (q (q (w 0x1c1c385875f0e46 0x20fc1fb8a9b11be 0x21341318ae1032e 0x8844e780291426) (w 0x212c41d824715d6 0x4c42488390fd2 0x2b6c42285b90bb2 0x1ab424287ab0406)) (q (w 0x12140d4816303be 0x2bc3c68217109e 0x1f2c0af81110232 0x21142dc850b1082) (w 0x20ec47d801115b6 0x58e11885ff0406 0x13ea0d4c4850d3d 0x213c566855f0452))) (q (q (w 0xbe417e88470352 0x20fc41e83f70dbe 0x174c01b88e7109a 0x2dc2cf85a10b9a) (w 0x142c2dc816314e6 0x210456d85d9108a 0x57c00887cb11f6 0x17fc11882031076)) (q (w 0xfdc4cd8a4882c7 0x8820efc5bb0776 0x121c55e4217940a 0x1a7e3ad85e68c4b) (w 0x16ca0efc5d903bd 0x170456946ad847e 0x1b2a36fc251087e 0x1e0415486cb8d9a)))) (q (q (q (w 0x1c1e14482a88dff 0x2b7c0ad82810455 0xf2c51980d1108e 0x1bdc09389c714ca) (w 0x1de4110821f0f56 0x213438185cd141a 0x6a442289df07d6 0x443e58adb090a)) (q (w 0x20ec10183f1015a 0x17641dd85bb1096 0x102441f88410a1a 0x58c2068493128a) (w 0x2b410f40d18bfe 0x80c2e68ae7138e 0x28cc37c81968e07 0x85c0938acf1302))) (q (q (w 0x212c1018221043e 0xed403d46f98776 0x6dc0b081ad0f1a 0x260446c813d0436) (w 0x57c37c859f159a 0x124c4a2850d07e2 0x1764204883f0b76 0x212c068884f1082)) (q (w 0x2b6c42280b10166 0x80c056883b0022 0x13a2068c5ff02c6 0x58e17e8161896e) (w 0x3422ffc6170af9 0x177c0b140d18462 0x17ac321860c82c7 0x1c2e51582b48df3)))))))) (q (q (q (q (q (q (q (w 0x1c8e1018ae7138d 0x51247dc9eb0c6d 0x8841f089cf85ca 0x1ce63af8738940b) (w 0x16dc1fb83bb1491 0x28362dd8a9a8ebf 0x97c0cb82931489 0x261c40f8a1384de)) (q (w 0x8bc41982310926 0x6a43e44a4581a2 0xb8c26a4a4b8b6e 0x12c420c846d0a8a) (w 0xec425d89b90966 0x2094417882d081a 0x13f428685070a16 0x208c1188493130e))) (q (q (w 0x2b3a4dcc0d1045e 0x6b40f48197040e 0x20dc526c2950576 0x57c4dc8a4b1537) (w 0x8c42498987103e 0x34452288351066 0x26c24dcc3c7045e 0x20941ee83fd0852)) (q (w 0x27405b88e7003e 0x10242ec88230022 0x286c19e48e7904e 0x12ec4dd82e50362) (w 0x2094417882d0762 0x13f428685070a16 0x239c54d4a1b82be 0x102450d82471066)))) (q (q (q (w 0x207c0af89b9104e 0x20d41188493130e 0x26e611780d1148a 0x286e137825f032d) (w 0xf9c31482f9154d 0x12c4382877b08de 0x1db420683b10ede 0x141c3068825105e)) (q (w 0x292c21f84fd0a1a 0x286c41a863f0bd6 0x207c562825d0f52 0x20cc1188493130e) (w 0x176412380d1045e 0x26e42da85a50b42 0x239a3b6c3bb07ee 0x173c41a882d0a16))) (q (q (w 0x20dc3b6882712c6 0x207c0af89b9149a 0x20cc1188493130e 0x20a412380d1045e) (w 0x2a823b6c0d1045e 0x298440f48e78b6e 0x20cc1188493130e 0x3463b680d1045e)) (q (w 0x1db62e3808d1491 0x26e60c5819104fd 0x291650d81cb141d 0x13ca525c5ab0c6d) (w 0xeec52e4a4d8976 0x2a162e18a8494bb 0x286a475c8eb0641 0x7c1f04a9b83d2))))) (q (q (q (q (w 0x2a9e17e83e69543 0xa242f586ff1469 0x1b343454acf8bba 0x28d62f58a348d17) (w 0x2bc1f682f90669 0x18e42b389ea95ab 0x27443684ae18c76 0x882368c2df0686)) (q (w 0x16c42a5854314da 0x115448783dd07ca 0x186a487c09f0812 0x87c11285ab0a5e) (w 0x22e2112c26b056e 0x23724e8c88505ae 0x6cc0a24aeb890a 0x14c42b64aed8042))) (q (q (w 0xc3e165830e8adb 0xc2a25ec2cf0979 0xb24177430b8596 0xf1616683c485df) (w 0xbc217bc2c905ed 0xb2417942f18592 0xbd616482f485e7 0x154a186c2cb0619)) (q (w 0x14c44ca45538a5e 0x27be16489ee932b 0x150230fc0970c3d 0x149c29f45418a4e) (w 0x54609081508a7f 0x8020a9c12102a5 0xb0416f42018246 0xc1e161830685bf)))) (q (q (q (w 0x1572096c11f0259 0x14a42ad455d8a52 0x12e629584b88ab7 0x249a097c11f025d) (w 0x173c4dd49278b9a 0x28262e48a089377 0x2aca508c5cf1421 0x14040b14ab38ba6)) (q (w 0x23462ef88d082c7 0x249246ac5df11a9 0x170452449258baa 0x28d62ee8a349493) (w 0x26c2521c2751485 0x177457549b18baa 0x269e0f789a695d7 0xa8a4ccc2c91331))) (q (q (w 0x63c4f142a387e6 0x6a62dd81a893c7 0x23ca47ac35311e9 0x12041c148f38b7e) (w 0x288621c8a208707 0x2a5a497c5df125d 0x16ec55b4a978bbe 0x15662948558956f)) (q (w 0x28ca516c5bb1459 0x19640064a338bbe 0x19663398080801b 0x622040c6750101) (w 0x1a940c446738d46 0x19d635782008313 0x802351c6b10401 0x1b8c1a142018d66)))))) (q (q (q (q (q (w 0x1abe37283428d4b 0xd0a358c6e90685 0x1bb41a146b38dd6 0xe2637783888687) (w 0x105a371c70f082d 0x1c9c25c44178e22 0x12e639484b88dcb 0x1672374c7530b39)) (q (w 0x1de432c459d8eaa 0xe263bc83888cb3 0x1ba2371c76f0dc5 0x1b3434246e98ede) (w 0x19c636686708d0b 0x19ca040c6cd0101 0x1d9c35246738ece 0x1afe3b486be8d4b))) (q (q (w 0x622006c7690019 0x1da435741898ed2 0x19e63ab86788d5f 0x1b5234cc7570d31) (w 0x1d5c37246cd8eae 0x1a463a586908dab 0x1ac236bc74b0dad 0x1c6433e46b18e96)) (q (w 0x1b9638c86f28cfb 0x19ba359c7190d65 0x1b1434a466f8d8a 0x1a76362869c8d2b) (w 0x1b0a33fc6c50cfd 0x1b1434746c38d8a 0x80636282008d1f 0x42362c86d0021)))) (q (q (q (w 0xb34008434d869a 0xb261648010859b 0x42375c7ed0021 0xafc00846ed90d6) (w 0xb2e1658010857f 0x42167c2cf0021 0xd4c0084347868e 0x1bbe404801086a7)) (q (w 0x42379c8630021 0x215c008470f90a6 0x1c6641d80108e23 0x42393c8710021) (w 0x217c008472990ce 0x1d4e41180108e97 0x423aac7910021 0x3c1ab40118f5e))) (q (q (w 0xd5e09284b8801f 0x28d225cc1250da9 0x173452146d58c86 0xa8e32482a28eaf) (w 0xe0a3b3c34911e9 0x141454b43838bba 0x1dbe1558a448ed3 0x13723bcc5011465)) (q (w 0x10a42d686130a6e 0x1e462e783dd07c2 0xf7c1ee82e70599 0x21f23d7c5cb08aa) (w 0xcf23f6c50d0a16 0xec4404c51b05ca 0x88410b8ad69047 0x214e47484ca9077))))) (q (q (q (q (w 0x146c1d882e90679 0x17e40f7827a90af 0x150c1f786190b02 0x9f242fc51d0b92) (w 0x88426b82050a8e 0x4e42e88abf0436 0x6e430e48638a3a 0x21ae13e821e90cf)) (q (w 0x21b62d585fd042e 0x16962cf85a51599 0xcea438c09d0ddd 0x21da47ac3b10a42) (w 0x2232519c3f707fa 0x20ba51ac5bb0b72 0x20d2521c82505fa 0x29162f3864d045a))) (q (q (w 0xfa41e082ff0cb5 0x11fc3594a9787d6 0xb5c4434ad78906 0xb2c19c4aef9176) (w 0x882579c2c915e3 0x2bde1018af5826e 0x142445d4af98b9a 0x142443b4afb910e)) (q (w 0x191c4664afd911a 0xfdc46f4aff8c9a 0x167c4364b018bb2 0x93412887a890db) (w 0x12241d484aa9607 0x16e42de882c960b 0x2094284882c960f 0xb7402986829613)))) (q (q (q (w 0x2e432c40538b8a 0xa644bc465983fe 0x137c0bd81790456 0x1a0e0ac855f0a2e) (w 0x1a40778a8301e1 0x56427a406981e2 0x12ec585c55f1507 0xa5c15d4b0d8a3a)) (q (w 0x1dbe50d876f161f 0xf8a588c2930575 0x1dbc15b4b1385a2 0x71c0e980748edf) (w 0x814012821c83a7 0x71c0cb8a6794ce 0x89415e82b70eae 0x86c57680e68eaf))) (q (q (w 0xf2c04189fc962b 0x24d447485c5079a 0x18740d78974879b 0x17d431c41af87de) (w 0x9ac2e6875692eb 0x940da81448eaf 0x18742d5821d043e 0x299c10f49fd87de)) (q (w 0x79c0cb4a67840a 0xa0415941f183e2 0x2c662378634962f 0x1ddc24c4b1b8aaa) (w 0x11ce2398498963b 0xf3a58fc2950fc5 0x1c6c49a88fd11ca 0x1d42590c4990e3a))))))) (q (q (q (q (q (q (w 0x17e430e4b238982 0x11ce2168472964b 0xf7a031c37100c5 0x3c38c4371814e) (w 0x232c0078874964f 0x2cae145862c9653 0x47c09284cb0fed 0x14b430588c4965b)) (q (w 0x1af412c4b2f8a4e 0x2cc629686088d7b 0x92c599c5ef0c19 0x24062e98900966b) (w 0x2cde16282c10795 0x149c352873f0a81 0xe8435286f08e7f 0x2cee2af89c29673))) (q (q (w 0x271a59ec52b0995 0x2b8259fc53103a2 0xa545a0c2b504ce 0x2cc62938b309687) (w 0x184a5a2c4b70dd1 0xb6c3304b47833a 0x92459946618a72 0xdfc1c284e49667)) (q (w 0x9ac13487c09693 0x173413589769697 0x2d3e2af857e969b 0x27c25a8c39d0dcd) (w 0x21925a9c5cd04d6 0x21bc41c88731262 0x2d5e14a82b496ab 0x2d661af8365099d)))) (q (q (q (w 0x2d6e11185ab0c39 0x2d7629685290c51 0x18ea5adc5cd16b5 0x174c44a4b5f8abe) (w 0x2d8e1d9833696c3 0x2cf20b0c5d702c1 0x6743054b3d8a4e 0xa4164419d8a76)) (q (w 0x14ec4e9819c96cb 0x274e01482f6833b 0x2d1a5b3c00f0de5 0x157c31e419f833e) (w 0x2da62eb8686968f 0x1d8a5b0c5cd16c1 0x157c27c4b6b8dc2 0x2dbe23788e696db))) (q (q (w 0x3b40788237017d 0x8de4258b26817f 0x2132593c127099d 0x156a5b8c6510c96) (w 0x7e43d047498e92 0xf841b6846a96e7 0x2dde2b289c296eb 0x25223b0c73b0ec1)) (q (w 0x2de62e682750a96 0x14fa4fbc55513ed 0x156a5bdc6b30e86 0x157c27a4b7d8e9a) (w 0x56c27a4b7f8a2a 0x7cc5704b818ac6 0x216a5c1c2951686 0xad25c2c8a1001e))))) (q (q (q (q (w 0x85c5024b878526 0x2de44c08638940b 0x270424f4b898bea 0x18c42c5862e9383) (w 0x18c64718ae08c5f 0x7cc0f488e311f5 0x9a405289769717 0xa0415a4b8d8ba6)) (q (w 0x2e462fc861a971f 0x23b41e584c50c11 0x2c7446e4b93926a 0x2e562b184f8963b) (w 0x271c5cbc54b0c35 0x17ac4e54b99832e 0x2e7623d86411737 0x18f25cfc00f05e5))) (q (q (w 0x7a40cb4ba1872a 0x18d44654ba383e6 0x1e525d2c5310a6a 0x2de44714ba7873e) (w 0x2eae5d182b49753 0x198a5d6c5e90c6d 0x421e6c3cd048e 0xaf25d7c0a5014e)) (q (w 0x14cc25e4bb183f2 0xcec00f8332897b 0x2ed649b83ce9767 0x15543434bb78932) (w 0x12643bb86289773 0x2ef62f586289777 0x23da5dfc56513d1 0x87a5e0c54908be)))) (q (q (q (w 0x2eaa5e1c0a504c2 0x14e42644bab94ce 0x215216ac5bf05aa 0x2d2424e4bc5966e) (w 0x14e416d88e09693 0x14e647689350b7e 0x2d241be837909c9 0x23863a3855c86f3)) (q (w 0xb0c160831d10a1 0xf362df83cc9693 0x13ca5e3c1550455 0x2f2e2af8bc98a2a) (w 0x2972585c5171615 0x15542734bcd8b76 0x18342f485910c7a 0x1d6c3ac88ed0e6a))) (q (q (w 0x1d725e7c5d70bce 0x179a3aec58f0b26 0x1c7c2c58bd19322 0xb2a5e9c4991396) (w 0xf6c2298447001e 0x2f5e1c9830a97ab 0x12645ecc7210ec5 0x2f7604f821e97b7)) (q (w 0x25fa502c9011409 0x100432b4bdf812e 0x2f861c9830e8caf 0x264e1fb83bb1325) (w 0x20641498a1b14c1 0x2f9653986ee97c7 0x8b440182030b9a 0x2f9c5f1880497cf)))))) (q (q (q (q (q (w 0x2a043774be3881a 0x2a1404e880c97d3 0x1bbc023880f016e 0x207431f8be90f4e) (w 0xa041168805052a 0x11c04d80b6950b 0x238c1338a5897d7 0x200c5f586ee94b3)) (q (w 0x2f8c40d8a8517db 0x892542c7c7081a 0x11c37742258b9a 0x2fb25f1c40d016e) (w 0x13b419c4bed881a 0x18dc53f802709e2 0x2fbe54f80ab0dde 0x121421f83f714b9))) (q (q (w 0x1bbc04e880f101a 0x20742ea85b70106 0x65c11f823b17de 0xadc15d89b9035a) (w 0x2fa43d386011032 0x2fb4104822d100a 0x2f8c54287c7081a 0xadc54d82ba97c7)) (q (w 0x2f8c40d8be7100a 0x2a162068819150a 0xa041448acd1039 0xb443314a9b8406) (w 0x188440783f715aa 0x18342c9858b0d8e 0x193420686c911da 0x10fc08d880504a2)))) (q (q (q (w 0x2802363c1110f4e 0xac2c082d109fa 0x4f410d81b70372 0x23fc40e8acd1302) (w 0x2bc40785d907ee 0xaa40ec80a90dde 0x10fc1d88a9b0d8e 0x206c406864d04a2)) (q (w 0x167c2da85cd0ba6 0x1e9c08d88051032 0x80c07987c70222 0x18042a9857c8d8f) (w 0x206c2ff84aa8d93 0xd141c983950d92 0xcf419a8515061e 0x1c1a2ffc1d90762))) (q (q (w 0x1c3440e86cb0c8e 0x20641d88ad50e46 0xa42ff85d9048e 0x87c3778adb0442) (w 0x2bc3638203042e 0x1f1c08d880507ee 0x1ebc40683bb01e6 0x1b2640780a9081a)) (q (w 0x13b427884a51765 0x8ac0ae86370c72 0x64411f8acf103a 0x206c517827d0c9a) (w 0xa412385ff0d92 0x85c10f8adb101e 0x2a437780af0442 0x1f1c088811b100a))))) (q (q (q (q (w 0x1b1c101840d01e6 0x46c402822d1006 0x80c57444ed950a 0x177456f44f18b9a) (w 0x2b6c4078813090a 0x3cc10180a90dde 0x1c8c406881d0512 0x1e9c40284f1121e)) (q (w 0x2064088811b0f8e 0x14142f344f18b9a 0xa242428ade8bff 0x201440e85d901ee) (w 0x1c0c48d87a71026 0x28456d880f169a 0x1bbc3e3809b14e6 0x206410185cd09e2))) (q (q (w 0x286276880b0926 0x1862278c45507b9 0x1b262e486c78a86 0x2982381c2950edd) (w 0x1dbe08d87079426 0x284401822d100a 0x1dcc4da40a19032 0x243e3ad89830bce)) (q (w 0x1d7416b83cd0796 0x243a4dac5c10806 0x2b6c377490f926a 0x243c52480831403) (w 0x17043ae89b51026 0x284e1018403087e 0x2a4500c2031401 0x200c50985091026)))) (q (q (q (w 0x13b4405822d0c9a 0x1e9c08d880504a2 0x2a16050881b0222 0x12a4229855314b5) (w 0x514014815d07ba 0x7ec0c88a010456 0x28bc10f822104fa 0x257410185d3042e)) (q (w 0x201408c822d1006 0x203405081110236 0x7ee2498a851236 0x25742e9883b016d) (w 0x12b241dc803101a 0x6411e80e1084a 0x10a404b80b70dde 0x142450989b50f4e))) (q (q (w 0x2a9437740199016 0x1e9c04b80b701c3 0x20ec00c824704a2 0x204c40182030c9a) (w 0x56c17e88148033 0x98414d822b07da 0x1f1c36a881d162a 0x10a421f80830f4e)) (q (w 0xf3431088fd07a2 0x179c3ad8759126a 0x203c16b85d90776 0x142400c83f11236) (w 0x202c24988191026 0x200c101864d0b6e 0x280404d86ee8033 0x13b411688030032))))))))) (q (q (q (q (q (q (q (q (w 0x660fd80a11036 0x29e2212c20317c9 0xf4a41dc5910b2e 0x13242c987331306) (w 0x1cce2df883b0c22 0x1e9a4dac4030bcd 0x1bbc04a880f03be 0x284e04180a11036)) (q (w 0x200c51c8a910f4d 0x13b440588191596 0x6440285e303f6 0x2984050881b0bd6) (w 0x6440281fb1032 0x296e1c5830a9473 0x157c5c584f30afe 0x246c4078a39103a))) (q (q (w 0x7ec2498819016e 0x204c28288150976 0x6440284fd0a12 0xaea53cc4ed1016) (w 0x157c5c584f50452 0x28e44074a859032 0x2074438880d1473 0x205425d81fb150a)) (q (w 0x13f428488130a0a 0x13b44058019100a 0xaec2a388e2950b 0x2a462af8b8b0af2) (w 0x2e2a53cca8514f1 0x8ec53f4a858abe 0x7ec5d18291056e 0x206400c8805150a)))) (q (q (q (w 0x2a6e14a82ba8523 0x6440281fb0522 0x206c31f8a128033 0x6440e8a790142) (w 0x2032148c1fb016e 0x7ec05b829110e2 0x284e0d487c68523 0x2074148891b101e)) (q (w 0x206c2498a790032 0x284c40d42918142 0x1602509c80f0142 0x28e45094a798a8a) (w 0x284c00c881c9427 0x28e61688ab29427 0x203440185d30849 0x94c35344259236))) (q (q (w 0x2a5c146828b1362 0xf742428aeb0852 0x1bbc009801f0f8e 0x205c40387e50156) (w 0x179c3ac88fd0c42 0x16dc2ea863f07fa 0x2b5600e8a10954b 0x205440984bb0dde)) (q (w 0x2a9427e85050a12 0x13b4405880f084a 0xa440fd80a11036 0x124c509891b101a) (w 0x23ca00cc019103a 0x173c40d88130c96 0xefc1f086e70b96 0xfac17d85930772))))) (q (q (q (q (w 0x1c6c31089a9152e 0xe7c07e8429092e 0x202c3c483dd08f2 0x7c3e385d907f6) (w 0x203c00980470082 0x205c40387e50dde 0x21c405b80191022 0x7ee17e83e88143)) (q (w 0x11e43e342918c42 0x2044276c80f084b 0xfaa479c01910e3 0xf7a48dc4991242) (w 0x2a962148a138152 0x205440e89311035 0x162c2eb85d51442 0x126438f89910bce))) (q (q (w 0xfec407458b8b7a 0x2ba623c880e9263 0x24c4552caa50b15 0x43c3d384fd15d2) (w 0x186a5d9c7c701e6 0x283c2b3856f1436 0x207440d85f5052a 0x15be40c86450c96)) (q (w 0x2a525f1c62107d5 0x203c2ec83fb08f2 0x13f42b78bb30772 0x2f4a2b7c5bd0f8e) (w 0x10e432582551262 0x16f42e58ae91036 0x9545e94bb389fa 0x15ba5f2c5bd0872)))) (q (q (q (w 0x43c3d380f31766 0xe7c405456f8f8e 0x1c6c1ee849d05ce 0xfac48d86210852) (w 0x1e2407980a90dde 0xfec2ec83b9022e 0x2ece3e3880f08f2 0x191440e82951599)) (q (w 0x2ece2d485b11766 0x286c15a85731291 0x283c2e585738ace 0x207440d829517cf) (w 0x2fb640c86450c96 0x84a2b9c573141d 0x13641f081270106 0x13fc405881305ca))) (q (q (w 0x157c29b88150a0a 0x19a447686370c26 0x1c9438e85950bd2 0x24c424c89cb17ca) (w 0x15cc40d843904aa 0x16f440c85a515d2 0x11ec2f58a2095d3 0x2fc605483e097df)) (q (w 0x2fc65f882e70ddd 0x50c2aa81f30af1 0x135426b862905da 0x1c6c25d854311fa) (w 0x142424e88151026 0x2fc4405839f0a0a 0x175408b878901e6 0x2a9449887c708f6)))))) (q (q (q (q (q (w 0x2fbc40d847b0412 0x2ecc574881d1262 0x1e9c3e380f30ade 0x9bc0a14aa5821e) (w 0x135c30d82ed17e7 0x204c25d854309aa 0x202c2828509102a 0x284c214858b17e2)) (q (w 0x2fbc40d8aa50bd2 0x207423d82091262 0x1e9c2b78bb315d2 0x162e3e380f3021e) (w 0x172c40d893117dd 0x2ecc574881d0b16 0x43c3d387c70ade 0x27243bd458b81e6))) (q (q (w 0x10e412a88dd0bd6 0xe6c2a585809263 0x18b42f48b969393 0x206c24d871b11fa) (w 0x126e2de85d51262 0x10a4509c54b07dd 0x206c2e589c90936 0x20742ea847b1262)) (q (w 0xa4c1478295032e 0x162c14082ad055e 0x1f1c5f6856f1032 0x8b4402810f0f4e) (w 0x204405080f30b7a 0x2f642f340a18032 0x1db42c98a20855f 0x126e08787a70f8e)))) (q (q (q (w 0x1db412a85931395 0x126438e89350b8e 0xc542f3456f8866 0xeec2ec83e70796) (w 0x1e9c5f4880b101e 0x18844c8849b0ade 0x1c7438d871f126a 0x10cc20085c70932)) (q (w 0x203400c881109da 0x25d440e43158142 0x126e23787c708f6 0x24d433583bb101d) (w 0x43c3d386570e3a 0x1c1c408849b0802 0x6440c83151036 0x2da18ac0a1101a))) (q (q (w 0x1e2404a849b8082 0x1f1c07c80fd0f4e 0x15ca2c5c0f30dde 0x207440d85a58b4a) (w 0x206418a86450c96 0xc5600c88110b16 0x171c4e5820f1641 0x162c2f586410866)) (q (w 0x10043e3847b0502 0x6440880a1101a 0x272618a8295103a 0x2c82552c8190e0d) (w 0x43c3d3808d086a 0x206c55285c701e6 0x11ec20086451392 0xa0414a881d0f8e))))) (q (q (q (q (w 0x203400c8811062a 0x10437740a18142 0x2841168804862b 0x9b4560825c8143) (w 0x269413480e084db 0x176423c891a81c3 0x162c40787c70776 0x10cc40d458b8802)) (q (w 0x2044328897f0b16 0x201404b880d0032 0x2696050880301c2 0x162e3d384350b15) (w 0x269400c880d1022 0x272600c88110ca2 0x2ea44a485431755 0x207440d85cd04d6))) (q (q (w 0x2064322864b154b 0x2ba647182b69583 0xabc32b4b9794c6 0x2b042c5880c855f) (w 0x200c4e488051022 0x162e00c89a50142 0x269640585051029 0xfec1dc84291235)) (q (w 0x203c50b8ab307ba 0x207437785d50052 0x19441018ae70442 0x271c40287a7020a) (w 0x204440c826b04ee 0x162c2e9809f0032 0x29b24e4c0a11006 0x186c55981b509a6)))) (q (q (q (w 0x87c10d85ab0b62 0x162c2e9809f1392 0x25da269c0a11006 0x162c4e4c5d3013e) (w 0x1bba50bc0a11006 0xf742d882210052 0x2c6c2724a6d9296 0x1e9a560c2fd11a2)) (q (w 0x3fc07c880501c2 0x1644560880e81c3 0x188439a860d0bd2 0x179c3ad875911da) (w 0x20542eb85050eba 0x2b0620285b70c96 0x2eae00c84251021 0x157c25d82f909e5))) (q (q (w 0x164c409862107ce 0x272c27e85090e36 0x1f1c0708bd30932 0x2b0440785d91756) (w 0x134c40d85b70c96 0x20440508803080a 0x272a560c2470032 0x1f1c2f5847b01c2)) (q (w 0x192c1238ac1103a 0x1014269881b0b6e 0x6440880a11006 0x27c2148a6c81c3) (w 0x284401858b0ba6 0x29b40708a1694db 0x162c48086ee81c3 0x38440580a11006))))))) (q (q (q (q (q (q (w 0x273e17389ce81c3 0x29cc0798bab1235 0x203c2ec83fb0dde 0x29b407085b10772) (w 0x174c269881b0c96 0x204405088030b16 0x157c27940a18032 0x134e40c8ae881c3)) (q (w 0x206a2c5c5eb1725 0x1914506858b0eae 0x16ec40c84d3103a 0xeec2ec83eb0e0a) (w 0x287448d44d39026 0xfc400c88110ca2 0x1764205880d0776 0x134a2c5c0a1101e))) (q (q (w 0x206a269c21b027a 0x134c123826b0c26 0xf2c4768813098a 0x17641f58705126a) (w 0x131650683bb0b76 0x504269cabf09b5 0x283427e84c50ba2 0x1c1449a83cb05a2)) (q (w 0xeec2dd85d907d6 0x206c1358b96898b 0x1314322864b103a 0x2064479858b100a) (w 0x20341f880191022 0x1316050880f0816 0x19143258aa51009 0x246a2c5c8190ca2)))) (q (q (q (w 0x102c40683bb07e2 0x2842c5880f0bb2 0x131407980191022 0x203c00c8811084a) (w 0x206c4bf87a6884b 0x20442128433086a 0x284205880d0032 0x195436782de884b)) (q (w 0x1316477861285bf 0x1bba2c5c2170289 0x109605080ad084a 0xcdc0f3839700d9) (w 0xb441cd807700f6 0x1e241e5849500b2 0x3f449a871b0f4e 0x1c14310808d09fa))) (q (q (w 0x2f3448d8a0d0f8e 0xfc4377804707d6 0x102c40683bb0b76 0xe5e401880f0bb2) (w 0x1e9c38e89350cd5 0xe5c079810f0932 0xeec1f8881110e2 0x200c205880d101e)) (q (w 0x169614a85a4872f 0x1914325881d1036 0x43c38346cf9032 0x10cc21a881b0f4e) (w 0x8b440286cf072e 0x102c40684251006 0x28400c88111032 0x200c4ae8b4c872f))))) (q (q (q (q (w 0x21c62378638884b 0x11e42f38bd90929 0x2fcc1f748ef8bb2 0x135426b83d705da) (w 0x204c40a85430976 0x179c27e85090a0a 0xe7c24e871f1322 0x45c10485bd0f12)) (q (w 0x1c1c2e5842501e6 0xf1c36783f11032 0x204c5488814884b 0x13f42848505103a) (w 0x264430685e70bd6 0x125438e871f11da 0x91c53b87a70872 0xfc440c80b114c2))) (q (q (w 0x109440d85b70d9e 0xa04498881c91e7 0xaec54d88030f4e 0x45c0fc8acb14ee) (w 0x16dc479839f0f12 0x1b3c40c84251036 0x202c40785d9081e 0x6440880a1072e)) (q (w 0x1b3e2e9821e884b 0x1da2479ca6911a1 0x13b421249318b6e 0x135a212c0191022) (w 0x1bba50bc547027e 0x200c10185cd1406 0x28762128805045a 0x29b610185cd043d)))) (q (q (q (w 0x23a41e882110999 0x27b2548c5c5126a 0xf1c20749ed8b8a 0x2a961cb80a10032) (w 0x142455fc7590bcd 0xfac40986210b72 0x200c4ae84ed1402 0x2a9411686510bb2)) (q (w 0x2841f880191022 0x109440283971016 0x10a45ed85e6954b 0xa440983e30a12) (w 0x80c11086ef1402 0x13b43d381051583 0x1944401895d04ee 0xeec40685cb045a))) (q (q (w 0x2a942c785890772 0x2841f880191022 0x109440283971016 0x135a4aec80f143a) (w 0xee45f14a1d8976 0x14242f38ac10eb2 0x204c2ec85d301fe 0x203c20784ed0f8e)) (q (w 0xfc440880ad1402 0x16dc11688031016 0x206c32783970142 0x2044212880512ba) (w 0x177446e40a18032 0x10960ea8ae2872f 0x15f2276c2950ae5 0x292c54f495d8736)))))) (q (q (q (q (q (w 0x2a960ad856b1403 0x1262560c5cd09d9 0xe0c1c44ae393b2 0x1cf439683e88707) (w 0x29762ee8a5c8713 0x18ec31c842513d5 0xb5c4be4ae99302 0x2e4e0f482b492fb)) (q (w 0x290631087351481 0x3ba5d5c3b10b01 0x18841f640cd819a 0x2f6e13989c49767) (w 0x2a725f4c3b10961 0x25e254ec2b5170e 0x25e615e82b70482 0x2fb61ed802707bd))) (q (q (w 0x2cda5f8c045136d 0x86a5f9c4330b82 0x41424c4bf596ca 0xfcc23b8649086a) (w 0x170421f8b3697ef 0x11e407c891a97f3 0x2ff6204894a97f7 0x28e05182e707b9)) (q (w 0x215a5ffc3b5095d 0xc242794c01808e 0x301609c821a9807 0x30a603c05d0479) (w 0x255c4284c098222 0xfc41fb83fd10aa 0x2dae5b5831e92af 0x18ea605c16709e9)))) (q (q (q (w 0x30a606c5650912 0x3c15f40c388ba 0x2ab2608c3a9181f 0x6d40a14aad8b92) (w 0x305613883ee9827 0x2f1260bc1f5135d 0x1eb42008c19886a 0x215408d810f10ba)) (q (w 0x30461d78c109837 0xf824bcc9790435 0x5844324c1d85ca 0x17d4137861a983f) (w 0xaa610c5510b92 0xdb41f04c2380c2 0x2dd41ef4c2587be 0x309e0fb807a96eb))) (q (q (w 0x30a632780ff0931 0x18e2608c8691821 0x201a121c2430482 0x1cb42ce4c2b81a2) (w 0xffe1ff8bf2985b 0x1352617c3af0965 0x248c42a4c3185ca 0x30762e78c1c9867)) (q (w 0x30d621480f30931 0x30ca61bc11b0959 0x2152619c083013e 0x7d42c04c3987a2) (w 0x30f613589589877 0x186425985f71821 0xb941ee4c3f8a86 0x73415d4c41813e))))) (q (q (q (q (w 0x2e42621c1e502ea 0x21a46074b918a86 0xb0c5b585e6981f 0x17ec2134b6b8582) (w 0xe3c31d4c45890e 0x2fb415f4c47871a 0x2fe2624c4470786 0x27415f4c4b926a)) (q (w 0x313e2fa8aac989b 0x31462fa82771559 0x2192629c3a70afd 0x15a42bc4c5589d2) (w 0x31660af852298af 0xafa62dc5650aed 0x11e424c4c5d808a 0x318623c893c98bf))) (q (q (w 0x38e087809701c5 0xf2a620c40b1881 0x306442a499b9336 0x30e604f8c389833) (w 0x15ca631c5ad09a9 0x21bc632c2950b92 0x1914325883910e6 0x1352633c8690ca2)) (q (w 0x168c2d684db1826 0x1f3623c87cc8b47 0x217442883a50679 0x882609c3fb07fa) (w 0x8c440381391866 0x208410185d10f9a 0x216416082c3045a 0x13541b9846a9867)))) (q (q (q (w 0x16b41e18b4d07ba 0x80c30f8ab3013e 0x1c1449a8c190ba2 0x187c3e687ad07ce) (w 0xb1416182030ba2 0x19aa60cc85d10b2 0x176416282c314e2 0x2162538c85907f6)) (q (w 0x9c450f4c698f9a 0x2fcc214886f057e 0x248c04180b70796 0xb0453887ad021e) (w 0x1c1449a8c191042 0x30cc41c8c6907ce 0x21741fd82c30bb2 0x2b5250fc2c510b2))) (q (q (w 0x2ac1f082bf0b5a 0x287c42a8a718b9e 0xe7c19e885095ab 0x45c3c7849d0736) (w 0x313405b4c1981e6 0x215456a8c671832 0xf9c310871b143e 0xfec619883918d2)) (q (w 0x176416282c310ba 0x215c4284a1f90b2 0x5e40ac88650a0a 0x179c06880190276) (w 0xfb415f86210eb2 0x21642ec82c50586 0x20c61c4857943e 0x30aa56ac2c1058a)))))))) (q (q (q (q (q (q (q (w 0x215e50f885718ba 0x4ec60cc15902f1 0x1434282880710ca 0x52c0ac8c549867) (w 0x34400c813b02f2 0x29fa00cc2c70586 0x2a145d181f5040e 0x18fc43982950576)) (q (w 0x30e6434870710de 0x11246088c5b181d 0x17242a18c3f08b2 0x191c326887310de) (w 0x2ba2608cc391072 0x18640d885af0946 0x150c55684d909aa 0x21cc43785c90bea))) (q (q (w 0x46c41c86470c9a 0x304a251c8691822 0x215c1fb885514e2 0x29c650f88590946) (w 0x303c04e845312ad 0x173c5388c49057e 0x128c42b83f710aa 0x318a251c859143e)) (q (w 0x87c55983dd0c2e 0x21544108203013e 0x16dc2dd85bd10de 0x26d2251c4a30b6a) (w 0x146c25148578b76 0x2741018ada92af 0x16ec2de88551042 0x34428e8806936b)))) (q (q (q (w 0x287e2f38c6710ba 0xafc3108759136a 0x255c42883fd07da 0xb1416188590bb2) (w 0x1ba2251c4a309fa 0xf442f38605041a 0x188449a8759178a 0x17641fb83ed0e0a)) (q (w 0xb0416282c310b2 0x2192302c855058e 0x103442849578a1e 0x8b4383883894e3) (w 0x21bc3d6897f1042 0x21545e28bf3086a 0x2144206840b10ba 0x2c405688691866))) (q (q (w 0xfb438289350166 0xb0c1f88859058a 0x21725f9c2bf136a 0x2fcc2f3801918ce) (w 0x1d64384873b0166 0x216416283ed0c42 0xafc4da82c307e2 0x6427e8a1e8033)) (q (w 0x18843ac82bf136a 0xfc442c82c507da 0x176425180198586 0x151c26c44a390b2) (w 0x287e3b78838936b 0x1b1a5f9c11b1871 0xf9a363c5c90bea 0x179c3ac86210f9a))))) (q (q (q (q (w 0x303e2dd82c50586 0x2084608c22d1071 0x30fe0a584e89827 0x307e0a58159183d) (w 0x192c328864516a9 0x312609b82be96ab 0x5e441c822d1042 0x201c0ac8051135a)) (q (w 0x13f4284850b10a2 0x18843ac8b550bce 0xb0c43287cd07ce 0xfec2dc85d9058a) (w 0xb141618bb28f9b 0x306a62ac3fb0bb2 0x21cc14a8c3917ce 0x1944322886f1072))) (q (q (w 0x1bdc3ac85e70c96 0xfec3e684ff18aa 0x1f3643485d90b72 0x20e25f3c4a310c2) (w 0x179a61cc873052a 0x191461c4c558ec2 0x2a443ad4c398ca2 0x2f9e5f3885898b7)) (q (w 0xec4631c0510679 0x14242858851100e 0x2f9c42e84a310c2 0x31ae5f9883898d3) (w 0x2f9c42e80511855 0x2dc626860498db 0x31be25188610b72 0x2174608c11b1821)))) (q (q (q (w 0x19346354c7197ce 0x31ba639cbe710ba 0x176442c4c75806e 0x2dac1fe885898ef) (w 0xdc63b8c6d10a2 0x8b441c811b18de 0x16e45f3885d18d2 0x31e663984a310c2)) (q (w 0x103442885090c09 0x16e45f3885d0812 0x2daa302c4a310c2 0x16e41fe8c7118ea) (w 0x13f463984a310c2 0x31ba5b5c60518f2 0x2f9c42e8c6d1822 0x18163028c7909fa))) (q (q (w 0x18144288b6b10b1 0x13f4634460598ee 0x11542e583da96d7 0x31a622a88f69823) (w 0x2174434822d143d 0x1816302886f17ce 0x91250fc22d18d5 0x260448e84870186)) (q (w 0x2de43918b891732 0x173443985f515ce 0x31cc41c886f0c8e 0x2f9c42e886917e6) (w 0x30e30288210406 0x21bc1e8843f0121 0x173433e8855178a 0x4b411086930ba6)))))) (q (q (q (q (q (w 0x132426681270346 0xb1449a88e915aa 0xb1c160800b000a 0x80c25188610b72) (w 0x16e434f86051042 0x31dc06184a310c2 0x27c2e98220800b 0x30e1fb88588017)) (q (w 0x30c42a8c490015 0x30e30288210406 0x21842848a7116d5 0x128e5f3885d0946) (w 0x2f9c42e80d10009 0x30c61540058946 0x165f3885d000a 0x80c0028b650015))) (q (q (w 0x128e17382c88187 0xff41fb885110aa 0x307a302c00510b2 0x1f3442c46938586) (w 0x2476204885d0d3f 0x304a538c09f1699 0x2dc42e811b0186 0x313442c891d0f9a)) (q (w 0xb241768861003e 0x306c41c40c3800a 0x8c405b87cd926a 0x17641f680190e0a) (w 0xa460c880710b2 0xb0c15f801f004e 0x16ec3028005058a 0x1f3215fc0c310aa)))) (q (q (q (w 0x2dc1f687050462 0x6442c801f004e 0x1416282c30592 0x30c42a85bb0c0a) (w 0x80c2e882208033 0x662eb80188f9b 0xba46078c3310a1 0x14164885918ba)) (q (w 0x175c06188550c0a 0xafc4328019100e 0x287c42b491d98ce 0x13a439a8759143f) (w 0x1f34282814b1042 0x9c014885102f2 0xb1c161801f05d2 0x175c0618855000a))) (q (q (w 0xafc4328019100e 0x14164891d10ba 0x255a432c51d057f 0xafc43288070032) (w 0x6434f88608033 0x80c2e68220857f 0x2345fc882110de 0x44449a87ad07a2)) (q (w 0x9c1f680b70e0a 0xb2442c8b65003e 0x1416082c50586 0x30c42a85bb0c0a) (w 0x2174206869f98ee 0x2c434f42bf857e 0x1c1462587ac8d3f 0xb1416183ed047a))))) (q (q (q (q (w 0x9c63b88550c0a 0xdb41a482f50046 0x30c00c82bf05de 0x1734437869f000a) (w 0x9c4f782030442 0x30c00c82bf05ea 0x2152177c859000a 0x142463b80c3143e)) (q (w 0x6443082bf10a2 0x208462d82ef1042 0xb1c16082c505de 0x214428488550c0a) (w 0x30c00c82bf10c2 0xe7c0fb878e85df 0x1b843498b4902e6 0x14243ac87630e6a))) (q (q (w 0x1554507469390a2 0x21cc437873709ca 0x30e43258a9116aa 0x201c34988570c8a) (w 0xb0416282c3045e 0x31dc42a8605058e 0x2184428850913de 0x6415f82f5003e)) (q (w 0xbbc42e80050186 0x10cc325890e8d27 0x91c2e6886f07fe 0x2084101821b0442) (w 0x9c177885d0d26 0x214417a89ef0a12 0x16ec00c8861057e 0x30c42a8605000a)))) (q (q (q (w 0x662448b76800b 0x5e2061c1390f99 0xcd215fc5190092 0xea45df40438086) (w 0x3c38842ef868a 0x26c38842f59126 0x4e4102821c87ff 0x1a4e0f089548c0b)) (q (w 0x9942b181e50af1 0x7940bd469f87de 0xf6417b478f82ae 0x3e44f043d9804e) (w 0x50a3d6c4350cd6 0x9dc3d548078052 0x5f40e2817890c3 0x13a40e0815090cb))) (q (q (w 0x12ec49f491d89ca 0x10cc2f58bba92ab 0x41c07f878692af 0x224047865e93c3) (w 0x198e219866293df 0x65a50fc981141d 0x187430c81b90472 0x19441fd849895ab)) (q (w 0x17ac12a89b29693 0x2d5620580b69367 0x3f424e4b6b80a2 0x26c10b4b77873e) (w 0x255628989549733 0x97413685ab1589 0x1de2136c295056e 0xe240b147798776))))))) (q (q (q (q (q (w 0x9444e5438985fa 0x5641154bbb8872 0x13e417c83e8977f 0x2f9e04d8ada978b) (w 0x5ca5f9c2030dd6 0xa4c5e34bf9835a 0x177c17e84e8981f 0x1332609c1250242)) (q (w 0xeec3fb87f11472 0x174c04f8a049473 0xeec3f787f10a42 0xee410184771262) (w 0x18fc2f3875b0dd2 0x175409285eb09fa 0x28163f981230b6e 0x143c51cca390fe5))) (q (q (w 0x1ba41dc8a050ff2 0x48c2f3875b11d2 0x17542db8125023e 0x281627e85eb0c7e) (w 0x281650283fb0fe5 0x1fbc29080d10fc9 0x28143fa87f307fa 0x1fc41dd87f2940b)) (q (w 0x47c28d8a389837 0x1d6c37483b911d2 0x13f431f8a050bce 0x16dc2ea81250bd6) (w 0x2acc3f84a398246 0x47c26682d105ae 0x2fcc3fb4c1f824a 0x28e43f78c1f1857)))) (q (q (q (w 0x1d6c47486e90772 0x4940918a050bce 0x18fc2ea85b709fa 0x10a44d84a058bd6) (w 0x87c12383e31473 0x306c60fc5d3013e 0x2fcc3fb84cd05a2 0x1d6c47486e90772)) (q (w 0x48c50283f10bce 0x13f41018125023e 0x17ac31f85d50b6e 0x174c0538af4940b) (w 0x5ac4c0822a95eb 0x80c3fe8221042e 0x260457289fa9837 0x80c2e980a7042e))) (q (q (w 0x8c43f449fb8ffa 0x1f9448189fb1867 0x174c50288011836 0x102c37587f1014e) (w 0x27ac56649fb8fe2 0x2604291822b02b6 0x80c3fe821715b6 0x174c37580a71836)) (q (w 0x27ec50288010fe2 0x8c429087e493f7 0x145c2eb87f89837 0x1334474875b0bce) (w 0x47c5f987f705ae 0x19342db84fd024a 0x27ec60d87ef0806 0x30e611887e49837))))) (q (q (q (q (w 0x280c3754c1b9836 0x235c3258bd29893 0x11bc079811b0fea 0x71421f8b431596) (w 0x91c1348a2b0f4a 0xf1c2db84fd0ffa 0x1fa41018a9f13f6 0x27ee50288011836)) (q (w 0x2d0e32584791419 0x2a7c3328a8902b9 0x80c4fd8c490b3e 0x28144008c1b0fd2) (w 0x5540b7870a93f7 0x1fa414a8a9f13f6 0x1ff450288011836 0x5c454e470b8406))) (q (q (w 0x1ff41358b530262 0x1fca4fdc70b0ffe 0x179c3ac87351826 0x1fe42dc84050bae) (w 0x148428b87f70fde 0x1fa432884fd0a3a 0x1baa4fdcc3913f6 0x1fa45a68a058136)) (q (w 0x27ee38587ff13f6 0x1bac54ec09b15f1 0x27ec3fa80d10fca 0x2f3a385c70b0ffe) (w 0x193421f8a0d08de 0x6a43f487a51002 0x55427f8a2b04c2 0xfdc12387f90452)))) (q (q (q (w 0x86c60c81790ffe 0x4dc0228a9d0fe2 0x1fcc3e28af50136 0x80c3fe81210dd6) (w 0x2fcc3fb85b90e16 0x4dc00d81788e17 0x306e32687fe93f7 0x240261cc2931865)) (q (w 0x6a43f88c4b8816 0x8c43f48b4d0ffe 0x48424283890fde 0x313638587e50a16) (w 0x2d0c3fa811b1589 0xe243f78c4b0fe2 0x56c3fc86eb0242 0x1fdc2858c390456))) (q (q (w 0x1f943e287f317e6 0x18ea090c2030e16 0x1ffc0908ac588de 0x31344008425169a) (w 0x30e4115815b0ff2 0x1fcc101870b0fca 0x1bac5f987f70f8a 0x48638587e51866)) (q (w 0xfaa5a1c46f07d5 0x200424285eb185a 0x1fa45a687ff0c6e 0x4842d483b90462) (w 0x109409281231872 0x1fdc2dc87c50406 0x176438587e517e6 0x1218fe6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(5,117110136520868),(6,14499438098204019703812),(7,1053962173398220933),(8,10470064156),(12,140204712927439),(33,65289669010057028514750597),(41,16783369638942690720659733891573227525),(49,887303695062114436),(52,3189150858733424164177580376735061221398781969),(64,15975249690491451768851),(80,1376296),(81,8117540287063193264261),(94,25942836127355921462632720756362311845709443399697),(95,5801467373239612014733242684030990),(97,125906229469332),(102,708130115659372115452030607389),(104,1843241),(108,102265387180181),(112,1148545463832297670),(113,8117436690526526218394),(144,815247749754322979),(150,10773132750418941878276),(151,10773348927599370608644),(168,1324083581899038726),(169,1324114368627269638),(176,13208337187768912887846),(177,13208332683068834390054),(196,14499618255385133416482),(206,63145550654552837226635123111147970596),(207,114852675792886372512440365),(212,4686036001856091234335),(215,76473561155696537263022254),(233,7047444454062500708488),(239,38690238382108756685332500),(248,1053948428160475281),(253,12618036868861905264713),(256,1842004136921817106),(267,1098977826827509908),(269,103366241058964),(274,1139516820744831124),(283,981897982156210240),(286,8117549265122437005452),(289,140202632241307),(302,1053948428361777309),(304,1053946228801650845),(306,1139539361270186141),(310,1148546560793247901),(328,15237474527328661594185),(337,38388006895679902000398401),(343,21270041544125409628180879924118421533),(351,8523301078498788278405),(356,1613956),(357,1630340),(358,1728644),(359,1859716),(362,107599010100150317097787465),(367,2028429149014349121198275170451460),(375,77078319213415630957715663),(376,954875284611965060),(377,1026932878649892996),(378,981901280825409620),(379,1026937276964839556),(387,12027736546106405347334),(389,13826064583),(390,15436677319),(391,15436726471),(394,92368708640808),(417,15053020595190753755202),(419,1679492),(422,1695876),(425,1794180),(427,1837524729771876418),(440,73752592536779443454517381),(444,487342838059039030530517150028707184369696),(449,4605623891780322155403737747064302053372846150),(451,106115624304809),(452,31133566520766339901628454),(459,115457138711705834291388478),(469,9335065929974206242976),(482,14631469267),(486,69289680713377433653755666482873409604),(490,15089914065743839068194),(492,1026942224767164565),(494,990910679573102740),(498,9335115471769868869780),(500,1540282755513507910),(503,139104060407996),(511,116560380469332),(523,126941712488478997090025498),(530,16040476847),(569,871548477969045275582340005917),(589,972865490375549061),(593,14295834821),(604,1787985133870800962),(606,15436906723),(610,21270183520993844115684454984462073888),(617,73753035317174659844440212),(620,1062977070777794724),(623,1071984270166614182),(630,1148557009576870081),(632,9335065929974743072916),(668,1032480683002375749972653678669),(671,1639370194458083372),(672,1639378441399271468),(681,1135037413527748780),(684,2576140873485644109582156943425570),(685,1648378493358686254),(686,1648386740299874350),(694,1144045712428351662),(695,2596457943597154669238087837810717),(697,9408979022453719703742),(709,604183654621506695800311414916),(718,129359564235807841105625138),(721,70126147096801536703266948),(722,1148557008905445544),(767,113643749941746546684657737),(770,9003042535651572883625),(783,1098984424098644125),(784,3383639),(786,1148555359436939483),(791,14093889002892771967038),(792,1148546562739675308),(810,14351864145614343290884),(811,106390194929471083625316381),(812,124824616379946375282065427),(813,14647012050793696116740),(814,765085634516693075998571724820),(815,15089733908562725355524),(816,8458074324795254058360452026114125),(817,8458081755156015568616188358983740),(818,106115489980583),(819,76171108339870595208839340),(820,3547445),(821,102762273731957281459183645),(823,3350799),(824,3547409),(825,14352044302795457003554),(826,1801471740275482642),(828,3252501),(830,3318037),(831,3350805),(832,3186971),(833,1148546563343458440),(834,3547421),(835,108203214782563847118823462),(837,3547423),(839,3350817),(840,3285285),(841,1053948428160475305),(842,3350821),(844,3252519),(845,3285287),(846,3350823),(847,626468995135880870838242975901),(848,3547433),(849,1819486138784964626),(850,14352044320389790793794),(851,14610298719827390726178),(852,14905446625006743552034),(853,544742282047504065472407961628),(854,9003029036947452944562),(855,14499618272979467206722),(856,14794766178158820032578),(857,14942340130748496445506),(858,3416373),(859,8412616116498780954676),(860,940873120095352198416701169733),(861,389300641935207681905832887037490209366020),(862,117268165960611931365933084),(863,3219773),(865,3350845),(866,1925252),(867,140204712960220),(868,139105000005852),(869,3547457),(870,3252551),(871,959370086871089300),(872,2150183033198643116711202311913476),(874,14093884498192089227295),(875,3285319),(877,103064763441275221303656456),(878,2892105),(879,38388006850642804872568861),(880,3514697),(881,126035018123768025208995866),(882,3318097),(883,14610298737421724516418),(884,126035018231867610875183154),(885,1081379),(886,1081451),(887,11275370536),(889,15301902436),(892,114852638899398225093468220),(893,103065538357668497993728060),(895,115759369887351677789798432),(897,1148557008905445536),(899,139103925969056),(901,12148088867),(903,13422854216),(904,14228160596),(908,12885983296),(912,3514721),(913,1148557008905412789),(915,16912515196),(916,15436120166),(918,3514711),(919,3449189),(920,3481957),(921,63140865368410444705342629295335899156),(922,3383655),(924,3449191),(925,3481959),(927,37480722203628425615786028),(928,3285357),(932,1783486482179801134),(933,15033466976),(935,972894630654935133),(936,124826092412252981700476978),(937,12080676916),(938,9664757776),(939,76473192193778621430956192),(942,316950433269033357581189013564),(943,12544348967910376710164),(944,3088743),(947,9335043413626075128008),(948,4722888957057577967689),(950,102763306749625409194074141),(951,139103926231233),(955,3137889),(956,287233222680701967968844193828),(967,1044962118888398984),(968,517267251252733703770104018119229789077564),(982,2596388618048038948790388941643805),(983,9335065929974743113876),(998,125906229428372),(999,1081374),(1014,125357748199465),(1027,887308094182588581),(1028,8449581680390435315848),(1041,8449622214436684636296),(1053,2535588435190223010516664742019092),(1065,126034796825896133218549796),(1067,13872528069060052295753),(1069,1081430),(1071,626466878999079603339101806748),(1072,9334917296341484306460),(1073,76170776109298042581254292),(1074,1044931332160127112),(1075,9335178535360200933549),(1077,5111771392894694557955879068729492),(1078,77078319289954831235776660),(1080,140204511314015),(1082,17046732926),(1127,116561655111769),(1128,103366958043230825345597513),(1129,123158187941952),(1130,103366958043227526810714191),(1131,15034122329),(1132,99517413433477),(1133,846776247090651269),(1134,115457138711705835902058558),(1135,12618104422856315822165),(1136,1765480330611507246),(1137,1148546560793501868),(1138,14093889002891698135102),(1139,4686036001856561020990),(1140,3416421),(1141,103669226351082535891025928),(1142,3416445),(1143,2596435662792178415199233025638431),(1144,21270183535851542844599138460688384032),(1145,487341176321185540725606491530273262977062),(1146,8302007721203017785480),(1147,1148557009039884501),(1148,102762974726247580644745236),(1149,1148548759615291564),(1150,3383679),(1151,2596462903820604222816333502840863),(1152,7969952822025367494789),(1153,9261238419633185661061),(1154,1067452076055625780),(1155,108203214782563847118823494),(1156,977380080823631924),(1157,14130782486092791480408),(1158,1148557009576755388),(1159,844313797031065508779735580732),(1160,2810197),(1161,66498004196050638557839424),(1162,274854729019115366590001463342),(1163,106113677393950),(1164,1013431976714764489),(1165,2596440612436604691930289309106208),(1166,7261830582517546880698291272876038),(1167,1148557007965921461),(1168,2892119),(1169,3468379745758919294996),(1170,14093884496543291547710),(1171,1148557007965823149),(1172,119303454752840),(1173,119303454769224),(1174,2941269),(1175,272378244514519284621985234982),(1176,4722929489454224302153),(1177,107598678058756989319151652),(1178,3416405),(1179,2892117),(1180,977386677893398592),(1181,73753182891143743537709225),(1182,21270041497080665636292930020198367264),(1183,1044962122311188649),(1184,115457138711701987074490451),(1185,846776247359185044),(1186,977386678698704960),(1187,119303454654494),(1188,1148557009576886460),(1189,990910679573217461),(1190,6863004042621361627236),(1191,1026943867390058592),(1192,106113676853276),(1193,81919253839900),(1194,127008962560169),(1195,21270224108098994920349051613742800928),(1196,106115489931424),(1197,1013430876934578336),(1198,130857722839121),(1199,900801844728102964),(1200,139103590645948),(1201,139104663273524),(1202,1143996227424780340),(1203,2150158270771006118241827568320546),(1204,1148549312323993772),(1205,1148547662922252463),(1206,9408979015856314253487),(1207,1139548159443738805),(1208,66498041337254359413522460),(1209,1139548159443640477),(1210,140204712902846),(1211,134153036538004),(1212,70729281737444505093890196),(1213,2924885),(1214,19275915559573569796066474858685693972),(1215,139100368904340),(1216,140203437580460),(1217,3514709),(1218,1013408883009912884),(1219,810736450055700532),(1220,954851638131720256),(1221,88517129191488),(1222,88521222914112),(1223,88521222914078),(1224,3449209),(1225,316948317648849031980066185236),(1226,1144045712428294318),(1227,1071984268623323333),(1228,70730462455180858096132256),(1229,2596440618179371269981251945775172),(1230,1044930232648499336),(1231,8560158544446727987336),(1232,106115624149152),(1233,1139538263033618601),(1234,1035937876733141032),(1235,1071967223843987592),(1236,1540284405183602758),(1237,1044941227764793480),(1238,905329639316308104),(1239,139101174366365),(1240,4686036001856426803260),(1241,940873120169152685510756835357),(1242,1044961020786090148),(1243,972865490979455109),(1244,1135011022027219100),(1245,8560320698775009566884),(1246,3137879),(1247,115759001083088888255889478),(1248,21269757543345609902387198360010620936),(1249,140204713033950),(1250,1099004215777730733),(1251,1139539361270243502),(1252,14295728309),(1253,21270183535851542438757256940415844384),(1254,21270183535851542438748247541600976928),(1255,7859218307238809895077),(1256,9298185943824139460677),(1257,1026937276964839589),(1258,103367843486943064869191750),(1259,1098977826827305021),(1260,106692426519498125117997118),(1261,115461676898979994475085918),(1262,106115490078880),(1263,8412616123095850721344),(1264,79171347292193),(1265,8781695134059420057773),(1266,130857454665901),(1267,2596462895357238023783994054197280),(1268,76171108339870595209101516),(1269,140204578291884),(1270,102762421323925919114084425),(1271,123615801299355078483943430),(1272,134153036538020),(1273,15772049460),(1274,8634116660276118233255),(1275,115461234177122225445879926),(1276,21270183535851542254262790756862754836),(1277,8560104494653659848837),(1278,76473561128674939498832040),(1279,7084401004151520624668),(1280,1148548759816749222),(1281,1098981675319574661),(1282,12147925027),(1283,3481929),(1284,9335097462319832473764),(1285,140204511707329),(1286,576517933217013845),(1287,140204713033918),(1288,8560320698775009263749),(1289,139102986404013),(1290,316941969976567255590391824416),(1291,9003056068993060610221),(1292,1040437078246555688),(1293,1139539361538744494),(1294,9003074085041173471396),(1295,1148557009174216876),(1296,2596457951153051749317209468690461),(1297,53199193175658590463164552),(1298,972888031773327508),(1299,7084252354570109820981),(1300,124523196739434889154707524),(1301,1053948428361834670),(1302,9372080966927616114773),(1303,623995531359238162279860240532),(1304,134156190908594),(1305,116561655046231),(1306,15302557813),(1307,103065612158155590640083004),(1308,8154032906458754646076),(1309,130857454641328),(1310,13825794191),(1311,7674638247921580048417),(1312,1022574139820154865835433451590),(1313,8486403092793753395252),(1314,931007078510601043432270659649),(1315,12752167078),(1316,102763306749625409193877524),(1317,140203706007731),(1318,1071984270167023814),(1319,108505778332911723763974206),(1320,1044962122512515238),(1321,16443228326),(1322,9408915966561176993964),(1323,5111724351475580778394875474608300),(1324,77077654945958849548648596),(1325,14027391175),(1326,314471832295657679477908611092),(1327,869298644079460476),(1328,128655814000800),(1329,106115020202144),(1330,6896583826352857004366684597256212),(1331,9003038032051945513128),(1332,108203214755541698256355366),(1333,8560302678878136598664),(1334,139100838862996),(1335,1071984270167023782),(1336,139102516682933),(1337,9002983985007522218117),(1338,1053948427489247389),(1339,128655813771421),(1340,1044961021591658672),(1341,6896583820305423996690734640431124),(1342,126455716839591),(1343,1035932379846680744),(1344,972888031169323141),(1345,1071984270166999209),(1346,1148546563343655089),(1347,1040455769877504071),(1348,9408965505607322312882),(1349,139654889177183),(1350,869299193432563872),(1351,1130537659506532500),(1352,8458022326779910829354518493823029),(1353,127006345150639),(1354,316948317648849033079644938322),(1355,65969876167093161339265914265217024004),(1356,38388006927205099391909917),(1357,140200685994144),(1358,139100369002629),(1359,140200686010534),(1360,73752444949314401467441285),(1361,107601666485341776270606372),(1362,1148544911526052015),(1363,846786653983331405525146026057),(1364,954832946366963796),(1365,126457259827241),(1366,139105000005820),(1367,16913170549),(1368,73751596277473879715479676),(1369,972894631594852533),(1370,140204176163009),(1371,1058416289699922005),(1372,9408893426019293560992),(1373,124807187701924),(1374,140204511650014),(1375,15200693642367945474136),(1376,1148557008905445557),(1377,812120101089506725772176728081),(1378,140203706007647),(1379,886400735498763035596462563366),(1380,115457138711704184554004511),(1381,128655813943456),(1382,1148555356685090984),(1383,2596462903819534190048024063115295),(1384,140204176163038),(1385,314474553190408551085539557407),(1386,76473782561669116780339374),(1387,122407650373614628820762655),(1388,940873120095352198416231268381),(1389,1031423832416747653),(1390,140204511314031),(1391,19608161693956502602547372067530203165),(1392,140202632265900),(1393,21270224100671354205007912149505785888),(1394,1148555356685090991),(1395,140204712542383),(1396,1148546562739552428),(1397,115457138711705833821421599),(1398,125355601207437),(1399,9371972920119111884869),(1400,8560262138234817020036),(1401,1044953874295750788),(1402,959366238378991749),(1403,1098977826223325317),(1404,1139510222869659781),(1405,1144039663100477545),(1406,1026937276695650388),(1407,139654889218113),(1408,188022797295701),(1409,810733703222796349),(1410,1148541614803321039),(1411,15302295669),(1412,1026930678283706420),(1413,140203236540585),(1414,140203236565161),(1415,1148524019664150688),(1416,106114684674208),(1417,9003002017000365129797),(1418,564567155771003225575670390932),(1419,869298093987987519),(1420,140204511707231),(1421,140204510666847),(1422,21270224108098994440720193798900531232),(1423,106115690905630),(1424,174245675710953281637096638110207630901268),(1425,8376937259345317332081841661321266),(1426,1139544860908814523),(1427,107600485893723258083909700),(1428,1144034165945630846),(1429,945824880326280696910781571103),(1430,13135108664975164244003),(1431,14020660473501886275644),(1432,14020102025498824892508),(1433,114852675792886372512571451),(1434,114852675792886372512522269),(1435,12544308438262711230531),(1436,262470492148165809933201719312),(1437,140204712976606),(1438,13134604256868827963428),(1439,1139542110049312935),(1440,9408839382824771821744),(1441,12618577314011329257554),(1442,1032478869355459471039554797618),(1443,1148555359436914878),(1444,106389051217826615373864992),(1445,869298644079050780),(1446,139101174407316),(1447,1148545463832150192),(1448,980480551227314684194674253890),(1449,139101174407332),(1450,959377232287137928),(1451,140200686092464),(1452,107598678058756989990314020),(1453,9335043396581295685780),(1454,14093889002893308944478),(1455,140203236507838),(1456,134702322122836),(1457,8560194582591139094664),(1458,1613989),(1459,8634103167071704154212),(1460,13208364209916567396390),(1461,959377232891216020),(1462,1148545463832068262),(1463,8227819882753592852542),(1464,138551351058529),(1465,1144020420103487504),(1466,5111771402567281864138860839272596),(1467,871548476862227118710610714641),(1468,140204712566957),(1469,269902968788186869195566759980),(1470,1837529677708247086),(1471,1148544913740734630),(1472,127558852821167),(1473,140202632290485),(1474,119860593524822),(1475,106115489988783),(1476,1148557008905683125),(1477,1148548762568237233),(1478,117110941851805),(1479,106115489988671),(1480,1139544861512794299),(1481,106115624304815),(1482,1044962120431952038),(1483,9408893426020166049952),(1484,1098977826827509893),(1485,21270224108098389977810386484313161760),(1486,2576175539736011340464119670374431),(1487,70730573144651400432124101),(1488,9408965499558397796542),(1489,128655813984433),(1490,15772401790),(1491,7822068058931142991945),(1492,9408979016953410085045),(1493,1062977070509400240),(1494,140203706007675),(1495,117110136283164),(1496,106115489857681),(1497,15237542078024470118470),(1498,106691983639995675218427924),(1499,21270000932261458332952081026183856148),(1500,108207678930658481849278502),(1501,21270183535851542438757254739848855581),(1502,115457138711705835902189662),(1503,127006345150633),(1504,140204712829133),(1505,73753109032085114106265757),(1506,846822926517796851447824580695),(1507,104465551450281),(1508,1071983720075436230),(1509,1148544913740734662),(1510,35666780080896968118411284),(1511,2843647215126241601742451459194330079501451302),(1512,15532735035694717403224),(1513,21270183520992635189873849754102235168),(1514,4949487367239440447556698884333764),(1515,14966915271),(1516,3088737),(1517,1099004215307903133),(1518,1098995419684708530),(1519,16980025501),(1520,15436865735),(1521,15237542081323072151634),(1522,2596457945712885561051378182520861),(1523,125906229543045),(1524,1013431976446206112),(1525,972888032578633861),(1526,9003002018649834406021),(1527,316951038063953030823784210461),(1528,972870438983278725),(1530,108314513285268),(1531,106390158035979087915786269),(1532,6973648475517619568776),(1533,2596440612436530886939045869641757),(1534,1013430876733325493),(1535,1013431976714305681),(1536,1031448024223129733),(1537,8781695141208057831625),(1538,1031427680908943508),(1539,66498963782546637051822213),(1540,123709689176219),(1541,71939646596776407743144101),(1542,140202833731774),(1543,106114818891945),(1544,9335065929974743187652),(1545,13208337187767973388323),(1546,1139540462862344349),(1547,139101174309021),(1548,1044962118485704840),(1549,138547122675747),(1550,8449581680390569533588),(1551,4320673239638349344198295624155224),(1552,1148557008569901229),(1553,4138096883630202113681146359382149),(1554,9002984002601856114836),(1555,7674606730970861240456),(1556,871547570167862409938759852063),(1557,12147523619),(1559,1013430876934611104),(1560,73753182904656193365123273),(1562,106393626312117862257115224),(1563,1013431976714764481),(1565,1062977069368484009),(1566,1139516820744904864),(1567,108205022599511867673821254),(1568,1031445275242733749),(1569,8560158541147924627616),(1570,9408852908469007302810),(1571,140201759989950),(1572,1098981675319574563),(1573,959382182841196677),(1575,140204712960188),(1576,1148557008569802909),(1577,1071984268556181680),(1578,13245338770554733002840),(1579,1062977069301235887),(1580,1049465172316979241),(1583,871548476862218111512295505951),(1584,21270041497080061025804663766722543647),(1585,8560262142083443753129),(1586,1148557008905740481),(1588,1148557009039925461)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c08d811110d5 0x1fbc3f88beb0f5e 0xfec1fe83f70fea 0x1bac3f9812107e2) (w 0x4860c8818b0406 0x29ba3d7c3b10af5 0x2814090486b82b6 0x1f942858c2a8243)) (q (w 0x28343f84a058e16 0x1f143f985d308f2 0x1fd450282031892 0x8c43f48a2b01a2) (w 0x4843fe870b0fca 0x281608d8a608e17 0x29be1da811900f1 0x1fa24a0c94107d5))) (q (q (w 0x1ff451589c71836 0x1fd2090c70b0242 0x193432587e9140a 0x17346244a058ffa) (w 0x1c2c1018a050ffe 0x16c411041218242 0x2fce09f8a088e17 0xc7260dc55f141d)) (q (w 0x15545624c2b86c2 0x30b61b782f0958b 0x18a2619c11b0575 0x215a61cc5eb08ee) (w 0xb5c28483cd0eb6 0x55e0ab8b94879b 0x18125cac55f0ccd 0x28aa624c5d104b6)))) (q (q (q (w 0x298e5cb8a631572 0x26410982550f49 0x170c08f81230106 0x1baa55cc1210fce) (w 0x1e94087840b1502 0x1f9c12682550fd2 0x2e5e3f787f10242 0x102c1ee82e70dd5)) (q (w 0xcf425487f4989b 0x133416885210c96 0x3134214860d0bc6 0x23a4092805116d6) (w 0x2ae460e87f711da 0x4843f385c30816 0x1f92626c6b5023e 0x1fbc5cb8c4d045e))) (q (q (w 0x2e5e3f881210fce 0x1332626c2ed0dd5 0xb4462687f70a12 0x1f9c2e18125023e) (w 0x2682626c8e90242 0x200408d8c5b852a 0x3176325863f0fea 0x1ad455c8c4d07b9)) (q (w 0x319e31089a8989b 0x31ae1fe85e70eb2 0xbec63585090a7d 0x19ec352874108ea) (w 0x1fd421c80930cee 0x10a41b28c4d0812 0x1fa462e860b0c1a 0x84c117822d0fca))))) (q (q (q (q (w 0x60408f80090006 0x1ad43f887fb0fd6 0xee45cb83bf11da 0x4843f385c30dd2) (w 0xc2a001c123024a 0x24e27a8009872a 0x5640fa851702f5 0x1f1423c87690ff2)) (q (w 0x1f9c2e186eb008a 0x3154609467b8242 0x1fd23a0c3fd0a0a 0x11405b84090cf6) (w 0x8bc3f28a050dd6 0x1ad455c81210fce 0x9543f487a5021e 0x1fc40018247049a))) (q (q (w 0x170c37483b9172e 0x48c09281210fce 0x19ee2b0830a8007 0x12ec0ac809312a9) (w 0x14343fc87f70fca 0xc4427e85050a12 0x48411687e68127 0x1fee2b28c528d6b)) (q (w 0x28163fd830f0671 0x1fe43a087ef0816 0x5ec0be81590052 0x317409087e70b86) (w 0x1f940fa86eb008a 0x200409087e7045e 0xc35a87e90bd6 0x14843f740038fe2)))) (q (q (q (w 0x145c62e87f90e82 0x1f9c2e1822f0fca 0xc35a87e90242 0x200457587c48007) (w 0x1e9235ac281052a 0x43c3fa87c517de 0xaec09087e70236 0x1f940fa85e50bc6)) (q (w 0x1f9c11687e9045e 0x1a0c50245e58242 0x2c405787ef05ce 0x200415d80930dd6) (w 0x1fa40fa86b50bca 0x8bc2f1822d0fca 0x4843f387fd09fa 0x24e001877b0fe2))) (q (q (w 0x179c1fd8c330fe9 0x1fa40fa8c5d0d6a 0x170c117822d0fca 0x1dec3ad81210fce) (w 0x8aa001c0930006 0x17f43494093840e 0x237c23782bb0c72 0xc1fb87fd0e0a)) (q (w 0x1fa414a822f0fca 0x179609087e7045a 0x24d43b6826d0f49 0xfdc1dd87fd0bca) (w 0x1f9c11687e90006 0x7d415945e58242 0x237c24287c48d6b 0x20042f586e90e0a)))))) (q (q (q (q (q (w 0x170c09281230bca 0x1f9c00183f70776 0x11e42b745e58242 0x43c3fa87c50f4a) (w 0x31742f280f30236 0x8bc11687e50fd2 0xc09087e707ee 0x15be17c89548007)) (q (w 0x1a4a2f2c10f056d 0x26bc08789dd93ba 0x277415e4a058ffa 0x1fa43fe870693bb) (w 0x2ae609087e7045a 0x43c3fa866b0f49 0x8b43f48ab90236 0x256a5cbc1210fce))) (q (q (w 0x2e5c3ff495b881a 0x2e5e1dd83f70006 0x1f943f482711409 0x4843f3822f045a) (w 0x28962068a24940b 0xa540fa82470569 0x191404688010426 0x46c08787f50f4a)) (q (w 0x8b455c87e50fd2 0x171c08f8123045e 0x195a55cc1210fce 0x46c3fa87c508f2) (w 0x28143d289dd01e6 0x1f9c11787e50ffa 0x23410949dd8242 0x28144ee87a5048e)))) (q (q (q (w 0x1c7455c822d0fd2 0x2e5c38089350cd2 0xc3ff811f0246 0x48e09087e70b8e) (w 0x286a2e3c97b13d9 0x13b4400497b8ace 0x1ff432887e90c8a 0x20061c684b289db)) (q (w 0xc3a3b7c7fd0edd 0xce419e89dd8716 0x144172851f1573 0x1d043f78b978816) (w 0x16f409187f109c2 0x4843f3822f0fca 0x26ec09d86ea8e83 0xe5418585130976))) (q (q (w 0x12ec0ac851309ea 0x1d043fc46eb92aa 0x1f9409187f10dd6 0x1bae09087e7045e) (w 0x16bc4d48a871281 0x1d0623b83fb0456 0x1fbe0ac80af02f5 0x1cfa543c1f50a2e)) (q (w 0xde424c8361085a 0x1cd43908b2d099a 0x1d6c3ac876311d2 0x2a1c3fc84ff0bce) (w 0x1bac3e287f708f2 0x281427680f30f4a 0x1dbc3fa83fb0e0e 0x8bc11687e50fd2))))) (q (q (q (q (w 0x48c3f885cb0b7a 0x47c3fe80030ffe 0x1f9c3f58181024a 0xe3f985d90242) (w 0x2da08fc1170579 0xa41784121808a 0x49614089748247 0x12e20c0c567141d)) (q (w 0xb1c1ab4379858e 0xd5e1b683d8858f 0x208a1ecc09f07fd 0x13fc0b043ff880e) (w 0x12e627f8b6882c3 0x2e42276c5d117b5 0x103460046eb8b92 0xdc62e983708edf))) (q (q (w 0x38a3c7c5170f1d 0x174430240e384d2 0x55e28b81568c0b 0x19623b3c44d0ecd) (w 0x17d44364085810a 0x14e621d85388cb3 0xbba3d2c64117dd 0x170c4d942ef86a2)) (q (w 0x1f963208c388f8b 0x19823bcc3f50ef1 0x174c5e146618b82 0x1fa62ec89928fcf) (w 0x1d723f5c5b7121d 0x161c41d475d8b12 0x1fce2ec8bcc8fe3 0x2b3a3fac5cd13f9)))) (q (q (q (w 0x177c52047f78c86 0x9b6087826c8ff3 0x672029c08b00a5 0x192c5f2419b8336) (w 0x1ff62ee8940833b 0x1a7a3ffc5b717a5 0x100c1e6469f8a2e 0x1d062ec8740879b)) (q (w 0x123a411c5b7179d 0x282246c48d069e 0x19043e2448f8462 0x1f962ee87e48f8b) (w 0x19823bcc5c50ef1 0x16ec3f446618876 0x1fce1fb87f28fd3 0x66a41dc29b1549))) (q (q (w 0x192c3ff419b8b7e 0x21b632589308fff 0x22ca3a0c6450e81 0x2d4a487c5070a16) (w 0x2a3c4b949418262 0x172c23180a504ee 0x9de55589a4814b 0xbf42728b1b07cd)) (q (w 0x25ce39b87050b3e 0xb5c36dc6db0795 0xb7a4c9c3bb07ea 0x11743d542df8006) (w 0xdbe1b783ee934b 0x1c624d9c36d0245 0x134417949fd8136 0x1392268cc250052))))))) (q (q (q (q (q (q (w 0x281625b84e585fa 0xf9c18e83b91625 0x1d8c37087590c42 0x229c32288ba9483) (w 0x2a9645b8b66951f 0xfba555c5f50b65 0x12aa567c54b04ea 0x2072596c3b1080e)) (q (w 0x2f6424f4b678a16 0xbf41f64b698bce 0x1ae41e54b918bbe 0x1ae647689350876) (w 0xc32a86770121 0x126e04d849a8cab 0x27c2e9858b0015 0x19de1018af48b17))) (q (q (w 0x2f0e204811b016d 0x26c25e6c39f16d1 0x11ac1f14bcf8872 0x2f4e1a383530592) (w 0x2f6e23d84791149 0x2f6c3ea84770fc5 0x9ac2e98bd297b7 0xb3404f867704d2)) (q (w 0x24841f44bd38cee 0x174c5e9897697cb 0xfec54a4bd3813e 0x10e420287fe952b) (w 0x2fbe3da88a310f2 0x30063c381030f45 0x300407c80fd0f09 0x29562988a549803)))) (q (q (q (w 0x101443c4c1389f6 0x3c3aa4c2587f6 0x20042564c338f3a 0x125449088de9003) (w 0xebc22d84ae9243 0xe9424484ae88b7 0x30e6127860c874b 0x259a021c2e70085)) (q (w 0x3136001847d0902 0xf8a629c5510c31 0x126262ac5a10b5a 0x1aea62ec49d06b6) (w 0xc05e46bb8006 0x15660018558817b 0x197a006c0030019 0xc32d465f8006))) (q (q (w 0x1aa600186a88cb7 0xf52034c00300d1 0xc35343d58006 0x19ce00186728d4f) (w 0x2a5a0c4c0030311 0xc4b34a978006 0xe00189ee92cf 0xb224f7c4190915)) (q (w 0xf0c635c3db17da 0x4ac2ac4c6d889a 0x1f603e80ee8257 0x13d2637c09d0595) (w 0x31c625d81590a26 0x31ce442839f0f3d 0x15ee0da81ab0af5 0x31d6353869902a1))))) (q (q (q (q (w 0x281416b8a910e6d 0x25f263bc5df096e 0x3c3a5497d896e 0xeb42bb4c79915a) (w 0x197c1a14c7b8a92 0x84c26187f098fb 0x1bdc33487510987 0xf4e2e183d30e02)) (q (w 0x130e2e185990985 0x166638f858917a1 0x1fc61d885430b01 0x11a21b7c36d06dd) (w 0x2f4630d83ef0bee 0x5d24bdc97b141d 0xf9a63fc17b003a 0x175c4614c8187fa))) (q (q (w 0x27d427c4c838baa 0x1a943898442990b 0xbfc00182c68887 0x64413d4c8785fa) (w 0x11c43734c898316 0x260431e4c8b88ea 0x21e42018888991b 0x9c05b4a339466)) (q (w 0x30a2647c2f1003e 0x102c1ee4c298866 0x324e173809d1923 0x32562e980a707c5) (w 0x206264bc15909f5 0x326e1178c9983ea 0x2e1264ec22f1031 0xd541a8834b07ee)))) (q (q (q (w 0x32862858c98993f 0x14bc29883b10aed 0x135409184d69947 0x48e299852f0696) (w 0x30c264cc50d1931 0x14cc29785cf0a22 0x329657587de9863 0x20ca653c50f09e9)) (q (w 0x27261558c9b1392 0x87c5fa85b11565 0x302a654c5d3013e 0x302e299853102e2) (w 0x22b2655ca030d89 0x32be40c8cad81a2 0x327c47384851709 0x328414a88cb0fbe))) (q (q (w 0x17442e68aa5118e 0xd541a8834b1956 0x326c41982ab0502 0xc1a155c9c91126) (w 0x1efa366c6e70d9a 0x2726041809703be 0xaae1558c9b13e5 0x27ce23784771749)) (q (w 0x14bc29a85cd0c35 0x32c632587e8993f 0x2e92657c1f5195d 0x2e961aa83510916) (w 0x1352659c48511cd 0x14cc29782e50b9e 0x20cc135861a996b 0x14d42db85bd118e)))))) (q (q (q (q (q (w 0x5741154cb78a5e 0x2e1265dc2031973 0x32f61aa83510696 0x138415581931975) (w 0x32fc64e8832997f 0x32fe04e8bc2993b 0x16d465b4cc1808e 0x330e04e80b6996f)) (q (w 0x1b1455b80451126 0x331e17e831c998b 0x13ca64ec1f51939 0x18fc3044cc98616) (w 0xf545be4ccb8bd6 0x16e465085e687ab 0x232c3228cae96fb 0xaac29885350c6e))) (q (q (w 0x32be65b85e69943 0x302e0288c0b1831 0x20cc2e882031461 0x30c46058819045e) (w 0x32bc27e8c991106 0x327445f8b7d116e 0x28c665e85d91942 0x231c0c98a5f193d)) (q (w 0x135c40384d496fb 0x121431e88ca9817 0x31e2618c3e908de 0x232c24280d116ee) (w 0x220c0fc8c330c6e 0xd441a585310a6a 0x28c43b1872106aa 0x20643ef88a11942)))) (q (q (q (w 0x20cc101822b02b2 0x327445f82ab1936 0xd2e64e88bf0a2a 0xd2c27982f91861) (w 0x14c429a88a10fbe 0x327445f82ab0a66 0xaae51887590c42 0x2821a5c09b0d89)) (q (w 0x2744494a3181a2 0xcb405b82cb07ee 0xd4418588a107e2 0x46c1a8830b1946) (w 0xcb41fd88ac865b 0x220a196c2ab1142 0x14cc29883fd1792 0x22841968c9d117e))) (q (q (w 0x123c42542ab8556 0x224a5e4c2ab065b 0xee41dd85b30ba6 0x162a618c5330a6a) (w 0x172c30c458b8406 0x135a619c52f0a6a 0x6540c988b7129a 0x2a0a4a6c5330a5e)) (q (w 0x145c541c5330a62 0x14c464b4c999792 0x16e44a64c978a66 0x326e11685e71066) (w 0x212a551caa307c5 0x327e1558c9d845a 0x328629885350c6d 0x22b444189fb1449))))) (q (q (q (q (w 0x30c407f8b910d8a 0xaa407982030fbe 0x212c0ec8ca10502 0x228464f88330556) (w 0x1d6431087650d96 0x175c2dc84ff0bce 0xa72650cc99117e 0x291c15581950326)) (q (w 0xa7664f88331942 0x253645b85d11299 0x9443df88db0d89 0xaac42585cd118e) (w 0x32aa650c2471066 0xa741238ca10406 0xa7664f8833129a 0x132e0d081a70995))) (q (q (w 0x22841fe80511105 0x328618788f4993f 0xfec1fe88ad1106 0x32641a88c9f1142) (w 0x220a14ec29d07e2 0x13fc28288b7196a 0x32ae1168832993f 0x8b44198a9d0d89)) (q (w 0xa7432688c7195f 0x259a14ec2ab1096 0x3fc3ef4cb78386 0x11409b8178997b) (w 0x224c65a88b6999b 0x122a65ac5bb0b72 0x23ca667c35506a2 0xa7419648f385fa)))) (q (q (q (w 0x333c31a429d8556 0xcb624985310a6a 0x2c2378a0d1125 0x231c101864d0c6a) (w 0x8b465781711066 0x212c29885351462 0x228414e84fd0556 0x224a196c32d115a)) (q (w 0x20cc101800b156e 0x13f4247822d02e2 0xaac4258647053a 0x22820b8c32d1196) (w 0x3284456429d87fa 0x32641a888a107f6 0x5c45e4816d07e2 0x57214ec29d1106))) (q (q (w 0x5bc247416d82da 0x188439a88f2865b 0x16d40b78c9a91e7 0xaac42585e7091e) (w 0x326445f85d702e2 0x59c26b4c9b853a 0x27cc4794ca182de 0x212c3288c9b0eb2)) (q (w 0x175c0b8814b0556 0x27ce64c88bf0a0a 0x5c4299852f1941 0x165c58c8c808a67) (w 0x14d4310873509d2 0x175c0b8814b0a62 0x326445f82fd0a0a 0x193463488c69633)))))))) (q (q (q (q (q (q (q (w 0x2c643ac8c9b18d3 0x14bc45089f3115a 0x220c28282ab1096 0x123a4f9cc99117e) (w 0x58c45b85cf0a66 0x1d6439a81710296 0x27cc46586471936 0x220c28282ab1096)) (q (w 0x27ce4508c99117e 0x31a2299c5cf0a65 0xbe447a4b198a5e 0x326c3ac873502c2) (w 0xaac42584071632 0x27cc0c9816d0296 0x22fc0b8816f193e 0x2f2429988b71932))) (q (q (w 0x181c14082a89633 0xd94237873f0c76 0x2da424e81a30822 0xb441cd84cd0992) (w 0x21a429883390676 0x32d414e816d03b2 0x1d9436584b713e6 0x1d8c390875b11d2)) (q (w 0xbe42eb86870702 0x326c3ac873502c2 0x22dc0b78c9f0ca2 0x326445f8bc90a66) (w 0x1e7408381710296 0xaac4258b19115a 0x232c4f9840b0326 0x2c6620589f28c0f)))) (q (q (q (w 0x181e5e481f70c0d 0x156439f82490551 0x68c20883650c4e 0x13342648b69093a) (w 0xce419d82d10736 0x7644348b19020e 0x32d414e819302da 0x1d9436584b713e6)) (q (w 0x1d8c390875b11d2 0x1e740b082f90aae 0x1d6439a868703ee 0xaac42586471936) (w 0x52c0b78c9f0bae 0x181c29988b702e2 0x9265e48c99117e 0x924456840711e9))) (q (q (w 0x1d6439a816105f2 0x22dc30386471936 0x2f240b78533193e 0x52c155884b13e6) (w 0x22fc0c9817102da 0x2534655416d9932 0x228417e88828327 0x11bc2554249881a)) (q (w 0xc7464084290736 0x24d4370872d13da 0xeec17e87370e7a 0x220c16b88a102c6) (w 0x224c14e85d70296 0x20cc4a684ff02da 0x123c0b8816f045a 0x326445f82ab1096))))) (q (q (q (q (w 0x123c0b8816f1946 0x1cfa299c2ab1096 0xd940d1837b0c9a 0xc7464088570822) (w 0x1d644f684cd0992 0x24d447486e10e5a 0xb5c39b873d0e6a 0x228444181610776)) (q (w 0x12dc299840d0492 0x5bc419894d09fe 0x212c434848f045a 0x175c0b8814b0556) (w 0x16ec14e8c99117e 0x5be456816d1126 0xaac425832d02e1 0x48c2e88caa865b))) (q (q (w 0xaac425816d065a 0x146c0c9848e8247 0xaac42584bf0246 0x212c65e816e8247) (w 0x32dc15441938556 0x184c0c985ed0a76 0x10cc29c8b330c1a 0x88412385cd118e)) (q (w 0x20cc101834b0436 0xe04247822d02ce 0x23b439a868702c2 0x1d943ad87590d96) (w 0x48c45b84ff1936 0x224c2dd816f0ca2 0x14942eb829d02da 0xaac42581d910d2)))) (q (q (q (w 0x5c40a58c99117e 0x10cc1f984988247 0x5be2f5860a82db 0x48c29785310af1) (w 0x64e3108b9082e3 0xad214ec42b0ab1 0x48c0ca818f14ae 0xcb621c87be8557)) (q (w 0x1d3a1a5c4a10c31 0x14d450544a185a2 0x940a145258a62 0x14e621983cc8a67) (w 0x26c2303c47710d9 0xcb61238269065a 0x22fa39fc4551865 0xa0c354474f992e))) (q (q (w 0xeec35c4287850e 0x1ae609182ba8d53 0xa04652479d8236 0x22843ce88698c7e) (w 0x27c4e488928f3b 0x253622e8c1490db 0x1d6447e88690555 0x1b1457a88928557)) (q (w 0x191c434c203156e 0x1e724e4ca311096 0xff42f3875911fa 0x17544368a251106) (w 0x2df431f85b70236 0x1e7651889c91142 0x23e42e484290c31 0x1c1416b8935116e)))))) (q (q (q (q (q (w 0x14bc29a8c811246 0x9243a748b78776 0x121445b424985f2 0x25343df87df011a) (w 0x220c2de85d50a5e 0x9242048893081a 0x18fc15585e68e9f 0x17541f8874f118e)) (q (w 0x2972155c8330b7a 0xfdc2428c370852 0x224c3ef8491011a 0xd444a6873f0f7e) (w 0x16f4311852f06aa 0x20cc116884b0556 0x33121a8ca310f3a 0xaac1a888c70c7e))) (q (q (w 0x8b4425811b1462 0x22b4450879d1066 0x17341a589c28557 0xd2e29785310a6a) (w 0x2dc10d811104f9 0x1d6213ec045026e 0x16ec32685e71766 0x9241a58893118e)) (q (w 0x212c2ec83f10812 0x9f2124c2031862 0x9243628a9d0136 0x22b40ca818f1462) (w 0x1b6a0c7c2ab1196 0x14940c741958736 0x20ca0c7c2ab1196 0x232c292818f193a)))) (q (q (q (w 0x14447a418f8556 0x63e0c788a08493 0x14c428287af1105 0x13f445681230a5e) (w 0x2a0c45f427d831e 0x13f4656881904fa 0x18045be418f831e 0x239c1968b1684fb)) (q (w 0x224a155c18f0246 0x14842bc434b8cae 0x325c45f88d11106 0xd4647289d505f2) (w 0x174c3df87210695 0x25dc079810f0ec6 0x21b419682ab0bce 0x176413e88c70b6e))) (q (q (w 0x63c23b864507f6 0x212c434848e84fb 0x63c465864504fa 0x8b435c884a84fb) (w 0x1272155c27d1066 0x14c415580f312ba 0x1c8423b81230a5e 0x20cc2de85e70ec6)) (q (w 0x19141fd85d904fa 0xd42155c18f1196 0x188447e82ab0502 0x8bc2f388190eb2) (w 0x14c413e88330b7a 0xfec2ec81230a5e 0x63c46584770c8a 0x63c2498ba48247))))) (q (q (q (q (w 0x24ca091c1230c46 0x48c450418f85ae 0x48c27e81708247 0x5c618283ec8247) (w 0x14b40c386750ea1 0x1ac438a8444830f 0x61e295818684fb 0x2182155c53b0c15)) (q (w 0x18fc5de432d84d6 0xd4624187ca8697 0xaf21aac26b0fe9 0x2d3445c452584d6) (w 0x17ac35483428a5f 0x1d4a298c47d0902 0x93c1554535801e 0x19d61d88332849f))) (q (q (w 0x22ba358c2731629 0x9a458a435586aa 0x146c2c046b9812e 0x1b1c41646c58a86) (w 0x31f236dc835106e 0x258216cc2d905f6 0x1eaa38ac8af04d6 0x259a39fc84d17be)) (q (w 0x1ae20a7c301029e 0x1d3e4b886b9821e 0x1ae43db843f06a9 0x12fc3f983558852) (w 0x10a421f87148f3b 0x80c2e8861f0f6e 0x210c3ce88a70fe6 0x191450647159056)))) (q (q (q (w 0x34424787150f3b 0x1d3e3a7873e8f5f 0x179614a82710bc9 0x207c41a88370f52) (w 0x10d43d787bf8e9e 0x123c38a84290866 0x1ebe3f984bf01a2 0x80c30f8a030021)) (q (w 0x2d2c3ce874f0ba2 0x10d421984290e7e 0x1d3e068848f0e2a 0x23f430e89db056d) (w 0x20dc32285e70eb2 0x1724138810f121a 0x207c41a882d0f52 0x10a421984350e9e))) (q (q (w 0x1c541fb85d90b76 0x1fcc3d780d1091e 0x2d6c29b8b268e2b 0x10f463e474f87de) (w 0x1d423d7c08b0862 0x2db23efc52d0a56 0x17444bb48198a2a 0x17c42ad86329067)) (q (w 0x46c292455b867e 0x18ce31f8a0c8a4b 0x123c4218b4d115e 0x82438a808301a2) (w 0x21862f98b2a9097 0x10341d8851b0665 0x21b60918a6090d3 0x46c383c1230e0d))))))) (q (q (q (q (q (q (w 0x191c31f884c9107 0x344117882a9127 0x1cfc40f484b9096 0x17cc11a862c8e7f) (w 0x212e3ce884a8be7 0x2286287855f1499 0x2212456c22f0e29 0x48c50f48b792b6)) (q (w 0x231e0918980917f 0x232e21d842f0dcd 0x23243de826d1091 0x146c26c48f98246) (w 0x269442149338a86 0x1ee41368844929b 0x311c19a49718246 0x122c168887b0726))) (q (q (w 0x2c421183cb13da 0x24d44538355015e 0x2b6c5658b83159a 0x80c46f874b0e0a) (w 0x22c4421882b052a 0x16ec117848f01a2 0x212c1fb83bb0bb2 0xd5609188ad0106)) (q (w 0x22b642686c71089 0x313a4c0c7071089 0x213c42688450e46 0x20b24d2c123103e) (w 0x2ab24e4c12318ca 0x17d44e4852f04d6 0x27ce5a6883693b7 0x50439349db93b6)))) (q (q (q (w 0x282e41a88b90f9a 0x192c4edc9a513b6 0x1c54041848f141a 0x287e1aa884b045e) (w 0x48c3e1810f14ed 0x10a421a87be949b 0x27ce4f988cc8f7f 0x80c39185cd1405)) (q (w 0x207c427884d0e32 0x169441a4a578246 0x48c56045a58246 0xe6c1c9833494bb) (w 0x2c421184970916 0x2b2c5c18acd01e6 0xa541018727008e 0x27cc2d28a5d110a))) (q (q (w 0x27b41e582d114ae 0x1c1431089350e36 0x1efc24983bb11be 0x17642dd8123097e) (w 0x287c1aa884b07ee 0x123c11787150106 0x1c563258a0c8b4b 0x1ef21aac3550b4a)) (q (w 0xb6222ec8ab08ba 0x25a216cc2d305fe 0x6c457089c30472 0x48c2fa8aad1266) (w 0xeec16c83ec8b4b 0x10345f447bf8112 0x1efe23f87be9097 0x213a499cb3b0fb5))))) (q (q (q (q (w 0xa544ba4969949a 0x231408d870293e7 0x48c45588c91092 0x213413687c0943f) (w 0x22ea52bc123119a 0x18fc597497192e2 0x212a47cc60111f2 0x1eac421883d131a)) (q (w 0x12ec2af8ca694bb 0x2a0e14a863894c3 0xd0c55bc37f07d9 0x2b0600283bb0006) (w 0x20aa58cca831085 0x2c9e457884316a6 0x20ac595cbe70e95 0x2cbe068822f114e))) (q (q (w 0xfb259dcb891191 0x43688b5b85fe 0x2cbc101882a96fb 0x20da597c22f01a2) (w 0x2a415b49c99392 0x276c58f89c904d6 0x11dc3f0848f134a 0x8bc1aa8b2f08f2)) (q (w 0x116400c8534934b 0x20ac41b86db0892 0x48c59d45358246 0x20dc4f9881e9393) (w 0x2cee2d384d493b7 0x13523d7c0870f5d 0x296415b4ba58a1e 0x50a52cc1230236)))) (q (q (q (w 0x12ec5d24bb38aa2 0x20bc48285c9174b 0x48c4714bc9905a 0x65e091819691c7) (w 0x199a4ccc1231331 0x48c13246678246 0x986091826084cb 0x972515c1231455)) (q (w 0x48c4f4425d8246 0x29d60918a7493d3 0x286a565c1231595 0x48c4e34a1b8246) (w 0x1c8e0918722938f 0x3a341c1230d05 0x48c3ab400f8246 0x6be09181ae8eaf))) (q (q (w 0x2e220f8c12303e1 0x48c5c54b898246 0x18c609186309717 0x1f9a5cfc123173d) (w 0x48c2b947e78246 0x2e8e0918ba28ae7 0x298a5eac12317a9 0x48c5d44a638246)) (q (w 0x2a160918a849753 0x29da381c1230e05 0x48c5744a778246 0x25e6091897895d3) (w 0x2b52136c12304d9 0x48c3494ad58246 0x1a7e091869e8d27 0x32325cac1231729)))))) (q (q (q (q (q (w 0x48c6424be98246 0x27d609189f4982b 0x2692091c12312f5 0x2cc24bdc15f0c02) (w 0x2d1a598c8c50c96 0xada618c847118e 0x6645ed8c31163e 0xc1c36986bf04b2)) (q (w 0x11d423c846f07da 0x1ca35fc24708ee 0x68401c81650066 0x1a3412c8109033e) (w 0x24433e86790d82 0x3cc06786bf000e 0x127c30985e90bde 0xb4c1b083630d52))) (q (q (w 0x11e411783bb06b2 0x5c1e4815f06aa 0x23b43b286710d42 0x1c843ac86210eb6) (w 0x16ec32585e70ec6 0x1ca01cc5d907ee 0x5fc0cf81a500d6 0x68c097406b84b2)) (q (w 0x4be0cf853e80e7 0x5940a9817f0a7d 0x1ac3098073025e 0xc5c2f7849f0212) (w 0x1fc1f687510626 0x8bc1dd865f010e 0x1d9433886a108f2 0x1d8c39087590c42)))) (q (q (q (w 0x1a5433780170da2 0xd0c34786c30d3a 0x1acc3a18c8b06f2 0x1d6c4768b310072) (w 0xfdc4d2864b0bce 0x16ec4bd83c90bb2 0x141aa847508e2 0xe43688b5b02be)) (q (w 0x1d6447686211662 0x269432585e70eb6 0x16ec1dd83c9002e 0x25ec00283f70bb2) (w 0x57c1aa847108ea 0x10cc325899a8073 0xe44d2806b8b76 0x57c1fb85d90776))) (q (q (w 0x20ac1018b2a8073 0x426515821a80e7 0x80c5c1861f0f85 0x54e5ff878a825f) (w 0x275a01cc039165d 0x22d430881fd0ba2 0x149c29688310fbe 0x67e3ad88ed0eb2)) (q (w 0x184a0d0cb910da1 0xd641b0849f019e 0x11c423a80050342 0x5c219815f06aa) (w 0x1d6c47683bb00d6 0x1d8c39087590c42 0xfdc2dd864b0bce 0x140d041a38bb2))))) (q (q (q (q (w 0x174409741a1802e 0x1f243e58a631176 0x6841ac849f01e6 0x67c31087210346) (w 0x1ac2f387590ec6 0xeec4d284330c96 0x8bc1fb85d90b76 0x11e401c808308de)) (q (w 0xd54238847708ea 0x25da01ccb2f02be 0x1eda097c7c304d2 0x210a0cfc10f0236) (w 0xd543e584791462 0x10cc65841a382be 0xc4e5c188b0834b 0xd54237822f1056))) (q (q (w 0xe40d281a302be 0x1d4a01cc15f1462 0xe44d24317801e 0x245c565403982be) (w 0x174430f43638f92 0x68c117836286f3 0xd5401c848508ee 0x20cc453403982be)) (q (w 0x80c5f380108347 0x123c01c43638f72 0x76c59c403982be 0x49c10d87c883b7) (w 0x76c1f6803102ca 0x33c4b3849f029a 0x20c002824704ae 0x28ac15940cf8d42)))) (q (q (q (w 0x20da337c7cb163e 0x3cc337881f1506 0x5940ec81db093e 0x6ec0a683ed0062) (w 0x17a4263853b12ce 0x14067860d0c26 0x322c32d8b350d42 0x1423c847508e2)) (q (w 0x1d64310876508de 0x1d6c47687630e42 0x210a018c5d90bce 0x344067c82b0626) (w 0x11bc1178031029b 0x22c043815f06aa 0xf2c01c89ed0cc2 0x179c3ad83bb126a))) (q (q (w 0xc62dd85d907ee 0x14c466582011645 0xf2c59a80310bd6 0x1d6c3ac893511da) (w 0x17642dd83bb0bce 0x14117835507ee 0xc6043803902be 0x59631f8a31019d)) (q (w 0x11bc11780310c96 0x962018c15f06aa 0x43c3e141db8996 0x2c7c31d8bda8403) (w 0x1a1c2aa846f0f96 0x76c309853b029e 0x1b3425b87510bde 0x244003807f07da))))))))) (q (q (q (q (q (q (q (q (w 0x188439a86790d86 0x322c1a188e911da 0xb5c16d875b0eb2 0x192c03585e705ba) (w 0x11e423a847708e2 0xfdc2ec85bb0776 0x57c1aa8005045e 0x5320a7c0310072)) (q (w 0x57c1aa846f045e 0x1fc3a8414d829e 0x332c33f84c10122 0xb740a685eb0a62) (w 0x1d6449a88ed0796 0x16ec1dd85e70eb6 0x8bc1aa83f70bb2 0xc401c815f000a))) (q (q (w 0x11bc117814f02ca 0x1fa2018c15f06aa 0x8bc01881a502ca 0xc60af835508de) (w 0x20ac42186b90f6d 0x53e33986bc829b 0x10cc21f8a310299 0x57c11780310852)) (q (w 0x1f72018c039097e 0x28c4455414d88f2 0x57c1aa8031029a 0x5962128be88063) (w 0x86c2cf827304c2 0x1edc10180970442 0xc20edc82b1162 0x20aa018c15f091e)))) (q (q (q (w 0x2f6a12cc8af169a 0x1f843e58b1f12ea 0xb76237847908ee 0xd52189c4851161) (w 0xb76018815f05ba 0x2ac44a48313122d 0x299c0a2818b036a 0x9641358219004a)) (q (w 0x210c4578b271056 0x8bc1aa80d105ba 0xc401c84bf02be 0xe64ed88348063) (w 0x18e210cc7af07a1 0x17d44938259918e 0xc4e007872885bb 0xc60af848f0061))) (q (q (w 0x27c21aac5671455 0x2a0c09882670b3e 0x196a263c20315d2 0xfb40458087060a) (w 0x198431083cf0dce 0xeec3ad8759126a 0x22e1fb85d90b76 0x2562040c0b90101)) (q (w 0x2db22f7c269022a 0x19be0ac86618a2e 0x972338c2f907d9 0xaec15b867383c2) (w 0x19f608a8679852a 0x1f6a346c0310f8d 0x2e540a586671772 0x14429089ad133e))))) (q (q (q (q (w 0x1d6439a81f50fa2 0x16ec32585e70a72 0x1f8425f83f70bb2 0x245c53146958d1a) (w 0x2c7c15d46958d2a 0x2343d1810f0d43 0x1a340fa86bd8f92 0x6943f0468d8d2a)) (q (w 0x27b2346c68d0d2b 0x7d435046bf926a 0x1a3448b80310142 0x157c50288468d1b) (w 0x1a343e546a18aaa 0x1b060468a4c8d1b 0x282346c68d0fc5 0xd5415a46c38062))) (q (q (w 0x14844cf88e30cce 0x33a1aac1f500a2 0x33e53182090236 0xaec15e826711c5) (w 0x28ac47182b68d9b 0x1b3636681e103d6 0x197c58583051151 0x2c641f683430b4e)) (q (w 0x35406b80b900ae 0x1bdc02986850c42 0x1db412a87990e02 0x46c0cf8117011a) (w 0x17641dd80f3130e 0x11e4002846f07ee 0x1eda029c47f0906 0x24445c840b98cf2)))) (q (q (q (w 0x133410583d281ab 0xf4e39984c30c06 0x9fa029c05318b5 0xadc261c5fd03d6) (w 0xa5454180c70576 0x14c457811b14ae 0x11e423780cf0d86 0x46c56540538d1a)) (q (w 0x2bbc12383d2819f 0x1dcc0fa884b057a 0x1bf44c186690e62 0x1b041e787e90e02) (w 0x22c408d80cf106e 0xeec029881d119a 0xc41fb85d90b76 0x1a3423c84bf08de))) (q (q (w 0x1442908a6a80a7 0x20f44a282d107a7 0x180e42189ed0796 0x1034028867111e9) (w 0x20f435086348cbf 0x1bdc31087350cbe 0x16ec1dd86590c06 0x210c40283f70bb2)) (q (w 0xd5c25546698062 0x1b0629083b114d6 0x19a64c680a90cd1 0x231c31a859f042d) (w 0x1cd4350863b0406 0x289441e86030dee 0xfdc2ec85bb0776 0x27f40188843100a)))))) (q (q (q (q (q (w 0x2c2c42346698cd2 0x84426684b5096e 0x277c4f686fd0e62 0xfdc2dd83bb107a) (w 0x213c0188805097e 0x2343d5898d144a 0x210c01888050106 0x210c32f883c8e63)) (q (w 0x25f4105859c8e67 0x17a45858847096e 0x1ccc35086350b4e 0x1bdc4c186210e6a) (w 0x19a440f8731079e 0x11e40298805109e 0x17642dd83bb0d1a 0x14e237803107ee))) (q (q (w 0x4e428e85d109a5 0x301413386308417 0x16760aa8a2a89a7 0xadc15e81eb11c5) (w 0x1ac168820a8cd3 0xeec23c87e10fb2 0x229a035c3f70bb2 0x82e531811b09a6)) (q (w 0x1ae041846f00d6 0x67a269c4790d79 0x1a864c3868d811a 0x1ac0fa84d31536) (w 0x26d2035c0530d86 0x28aa269c51d026a 0x25a235ec1391886 0xaf435e8837011a)))) (q (q (q (w 0x14745ed88b10236 0x14c03588bb03ea 0x11e434a406b8d86 0x4e405a817c8d2b) (w 0x229c0fa851d0416 0x316a05ac6cd0236 0x184205ac0b5130e 0x17a402b805516f6)) (q (w 0x35c241847f0f32 0x245c08b8b1904aa 0x11bc079811b033e 0x316c08d88af000a) (w 0x260c3b987010d0a 0xf3c2378695016a 0x1562dd83bb07ee 0x160416880370329))) (q (q (w 0x4d42a384d302fa 0x1af411c8a7704fe 0x212c15e82bb110e 0x14740fa88b10236) (w 0x15446688bb034a 0x16ec1dd86c300d6 0x156029846f07ee 0x1f2a035c0830185)) (q (w 0x159c31a40b588f2 0x218c11082610b56 0x82e09c85d1180a 0x5f234ac8c715c1) (w 0x7bc398c2f1008a 0xc4434a813509a6 0x1eac52e898d08b6 0x1474105881f011a))))) (q (q (q (q (w 0xc4402846f078e 0x2d44218083108a 0x82e02a8053109e 0x160401b81951079) (w 0x151c168817d1756 0x1a5409a84d303de 0x82c0d288430a3a 0x20144268845109e)) (q (w 0x16ec1dd805300aa 0x14e237803107ee 0x156029846f13e5 0x6561358ba9070d) (w 0x97c47186930575 0x46c0d2c66904de 0x286c3498b108417 0x19a64ac845b84be))) (q (q (w 0x2f6c45887338236 0xc402a881d0fbf 0x2d605a805580a6 0x20ce2e6872312ed) (w 0x15c44e1484b8106 0x962431c4af07de 0x263412cc86304f2 0x207c04687ab129a)) (q (w 0x210c2fa846f1096 0x213c4fe883290c7 0x5ca488c05300aa 0x249e41e80510452) (w 0x112422c8019046d 0x18e44638a1312cf 0x25ee421846f0bea 0x15c56b87830ca5)))) (q (q (q (w 0x3cc08c80d70f1a 0x194e34288431072 0x211c01b8a1902e5 0x17244228c771326) (w 0xeec25786190736 0xc440283f70b76 0xc4402892712ce 0x270c2aa85f50c72)) (q (w 0x6c43d586531086 0x91c13c81ad0372 0x1f2c31c88c712f6 0x1fa43808911103e) (w 0x16ec1dd8863079e 0x17d4300846f07ee 0x15405a8053109e 0x15611687c880a7))) (q (q (w 0x148457481311339 0x1f644f687d100a2 0xeec36182030186 0x1fa4041847908de) (w 0x19442f3875b126a 0x17641fb85bb00a6 0x2f6c029847900aa 0x2d6116883680ab)) (q (w 0xd4a329c00f0e4d 0x31e404581db026e 0x1a0c1d683a71152 0x21ec0288521066e) (w 0x16ec1e582d1166e 0xeec1fb89ed0412 0x1e0e17c875b126a 0x1d6431085d90cbd))))))) (q (q (q (q (q (q (w 0x2ba241cc3f70776 0x80c3d8870f11b2 0x196455e887e90c7 0x20e443180c70116) (w 0xa7c237837f0f06 0x27b43618b3700aa 0x179c3ad89350776 0x14c32687e90106)) (q (w 0xfb42dd85d907ee 0x179c1dd87590c42 0x17641fb80530c9a 0x197c443408b8b76) (w 0xeec4f6808b1162 0x18843ad893500aa 0x14c32685e70eb2 0x1b0c2ec83f70b76))) (q (q (w 0x8ac46c88c68117 0x68445981590de6 0x2df432d808706c6 0x22ec3ec84830dce) (w 0x20c36180c30116 0x5c59b87590c42 0x179c3ad89350796 0xfdc2dd83bb0bb2)) (q (w 0x80c029864d0fd2 0x22e0888a24810f 0x1744409887d0f72 0x91c12881a3043e) (w 0xb6c16983610c26 0x20c02a8031010e 0x24d41e588ed0fd2 0x14c32685e70eb6)))) (q (q (q (w 0xfdc2dd83bb0bb2 0xf343ec40878406 0x1f5c0888a250fa2 0x87c2e886c30f46) (w 0x1054306824704a2 0x154101808708fe 0x1d6c47687e90106 0x1764029864d0bce)) (q (w 0x1ada043c3f70b76 0x17641dd882b0cbe 0x28411684bf07ee 0xfb42b7882e8347) (w 0xfdc2ec83bb0342 0x44458141a1905a 0xd844128613144a 0x120c23f81a105a6))) (q (q (w 0x21c0d1882b0f92 0x18841dd89350796 0x179c3ad88ed0eb2 0x20c2ec83f70b76) (w 0x14c02a864d0fd2 0x14c11686c30062 0x1c9c13088da810f 0x6dc57441a182aa)) (q (w 0x1c9c09b802b0436 0x14436080510406 0x206c16889d1081a 0x19bc46041a38062) (w 0xfb21b0c2f905fa 0x103412443638bb2 0xd841bfc8850493 0x1bdc310836305f2))))) (q (q (q (q (w 0xeec25f81a30796 0x206c23783f70b76 0x21c45788cd0062 0x2f9c393436180aa) (w 0x21c10183611172 0x1f843df888486c3 0x2343e08111144a 0x18841e783cb0106)) (q (w 0x20d43ad8759126a 0x21bc4578361148a 0xeec02a80871036 0xc41fb85d90b76) (w 0x150c26c405580a6 0x10341e940878a3a 0xd8e25b84cc86c3 0xf4e08c83b5184d))) (q (q (w 0x21d20b2c5f502c9 0x11bc3618a9d1712 0x16943e8441580aa 0x16964c787a28adf) (w 0xb6c169856f0fb1 0x5c449942d385a2 0x11bc3e482d31582 0x18843f4847108f2)) (q (w 0x1d6c49a83cb0eb2 0x16ec1dd85d90bce 0x2da0b8c65107ee 0x9941f742d38096) (w 0xf2c4968a0485b7 0x16ec1dd86b7104a 0x15be25f83f70bb2 0x15bc32fc5211755)))) (q (q (q (w 0x157c2a581ef105e 0x200c4158535118e 0x8b42aa86010062 0x10540b889c312ea) (w 0x156237805300aa 0x2d20b8c1d902f9 0x14e029841500aa 0x1f8202ac165138d)) (q (w 0x10cc21a87a317be 0x25e20b2c05308f2 0x38e04b80e304d2 0x10560fb852102f5) (w 0x1522b7c1370e95 0x22bc2e689f104ea 0x20442b781db087e 0x594029846f0062))) (q (q (w 0x13b435840558406 0x1e9c04b811115d2 0x2f1a0b2c2030062 0x80c13989ff118e) (w 0x13b646d871883b7 0xa6c46382611285 0x76e0ed84ec8cdf 0x236c38782fd0e51)) (q (w 0x5540ac83ed04c2 0x25c101866f0456 0x19342f387590c42 0x4440718a2503b6) (w 0x17642dd83bb012e 0x2fe410d40e387ee 0x2bc463813109db 0x18f2358c2030456)))))) (q (q (q (q (q (w 0x1eec34385550452 0x1ee4358814b02b2 0x2a42ec80c30cb2 0x19342f387590e6a) (w 0x1a1e2ec811b0f56 0x13b6098804509d9 0x80c11588c70022 0x5640b187ba8d83)) (q (w 0x1ee43d886c10296 0x42360c0c3144a 0x1cd436087838136 0x1eac32685e70eb2) (w 0x59407186870d9a 0xfdc2ec85bb087e 0x154029842908de 0xc416e881a81c7))) (q (q (w 0x1a1e114863882cb 0x46c08886590d62 0x15407181650152 0x15623780530852) (w 0x25c33781a10455 0x13b439341a18406 0x13b6101822b118e 0x6860d086590d0e)) (q (w 0x1b340d0809b0e4d 0x38c0b282dd00aa 0x156029842908de 0x922071c40d11e9) (w 0x1f220b2ca4305f2 0x1a0a0d0c05508f2 0xc741918a43006e 0x289441284af0736)))) (q (q (q (w 0x255452146599006 0x1adc1f6868785f2 0x11bc1dd8a250cb2 0x44401888030852) (w 0x1d8c37087590c42 0x1ea4136881f148a 0xfdc300882b087e 0x14c0d085d90b76)) (q (w 0x2543a9465980aa 0x14c21f87a90cb2 0x194075465980aa 0x1a22065c7af0196) (w 0xf2406584c90e5e 0x29ec49a89728197 0xfdc2ec85bb0776 0x2092075c82d096e))) (q (q (w 0x12dc06580eb0cbe 0x152c0f78abd105e 0x200c41085bb0a82 0x20b40cc85f50062) (w 0x32e21e88350b92 0x1e2c21e8ad70e86 0x3cc08881190f52 0x3ae241882108de)) (q (w 0x54a12cc5f504b1 0x3dc56b87430196 0x3ac12c87a9087a 0xa0414d88c715aa) (w 0x1f242fa84830c72 0x20ac32c88350072 0x11bc02a88210342 0x263201cc0530852))))) (q (q (q (q (w 0x2543a54055845a 0xc433c88108197 0x10cc21f87b700aa 0x210a02ac0530072) (w 0x10cc02a80eb845a 0x65a02ac03900a6 0x5dc0a9c1e503de 0x25443e541a18a42)) (q (w 0x1f8438187ca8cb3 0x8b4358c6590d13 0x15423c8053086a 0x263438146c18072) (w 0x27cc07547af9086 0x1b04457803908de 0x2a0c3e5405580aa 0x1b063f080eb8bea))) (q (q (w 0x1efe3d3826d1009 0x1f2a41cc0950e31 0x16943df87a30cf2 0x4443d548638926) (w 0xec1d1486f8236 0x1c24503831d063e 0x289441e82ff07da 0xeec04183c90006)) (q (w 0x1424983f70bb2 0x134c4ef48d98876 0x2446168869512b6 0x2af45038cc7108d) (w 0x8dc1e885fb0dfa 0xe6c1d783a91222 0x16ec1dd84af14ba 0xc43df849307ee)))) (q (q (q (w 0x19e446c84af90de 0x21bc01887bf0852 0x2a0c26182ba8dfb 0x1eac261c29512b2) (w 0xd0c35286f10dfa 0x14c20886010876 0x120c00280390412 0xc43df846f10c6)) (q (w 0x1eaa21dc05510de 0x10ec52b89f304b2 0x14c214846f10de 0x10ee01c822d00aa) (w 0x124c4a289191079 0x4c32d46a58236 0x18845ad8719010a 0xc44042ca650dee))) (q (q (w 0xa6c56a85c90d4a 0x17d41a886390dce 0x17641dd884d0d82 0x1044214846f07ee) (w 0x10fc01c808d000a 0x46c029843b087a 0xd4601c822d00aa 0x18e640d89f31009)) (q (w 0x212261c4c31099 0x10344a28ad50b92 0x27cc4ba84ad0536 0x1b9c31c84c30bea) (w 0x17641dd86890906 0x10a4237803107ee 0x15424982090822 0xe404680c7000a)))))))) (q (q (q (q (q (q (w 0x14c21d843d087e 0xe601c822d06a2 0x1562e8813913e1 0x10cc45881151595) (w 0x20dc029843f0f86 0x71c13040858072 0x11409b88db02e6 0x80c0ac822b10ea)) (q (w 0x104625b891c86a3 0x2d6c1a888c305fa 0x289406188871176 0x232c34c8111012e) (w 0x1d643108735156e 0x214427864d0bce 0x17642dd83bb106e 0x21cc018881d07ee))) (q (q (w 0x10fc3e184331162 0x2932042c03900a6 0x14e01c8053087e 0x214029822d109d) (w 0x9c44ac40538072 0x1f7c4274085822a 0x10ee54e887486a3 0x2074029843d919a)) (q (w 0xd4405a80390062 0x14c4668031103a 0x2d2c1c340398072 0x14e3e0884d0cde) (w 0x14e029832d14d9 0x28321a8c1a51069 0x148419c44c38ca2 0x20d460b87a88c73)))) (q (q (q (w 0x1f2a029c73f00a6 0x1a263f087c9032a 0x20d463980c306a9 0x7d409182b486ab) (w 0x45c1aa8699852a 0x2134419881e86ab 0xd4636683508d83 0x1b0407c849706aa)) (q (w 0x20c38d80530d12 0x176446f87f30c42 0xd5638a86c307ee 0x1cfc02986ab06a1) (w 0xd542148433086a 0x1a643e040538d86 0xd560878a7686a3 0x10421a8c64b06a2))) (q (q (w 0xb7e00682df0d2e 0xc3c07883930249 0x211c17c82df00ca 0x1442908683066e) (w 0xe6c1ac839f107a 0x196408684970f1a 0x1eac168800501e6 0x4965f8871880cb)) (q (w 0xc3c1c983950c69 0x125c07e878c85bf 0xb7c19b839b0766 0x103c02885210d06) (w 0x17d403286b1024a 0xb441a8884d0f56 0x24d439d871b0796 0x23404780890d16))))) (q (q (q (q (w 0x1c3438287090c42 0x237c3f980a10c96 0x16ec1dd83c7141a 0xc424983f70bb2) (w 0x283c1cc848a80cb 0x114411b435992ea 0x206c2f287a688a3 0xd44506448b900a)) (q (w 0x277a1a8c0310916 0x12dc54882d10c72 0x2bc341884705be 0x179625f83bb0162) (w 0xb6e2b8856705b5 0xcdc16d89a7117d 0x103c2908a9105a2 0x237c38285e517e2))) (q (q (w 0xfdc2ec83bb078e 0x211c25b85f505be 0x22b438c80450d06 0x122c1a8884d0f56) (w 0x1942148433086a 0x14e249803100a6 0x186c2c081cb138d 0x17342a483ad18f6)) (q (w 0x54c2b3857c80cb 0x186c1b48263138e 0x17342fa85490c32 0xb6e01c80528397) (w 0xb6a1a8c00f0021 0x231a16dc0390986 0x30c453448b93ca 0x15bc08444c39056)))) (q (q (q (w 0x2a7c36681550236 0x180c42241098406 0x20c49a80c30212 0xeec46f87f30e0a) (w 0x1b0c1fb85d90b76 0x261c62d881e8adf 0x2a436645e58d86 0x31c0ed41098212)) (q (w 0x10fc4fe86c083b7 0x15bc08481db0f56 0xc3a084c6c30bca 0x129419a833d0a32) (w 0x121c11b41db8912 0x17962a784890adf 0x422301c1e502e5 0x1b8a084c2db0072))) (q (q (w 0x14434146598bda 0x12c02287548d13 0x1aae3268a0c8d2f 0x1ac6457884b0fe5) (w 0xb444e881db0345 0x30c41980af0162 0x30c41989d08347 0x1b040d18a248d83)) (q (w 0x1c1404189350796 0xeec46f87f3091e 0x68e1fb85d90b76 0x1b063e889ed0fb1) (w 0x42435581a30d61 0xd820d1c03905b6 0x12fc1e586b705a2 0x237c3828535126a)))))) (q (q (q (q (q (w 0xfdc2ec85bb0776 0x20d441580311006 0xb6c08486ab0346 0x2a743a541a38072) (w 0xc440888af0a6b 0x167c56e84b88d63 0x8a40ac82211182 0x1c9c27681370296)) (q (w 0x15fa276ca0b0406 0x13b235bc3b10a42 0x1c2439d86c31066 0x13b61fb85d911be) (w 0x8540a9857502f9 0x173430c890d04c6 0x2ac25987270bea 0x13b4054809b015a))) (q (q (w 0x68c35884290d86 0xe416d81090d56 0x1f401986548157 0x209456f8a7b0712) (w 0x1a0c41782df01c6 0x16ec3a98013008a 0x3c43828935000a 0x176446f870d0d16)) (q (w 0x1f2436d86c907ee 0x200c50682a5054e 0x20ac41a85f50062 0xbec16c82188067) (w 0x10c41fb85bb0776 0x10a4055803280fb 0xb6c08486ab0346 0x67c05c40338072)))) (q (q (q (w 0x7fc04040ab8eda 0x18e460d830e8103 0x308409d8c228173 0x2e443d82d7114e) (w 0xd3c1a483d105a2 0x1a8408b80b10152 0x22bc38187af06b2 0xa543a580450156)) (q (w 0xeec46f8705126a 0x8241fb85d90b76 0x8b401888111086 0x2ae01982db0072) (w 0x2e64e889551181 0x38e3d886791079 0x2554423826d0f75 0x196c46589ed12e2))) (q (q (w 0xbe417e82fb05fe 0x2b72084c0050776 0x8a40f7892f13d6 0x5e40be814b02aa) (w 0x1de44b8851d0276 0x1c640598683108e 0xfdc1dd8679024a 0xc43df8a2501c6)) (q (w 0x316c3d5821110de 0x1efc51280e30212 0x224041803107ee 0xcc046886f011e) (w 0x188458040e38156 0xe407181098dee 0x8dc603871881c7 0x1eac12c8489090e))))) (q (q (q (w 0x21bc52b8703129a 0x20c04680e3024b 0x38e055803305b6 0x254007805d0055) (w 0x4ec2448487008a 0x2994257871905a2 0x256c62d83d10f56 0x1fcc3828429126a)) (q (w 0x17642dd83bb11be 0xc43df886f07ee 0x256124883c80bb 0xe402e843f0fe5) (w 0x1eaa02ec0e30156 0x49452b87031072 0x46c381412590de 0x1a920cfc8051036))) (w 0x2c408d883d03b6 0x1a3815e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(2,67),(4,16040657095),(5,117110136520868),(6,1769950938648330244),(7,119860593524869),(8,10470064156),(12,140204712927439),(24,57180443811881),(25,77073670057377925639610420),(28,4649056945316288979029),(33,65289853509024612403519621),(41,631387505036221469195883946048),(42,125906699329705),(46,631387505811025258185889587264),(49,887303695062114436),(50,9335178528760983527605),(52,389300641935232441916208542080817074249745),(53,125906229469205),(57,125909114552372),(62,462801633169899980844313658383171229728774),(64,130869245478019521155596307),(66,1139534413736255645),(67,1139536612960837796),(69,1013420428419637396),(73,12752216230),(74,8301926651459975839808),(80,1376296),(81,8117540287063193264261),(82,139102516584605),(85,77077285709289465911631957),(90,139650057355329),(92,623982233396484219710468694085),(94,3166850113202627131669033295454382120826470417),(95,5801467373239612014733242684030990),(97,125906229469332),(101,123155839623264),(102,708130115659372115452030607389),(103,15101075637),(104,1843241),(106,12581143377415884128329),(108,102265387180181),(112,1148545463832297670),(113,631387505110039966839688658965),(117,1148557008099082270),(132,187473041481813),(143,106115489988753),(144,972870438983204997),(145,1148557006153957565),(146,77077322602787508398325788),(149,21103746035597721608254844369900052517),(150,10773132750418941878276),(151,76775792425931166672994332),(166,58830382424151),(167,262462633392378466706752110620),(168,1324083581899038726),(169,12483698857),(171,127006881996969),(176,1612345298226036774),(177,13208332683068834390054),(178,69521536473415194342121524),(182,871548477895258300936702566432),(183,114852675801898521180602428),(184,1044928033289470001),(192,140204712640687),(195,1022659369385639647765751824402),(196,1769972931565568044),(199,881448370657337257603008897060),(201,15237474524030059561033),(202,1148557006153883817),(203,12483674284),(205,940942028977764200924332826669),(206,309516445471746786130017910813),(207,9408852879875328442408),(208,7416428880081804624008),(209,631417430230347453968335568960),(210,1148557006153785504),(212,4686036001856091234335),(215,9335151500565008490670),(229,1148557006959190185),(233,7047444454062500708488),(239,38690238382108756685332500),(248,106115355779217),(253,12618036868861905264713),(256,1144020419029745692),(261,1148557008301465769),(267,1098977826827509908),(269,103366241058964),(274,1139516820744831124),(283,981897982156210240),(286,8117549265122437005452),(289,140202632241307),(292,123708548628649),(295,940873120095352198417305051181),(300,77078356066365883634942109),(302,106115557081245),(304,103915996954781),(306,139100905914525),(315,126457260343401),(318,2515281263158786803703400460992540),(323,14905541226988472623148),(328,15237474527328661594185),(334,21104030009139818081447655068085469228),(337,38388006895679902000398401),(341,940873120095352198417305010221),(343,21270041544125409628180879924118421533),(351,8523301078498788278405),(355,224307217989731),(356,1613956),(357,1630340),(358,1728644),(359,1859716),(361,972870438983205009),(362,107599010100150317097787465),(365,77073670057377926310715477),(366,1148557008100360373),(367,140204511641799),(375,9408974512256620175567),(376,954875284611965060),(377,1026932878649892996),(378,981901280825409620),(379,1026937276964839556),(387,12027736546106405347334),(389,13826064583),(390,15436677319),(391,15436726471),(393,1035947774888738918),(394,92368708640808),(395,981897982156111924),(406,1139514621720789020),(417,15053020595190753755202),(419,1679492),(421,14093884498194169970782),(422,1695876),(424,981897982155915292),(425,1794180),(426,1581213),(427,125359158239381),(428,1148557008234561726),(432,123708548612265),(433,107598678058758090038738980),(439,139101979844796),(440,8117540287063797440645),(444,1031430429688086685),(447,9298172431928765939784),(449,4605623891780322155403737747064302053372846150),(451,106115624304809),(452,31133566520766339901628454),(459,115457138711705834291388478),(466,9408852908468201922720),(469,9335065929974206242976),(482,14631469267),(486,448172984459752826362003103817),(489,1013402834622840968),(490,33551602663459632861003820),(492,12147925076),(494,990910679573102740),(498,9335115471769868869780),(500,1540282755513507910),(503,139104060407996),(511,1031448024021803144),(520,7261830582517546880699940540317702),(522,905316444975276168),(523,126941712488478997090025498),(530,16040476847),(541,1144053405721108606),(542,1144013822496850044),(545,2150173130585465956269840052797468),(552,76472712479359561232523328),(557,1139516821281775776),(558,1139532208941039644),(569,871548477969045275582340005917),(581,1148548762434142399),(582,17047486687),(583,1376321),(589,972877036052947077),(592,972894627433259077),(593,14295834821),(604,1612349146651205670),(606,15436906723),(609,8264902534729476866100),(610,21270183520993844115684454984462073888),(611,1148539963723653289),(613,107598678058756990325727277),(616,4949484888639168088682494141178004),(617,125907236135081),(620,1062977070777794724),(623,1071984270166614182),(626,886400735498763035597200875593),(632,9335065929974743072916),(658,1139534413736353968),(663,8412584591855373484132),(664,4650260735986674004680959797062793231340314690),(665,810742502202318997),(666,1139533863175135328),(668,448172984459752826362338648137),(671,1639370194458083372),(672,1639378441399271468),(681,1135037413527748780),(684,314470321470415540720478142508),(685,7748786679091443664093793047003182),(686,1648386740299874350),(694,1144045712428351662),(695,77077323039681759478808640),(697,1148557009576534206),(701,1071984268623061157),(709,1026937825176912004),(716,13023977841669412946003),(718,869298644079419559),(721,70126147096801536703266948),(722,88517128732700),(739,107900356057288093106585673),(754,631425893338422704456873803840),(759,1013416031178530973),(761,115457138711701986000478267),(767,113643749941746546684657737),(769,788222854663798920),(770,1031427681311695017),(771,4686036001307006525513),(783,1098984424098644125),(784,3383639),(786,1148555359436939483),(791,14093889002892771967038),(792,140202632290476),(793,4686036001856561012821),(796,7969898772232433639560),(809,1135026966690889852),(811,106390194929471083625316381),(812,126035128804232467466305562),(813,1787965337157812228),(814,765085634516693075998571724820),(815,1062973220607885481),(816,1148544911861424294),(817,8458081755156015568616188358983740),(818,106115489980583),(819,9298230997419579277484),(820,139101174309024),(821,102762273731957281459183645),(823,9408699764637844086932),(824,12618469227620272365650),(825,869298643810984093),(826,8560302678878136615108),(827,117110136447109),(828,1148524019194265757),(829,131407143305415),(830,1148541612990996637),(831,3350805),(832,3186971),(833,140203236073608),(834,3547421),(835,69218382681307851570864180),(836,140203236335785),(837,3547423),(838,7121168344774156394517),(839,3350817),(840,3285285),(841,106115355779241),(842,17114579116),(843,11342520336),(844,140204712665257),(845,3285287),(846,3350823),(847,9335115477817450897565),(848,58337312349404715387715605),(849,1819486138784964626),(851,1783483730447679532),(852,8458081755156237015113465927999565),(853,4612154444471520108609),(854,9003029036947452944562),(855,14499618272979467206722),(857,14942340130748496445506),(858,869299194304995488),(859,1071980419862626473),(860,8412706195644597207197),(861,47522051017481406482645614444041871364),(862,70126147015732895187017888),(863,126034243351507530727178313),(864,841868142864888629828118003742),(865,92365956767829),(866,1139536613766406320),(867,140204712960220),(868,139105000005852),(869,3547457),(871,959370086871089300),(872,2150183033198643116711202311913476),(874,14093884498192089227295),(875,3285319),(877,8117378109642684268596),(878,2892105),(879,38388006850642804872568861),(880,3514697),(882,3318097),(884,126035018231867610875183154),(885,139103590383803),(886,1081451),(887,11275370536),(889,15301902436),(892,114852638899398225093468220),(893,103065538357668497993728060),(895,115759369887351677789798432),(897,140204712665248),(899,16980123808),(901,1098994319703179412),(903,13422854216),(904,14228160596),(906,4612154446121257328725),(908,12885983296),(912,3514721),(913,140204712632501),(915,16912515196),(916,15436120166),(918,3514711),(919,3449189),(920,574468258824028433212132106404),(921,139103321989289),(922,3383655),(924,3449191),(925,3481959),(927,864759302471450652),(928,945889561694859118068370251863),(932,1783486482179801134),(933,15033466976),(935,59155777806808923694313832570239623236),(936,124826092412252981700476978),(937,12080676916),(938,9664757776),(939,9335079428127093751968),(942,38690238382111505666170940),(943,12544348967910376710164),(944,3088743),(947,1139531116745236680),(948,4722888957057577967689),(950,102763306749625409194074141),(951,125909182521477),(955,3137889),(961,99516272517148),(967,127005338443912),(968,517267251252733703770104018119229789077564),(974,4685941422416095535189),(978,38388006895680449608409117),(982,2596388618048038948790388941643805),(994,14020097521897922011165),(998,125906229428372),(999,1081374),(1010,14093884498193632993367),(1011,959366238379032733),(1012,4722834907814265790484),(1013,103065649051637140989607996),(1014,125357748199465),(1015,1044962118955507873),(1016,9335097462319765594288),(1017,423388948346871828),(1018,9335079442970970595496),(1019,314474552120375782775898505247),(1020,124825649627337670391423046),(1021,1148545462221480112),(1022,945889557894546081319138033751),(1023,309516445471746788331390205984),(1024,1013430876934627488),(1027,887308094182588581),(1028,8449581680390435315848),(1036,1148544912062988454),(1041,347124904190215039274758867772516631805990),(1053,140203236270255),(1065,126034796825896133218549796),(1067,13872528069060052295753),(1069,1081430),(1071,626466878999079603339101806748),(1072,115457138711701986000461855),(1074,1044931332160127112),(1075,9335178535360200933549),(1076,1031448023216472260),(1077,1071984270167023791),(1078,12953551008),(1079,123705863176220),(1080,140204511314015),(1082,17046732926),(1089,16980385985),(1097,138551351058559),(1104,140203236565190),(1115,9298172444022789865544),(1119,140204713033900),(1123,17114325164),(1127,116561655111769),(1128,103366958043230825345597513),(1129,123158187941952),(1130,103366958043227526810714191),(1131,15034122329),(1133,846776247090651269),(1134,115457138711705835902058558),(1135,12618104422856315822165),(1136,1765480330611507246),(1137,140200686117036),(1138,14093889002891698135102),(1139,4686036001856561020990),(1140,3416421),(1141,103669226351082535891025928),(1142,3416445),(1143,2596435662792178415199233025638431),(1144,21270183535851542844599138460688384032),(1145,8376927351593283010995480424947750),(1146,8302007721203017785480),(1147,1148557009039884501),(1148,114852565071884583927513116),(1149,1148548759615291564),(1150,3383679),(1151,2596462903820604222816333502840863),(1152,7969952822025367494789),(1153,9261238419633185661061),(1154,1067452076055625780),(1155,108203214782563847118823494),(1156,977380080823631924),(1157,14130782486092791480408),(1158,1148557009576755388),(1159,126459138875433),(1161,66498004196050638557839424),(1162,274854729019115366590001463342),(1163,106113677393950),(1165,2596440612436604691930289309106208),(1167,1148557007965921461),(1168,2596440612436604691930289309130832),(1169,3468379745758919294996),(1170,14093884496543291547710),(1172,119303454752840),(1173,119303454769224),(1176,4722929489454224302153),(1178,3416405),(1179,2892117),(1180,977386677893398592),(1181,73753182891143743537709225),(1182,21270041497080665636292930020198367264),(1183,1044962122311188649),(1184,1139516820744937641),(1186,977386678698704960),(1187,119303454654494),(1188,1148557009576886460),(1189,990910679573217461),(1190,9335047902374241239068),(1191,1026943867390058592),(1192,106113676853276),(1193,81919253839900),(1194,127008962560169),(1195,21270224108098994920349051613742800928),(1196,106115489931424),(1197,123709823721632),(1198,130857722839121),(1199,900801844728102964),(1200,139103590645948),(1201,139104663273524),(1202,1143996227424780340),(1204,139646432968732),(1205,1148547662922252463),(1206,9408979015856314253487),(1207,1139548159443738805),(1210,140204712902846),(1211,134153036538004),(1215,139100368904340),(1216,1139536060788539456),(1217,3514709),(1218,1013408883009912884),(1219,810736450055700532),(1220,954851638131720256),(1221,88517129191488),(1222,88521222914112),(1224,3449209),(1226,1144045712428294318),(1227,1071984268623323333),(1228,8302007725051375820960),(1230,1044930232648499336),(1232,106115624149152),(1233,1139538263033618601),(1236,1540284405183602758),(1237,1044941227764793480),(1238,905329639316308104),(1239,139101174366365),(1240,4686036001856426803260),(1241,995412079304810661),(1243,972865490979455109),(1244,1135011022027219100),(1245,8560320698775009566884),(1246,3137879),(1247,115759001083088888255889478),(1248,21269757543345609902387198360010620936),(1249,140204713033950),(1250,1099004215777730733),(1251,139100905971886),(1252,1139532763663155307),(1253,21270183535851542438757256940415844384),(1254,21270183535851542438748247541600976928),(1255,7859218307238809895077),(1257,1026937276964839589),(1258,103367843486943064869191750),(1260,106692426519498125117997118),(1262,15436751047),(1264,79171347292193),(1265,8781695134059420057773),(1266,130857454665901),(1267,2596462895357238023783994054197280),(1268,9298230997419579539660),(1269,140204578291884),(1270,102762421323925919114084425),(1271,123160269398222),(1272,134153036538020),(1273,140204712902849),(1274,1040433780048076967),(1275,115461234177122225445879926),(1276,21270183535851542254262790756862754836),(1277,8560104494653659848837),(1279,7084401004151520624668),(1280,1148548759816749222),(1281,1098981675319574661),(1282,886400735498763035597402202185),(1283,3481929),(1284,9335097462319832473764),(1285,1134988478280138804),(1286,576517933217013845),(1287,140204713033918),(1288,8560320698775009263749),(1290,316941969976567255590391824416),(1291,9003056068993060610221),(1292,1040437078246555688),(1293,139101174472878),(1294,9003074085041173471396),(1295,567521729951039552),(1296,2596457951153051749317209468690461),(1297,53199193175658590463164552),(1298,1013420428419661972),(1299,7084252354570109820981),(1300,124523196739434889154707524),(1301,106115557138606),(1302,9372080966927616114773),(1303,623995531359238162279860240532),(1304,1843368),(1305,14228717657),(1306,15302557813),(1307,103065612158155590640083004),(1308,8154032906458754646076),(1309,130857454641328),(1310,13825794191),(1311,7674638247921580048417),(1312,34439353320007497334100019086650666873569285840966),(1313,8486403092793753395252),(1314,931007078510601043432270659649),(1315,12752167078),(1316,102763306749625409193877524),(1317,140203706007731),(1319,108505778332911723763974206),(1320,1044962122512515238),(1321,16443228326),(1322,1148549312122667180),(1324,9408852893623519715476),(1325,14027391175),(1327,869298644079460476),(1328,140203236565158),(1329,140200686035104),(1330,6896583826352857004366684597256212),(1331,9003038032051945513128),(1332,108203214755541698256355366),(1333,8560302678878136598664),(1335,1013406682913554568),(1336,139102516682933),(1337,9002983985007522218117),(1338,106114684551325),(1339,12953321629),(1340,1044961021591658672),(1342,126455716839591),(1343,1035932379846680744),(1344,972888031169323141),(1345,140204511576257),(1346,140203236270257),(1347,127006546403489),(1348,9408965505607322312882),(1349,139654889177183),(1350,869299193432563872),(1351,1144039664711114852),(1353,127006345150639),(1354,316948317648849034729315033170),(1355,8052963399303364421297108674953220),(1356,38388006927205099391909917),(1357,140200685994144),(1358,139100369002629),(1359,140200686010534),(1360,73752444949314401467441285),(1361,484602636411945350640138360852266651238436),(1362,1026940575633997924),(1363,846786653983331405525146026057),(1364,954832946366963796),(1365,9408979022453182972082),(1366,139105000005820),(1367,16913170549),(1369,972894631594852533),(1370,140204176163009),(1372,8560325196876273451144),(1373,124807187701924),(1374,140204511650014),(1375,15200693642367945474136),(1376,3813588059840121236075651411619584052178362374),(1377,812120101089506725772176728081),(1378,140200484135007),(1379,886400735498763035596462563366),(1380,115457138711704184554004511),(1381,12953493664),(1382,1148555356685090984),(1383,139102986346669),(1384,140204176163038),(1385,314474553190408551085539557407),(1386,9335178535359059845294),(1388,940873120095352198416231268381),(1389,1031423832416747653),(1392,140202632265900),(1393,21270224100671354205007912149505785888),(1394,1148555356685090991),(1395,140204712542383),(1396,140202632167596),(1397,115457138711705833821421599),(1398,125355601207437),(1400,8560262138234817020036),(1401,1044953874295750788),(1402,959366238378991749),(1403,1098977826223325317),(1404,1139510222869659781),(1405,1144039663100477545),(1406,1026937276695650388),(1407,139654889218113),(1408,188022797295701),(1409,810733703222796349),(1410,1148541614803321039),(1411,15302295669),(1412,1026930678283706420),(1413,140203236540585),(1414,140203236565161),(1415,1148524019664150688),(1417,9003002017000365129797),(1418,564567155771003225575670390932),(1419,869298093987987519),(1421,140204510666847),(1422,21270224108098994440720193798900531232),(1424,174245675710953281637096638110207630901268),(1426,1139544860908814523),(1428,1144034165945630846),(1430,1013431976714739913),(1433,114852675792886372512571451),(1434,114852675792886372512522269),(1437,9261364533069216522436),(1438,13134604256868827963428),(1439,1139542110049312935),(1440,9408839382824771821744),(1441,12618577314011329257554),(1442,1032478869355459471039554797618),(1443,1148555359436914878),(1444,106389051217826615373864992),(1445,869298644079050780),(1446,139101174407316),(1447,1148545463832150192),(1448,980480551227314684194674253890),(1449,139101174407332),(1450,959377232287137928),(1451,140200686092464),(1452,107598678058756989990314020),(1453,103367511405016791359496199),(1454,14093889002893308944478),(1455,140203236507838),(1456,134702322122836),(1457,8560194582591139094664),(1458,1613989),(1459,1144006672785416293),(1460,2596440618179371292501449307193376),(1461,959377232891216020),(1462,1148545463832068262),(1463,8227819882753592852542),(1464,138551351058529),(1465,1144020420103487504),(1466,5111771402567281864138860839272596),(1467,871548476862227118710610714641),(1468,140204712566957),(1469,269902968788186869195566759980),(1471,1148544913740734630),(1472,127558852821167),(1473,140202632290485),(1474,119860593524822),(1475,106115489988783),(1476,140204712902837),(1477,140203706032305),(1478,117110941851805),(1479,106115489988671),(1480,12618036865563303231561),(1481,106115624304815),(1483,1035953822672429225),(1484,1098977826827509893),(1485,21270224108098389977810386484313161760),(1486,2576175539736011340464119670374431),(1487,8412697195593711812805),(1488,9408965499558397796542),(1489,12953534641),(1490,1099008066954502340),(1491,7822068058931142991945),(1492,1148557006153965749),(1494,140203706007675),(1495,117110136283164),(1496,106115489857681),(1497,76473302878739515617616004),(1498,106691983639995675218427924),(1499,21270000932261458332952081026183856148),(1501,21270183535851542438757254739848855581),(1502,115457138711705835902189662),(1503,127006345150633),(1504,140204712829133),(1505,1013427027099943048),(1506,846822926517796851447824580695),(1508,76471790025018298937933876),(1509,1148544913740734662),(1510,21270041544125409628171872724058374161),(1511,38388006927210597151375389),(1512,626471413061271037147977580700),(1513,1008923427472842921),(1514,604182749218571719067553030340),(1515,14966915271),(1516,3088737),(1517,17046446175),(1518,1098995419684708530),(1519,16980025501),(1520,15436865735),(1521,15237542081323072151634),(1522,1589822351414583366),(1523,125906229543045),(1524,1148555359906676908),(1525,972888032578633861),(1526,9003002018649834406021),(1527,5111662443287879423583383047340064),(1528,972870438983278725),(1529,9335097462319832539309),(1530,108314513285268),(1531,106390158035979087915786269),(1533,2596440612436530886939045869641757),(1534,1013430876733325493),(1536,85771571437601),(1537,8781695141208057831625),(1538,1031427680908943508),(1540,123709689176219),(1541,604186074354943536044875022504),(1542,140202833731774),(1543,106114818891945),(1544,9335065929974743187652),(1545,77077544414117043620905126),(1546,71939646596761015184359593),(1547,139101174309021),(1548,1044962118485704840),(1549,140204712976574),(1550,8449581680390569533588),(1551,4320673239638349344198295624155224),(1554,13422567513),(1556,871547570167862407739535269919),(1557,812121612837113087063264665670),(1558,1067469673342738564),(1559,1013430876934611104),(1562,106393626312117862257115224),(1563,1013431976714764481),(1564,940873120095352198416701071405),(1565,1062977069368484009),(1566,1139516820744904864),(1567,108205022599511867673821254),(1568,1031445275242733749),(1570,9408852908469007302810),(1571,140201759989950),(1572,1031430430090764457),(1573,959382182841196677),(1574,2576128491667288936085707345477676),(1576,1148557008569802909),(1577,9335178535359664062637),(1578,1022438075987951764),(1579,1062977069301235887),(1580,1049465172316979241),(1581,140200685936800),(1582,106390194929471083827011616),(1583,871548476862218111512295505951),(1584,21270041497080061025804663766722543647),(1585,8560262142083443753129),(1587,1860039978726907974),(1589,1098999269854716114),(1590,1139544860841935061),(1591,14295818389),(1592,130857387729065),(1593,9298059812248247607377),(1594,32038674249289998237229062),(1596,1008926177124515936),(1598,262470492037476332790507159556),(1599,1044931881915957381),(1601,17047535735),(1603,2028486098790218399601680219283477),(1604,864795044384989340),(1607,7969948315127138263200),(1608,990909029500354708),(1609,120960574890117),(1610,8117526774614708363397),(1620,118761551528117),(1625,38388006927205649281957919),(1628,1035932379846656168),(1629,1035932380047982760),(1631,1013427027099844741),(1632,1013427027637182597),(1633,972894628238917765),(1636,8781695141208057823432),(1637,14020097521899197530204),(1638,1044934630695026821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac2a7855100c1 0x29942e4813b0c32 0xf4416881a30622 0x1fcc3828429126a) (w 0x2bc38c80a911be 0xfdc2ec85bb0776 0x68e2fa81190236 0x299421485c918a5)) (q (w 0x68c42641db879e 0x68e018819f0236 0xe941d5856f0959 0x179430c41ff881a) (w 0x299446385c912ea 0x21342fa81ff03b6 0x1c14214893518b6 0x16ec1dd88df0fe6))) (q (q (w 0xc40cf83f70bb2 0x17409280c70346 0x2ac16d803901c6 0x157c0f7857880bb) (w 0x8b402e40ab8a2e 0xa3c0cb40338066 0x38e15a8b8700bb 0x4964a0826b03ea)) (q (w 0x2074506864b119a 0xe445888370062 0x20dc0678033109e 0x274a067c033109e) (w 0x5f419b85430a92 0x221c02885210b02 0x7d417c839b073e 0x188438e83e7092e)))) (q (q (q (w 0x10d433586f7126a 0x43c08b87c30f42 0x17641dd83c701e6 0x213c38a88cd07ee) (w 0x23320cfc031103a 0x22c40cf87150e0e 0xcc4278039019e 0x68e3b68968833f)) (q (w 0x24d40d1845b1199 0xeec46f870512b2 0xc440e83f70bb2 0x33c0cf811b109e) (w 0x33e0198039109e 0x10f406780390d55 0x2d40188033103a 0x8aa019c033019e))) (q (q (w 0x2d3445740398b5e 0x67e3198032819f 0x1b0421f85ef0f45 0xeec60287d7144a) (w 0x179c3ad8935122e 0x68e2ec83f70b76 0x91c1348a990f45 0x11dc242863f0346)) (q (w 0x30f454541a38066 0x11dc24289170c46 0x20c0d181db8066 0x68c04b878283ff) (w 0x7fc019863f03be 0x7fe24287d68347 0x68e36181a303b5 0xcc0edc4850f95))))) (q (q (q (q (w 0x12143e441a38346 0x68e0d182158066 0x1e7448b81a9019d 0xa4c02e40cf8236) (w 0x26c3ce874a80bb 0x68c019811b019e 0x6a43e540cf9596 0x1c620d4c0cf0066)) (q (w 0x1b0c0d4884d153a 0x1e744c340cf819e 0x8660d18a0c8353 0x86431f87071069) (w 0x68c06781a9103e 0x1fc35140cf8066 0x2ccc66584c10ea2 0x16ec00b83c90da2))) (q (q (w 0x5e35985eb0c8e 0x30e466582d70a7d 0x17641dd83c9002e 0x1aa4359874311da) (w 0x17ac2dd83f70c8e 0x130c512887c802f 0x1fc5a283068347 0xd8c18341a9800e)) (q (w 0x6a40488001002a 0x5647480c30346 0x56411589f709f5 0x1fc37484b50fb6) (w 0x4c3e741a38406 0x545c881a30122 0x23f431083ed05f2 0x120435786d30bd6)))) (q (q (q (w 0x12142d2847d000a 0x5c1e5843f08ee 0x1b0c49a87590776 0x17ac354848108fa) (w 0x1d6c00285310cfe 0xcc06786470bce 0x562dd83f70bb2 0x5e16b80c30fb1)) (q (w 0x1f42048c0450e1d 0x5c0d1c7d7144a 0x541e881df0b4a 0x179c3ad89350776) (w 0xfdc2dd80cf0c8e 0xcc24284770bb2 0x18845ad40158d86 0x2be43e740178eb2))) (q (q (w 0x191c3118015145a 0x1b0c0198485019e 0x5404d87ce802b 0x191c5068033090a) (w 0x283200ac033019e 0x8520d4c0330c8e 0x5606781a9002a 0x2d64093851702f1)) (q (w 0x1f6c0ac89550fb2 0x2e4419182f9006e 0xf44560835b07da 0x24d447486210dc2) (w 0x1d6c3ac8763002e 0x17642dd83bb0bce 0x11f4242801507ee 0x245c38340178066)))))) (q (q (q (q (q (w 0x22e201bc7e10f96 0x18fc01b40cf9302 0x11dc00b86470353 0xda00bc033090a) (w 0x8b431f848508ee 0x24d43ad85e7002a 0x16ec1dd80170796 0x5e01985d907ee)) (q (w 0x24d41e880830345 0x10fc2f385a50eb6 0x17642dd83bb0c7e 0x68e242847707ee) (w 0x11dc00a822d006d 0x5c0d1848503bf 0x8b40d440178066 0xf2c49a875b0bce))) (q (q (w 0x17642dd83bb002e 0x121423b801507ee 0x5e01880a10066 0x1f2a0d1c22d1079) (w 0x5411681a994ee 0x16943d18033090a 0xcc2428477087e 0x77e019848503be)) (q (w 0x9342d281a90f45 0xcc1fb89b104aa 0x4ec04341a9802a 0x191c01b42158f9e) (w 0x289410a86c08433 0x20c04685a5126a 0x8642f387e90eb6 0xeec0ef81a90fc2)))) (q (q (q (w 0x541fb85d90b76 0xb44019848508ee 0x11dc24287d7002e 0x5e01880a10066) (w 0x5c506419f833e 0x1eac34f88468353 0xa044d086471126 0x14dc2a0817f0ab6)) (q (w 0x17c437482c7099e 0xc13e87450e9a 0xeec17f82fb05fa 0x23401984290b76) (w 0x23a400a820d0422 0x237c396877f0e0a 0x3b20bfc3f70bb2 0xfc209807100de))) (q (q (w 0x3438b866d088a 0x23404480050006 0x42c05f4003811e 0x1c4c38b86810d1e) (w 0x1a3c085400d888a 0x104c1d180ed0dea 0xec016800d067e 0x5fc18f831d0006)) (q (w 0xcc32380050062 0x1a2c00a808d0112 0x237c3848a070e1a 0x2302001c3f70bb2) (w 0x1ba44aa85e90d92 0x321c06782f905fa 0xc1ad8b59063a 0x10a40cf85bb0776))))) (q (q (q (q (w 0x8440198647000a 0x1c144748015041a 0x176446f8709140e 0x2212001c3f7002e) (w 0xc3d8883d010a 0x23401b886f144a 0x67c3238083002a 0xe24980330352)) (q (w 0xf42006ca770f81 0xeec001802d8212 0xe00b83f70b76 0x22bc38386a10059) (w 0x6a432386451086 0xfdc2dd83bb0006 0x5c00a82090066 0x2144234003833e))) (q (q (w 0x21bc4c089550f76 0x1f40408218805b 0xbfc17e80b9005a 0xb041dd831105ae) (w 0xbe432384930792 0x36383800c805b 0xb404a888306fd 0x237c3868705126a)) (q (w 0xbe432383f70bb2 0x150c2e48b3a805b 0x299401bc6c90a3a 0x9fa01dc6471126) (w 0xfe26982bb051e 0x34063845b03ea 0xec08d80cf12b2 0x191c168831105ae)))) (q (q (q (w 0x1be1b0883c8077 0x1bc08d8707116d 0xf9c38289350076 0xeec0d48647005a) (w 0x82401983f70bb2 0x10a40cf8017002a 0xb600183c905a2 0x20f44428c170f61)) (q (w 0x1c60da81968077 0x286c15a83ef051e 0x14844d6817d02aa 0x2a3c16b887b00a2) (w 0x22bc42181f5006e 0x188c0d486470c8a 0xb44214819f0066 0x422001c02d0006))) (q (q (w 0x253401b402d802e 0xb5c067800d1126 0x191c4378a250076 0xb44041808d0352) (w 0x124c01683cb079e 0xc0cf80330b76 0x361dd83f7002a 0x1fca016c3a70ad9)) (q (w 0x210c45787070d42 0x3450686470c8a 0x5c00a82090066 0xc40508003033e) (w 0x361ad831c8007 0x18ac45e8281177d 0x1d6439a88fd09ca 0x14a429685d90bce))))))) (q (q (q (q (q (q (w 0x49446240158a56 0x5e323863f1092 0x1ef412388db0dd9 0x14b4293843f0c16) (w 0x255445e40339062 0x2cf417c8305116a 0x1f7203ec12d07da 0x23f43148081890a)) (q (w 0x17642dd85e70eb2 0xc294852d07ee 0x20c40188817002e 0x139c45e40178006) (w 0x14ac294814b02b2 0x22d416b84c8810b 0x16ec27288bd12aa 0x14ac29485270bb2))) (q (q (w 0x2260188003102e 0x1b5c0a884e7060d 0xcc462408f8d36 0x1fc3f4842905ba) (w 0xbe4044808f030e 0x1ba4310873507da 0x1d6c3ac88e911da 0x17642dd83bb0bce)) (q (w 0x6141a0852d07ee 0xc440b852b0a52 0xc41880171192 0x2724462403388de) (w 0x232426388490c9a 0x61c348807c80ff 0x1c00088e90c42 0x179c019875b0eb2)))) (q (q (q (w 0x16ec1dd846f00fe 0x205c0c183f70bb2 0xc41880170062 0x19345bc88c48003) (w 0x2a7c1158849118e 0x1cb458040078406 0x283400380850e7a 0xc440b85d90002)) (q (w 0xc00b88c91062 0x1e04b808a8003 0x22ac00bc11514ed 0x1ef412684331092) (w 0x149c3b6860b0c12 0x5444040338a5a 0x44412c8a251192 0x5343de88ab08ba))) (q (q (w 0xcc4628083011a 0x1ba40fe8031102e 0x24d4476852b0a5a 0xfdc00085e70eb6) (w 0xc1dd85bb0bb2 0x19c4044401588de 0xeec3ad862111d2 0x16ec2f387590e6a)) (q (w 0x22aa019c5d907ee 0xf44168814d06c2 0x24d40188817002a 0x17641fb85e70eb6) (w 0xcc44083bb0b76 0x29d200aca0d0006 0xce08789590ce6 0x23e203ec22d0001))))) (q (q (q (q (w 0x24d447682470eda 0x2140f58737056a 0x231414a8a9f15d2 0x16ac2dd884913e6) (w 0x212404088c91506 0xc440b846f00fa 0xeec2ec83f70002 0x220c455407f8006)) (q (w 0x20631f8645118a 0x1db421f82550df5 0x22ac33e87bd143e 0x204464852d0a4e) (w 0x541dd807d1092 0xfdc01888170002 0x232402980030b76 0x1fc03e88490102))) (q (q (w 0x231a000c003002a 0xe1158173035a 0x70c00ac1a7029d 0x14e6078a2a8063) (w 0xeec5fb84351769 0x14e101805280fb 0x105203fc1351411 0x27944f54081809e)) (q (w 0x2262908864810b 0x22e23c80ff1235 0x12ca047c1f51681 0x15a42be40b9876a) (w 0x271c30b81e5017f 0xeec06a89ec819f 0x150c28e84d681ab 0x426504819681db)))) (q (q (q (w 0x1242085c11b1879 0x12ac17b83930692 0x4b61b082490762 0xd84096845905ed) (w 0x181455d8108825b 0x5e40be81c5138e 0x53602287268213 0x53e04b82610435)) (q (w 0x30b2084c1390211 0x54626d84d7004e 0x86c1028131032d 0x60e130817f843e) (w 0x6163d48271103d 0x25d44e181d515a9 0x67e16f8248830f 0xb3a067c3a9019d))) (q (q (w 0x147408480ed008a 0xb8c26c41098272 0x12ec07641a98a8a 0x4ec17484d883bf) (w 0x41c1d041fd8a3e 0x8361238b16840b 0xec4124899906c1 0xf3c49b84948423)) (q (w 0x8661d68580842b 0x966087825d0579 0x31f2136c10f0cf1 0x137a13ec3050602) (w 0xa96115820714aa 0x65a153c5191831 0xb1e1f782c18a96 0x172436485a701d9)))))) (q (q (q (q (q (w 0x9c40f081ae85b3 0x34c06641af935e 0x7d42a580e2819b 0x38e41d8a1a81a7) (w 0x1f0a16dc2650c39 0x119422842dd811a 0x15fc0ea8a1a85ef 0x3cc1cd82bd0576)) (q (w 0x25d217fcbb7092a 0xc162fa86370732 0x9e413288c70301 0x8ac3328cb88303) (w 0xc1e14a857284f3 0x13e218fc5df09c9 0x152c47143238ac2 0xd0660d8949067f))) (q (q (w 0xdba1a4c5610afd 0xa440382f104de 0x150c28784d509ae 0x8921adc4bb0b92) (w 0x2f42112c10f012e 0x150c2e484d505c6 0xdfe0e284f886c7 0x172426a8bb309b5)) (q (w 0x306c19f85788743 0xd8a1d1ca850abe 0x50426d43638976 0xdbc17843a585d2) (w 0x13521e4c1410757 0x229a1e8c4d716ca 0x2821f6c8110a16 0xd8c1f64413845e)))) (q (q (q (w 0x13f415e89af0236 0x7d43f782bc86c7 0x15e42a181488863 0x27d42b1817518fe) (w 0x10c4137825f1436 0x5ea21ec20903ea 0x10f420944458d26 0xf4221ec00109fa)) (q (w 0x150c2e48aad0b4e 0x22a432287ac87a3 0x19a4019811b0f76 0x10f420987db090a) (w 0x2d9c45d443d8776 0x13f41e883a308a3 0x15e42a188ba88b7 0x286c40e85630a16))) (q (q (w 0x97c27e8ba30746 0x13f421843a388b6 0x116e2b584f48863 0x52402884bb110e) (w 0x27d463f817502f6 0x9bc12f8a1b0d26 0x82427e83a30862 0x286c5d1896a88bb)) (q (w 0x243c2a18aad04be 0x1fca232c5f509fa 0x234454843508f2 0x6943dd811b0fb6) (w 0x230c232881504da 0x696000843d08ba 0x9b6416850b1005 0xeec23b86451235))))) (q (q (q (q (w 0xd8c43d443d8bb2 0x2e8c214843d0236 0x1d5c53387f501e6 0xf441e3826d0b9a) (w 0xd8e0d2800109fa 0x150c5d185630af1 0x97c135826d1436 0x69400084fd06c6)) (q (w 0xd8c218800086c7 0x174409c81de88bb 0x1246041852e83bf 0x27d441280510889) (w 0x12be137825f04d6 0x427e836308ba 0xf444874363834a 0x3e421e445d89fa))) (q (q (w 0x42c45487db086a 0x9ac3dd845d102a 0x41b1882f044a 0x119440a410b834a) (w 0x20ba112c3a31186 0x10c20cac8c3032a 0x42c1128195095e 0x42e00084fd034a)) (q (w 0x135c26a826b0791 0x172425d854306b6 0x65627e82771026 0x150c09d83ab09a9) (w 0x6962e484bb01da 0x45c1b4838f076d 0xaf42c085790236 0x22cc0fa854312c2)))) (q (q (q (w 0x14240ca84fd0862 0x8961e383110a1a 0x158c2bf8a5b1829 0x97c13781f51436) (w 0x111405782ba86b7 0x150c2bc81d103aa 0xd6c45981f51436 0x14240ca822504be)) (q (w 0xf1c08583110a1a 0x204a085c00109fa 0xf443ec419587a2 0x2f441b48580844b) (w 0xd6e2e4854312c2 0x1eb45db84911059 0x1ee44538a8f086a 0x46c112848506b6))) (q (q (w 0x7d44d782bd01e6 0x16ec30083bb078e 0x896311800109fa 0x46c1ad82951175) (w 0x7d44d782bd056a 0x13f40ca8225078e 0x428384ff0002 0x55422241958216)) (q (w 0x11140e88578844b 0x14450d854306c7 0x1e9c01d87b90d26 0xee138825f0c02) (w 0x10d4335893705fd 0x16ec1dd864508ee 0xbfe046800109fa 0x202c40987f11021)))))))) (q (q (q (q (q (q (q (w 0x15e42a188a68747 0x14422281d10d6e 0xeac399887a8757 0x13f45d182ff0746) (w 0xec12f8a1b0002 0x13fc28384fd032a 0x207217fc10b0002 0x2f21d1c81312da)) (q (w 0x22043e880d700ae 0x12c0288c010f26 0x1a1431088d5044a 0x10d433587010dee) (w 0x23400084fd0776 0x82c44340578376 0xe8c02b83ab10f6 0x13fc28384fd1746))) (q (q (w 0x97c1238a1b0002 0x1417f803b04e2 0x13fc28384fd032a 0xd8a01dc10b0002) (w 0x24140288a1b0d26 0x180401d88251006 0x13f40ca826b04be 0x42c00084ff0a0e)) (q (w 0xec28280008077 0x20c5a6403b8216 0x2f602e822a80af 0x32ea06bc51b07a1) (w 0x42e101829515ce 0x221a0cac3b10d89 0x286a105c8bb01ae 0x2e8a112c5790ac6)))) (q (q (q (w 0x17415a82718dd6 0x4fe5a9826b027e 0x8da091c2950245 0x2ab42bc85f70ac2) (w 0x13540d881ab06de 0x150c25d84d71816 0x141c42288470b92 0xbfe27e815f0a16)) (q (w 0x1eac48d842901c9 0x210c32287ad01fa 0x8ac03784850482 0x8401280290f96) (w 0x54c3c68149040e 0x30640bd841503de 0x12fc27f884702b2 0x427e85d90776))) (q (q (w 0xd8e41e8051103e 0x16041ad83a705ed 0x150c4b08153032a 0xf1c1b188450dd6) (w 0xbfc41e880509fa 0xc8a0cac03b0002 0x69442342f78612 0xc442848505108a)) (q (w 0x201427e83c7032a 0x65601d800105fe 0x54c11d82390455 0x14450c817b034b) (w 0x65417f880509fa 0x427f8847107a 0x7f438c41958076 0x654184c8450a86))))) (q (q (q (q (w 0x20f400082ff100a 0x1a7c42f41958076 0x4ec178836706da 0x172425d80ed09aa) (w 0x141442288470a86 0x201427e83110a12 0x1a0c42742f185fe 0xbfc4028051032a)) (q (w 0xf1c00082f1107a 0x13fc18441958076 0xbfc4028195108e 0xf1c00082f1107a) (w 0x152c05541958076 0x65c4fa845a8157 0xbfe1d3834885e3 0x8dc1d685490b01))) (q (q (w 0x17dc2fc815305fe 0x280c1a982368613 0x173450c820305ee 0x13fc423830900ca) (w 0x65427e850b100a 0xec0008509107a 0x15fc195878e8613 0x9d42b181e5182a)) (q (w 0x13f418489c704c6 0x20f42858805032a 0x427f88470a12 0xe9c2bb42758076) (w 0x17dc0cb82370ac6 0xc262a18aad0dd6 0x15dc2bc832506fd 0xb8c18489c70ac6)))) (q (q (q (w 0x211c25d8bf309aa 0x13f42868507107a 0x682171c5430b9a 0x15e42c08b3f0662) (w 0x98c28281e5107a 0x12ec5568847138e 0x4e404384d70b4e 0x21142a182e3100a)) (q (w 0xec00084fd04ea 0xb1a01dc1950b9a 0x18742d385f91702 0x6562b08c02810f) (w 0xc5a0d0c1c50af1 0x7440d04275874e 0xb1e2878a1c8343 0x18a171c5df154d))) (q (q (w 0x80c5f340238046 0x6a628d81a880c7 0xd2a17bc51505ed 0x16dc66543098baa) (w 0xc9602583d28647 0xe92076c5c901d9 0x14540ca432b8ba2 0xd262ef8a04832b)) (q (w 0x3521a5c6011791 0x103410840d587ea 0xd6e2e086628423 0x1f21b1c5df11e5) (w 0xb0c13e407d87e6 0xdb6320895684fb 0x14e21b7c5d91529 0x3d4034437f8c96)))))) (q (q (q (q (q (w 0x4b6206812c80d3 0x4221a4c5010691 0x171403e41098b92 0xe8e45488b30f76) (w 0x18741f785f90581 0xe9c2b4857e8583 0x31c40048954874b 0x252453380708013)) (q (w 0x80c5738723043a 0x18542d940718b9a 0x30241e284ab048a 0x65c1a783930bf2) (w 0x12f418782270452 0xa415381790112 0xec41b0812d1346 0x226028852111ea))) (q (q (w 0xbf438e86bf1165 0xfcc1dd893d0932 0x71c20c863a843b 0x146c032857908d2) (w 0x159c62886c90a86 0x1962fa8aad138e 0x89e2448487062d 0x87608284350439)) (q (w 0x1eec3dc85010001 0x17743248477043a 0x54c0aa817a843b 0x17344bb8263138e) (w 0xeae4e3817e848b 0x1f621e4c7ed1015 0x20521e8c7c70a16 0xf4e487881309fe)))) (q (q (q (w 0x105640885071151 0x1fb41e485091025 0x207428388c28793 0x271c2b385768863) (w 0x17d40328aad0762 0x6c460540658a86 0xea21ec4bb058e 0x231a222c3f7091e)) (q (w 0xbc2055cc1b0156 0x20da22dc15313c6 0x84222ec22d0156 0xea044c40d0112) (w 0x117622283f708ba 0x119645d84ff1185 0x11a641684ff105d 0x422e8491845a))) (q (q (w 0x22a222ec3f70076 0x8b401d44af929e 0x11dc5f144b587ee 0x81c120822a8983) (w 0x84132815301ca 0x5ec0d58149004a 0x1ea42148c190f1e 0x1c6c32b8b4900a2)) (q (w 0x1f2423b84c101fe 0x17641dd8b091056 0x564323800109fa 0xfdc01d844508ba) (w 0x3961fb803b045a 0xf1c25a80891611 0x117431184450002 0xec000849101ca))))) (q (q (q (q (w 0x4ec164408987ee 0x12ec26a8445058e 0x13f404485c90a86 0x1444ce40e58002) (w 0x20940fe87528483 0x425a882f0a0a 0x39422280890a86 0x39627183e68113)) (q (w 0xc4a132c0ab0875 0x72c45f83990842 0x2a92189cb791712 0x72c45f83990842) (w 0x2de418984ff1712 0x99425e84651556 0xeaa0e5c5cd0406 0x72c00042658b9a))) (q (q (w 0xb2a0e5c089088a 0x18bc2aa84f9153a 0x11dc1f5872d0efe 0x427e85d90776) (w 0xa041fb803b0c8e 0x111410181590456 0x22422281cb0a6a 0xe8c27f87b88627)) (q (w 0xec2dd807d17be 0x1f600084af07ee 0x91410e80510e1d 0x1f40418af912fe) (w 0x11141fb803b09fa 0xc4c25781cb0112 0x22422281090002 0x271c59281968077)))) (q (q (q (w 0x1424387407d8b9a 0x21fa096c6f3025a 0x22ca10ec50909fe 0x87610e887d0a0a) (w 0x72c3118a9d0259 0x2242228001078e 0xc2c60a412d8076 0xb3a0e5c1910ac6)) (q (w 0x169c55680cf001e 0xb64076844908b2 0x22401d812d0272 0x81c178403b888a) (w 0x564463822b0b5e 0x33e14a83048113 0xf72076c5630afd 0x219c47b412d804a))) (q (q (w 0xbd216cc5cb0bea 0x26ea178c44908b2 0x522189c4bb0a22 0xe660ba8c7f036a) (w 0x16021d1c1c7032d 0x20fa1d5c1f501a6 0x4ec5084421845a 0x15545e2443b8976)) (q (w 0x11dc26085930c52 0x24fa222c8fd0c42 0x105a224c2cf0596 0x105e23e83bf0be2) (w 0x1554140803909f5 0xfa43fe88e505f2 0xe631088fd07d6 0xb6a071c0e30681))))))) (q (q (q (q (q (q (w 0xb2216dc5cb08c6 0xb341f1434185da 0x111222cc00f173e 0x145c222c5dd02b2) (w 0x2a5c1c0874888bb 0x12d62ee83e90ffa 0x1ff41f581c311c9 0x275225ac5dd096a)) (q (w 0x12d2161c2c3058a 0xfaa162c62111fa 0x146422244b5877e 0x12742398b508983) (w 0x76c427447398ba 0x1d2a0edc46f186e 0x3c22444c3813a 0x12cc4008767075e))) (q (q (w 0x145c20484550422 0x21c0d287ee898f 0x172c28b8159098e 0xb24608408788aa) (w 0x1d9c1d7800f059a 0x11544ad84b31002 0x21c51841a58812 0x7d43f787068967)) (q (w 0x8b420988430a2e 0x12cc41544c78966 0xbcc60844b3898e 0x12cc1168826898f) (w 0x172416344cf8076 0x20fc3348412858f 0xec2598827099e 0x133c1168988899f)))) (q (q (q (w 0x12ce01d84b3104e 0x286c30b82b1017d 0x16042a5805c899f 0xf0c1ed44e5856a) (w 0xc1a276c5cb089a 0xe342be43078b96 0x252419f82b489f3 0x104c09181f5067f)) (q (w 0x172c63644fb8b96 0x185c0d684f88a03 0x159456a88c71386 0x13e62fa823706b2) (w 0x231c14d854b1292 0x124c2e5850106b2 0x194427d85019782 0x14ae02889ac89f7))) (q (q (w 0x17dc1e180c1084d 0x18742d48c6a8a5b 0x150c287843c8a5f 0x7d454382bc887b) (w 0x14e62d8822a8a63 0x2a40b98b6507c2 0x19a402e8155015e 0x7d42e5826f1436)) (q (w 0x13fc282820a8a7f 0x139429088868417 0x13960fa839b073e 0x31d40c488e109cd) (w 0xd403380bb0b2e 0x3c407789a907d6 0xe9c1d5403581f2 0x1cd401a40678a42))))) (q (q (q (q (w 0x1c9438d868b0c42 0x2ca41bb84e5092e 0x664214844d08be 0x1e84069805d07de) (w 0xe1c14082bd022e 0x1f8c5ed88c901f2 0xd610581f502be 0x1f0c05dc463035d)) (q (w 0x104c2e5853f006a 0xd632283fb1186 0x27d42bc85430731 0x158c20980ef8a2e) (w 0x9bc12f8a1b1746 0x104a078c0350412 0x176401a80f10a62 0x1914427403589f6))) (q (q (w 0x13ec01a80f18ca2 0x1e6c1cf887e806b 0xe6605886688417 0x2a8a1d5c0b10e0d) (w 0xd21f7c3b90b2e 0x8ec55540358756 0x1b1c16c84bd04f6 0x13e413dc44d0786)) (q (w 0x8242e581811912 0x124c20980ab1782 0x8dc2b288be8303 0x252430e854b089a) (w 0x2f042fa85cb0302 0xd407886510303 0x113414a8358806b 0x124c2e58123121a)))) (q (q (q (w 0x12f653888368757 0x139632280350756 0xd642b3844d00f9 0x3c45bc88c7117e) (w 0xd424984e5103e 0x9ec1ac40358ca2 0x15f2078c5cb1836 0x3c213dc54b035a)) (q (w 0x11342b3861d05b6 0x17d42e58359141e 0x270c1c6827a81e3 0x8ac0a5838884f7) (w 0xde1a0803685b7 0xd66415822f1021 0x21ea1c4c11b0349 0xd41ac44e587fa))) (q (q (w 0x14cc1f144f99462 0x2e8c05f44dd89ba 0x3c205fc25f1436 0x9ec45f40f1918e) (w 0xc1463c425f8aca 0x2f0448f8ba9089a 0x13ee118884284f7 0x210a13dc81104f6)) (q (w 0x22c4323853194e2 0x13e601a84f904f6 0x9ac55685ab17b9 0x2c4c3a745338b96) (w 0x25bc2d4826b0b96 0x13e651884f88a7f 0x12dc2648be30e55 0x15a407788a9095e)))))) (q (q (q (q (q (w 0x14dc2a482d118f2 0xf941ee852d0772 0x16e42ec839907be 0x172c0d781f5114e) (w 0x121424681910316 0x3be3eb83071162 0x152463c85210749 0xff41f2852d10f6)) (q (w 0xc1c24680ef07e2 0x172c0d781f50322 0x6be50d82c081df 0x172c0d784c301dd) (w 0xe4426740ef97a6 0x55402e838703ae 0x15a40c581f50cd2 0x6be22f844d18f2))) (q (q (w 0x142425782ff10f5 0xf820ebc8a709fa 0xbf418e82d10162 0xd22160c2910db2) (w 0xe6c2be8555149e 0x2a424285d90582 0x16a42f4806710f6 0x34c543861b1152)) (q (w 0x22c41c382810fae 0x7d415e85cb067e 0xcec4ca857e8583 0x148402883a705fe) (w 0xb041f883fd10f6 0x172c0d78a1b067e 0x113463c81d7114e 0xd40d7c1f508be)))) (q (q (q (w 0x75e01a84f901de 0x14d4421822d1055 0xd427c81d70583 0x113422f8c7883af) (w 0x315c0cb42ff806e 0x169c2fc807f02a6 0x286a03fc51d0a86 0x54a183c1f518ae)) (q (w 0x15dc2bc8c470472 0x210c32388b10aca 0xbfc03f8aad060e 0xd40eb85430a3a) (w 0x1fe1c4803589f2 0x172c1f2854908b1 0xbfe05481d78ece 0xc1e22a8409034a))) (q (q (w 0xc1c1248087061d 0x102404f81d6860f 0x324c16541d788aa 0x2d4427433f8492) (w 0x2d622a8409160a 0x13c42d88af505e5 0x11542048bfd013e 0x2d61a280b505e7)) (q (w 0xe4659683930491 0x14ba05ac455016a 0x131a1d2c5cb1912 0xf9622a85cb17da) (w 0x16a42d88ad505b5 0x21c42383a507ca 0x10240d2811103b6 0xff431184550b96))))) (q (q (q (q (w 0x2d41a28845107a 0x191c1a282f3010f 0xc1c1c88307016a 0x1fc27c803508aa) (w 0x76e20484aa80ff 0xd422a803700fd 0x2b143fc403589f2 0xe461c4884680ff)) (q (w 0x209a1d2c56d0af9 0xec07184130216 0x104c4b140e3806a 0x225c34c803b01c6) (w 0xd43288645107e 0xd401d888b0076 0x2b82085ca3101c7 0x6e417a88c7090e))) (q (q (w 0x17d430e86190a92 0x108200cc01905e2 0xec00c89630d32 0x220c41f4019806a) (w 0x6444b864705e3 0x38c085803b006a 0xd6567807c8033 0x20aa03ec11b0421)) (q (w 0x38e20983ab04f6 0x207a085c3fb09c9 0x123c20980e300e2 0x38e08b870680e3) (w 0x1d5a108c4bd109d 0x9ee04f853f186a 0x1f245bb80e30f15 0x2a5a1f2c019103e)))) (q (q (q (w 0x3e42c584730026 0x180413d873f0f96 0xb0c39084770032 0x209413d883c8587) (w 0xb0c1f244598032 0x18843ad88e908b2 0x23f45ae87630e42 0x28428585e70eb2)) (q (w 0x104c2dc821108ee 0x642ec810b00e2 0x1c4298882a80e3 0x20b2038c48f0826) (w 0x123c42242c394e2 0x1c620980710586 0x104c10883ab103d 0x159c4f7803487cb))) (q (q (w 0x2e2446388bf060a 0xf94104821116f2 0xc1607987068423 0x9ec1f2cc930ea5) (w 0x162a13dc4990852 0xc1413d44599926 0x116461a8bea84f7 0x9ec40f840b0b16)) (q (w 0x1c8410884770826 0x179c3ad876311d2 0x642dc80a10a16 0xb0a038c0710bb2) (w 0x1c603888450826 0x8462098a711055 0x317a038c0711086 0x123c038427b81fe))))))))) (q (q (q (q (q (q (q (q (w 0x1c41fd821080e3 0xb0e24788428423 0x1c603883fb0422 0xeac4a4825f046d) (w 0x4fc42742118b96 0xc5a09fc5430422 0x137205fc26b017e 0x172c137826b0682)) (q (w 0x207c03187188423 0x169c2d4821104bf 0x8462a186c912c2 0x2094521803d1381) (w 0xe9c079878b0a0e 0xc5c38380e3105e 0x2fc135839b087a 0x104c1fd85430032))) (q (q (w 0x4fc41b40bf8142 0x126414089d8827f 0x1c1c5d180f3056a 0x25242f4813f08ee) (w 0x6405f8aad0dd6 0xfec2a185d90b96 0x84422f844d0852 0x166449e40bf8826)) (q (w 0x4fe1fd85d90932 0x1c420980bf04bd 0x14cc1ac40bf891e 0x2fc16180bf00e2) (w 0x2fe196818480e3 0x616205804d0679 0xfaa108c1170575 0x102c1ed425f8772)))) (q (q (q (w 0x102c60e426f85ca 0xc1604f83e28587 0xb8a196c5110679 0xb94648435991ca) (w 0x11ce1dc836e887b 0x19a2246c49300e1 0x1da442344bd81e6 0x16e4263c3fb08ba)) (q (w 0x24e428044c9908a 0x3c2267c03b109e 0x4aa078c83705b2 0xf9c48384cd077e) (w 0x211c17c82d1096e 0x1484260833b067a 0x211441e893900a2 0x18843ad88e9000a))) (q (q (w 0xe6c62e87590e6a 0x8b43b18721093a 0x17643ac88fd10c2 0x912095c5bd07f6) (w 0x1442908245813e 0x1c6216cc83d103e 0x130641e8b6b013a 0x20ba26ec2c907b9)) (q (w 0x131c48944e58012 0x24e41728c6289e3 0x14742a18c3b107a 0x14428f833c89f3) (w 0x13e2280c2e50816 0x211227cc39b0076 0x14b658385b917a6 0x38c54382910415))))) (q (q (q (q (w 0x213a105c3110cd2 0x82c42384c70156 0x14b42f387590522 0x17641fd8493091a) (w 0x1d8c390849d0032 0x176400c852d0bce 0x2ae24683fb0926 0x3c4148845d105d)) (q (w 0xfaa078c4930032 0x27c0fd88b307de 0xb8c459420b824e 0x82c1f7c5890b72) (w 0x145c224420b8bb2 0x1d6c1f785e688bb 0x2c22e820b11d2 0x188407886770406))) (q (q (w 0xa7c24685d90b96 0x126421480ab045a 0x1572078c01907f6 0x1cec3bf831f1592) (w 0x22cc46887090e5a 0x6ec357878f0e8e 0x27c13288b50d2e 0x161c2c48b070b72)) (q (w 0x3c43ac85e70b0a 0x2ac002848d0bb2 0x12741cf839d18ba 0x1ee2078c01907f6) (w 0x179c58385b9014a 0xefc2168be30eb2 0xfec24c85d901e2 0x7ec3ed40f18032)))) (q (q (q (w 0x18843e4867708ba 0x179c2dc87d883f7 0x6407881fb0eb2 0x8b424683fb0bb2) (w 0x16241f540ab8156 0x18844c885e701e3 0x2ac0fdc71b0e3e 0x2ae1fd85d90032)) (q (w 0x132439f818112d1 0x179c3ac8601097a 0xfec249848d0a5a 0x2ac07c80190bb2) (w 0x2ac24684bd0f96 0x1e8c05287c88303 0x3fc052c105045a 0xc5a055c0ab0302))) (q (q (w 0x113422f8b690b7a 0xe6c1c780370852 0x14740fa8c3b0af2 0x10a427841818a86) (w 0x179c17e8759027e 0x207c00485bd108e 0xec30081090302 0x12341fd85d90032)) (q (w 0x60605584bf0622 0x82e31088fd06b1 0x16142c489bf1249 0xa2410587590bce) (w 0x139409f84290db6 0x6430081090d0e 0x12fc18883fb0bb2 0x2ac2468181045a)))))) (q (q (q (q (q (w 0x8b408487c8827f 0x2ac246813f0302 0x207c05d87a8827f 0x3e44a980bf180a) (w 0x118c3d540bb8b96 0x12fc30084bd09e2 0x16f42f3875901f2 0x2ac09f80ff0176)) (q (w 0x17641fd803b091a 0x12f43e540ab8032 0x294055813f091a 0x20f2052c13f0156) (w 0x31aa055c82517a6 0x2ee2e5839904be 0x10a43ac8621091a 0x179c3b187210932))) (q (q (w 0xfec2ec80bf8b7a 0x4ac267413f8032 0x294246803b027e 0xfec2ec85bd0bce) (w 0x1c8424e84f90032 0x642de85e70ec6 0x29424683fb0bb2 0x126421480ba8257)) (q (w 0x188439082d90032 0x14b42f387590ec6 0xfec24985d90032 0x285205dc48d014a) (w 0x147c1cd833905f2 0x2ec09fc50105ca 0x64055840b00a2 0x29424683fb0926)))) (q (q (q (w 0xfec2ec80bf0157 0x2ac09587cb0032 0x2ee2ec80f08157 0x8b441286770e1d) (w 0x2fe24680a50156 0x3c6649822d0ea5 0x102c07884731295 0x6431080bb017e)) (q (w 0x137205dc0ab07f6 0x27c20580bf9926 0x179c2dc8b0710fa 0x176400c80bb0eb2) (w 0x2d2205dc0a507f6 0x6405d842903f6 0x2ee05583fb0bb2 0x3c6412895f0185))) (q (q (w 0x3c42058051027d 0xec055822d0176 0x29424683fb0032 0x4407c87ce8157) (w 0x3cc5b5809d0132 0x3c607f87d08177 0x2ec07884bd0981 0x123405280ab01e6)) (q (w 0x14a41a488bc814b 0x1abc0e088e08157 0x2ae055834902c6 0x11e423780eb17b5) (w 0x1f2205dc22d014a 0x11bc23c80bb1712 0x2960528bdb014a 0x2bc205dc45f046d))))) (q (q (q (q (w 0x10ec205805105ca 0x211c27f884481d7 0x2114284883c81e3 0x14044ee83388257) (w 0x4fe172840b00a2 0x34c033856d0af1 0x7d41d581551436 0x8740788051135a)) (q (w 0x19e24680a509fa 0xe3c01b845f076d 0x7d461d80e30af2 0x141441e40d38a86) (w 0x4fc0698181908e 0x13f4246849300ce 0x7d40954067814a 0x56427e844918fe))) (q (q (w 0x324c27680ba83f7 0x14ac153871916ca 0x7ec205805105ee 0x79407640bb82b2) (w 0x2ec05240ed806a 0x135205dc48d00ce 0x12ec21d81fb8592 0x19c05d825f8a86)) (q (w 0x29427e848d0b96 0x914052849100cf 0x87427e848d00a2 0x141444340bb814a) (w 0x141441242459186 0x2941168265905e 0x29427e813f00ce 0x5d209fc48d0176)))) (q (q (q (w 0x98c4e3815302aa 0x2ec09f813900aa 0x2ee05284fd091a 0x47209fc22d1611) (w 0x2746498b6b08c6 0x124c09f80810892 0x19c14f80a509fa 0x19e24680bb02b2)) (q (w 0x19c33b84fd0891 0x97c24680bb014a 0x13f424685cb0176 0x28c40384067814a) (w 0x12142c982e28103 0x29647e86211592 0x3ba05dc09d0b45 0x2040338843035e))) (q (q (w 0x21e043830681df 0x21c179834503ad 0x20422a833f0712 0x189c3b4408781de) (w 0xb02077c5b90692 0x137209fc067053e 0x4fc04041af813e 0x2d4183413f810e)) (q (w 0x2cb45f08248816b 0x75c07787d083af 0x16e42f387590e6a 0x3be2ec82890fb2) (w 0x152412482f31049 0x17a41f3861905f2 0x29456488e5045a 0x17642e58019090a))))))) (q (q (q (q (q (q (w 0x1d6447e862108aa 0x12ac1d482fe84bf 0x643e8820b08de 0x75c0d2840908aa) (w 0x21c040875904be 0x19dc0d741a588aa 0x6942f38b07035f 0x2042ec801901de)) (q (w 0x3be2048455010e 0x20920d2c54905e5 0x102422a822d035e 0x75e22a81d6835f) (w 0x20407783fd035e 0xa7c04080b5010e 0x872043c13f010e 0x4fc04380ef83ae))) (q (q (w 0xeb400740878102 0x115401b41af874e 0x2e5c28e80d2806f 0x21c04080671086) (w 0x8b40438081006e 0x34c084882a81a7 0xdc0338081010e 0x22a2043c0870102)) (q (w 0x34e04380670722 0x19c45480b50101 0x2d6069829f010e 0x17a441781a50c31) (w 0x643ed8ac9045a 0x22a422a80810b96 0x2d4069808700ce 0xff42f3875911fa)))) (q (q (q (w 0x16e42ec80190622 0x21fa05ac0871166 0x19c45480b503ae 0x22a205ac0870102) (w 0x20405a8067006e 0xdc07740b5810e 0x21c03388a90102 0x28c409f4087816a)) (q (w 0x21c03384b2816b 0x14641d880ec80cf 0x3b41d481ca81a7 0x11545678517006a) (w 0x2d4033813f010e 0x3be0ac8a4681db 0x2d4076845501a5 0x2d609f808700ce))) (q (q (w 0x2d403881df00cd 0xdc0404067810e 0x5ca01bc0b500ce 0x4dc0a781e31446) (w 0x19e025810d00b2 0x2e0427989e3032d 0x18dc2d385fb0bfa 0x1c614a855f150a)) (q (w 0x56409b80030435 0x148451840818406 0xf7405d83da810f 0x2ee0e68a8c816b) (w 0x34e413803b1051 0x2292076c4871505 0x142c44d410d8baa 0xec17a413f901e))))) (q (q (q (q (w 0xebc18b41a5970a 0x16ec2de882683af 0x183c2c2861283bf 0x564666870e83c7) (w 0x874031870e8417 0x11aa105c4fd0416 0x174c1ee83e10836 0xb06081819c84bf)) (q (w 0x210216cc53703c5 0x231c47d42f38002 0x27ac11d8a8885ff 0xaec15b81ad032e) (w 0x2e8a11dc2951076 0x2c6c1f442b7840e 0xb8a183c6210ff2 0x1122171c3bf08fa))) (q (q (w 0xcfe0ac8179008a 0xd6601d80371115 0x147c17280eb1571 0x28ac0bf40eb80a2) (w 0x20a401b80d282ff 0xb1e2a182c681a7 0xf3a006c35f0019 0x115c1ee435f8eba)) (q (w 0xd7e2dd835e8713 0x10a421c8baf07c5 0xfc455943918ba6 0xe2620483888733) (w 0x13ca182c5d30609 0x169c2fd85fd08b6 0xeae55e855f0a2e 0x2021f3c09d07c1)))) (q (q (q (w 0x20642d809b008a 0x17542eb88a5113a 0x11bc14c882287df 0x67c44c88d70ffe) (w 0x21e4290817d02a6 0x1ed421f80f7079a 0x19340a58155029e 0x228c12380030b3e)) (q (w 0x2a74444821b0442 0x80c33b8137008a 0x226c27f87d507de 0x20a4040889d0186) (w 0x216a040c48f045a 0x80c11080c3826e 0x23743bb8c2882a7 0xa240a985cd1146))) (q (q (w 0x20a41f78bdb0faa 0x2264328848f045a 0x54e31188d71112 0x54c0cfc09b10b5) (w 0x2020a9c22d1052 0x216c11688290136 0x54e0a988a50103 0x20a40a9867710b5)) (q (w 0x1b3a0a9c48f045a 0x30c247441b813e 0x86a216c22d1052 0x14840b8419f833e) (w 0x1be43ba86cb0552 0x216c54e88a3087e 0xa2407b819f048e 0x14400387d50f6a)))))) (q (q (q (q (q (w 0x10b400588891466 0x20a4101848f0bc2 0x22943238153045a 0x10fc27f89b082e3) (w 0x1c15387b5113a 0x91c101800b1112 0x18c44d8045033e 0x180a153ca9d1146)) (q (w 0x10fc3da826102aa 0x228c1538879079a 0x18c0228a9d1136 0x80c005888907de) (w 0x30c452885b033e 0x20a4452864702e2 0x30e0a9848f045a 0x30a0a9c43f0799))) (q (q (w 0x11442d40818102 0x16542cd89f88187 0x5c62e0865d0426 0x67e510859317f5) (w 0x176432587e317b6 0x179a109c43907f6 0x10cc46642a78a16 0x23a40c783ca885b)) (q (w 0xf820c7c5c5126a 0xa4096444d89a2 0x79e0f3825c825b 0x116e230844f001d) (w 0x1ad222ec453185d 0x107c062445f80ba 0x39c0d9845e88c3 0x16dc21c8bcc8367)))) (q (q (q (w 0x20dc09b887488bf 0x1e82231c48f045a 0x12645b9839b147e 0x1d8c390849516ee) (w 0x8409d8afb0bce 0x16dc2ec8875003a 0x221c23c83fb0c96 0x1da43c788c288e7)) (q (w 0x43c0d9825d0166 0x10a421c87c30132 0x16dc205888708e6 0x11e401b88cd0c96) (w 0x84c10041b39162 0x6cc43a80250242 0x20dc4588037119a 0x4820d9c7e317a6))) (q (q (w 0x102408d8875004a 0x213c45288970366 0x3e424c412188c6 0x40c22f41b38872) (w 0x8bc4b242018c96 0x2e8a109c121103a 0x1d745fd445f94ce 0x1f8c12384510872)) (q (w 0x174c4bb8063025e 0x1764209883710ea 0x192c0908463109e 0xfec44b8037119a) (w 0x28c44588213114a 0x7d40ba41218242 0x84e17383e6825f 0xe221f3c3fb1149))))) (q (q (q (q (w 0xcb418743898132 0x7c164432d808e 0x7e0888389016e 0x160210cc54d0431) (w 0x11aa231c5450a3a 0x2e6a239c345069e 0xc5a23ec64108ee 0xe3620c838d06d2)) (q (w 0x65a05cc1190171 0xea40eb441983aa 0x1236068882a83af 0x239c23784090959) (w 0x75c412844707fa 0x124606988350762 0x16042bf81b90831 0x124441344198472))) (q (q (w 0x10641d882650002 0x7d415d82bd0502 0x2e3c06644919462 0x23b43058609048e) (w 0xc243c0877b0d16 0x197c35b85370aaa 0x12143b4882503ea 0x124408a87a90f92)) (q (w 0x16dc2f5882f1462 0x33606988350c7e 0xff44128cc10ea5 0x125c36e8ac2822b) (w 0x3e453b87a88923 0x97415c44b381e6 0x12f615b82b48573 0x13060878b0f04b1)))) (q (q (q (w 0x79e53a81e71761 0x9c2263c3ad14f1 0x8020f4c1e91436 0x1bfc46e4201880a) (w 0x13261fd882a84e3 0xf8a267c5451749 0xc8c0a18429004a 0x136c41a85370a8e)) (q (w 0x173c25f834b174a 0xd2e28784bb09c2 0x239a268c2010f15 0xec413244e58512) (w 0x20a4000882689db 0x200a27cc40909e3 0x1406584850d161a 0x992296c5d91051))) (q (q (w 0x7f2280c8250a02 0x134c3a98be90ae2 0x228441785071006 0x2db20fec329065e) (w 0x7f4234826d02b2 0x9b20fec4fd0652 0x3182194c4690d12 0x1c440f87c913c2)) (q (w 0x10a445082f90766 0x20d4415864b09fa 0xcbe280832901a6 0x1443a982e91571) (w 0xcbc41785071006 0x20a41dd81fd0652 0x100427e838d0a02 0x24820fec52d1056)))))))) (q (q (q (q (q (q (w 0x7f441b882908ee 0x20d432584290736 0x14b4415840101a6 0xca618588a083fb) (w 0x7f2197c2651612 0x34c1b48467083a 0x10761d881fd904e 0x20dc3d486df0f91)) (q (w 0x200c0eb83ab0896 0xe3420e88250a1a 0x7f427680d3106a 0xfa1c6c8271052) (w 0x200c0fa82bd191e 0x14340eb844b103e 0x34c1b488251612 0xe340fe84a9094e))) (q (q (w 0x75a01fc1fd0762 0x31c20fec03f088e 0x200c1b48317071e 0x2c2413288250a1a) (w 0x1254222871a871b 0xd3c197883708ee 0x9942868803071a 0x13f4214839b104a)) (q (w 0xfec06988350c96 0xe3641481fd1056 0x1441f08c6f0c71 0xf0c18883c71212) (w 0x2c2c2228836871f 0x1e2c081849f0e36 0x192c214844f0f52 0x2bca20ec82b07f6)))) (q (q (q (w 0xe3417383d70662 0x16841c784fd007e 0xe341d984fd083a 0x7f406988350736) (w 0x20da198c03f1052 0xb9440f80710696 0x23b4198826d091e 0x1e2c081849f0e3a)) (q (w 0x13f4214839b0766 0xfec06988350c96 0xe3441481fd1056 0xfc22787a90786) (w 0x200c48480ea83fb 0x7f441784690a0e 0xe34188803f078e 0xfe1b4838d04ea))) (q (q (w 0xfc0eb844709e1 0x20a447787c881d7 0xfc2db84290736 0x20d4075882b0c96) (w 0xfec414403f81a6 0x3ac415803f03fb 0x3ae2a38ba4807f 0x318a13ac7eb06bd)) (q (w 0x11c16643318a42 0xd7e290848e8697 0x26444f6858f10ad 0x126438e871f126a) (w 0xc221c6c4050a12 0x23b447e86090062 0x26c43ad8759046a 0x17542f585e711ce))))) (q (q (q (q (w 0x12c401f84ac8063 0xf5e04e8aa0871f 0x207c08b84d1130d 0x112e118881e883b) (w 0x5ba227c453062d 0x17d40c3416f8b6e 0x113e223844e830f 0xbbc58283ff08d9)) (q (w 0xcec1878345069e 0x16ac115446d8762 0x13fc2f344a78c7a 0xe8a254c88d146a) (w 0x5cc0d6c239035a 0x12a62eb84a88747 0x432268c5a116fd 0x1384055410d8bb2))) (q (q (w 0x13b60828bba8157 0x2e82280c5090bcd 0x2b6a1c9c30b0726 0x17440a0832b02a2) (w 0x21d4151874a8a5b 0x1c4442d87190e4e 0x65c1e286ac8a5f 0x5442a3834f0446)) (q (w 0x50419584d70616 0x14b429741518ba2 0x7ea111c2030976 0x80c25d852d0a86) (w 0x88e11181fb8ba2 0x14b438c82310ddd 0x12ec11182f912aa 0x14b439342238406)))) (q (q (q (w 0x1fca1e2c4bb0406 0x1f3c04184850866 0x1c4442d88750e96 0x17445c08a2b12ee) (w 0xf1425d82030a5a 0xb2a0fdc22303f6 0x12ec279886b02a2 0x7ea0a8c55f0406)) (q (w 0x14b40a884491462 0x285a0a8c2030976 0x284416441fb8ba2 0xff460f422389b6) (w 0x2d942a187270a1a 0x1c3c2af83c70242 0xb3442d89550dde 0x80c33d82230282))) (q (q (w 0x13540a884bb0ba2 0x174425d822316ca 0x504111444982a2 0x174425d84f30596) (w 0x102c199414182a2 0xb9416584d50ae2 0x5440a084490656 0x50628785d10976)) (q (w 0x174402e8a2b1389 0x1e6407d87d682a3 0x173c1a084d48447 0xef421786588657) (w 0x173c17280ea8683 0xccc196814281d7 0xc4c17280eb032a 0x52075c40b0976)))))) (q (q (q (q (q (w 0x26cc1634015846a 0x20120a1c543174a 0x71c4f542c78756 0x30aa0e3cb4f157a) (w 0x23b4006832306ba 0x179c3b186e10eb6 0xc4e31f85b70baa 0xcb63108c4d07d1)) (q (w 0xeae1cb81c31779 0x9ba1dec5130875 0x17ec076426f8b9e 0x10be28d84c681db) (w 0x5420b7c63f02dd 0x310422c41518526 0x10660d684188877 0x52153c5b9054d))) (q (q (w 0x14a41ea40158a4e 0x19628d806487ab 0x13b20c7c2d7031d 0x62c0e544498c9e) (w 0x2d62e780b48397 0xe2138c64304e1 0x72403640398bba 0x209203bc07b00ee)) (q (w 0x1414460407b8416 0x333437941c9910a 0x13f44aa81591612 0x1ca2105c07b0a12) (w 0x82c417821d00c6 0x1bca105c07b0a0a 0x2c2410e833f026e 0x1ee03d850909fa)))) (q (q (q (w 0x82c03d80090619 0xa4535407b845a 0x14427e833f15e6 0x13fc3ec420b881a) (w 0x13fc45c430d8fb6 0x26fc57544599182 0x1192263c289090a 0xc3422c84c708da)) (q (w 0x11a4003824905f2 0xfdc1dd85d90416 0x14411685e309fa 0xec518807b081a) (w 0x18c16540078002 0x131e3b7875288db 0x1c263846d0491 0x4518807b045a))) (q (q (w 0x10fc51b8a48800f 0x174098812e80f7 0x2c02124c15901de 0x11b62428aeb137a) (w 0x92414a815108c9 0xec45a744c789fa 0x14245b2806e89db 0x13f40788845067e)) (q (w 0xcfc09d87188a5b 0xba41938af28a5f 0x1bc41e8945012a 0x14b429788470a0a) (w 0x28c400084fd0926 0x1f45184007800e 0x65c0d8833e80df 0x106411c83a90396))))) (q (w 0x8740fa82bb057a 0x28c427e811b00de 0x4d439884d2812b 0x10641d7805d0397) (w 0x46c0fa82bb057a 0x1f404a8a3109fa 0x41e38a31000e 0xf))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,77075994671426125643939976),(2,67),(3,15100207189),(4,127008962576553),(5,117110136520868),(6,99135754550050072937701446),(7,119860593524869),(8,10470064156),(10,32945590051500394952376348),(11,15101075613),(12,16979599447),(15,1013428677709635732),(17,108313439338637),(22,9372022476213258363054),(24,1427420576919896173925783339854097715741229084),(25,12953395357),(26,139102986346670),(27,16980287575),(28,1022608294040702414950687768663),(29,16979255381),(31,121510062096436),(33,65289853509024612403519621),(41,106115557138601),(42,125906699329705),(43,139101174407189),(46,12953575596),(49,15369412741),(50,9408979014205906165941),(51,815244451823886469),(52,47522051017484428944849675546907615249),(53,125906229469205),(55,15101141185),(56,140203303690433),(57,125909114552372),(59,7674773364157073948808),(61,21104030021514684559706499545024405524),(62,123708548587689),(63,8377266573155989247415625047531590),(64,704577),(66,9408970011955795984558),(67,15638208713),(68,1148545463831855273),(69,2596440612436530886939045869920287),(71,9408839382824771821737),(72,109962505297992),(73,12752216230),(80,1376296),(81,8117540287063193264261),(82,8376952117345392140848850285371423),(85,59485508650031222213458178638443257922),(90,574473397349129672136303476904),(92,123709823844497),(93,106114617499808),(94,106114818867366),(95,990910679573143700),(97,11342520406),(101,123155839623264),(102,574473699764948415592690016308),(103,140204712779969),(104,1843241),(105,16980017204),(106,3800484193329906098249),(107,139103590490300),(108,102265387180181),(112,1148545463832297670),(113,16980123793),(114,6936876271849708409218719309029458),(117,574474002144067359230337122472),(118,140202833830081),(119,127006345175209),(120,1035953271506542656),(132,139103590326441),(133,123158724812887),(134,2080887),(138,68009936535591981448618036),(143,106115489988753),(144,139649050722388),(145,140204712665277),(146,139101174407337),(149,1026930679089012800),(150,990910679572848773),(151,1044941227764793508),(159,125355600715862),(160,15504023733),(161,76473561142190688398115016),(166,138549807620220),(167,99517480599709),(168,125907034955957),(169,448172984459752826361533243421),(171,127006881996969),(176,1612345298226036774),(177,13208332683068834390054),(178,69521536473415194342121524),(182,871548477895258300936702566432),(183,1711437685778645052),(184,2596457942085776020266374077382676),(191,9002880402215824334996),(192,1035937878343753792),(193,9002826355171669549204),(194,8560248631284561641617),(195,1148557009576771804),(196,1769972931565568044),(199,1032473428561973812063675949092),(201,15237474524030059561033),(202,127008761307337),(203,12483674284),(205,940942028977764200924332826669),(206,309516445471746786130017910813),(207,174245343444519154615431753007435971026973),(208,129757942767783),(209,109964048269365),(210,1139530566720929996),(212,125907840344228),(214,12819341489),(215,119860794826885),(217,871548477895258300936769232925),(227,77077581330136384792944812),(228,1135033563357347945),(229,574473397053927716613254389929),(233,7047444454062500708488),(235,1013429776953016372),(237,1013431976714739920),(239,14228553845),(241,14020102025498287898684),(243,106113610784913),(244,139103590424753),(248,106115355779217),(253,1044961022799421613),(254,98962556788788),(255,1008876141962584151),(256,37783285762986249623412753),(258,831925025839625061987854589985),(261,1040455222470975593),(262,869291495843684413),(264,106115624206481),(265,9002984002601856082053),(266,21270000932261458332952081026184249364),(267,1098977826827509908),(268,1044947826982125741),(269,103366241058964),(270,126459139653737),(273,1008885487811174433),(274,76473265998790206305050800),(275,9408852910117267865652),(283,981897982156210240),(285,1148546013587841184),(286,8117549265122437005452),(288,1044945626079764644),(289,140202632241307),(290,1144040762612105321),(292,1044962120096456873),(295,940873120095352198417305051181),(300,106114684666013),(302,106115557081245),(303,5111721882547674288205326105936020),(304,103915996954781),(306,1035937877538447412),(310,1026919682362122292),(311,1031445275242807497),(312,2576175540340363448195508410384416),(314,316950432826257454417406558228),(315,126457260343401),(316,8486371573100698812584),(317,871548476862218111512295776287),(318,262474421489161483201370275844),(323,14905541226988472623148),(328,15237474527328661594185),(334,21104030009139818081447655068085469228),(337,38388006895679902000398401),(338,9408884439711766380710),(339,13872528069059850993705),(341,940873120095352198417305010221),(343,21270041544125409628180879924118421533),(347,12953477297),(348,7121298993149788815517),(351,8523301078498788278405),(352,309516445471746786130017886225),(353,1031441426750709908),(354,68623991745293150407744318061729562628),(355,9408879931164470018088),(356,1613956),(357,1630340),(358,1728644),(359,1859716),(361,972870438983205009),(362,107599010100150317097787465),(364,14020592919508079575100),(365,470471015927901549889426481225),(366,9371648620261259255829),(367,140204511641799),(369,103367843513966311968006217),(375,9408974512256620175567),(376,1139534415010627648),(377,105560096284736),(378,981901280825409620),(379,127007486189734),(383,140203705876652),(386,990909030104334517),(387,1022615550694565007523341590598),(388,1720444885033402462),(389,13826064583),(390,126459138875422),(391,15436726471),(393,38388006927205648610959430),(394,92368708640808),(395,981897982156111924),(399,108202919607636519910301769),(401,1711437685778645084),(402,123706400710796),(404,1148544913942102216),(405,1062977070778040533),(406,562167573797976748911909288286804012023852),(407,9408767329078352879668),(408,972891882211803305),(415,127558852354212),(416,15385147559110341468186),(417,15053020595190753755202),(419,1679492),(420,13208364209366677250121),(421,14161617033),(422,1695876),(424,981897982155915292),(425,1794180),(426,1581213),(427,125359158239381),(428,139103254085719),(429,1032480683002357733374919475260),(431,15638011969),(432,123708548612265),(433,1022569908321500267456127115302),(438,2576175540340953888138649257287712),(439,38689906340720928075997266),(440,8117540287063797440645),(444,1031430429688086685),(447,54708505555060685420535881),(449,4605623891780322155403737747064302053372846150),(451,106115624304809),(452,123709353918621),(454,316943179013094359008702701600),(455,8302034751045911183412),(456,64383048409795002721116253),(457,1148555357356351678),(459,115457138711705834291388478),(460,959382182505652313),(464,626467786025566774630070681732),(465,7047507509406495703176),(466,76775497444674020832575662),(469,945824880326294207709663911983),(478,1040457422299537541),(482,76170886965429261470965884),(484,125357748715625),(486,448172984459752826362003103817),(488,125355600715806),(489,126459139391593),(490,4095636594410358423596),(491,9002984002601855557765),(492,12147925076),(494,990910679573102740),(498,990909029500223540),(499,139646433239129),(500,1540282755513507910),(502,1026943871617933408),(503,99517144686678),(511,1031448024021803144),(520,7261830582517546880699940540317702),(521,1376309),(522,1035951070872674400),(523,15495837029652341907482),(524,127557309030589),(525,117110606307506),(526,3651232383133236331732077629571101),(528,116561118134325),(530,16040476847),(534,9372080965826292457557),(535,125907840344240),(536,1144040760464621673),(541,990909029500231848),(542,1031445275242733716),(545,2150173130585465956269840052797468),(546,8377209640308069960310094444560471),(548,309521886338924840862033125405),(549,105565196288041),(550,604185167070210948325499510932),(551,8302030245798761365556),(552,1144039660952993897),(556,1135033565236396137),(557,995412629462950021),(558,1013428677710028960),(559,73752887581088085536284840),(560,14832582811),(561,1031438677635891369),(562,1144040764491153513),(564,1035953270701236276),(566,38690312263660643698589727),(569,1135030266232430748),(574,2576175539736011340464121482543136),(581,1148548762434142399),(582,98962489376809),(583,1376321),(584,141573583435333603215528164547638851797009),(589,972877036052947077),(592,972894627433259077),(593,14295834821),(595,1148548761762906278),(596,113647439713906250637574228),(599,1035953273654026336),(601,7121253913714617491487),(602,12618104422856517156951),(604,1612349146651205670),(606,106115624304819),(608,140200685994141),(609,123159597719648),(610,21270183520993844115684454984462073888),(611,7121303499497859432553),(612,1008905278550892596),(613,107598678058756990325727277),(615,1099005318041018564),(616,1148552610657673382),(617,125907236135081),(620,1062977070777794724),(622,990910679572709508),(623,1071984270166614182),(626,38388006927208947883974687),(630,9408884439714115428528),(632,116560312991796),(636,1013429225250422836),(637,123158187999273),(640,113643749941746546550440009),(658,1139534413736353968),(661,110513871986854),(668,14161526950),(681,1135037413527748780),(684,314470321470415540720478142508),(686,1648386740299874350),(701,1071984268623061157),(709,1026937825176912004),(718,869298644079419559),(739,107900356057288093106585673),(761,115457138711701986000478267),(767,113643749941746546684657737),(771,4686036001307006525513),(783,1098984424098644125),(784,3383639),(786,1148555359436939483),(792,140202632290476),(809,1135026966690889852),(813,1787965337157812228),(816,1148544911861424294),(819,9298230997419579277484),(821,102762273731957281459183645),(823,9408699764637844086932),(826,8560302678878136615108),(827,117110136447109),(829,131407143305415),(837,3547423),(838,7121168344774156394517),(841,106115355779241),(842,17114579116),(844,140204712665257),(846,3350823),(851,1783483730447679532),(855,14499618272979467206722),(860,8412706195644597207197),(861,47522051017481406482645614444041871364),(862,70126147015732895187017888),(869,3547457),(874,14093884498192089227295),(880,3514697),(882,3318097),(889,15301902436),(897,140204712665248),(899,16980123808),(901,1098994319703179412),(903,13422854216),(904,14228160596),(908,12885983296),(912,3514721),(915,16912515196),(916,15436120166),(918,3514711),(919,3449189),(922,3383655),(924,3449191),(928,945889561694859118068370251863),(933,15033466976),(937,12080676916),(938,9664757776),(943,12544348967910376710164),(944,3088743),(948,4722888957057577967689),(951,125909182521477),(968,517267251252733703770104018119229789077564),(978,38388006895680449608409117),(982,2596388618048038948790388941643805),(994,14020097521897922011165),(998,125906229428372),(999,1081374),(1010,14093884498193632993367),(1011,959366238379032733),(1013,103065649051637140989607996),(1018,9335079442970970595496),(1019,314474552120375782775898505247),(1020,124825649627337670391423046),(1021,1148545462221480112),(1023,309516445471746788331390205984),(1028,8449581680390435315848),(1036,1148544912062988454),(1053,140203236270255),(1065,126034796825896133218549796),(1069,1081430),(1072,115457138711701986000461855),(1076,1031448023216472260),(1078,12953551008),(1080,140204511314015),(1082,17046732926),(1089,16980385985),(1097,138551351058559),(1104,140203236565190),(1123,17114325164),(1127,116561655111769),(1129,123158187941952),(1131,15034122329),(1134,115457138711705835902058558),(1137,140200686117036),(1139,4686036001856561020990),(1140,3416421),(1141,103669226351082535891025928),(1142,3416445),(1144,21270183535851542844599138460688384032),(1150,3383679),(1151,2596462903820604222816333502840863),(1152,7969952822025367494789),(1153,9261238419633185661061),(1156,977380080823631924),(1157,14130782486092791480408),(1162,274854729019115366590001463342),(1165,2596440612436604691930289309106208),(1167,1148557007965921461),(1169,3468379745758919294996),(1172,119303454752840),(1173,119303454769224),(1176,4722929489454224302153),(1178,3416405),(1180,977386677893398592),(1181,73753182891143743537709225),(1183,1044962122311188649),(1187,119303454654494),(1189,990910679573217461),(1192,106113676853276),(1193,81919253839900),(1196,106115489931424),(1198,130857722839121),(1199,900801844728102964),(1200,139103590645948),(1201,139104663273524),(1211,134153036538004),(1217,3514709),(1218,1013408883009912884),(1219,810736450055700532),(1220,954851638131720256),(1221,88517129191488),(1222,88521222914112),(1224,3449209),(1227,1071984268623323333),(1232,106115624149152),(1236,1540284405183602758),(1237,1044941227764793480),(1238,905329639316308104),(1239,139101174366365),(1240,4686036001856426803260),(1243,972865490979455109),(1244,1135011022027219100),(1251,139100905971886),(1253,21270183535851542438757256940415844384),(1254,21270183535851542438748247541600976928),(1255,7859218307238809895077),(1264,79171347292193),(1266,130857454665901),(1267,2596462895357238023783994054197280),(1268,9298230997419579539660),(1269,140204578291884),(1271,123160269398222),(1272,134153036538020),(1273,140204712902849),(1274,1040433780048076967),(1277,8560104494653659848837),(1279,7084401004151520624668),(1280,1148548759816749222),(1281,1098981675319574661),(1283,3481929),(1285,1134988478280138804),(1288,8560320698775009263749),(1292,1040437078246555688),(1293,139101174472878),(1297,53199193175658590463164552),(1299,7084252354570109820981),(1300,124523196739434889154707524),(1301,106115557138606),(1303,623995531359238162279860240532),(1304,1843368),(1305,14228717657),(1308,8154032906458754646076),(1309,130857454641328),(1310,13825794191),(1312,34439353320007497334100019086650666873569285840966),(1313,8486403092793753395252),(1314,931007078510601043432270659649),(1317,140203706007731),(1320,1044962122512515238),(1321,16443228326),(1324,9408852893623519715476),(1327,869298644079460476),(1328,140203236565158),(1329,140200686035104),(1332,108203214755541698256355366),(1333,8560302678878136598664),(1335,1013406682913554568),(1336,139102516682933),(1337,9002983985007522218117),(1342,126455716839591),(1343,1035932379846680744),(1344,972888031169323141),(1345,140204511576257),(1346,140203236270257),(1353,127006345150639),(1357,140200685994144),(1359,140200686010534),(1364,954832946366963796),(1367,16913170549),(1369,972894631594852533),(1370,140204176163009),(1372,8560325196876273451144),(1374,140204511650014),(1375,15200693642367945474136),(1377,812120101089506725772176728081),(1379,886400735498763035596462563366),(1380,115457138711704184554004511),(1381,12953493664),(1382,1148555356685090984),(1384,140204176163038),(1385,314474553190408551085539557407),(1388,940873120095352198416231268381),(1393,21270224100671354205007912149505785888),(1394,1148555356685090991),(1397,115457138711705833821421599),(1398,125355601207437),(1401,1044953874295750788),(1403,1098977826223325317),(1404,1139510222869659781),(1405,1144039663100477545),(1406,1026937276695650388),(1407,139654889218113),(1408,188022797295701),(1409,810733703222796349),(1410,1148541614803321039),(1412,1026930678283706420),(1413,140203236540585),(1418,564567155771003225575670390932),(1422,21270224108098994440720193798900531232),(1424,174245675710953281637096638110207630901268),(1430,1013431976714739913),(1433,114852675792886372512571451),(1434,114852675792886372512522269),(1441,12618577314011329257554),(1443,1148555359436914878),(1444,106389051217826615373864992),(1445,869298644079050780),(1446,139101174407316),(1447,1148545463832150192),(1449,139101174407332),(1450,959377232287137928),(1451,140200686092464),(1455,140203236507838),(1456,134702322122836),(1457,8560194582591139094664),(1458,1613989),(1460,2596440618179371292501449307193376),(1462,1148545463832068262),(1463,8227819882753592852542),(1464,138551351058529),(1466,5111771402567281864138860839272596),(1467,871548476862227118710610714641),(1468,140204712566957),(1469,269902968788186869195566759980),(1472,127558852821167),(1473,140202632290485),(1474,119860593524822),(1476,140204712902837),(1477,140203706032305),(1478,117110941851805),(1480,12618036865563303231561),(1481,106115624304815),(1484,1098977826827509893),(1486,2576175539736011340464119670374431),(1489,12953534641),(1491,7822068058931142991945),(1492,1148557006153965749),(1494,140203706007675),(1499,21270000932261458332952081026183856148),(1502,115457138711705835902189662),(1503,127006345150633),(1505,1013427027099943048),(1509,1148544913740734662),(1511,38388006927210597151375389),(1512,626471413061271037147977580700),(1513,1008923427472842921),(1514,604182749218571719067553030340),(1515,14966915271),(1516,3088737),(1517,17046446175),(1519,16980025501),(1520,15436865735),(1522,1589822351414583366),(1525,972888032578633861),(1527,5111662443287879423583383047340064),(1528,972870438983278725),(1530,108314513285268),(1531,106390158035979087915786269),(1533,2596440612436530886939045869641757),(1536,85771571437601),(1542,140202833731774),(1545,77077544414117043620905126),(1549,140204712976574),(1550,8449581680390569533588),(1551,4320673239638349344198295624155224),(1554,13422567513),(1564,940873120095352198416701071405),(1566,1139516820744904864),(1567,108205022599511867673821254),(1568,1031445275242733749),(1570,9408852908469007302810),(1571,140201759989950),(1572,1031430430090764457),(1573,959382182841196677),(1578,1022438075987951764),(1580,1049465172316979241),(1581,140200685936800),(1587,1860039978726907974),(1593,9298059812248247607377),(1596,1008926177124515936),(1601,17047535735),(1609,120960574890117),(1610,8117526774614708363397),(1620,118761551528117),(1625,38388006927205649281957919),(1628,1035932379846656168),(1631,1013427027099844741),(1633,972894628238917765),(1636,8781695141208057823432),(1638,1044934630695026821)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4e462489f5025d 0x189204ac4bb03f6 0x3945de41fb8bf6 0x24e463809281cb) (w 0xba645c850b1035 0x213a193c99713d1 0x16840c1452d95fe 0x13d20abc93f02ae)) (q (w 0x60e2d389eb038a 0x7163d885050f75 0x14be442850d1035 0x200a298c1411049) (w 0x14c6298850d0282 0x14ce44785071019 0x210229ac03b1119 0xf5229fc83f000e))) (q (q (w 0x12542ac81c306fa 0x150632588e70612 0x86a2a4c295070d 0xdc447454f8136) (w 0xdec18445518076 0x315426d430986fa 0xdee2e7813b05da 0xdf6026809f16a9)) (q (w 0xe040d3823507a9 0x23c45ce8ae30386 0x17ac23b85dd06da 0x1c45142358866) (w 0xb4a2adc409112a 0x115c05141198232 0x3124349817485a7 0x92422c45638272)))) (q (q (q (w 0xb2c0ab424989fa 0x1f0441a8ccd012e 0x56438d8bf7045a 0x427e83f3088a) (w 0x123c00388af0c8a 0x18c3934157919a 0x55c22c822d106a 0x1ac12441578002)) (q (w 0x1eb407c8835176e 0xcc3e087e1086a 0xf1420988348067 0x206c17485071182) (w 0xf1c0ab884d0066 0x13f42dd83f30776 0x233432284770002 0x2ae2019c007115e))) (q (q (w 0x9c19f81c9015a 0x13f40a68727004a 0x9040e440258002 0x1c9a013c4fd067e) (w 0x282a013c0270266 0x22446084ff045a 0x427e884d004e 0x5f2012c0250066)) (q (w 0x1c9c0fa806b8276 0x9c0448459029a 0xcc000802509fa 0x1c4247884c804b) (w 0x9440d85071182 0x9600084fd0066 0x2d84013caf70e4d 0x2d844bb4033804a))))) (q (q (q (q (w 0x2404393414d804a 0xc3a0abc025112a 0xcd419e82418a2a 0x97c1ee834506d2) (w 0x55c2d88221139e 0x2c4057814d04ce 0x9444a8b610066 0x128424b414d8236)) (q (w 0x1884503871b1586 0x10a424841578e12 0xee4559894b05a2 0x14bc639815707d6) (w 0x17641fd814d110a 0x22bc3cf87e108f2 0x3cc08d80b1022e 0xcc40d8025112a))) (q (q (w 0x80c5398726829b 0x55e0a6802516c2 0x74e0f881d30575 0x11e417e88eb1351) (w 0x17454987e11182 0x1e7c639803d07fa 0x297c12d802103a6 0x80c10b821f0442)) (q (w 0x53440d802516c2 0x2cc44280330a5e 0x1c9c0ab855b115e 0x102c5f587268043) (w 0x9444a814d0042 0x2134019848e8043 0xf60d783348067 0x27c1eb801d0e15)))) (q (q (q (w 0x27c013848e829b 0x319a013c84d0ba6 0x9a0abc2fd08ee 0x9e2e982030c3e) (w 0x228c01380210065 0x944514021813e 0x860108027912a 0x4fc41481411139)) (q (w 0xce0af822f0a0e 0x2dda0e9c1591355 0x227443c85ff17b2 0x13720f8c5170a42) (w 0x10a421c8c9312a6 0x9260698835104e 0x97e41280470ea5 0x200c1538a310991))) (q (q (w 0x126407c803085d3 0x14ec265816e878b 0xc21ebc8ed11d2 0x105c24c89b10192) (w 0x1d8c39089910856 0xeaa064c47707f6 0xc4413243ab88ee 0x64c3ac441789c2)) (q (w 0x89c41b41938bfe 0x261c31f845d071e 0x20d42db8a450bce 0xe3a222c82b0812) (w 0x28c2113c45d044e 0x12462bb838f8a2e 0x153430588c71759 0x20bc2af84910a6e)))))) (q (q (q (q (q (w 0x11143ad88ed1262 0xc5c252846f07fa 0x209c2ec8489090e 0x2c0c2db8829000e) (w 0x34c41a81110c9a 0x28c2248c9871056 0x209c41282e106c2 0xc44197849086c3)) (q (w 0x20a418b800706c2 0xc5e41584870912 0x18ec0eb89e5038d 0xffa0e3c55f03f6) (w 0x20a212fc82704be 0x11a420b825f000e 0x71c132c82f04ca 0x17a430641c789fa))) (q (q (w 0x18d44768b030c9a 0x1d6c08889870852 0x11141138b050aca 0x20ac41a85b709f2) (w 0xbae17583dc865f 0x2b8a1b0c4251971 0xffe14480ff08f6 0x105e1a2834f08cd)) (q (w 0x111623c8be504f5 0x11dc15184e306d9 0x4cc15f42a38bbe 0xc8c00a860c857f) (w 0xdb631f85eb0b6e 0x12460af826d09e1 0x10cc07e823513cd 0x19143c587c90776)))) (q (q (q (w 0x8d641481fd106e 0x7e4026806d00f1 0x2e0411a83b3022e 0x209c24684e1032a) (w 0x12ec118881f03be 0x34c41a84910a22 0x13429884f0809b 0xf52026c15f0922)) (q (w 0x196c4d487e50606 0xf0431088fd0d4e 0xdbc3ac828b051a 0x20b413682a711ce) (w 0x57c2ea88211062 0x16dc23b81fd0c8a 0xf8c21483c480db 0xdbc3b183b90e42))) (q (q (w 0x19142ea88310bce 0x1e62db847703fa 0x14c4075803f0879 0x173c176807909fa) (w 0x27406988351052 0x1d6c2cb885280f3 0xa9c1b7853b0252 0x1e4416826d00da)) (q (w 0xa7c3a980130f92 0x19140af85d509c2 0x1234414847703fa 0x34c41a85b7106e) (w 0xe5a026c44b009a 0x191423b87410502 0x1d6431088fd1052 0x5642ea85b70bce))))) (q (q (q (q (w 0x20dc322804d1006 0x34c41a406d83fa 0x1aea036c06d00f3 0x1a2c47488ed0336) (w 0x2c0c3c0877b04e2 0x44436a82890f52 0x12143c5881f01e6 0x20b408c8bc3016e)) (q (w 0x1141de809d0f92 0x20d431f87530026 0x13e441480d309e2 0x2084418806d1056) (w 0x13440188370baa 0xffc484824880db 0xa24415846d03fa 0x18fc40f85090416))) (q (q (w 0x74c4168b090bd6 0x11409d87c9106a 0x17543a9882901a6 0x1b427e833f106e) (w 0x5d2026c04d1006 0x1b60ac81ef0a2e 0x1b603681330ea5 0x304c2b58bd70c79)) (q (w 0x16ac2d78207032e 0x13403688c7177e 0xafc3a9406d82b2 0x13403685190112) (w 0x226247806d82b2 0x8ec260841d0f51 0x20d441485d9009a 0x1454412881f01a6)))) (q (q (q (w 0x22440f80711716 0x200c026850b0abe 0x1c4225408980da 0x1b4401804d0a22) (w 0x135a075c089105a 0xe2c4f585470af6 0x2284194815b0726 0x13425d8a610a1e)) (q (w 0x3ac29884f10b9e 0x157c044882d00da 0x123c40f4089809a 0x1340368089052a) (w 0x1b63268078809b 0x22a044c39d0939 0x941dd882b0866 0x20a4069800707ee))) (q (q (w 0x1b4026882f0bae 0xcc417440eb8f92 0xec460e82e7105a 0x1df43b48991104a) (w 0x1f2404e86d5090a 0x20bc2eb84090ea6 0x16dc414806d009a 0x3ac41380d3106a)) (q (w 0x28c21483fe8233 0x1ea441289090f92 0x11dc22487690ea6 0x17ac08c882b03fa) (w 0x20a406988350b6e 0x1b4026882f0bae 0x1112051c0eb104e 0x10a401f833505f2))))))) (q (q (q (q (q (q (w 0x24241738c93008e 0x1f2423c8769104a 0x1b4026882f0ea6 0x20d42db882903fa) (w 0x20ac075882701a6 0x258c22a81868233 0xb4406c83dc8253 0xe6c0eb831d188a)) (q (w 0x2cb425586e1104a 0x2914227818d0ec6 0x71c19782270d2a 0x123c204882902ca) (w 0x124c026882f0bae 0x11bc09488350b6e 0x209c05188370232 0xd7c17740d981d6))) (q (q (w 0x209c12f8b2d089e 0x20a41fe815b904a 0x209c237812901b2 0x464051883701d6) (w 0x124c18b822681b3 0x1da40ad41298812 0x20dc036882f0252 0x20a42db80d90146)) (q (w 0x46402680d3106a 0xcd2051c0eb104e 0xfe64982e7007e 0x64a06cc045091d) (w 0x20da094c5d707fa 0x2c0c5f08ad302b6 0x324c169803f0852 0x1f2406c8129104a)))) (q (q (q (w 0x13441784090ea6 0x16dc41483b900da 0x209c05180d3106a 0x182201fc11901d6) (w 0x1b621b849506ba 0x209c1f287691049 0x13441784290866 0x28e06988350b6e)) (q (w 0x207c05184b30931 0x28e23c81fd007e 0x1440be813b0ea5 0x200c0fa846909fa) (w 0x207c026882f0a0e 0x17fc2f38825007e 0x16dc051871f1322 0x20bc2eb80d3106a))) (q (q (w 0x28e41481fd009a 0x1f22035c04900d5 0x13413240a38146 0xf5c145832c81a7) (w 0x23a416a88fd15d6 0x12dc18f81c10eb6 0x17fc3ac873502c6 0x3662db83fd0bae)) (q (w 0x20dc075c2951401 0x58c2aa814b01b2 0x12dc3ac8735063e 0x290c41683fd0bfe) (w 0x20c4290851d104a 0x13441785d71042 0x34c44188350b6e 0x207c051882b0f92))))) (q (q (q (q (w 0x164c5a140d9807e 0x14dc0dc860b0c62 0x91c47686210b02 0x2d5c3ad875903ae) (w 0x45441b85e701da 0x175c0fa80d9019a 0x20d42db804d105e 0x13c401f881f1106)) (q (w 0x28c4051882b01a6 0x13641480a31056 0x28c2051c03f1309 0x20dc05180cd98b6) (w 0x207c44188350c7e 0x1e201fc04d007e 0x13401f882b0c96 0x72c1b38462807f))) (q (q (w 0x1f52026c1f509a6 0x1004390849901f2 0x1e644c87b5086a 0x30f4051c1e908bd) (w 0x46c2e6826b0a4a 0x9ac2e680a281a7 0x15c59040a383ea 0x2f6c45280f30502)) (q (w 0x2ea40698899057a 0x100413580a3056a 0x222202bc0d31132 0x1fd202bc05714e2) (w 0x35c44d40d992c2 0x161457185b9184a 0x3cc14080570b06 0x226415e8bdb114a)))) (q (q (q (w 0x28c15a8ba901a6 0x191413580d90852 0x2ea40698899114a 0x15e13580a3056a) (w 0x1444d681cd02fd 0xe3459088790106 0x10d42e286450802 0x2f4c08488891136)) (q (w 0x3cc4528bdb00ae 0xaf43da82811752 0x28c44c89af056a 0x15e2e6826b01a6) (w 0x34e4528bdb1639 0x238c09880a90435 0x10041f7864b01a6 0x262c21c80f30502))) (q (q (w 0x1ed402b8021053e 0x46c5e98889021e 0xb62069c38712b2 0x7c403c85790ee6) (w 0x2294047856708de 0x192c44488d7173a 0x1f545e987970872 0x46c08b898b055a)) (q (w 0x91c0fa829f01e6 0x16dc1f782690f6a 0x15c01080d31456 0x7d435e866680f3) (w 0x30c5e1408f84ce 0x54c444809f17a6 0x21e4047851d1136 0x22940ea852b0c7e)))))) (q (q (q (q (q (w 0x1e453182bb0176 0x9a451587b507de 0x7d402b802101a6 0x235c01989b080f3) (w 0x23e031885a8067 0x220c05dc0811081 0x34e531803e8187 0x2102084c9a11461)) (q (w 0x30c451864d019a 0xaec15b8a7e8187 0x456515803e819b 0x192c42087031145) (w 0x30e06188990ca2 0x210444c88831145 0x191c322863f0233 0x104a061c0c3114a))) (q (q (w 0x229448f803f0d32 0x54e44188990c8a 0x54c06789ef13e5 0x220c44c8645114a) (w 0x192c14f898a819f 0x30e06180cf1146 0x9ac01f41538176 0x121c2448b8482b7)) (q (w 0x111c1d48b8482cb 0x5fe22e84ad0962 0x61e3d984331695 0x10e40c9c4351129) (w 0xdc29a4187830e 0x66e11f8196832b 0x179a0dcc03710f1 0x21120e0c5d907fa)))) (q (q (q (w 0xbaa0e3c03f0282 0x2cc0a641cb88a6 0x80c005414d8ba6 0x19ac2c989cc83ab) (w 0x1c7449a85c104aa 0xaf20ebc433093e 0x520efc26b0146 0x2b2c01f40158756)) (q (w 0x7f621983ce83e3 0xb62c0802d0af1 0x61c23e85891235 0x9c320824704d2) (w 0x1004157418788ee 0x89e2ce85628417 0x154a11ac4bd04f1 0x175c44e423f86e6))) (q (q (w 0x7cc10c42498bb2 0x2294003889683e7 0x1ed400387b284bf 0x2e1400382f484cb) (w 0x2e8c2a683a484db 0xd14147805d0526 0x2274003888e84e3 0x2e4034879284f3)) (q (w 0x1e0421484410d16 0x121431f88dd11fe 0xa540cc87d1110e 0x2204428828100ba) (w 0x176444188850b6e 0x1ec424983c71252 0x4244368247002e 0x2e603788790236))))) (q (q (q (q (w 0x2e443b800710f1 0xe1c11a406f80de 0x3e4325891a8213 0xec01283bb08f2) (w 0x100443c87d10bb2 0x104c2984235886a 0x95413a428b8792 0x8d611a87b0851b)) (q (w 0x413b8bf10e1d 0x43c1e38879081e 0x15040748340855f 0x239c2f9849900da) (w 0x1d6447e85eb08f6 0xc8c0d387630e42 0x16ec2f3875b11da 0x3a621984010baa))) (q (q (w 0x69e43d82af0469 0x69a11ac00110f1 0xa2e03782350516 0xa2c048c09103a5) (w 0x1bc0d3823509fa 0x24628b8090834f 0x1c211ac413007d 0x2b2c11a423b8476)) (q (w 0x30943d240918122 0x1ec43e881b9110a 0x30941604235821e 0x1c4442846f09fa) (w 0x221c14a8c1b16be 0x1e4c08787b1046a 0xab45494235822e 0xa2e101841b1456)))) (q (q (q (w 0x2441458235007d 0x69c43b806f10f6 0x309423c819e8123 0x192c43f85d710f2) (w 0x21ec0dc88850872 0x67e08787b10fa2 0x1c3c03185230ccd 0xab4158820306c2)) (q (w 0x174c538841b042e 0xfc4af820317a6 0x2f3a0cfc877033e 0x9dc44387b1048e) (w 0x298c5c6841b184a 0x21ec01f820317a6 0x6e6383888510ee 0xfa41f583c104f9))) (q (q (w 0x1c3c009887917b6 0x104c0dc42359102 0x1bc0d38091033e 0x10ac31082348373) (w 0x179c4d88759086e 0x221c32585b70bae 0xdec3874235848e 0x10a421c87b10132)) (q (w 0x1f9427189a88517 0x18343b5862111fa 0x8d427e821d0516 0x91c43c8c2508ee) (w 0x192c2db887f0566 0x316c44385eb03ea 0x4ba11ac707110a 0x13f410e81350452)))))))) (q (q (q (q (q (q (q (w 0x1df44c88c250bce 0x1743e8847b0c5a 0x221c2f582350502 0x16dc32581b918b6) (w 0x175c0cf8707110a 0x69c43b809110fe 0xfa048c06f10f6 0x9ac06c412f971a)) (q (w 0x89c02a40d9824a 0xf7c09682cc833f 0x16ec10541a78ba6 0x1c8403685408373) (w 0x1d8c06488ed11fa 0x95c125875b0eb2 0x17541fd89b10bce 0x10e42f585b70c8a))) (q (q (w 0x142c07c87b88193 0x8344d8420b87a2 0x2c4579420d91ce 0x8a451581370566) (w 0x14ac028815502fa 0x2fea113c1f50a42 0x4421982358776 0x92e42d87110f9e)) (q (w 0x22344068991054d 0x246c24c83bb0e3e 0x10cc21c87b284af 0x4fc07488888517) (w 0xa2c4e582570faa 0x106c4bb88d70ba2 0x16dc32285d50406 0x95e3118bdb0bd6)))) (q (q (q (w 0xf0c156c1af0af9 0xcc21d8c4b047e 0x1ed442d808f0872 0x10a421d4033901e) (w 0x17541fd847d030e 0xca0c3c2470b6e 0xac45158203084a 0x95c1238267030e)) (q (w 0xce079810f0152 0x3e45f583f11395 0x1f543da885b0872 0x282157c269048e) (w 0x92c4d880630416 0x61c600837d0516 0x91c13482af07f6 0x17ac2db86450baa))) (q (q (w 0x30020c3c62317b6 0x17412b82b303f2 0x92c04d854f027a 0x106c46b86450baa) (w 0x5446e413d8406 0x23b43bf83230c1a 0x17544d487050e5a 0x562f585b70c8a)) (q (w 0x5409f889f0061 0x11c28a833705f2 0x2f40a2815d075a 0x107c0c6819108ce) (w 0x10a457680df08c2 0x25c35c8bf50436 0x235c09e80c706f2 0x89c01981870836))))) (q (q (q (q (w 0x1401085b717b6 0x244037829f0c8a 0x56311803f0406 0xc644584af0001) (w 0xf0c11f84250559 0x2fac5cc82b11456 0x174c20d843b1896 0xfb4000888b1252)) (q (w 0x89c44c874b00c6 0x24403780150406 0x2a1453e4015807e 0x222a019c2b5070e) (w 0x2c45ba88990002 0x10542d484230152 0x159c41d8acd156a 0xcc1348a2b00a6))) (q (q (w 0xa545318b83153e 0x272a023c2031162 0x192c5ba88d70516 0x8405480b10b6e) (w 0x16a42f4842301e6 0x2e0c5668ab508de 0x9a4123820314c6 0x7440aa826700ba)) (q (w 0x14f40c4413d9456 0xe042ae87470d5e 0x16442f684e709d2 0x1cd40f1860d166a) (w 0x10e43ad875911da 0x320c2db864b0bce 0x23341f387c31186 0x4f446488730862)))) (q (q (q (w 0x1740dd8a9302aa 0x11c101814b1456 0x2f41338269048e 0x1142023c20304ce) (w 0x27c209ec151098e 0x54644b81210ba6 0x13f4232819f0861 0x3bc0a0845082bb)) (q (w 0x229209ec13d02ba 0x11c0a8813d0002 0xcc54f413d80de 0x11c09e82950067) (w 0xfc101806f002a 0x86428a8270802b 0x2f42023c295075a 0x5142a5804714e2))) (q (q (w 0x280c06b82b501b6 0x2d340ef80a301b2 0x1734092826b16a6 0x1bc01f8203002a) (w 0x6406740158122 0x28e2098014808f 0x1484016805103a5 0x1745d1854b0146)) (q (w 0xb6149828f0122 0x2262067c5511139 0xe1c20940d986b2 0x226a016c02d002a) (w 0x55429540db832a 0x2440168a1b0146 0x24621b829c805b 0x2a4a051c29b1525)))))) (q (q (q (q (q (w 0x118406f41258526 0xeec1f981fc827b 0x54601d80250b82 0xb320aec4710969) (w 0x4b43854187801e 0x21020c8c371014e 0x3920e9c83f0076 0x3962ed862111fa)) (q (w 0xfa0fcc2e71571 0xb5405541fd84d2 0x866654803e8417 0xfa113c391007d) (w 0x3a44d8423f9406 0x3a620086450866 0x2d620582e50169 0x222125c51509d9))) (q (q (w 0x25c01f408988ea 0x102404e81ca812f 0x194c12882368397 0x9cc01f425786a2) (w 0x4c6098803e84d3 0xfa110c221007d 0x96c01f421f843e 0x99e133803e84b7)) (q (w 0xfa04fc09f007d 0x26c01f421b8436 0x29e053803e8137 0xfa135c5cd007d) (w 0x174401f42718ba6 0x4de09b803e84e7 0x9fa101c203007d 0x98c01f427f8412)))) (q (q (q (w 0x4e609c803e84c7 0x51a147c903007d 0x8240a441478412 0xa4e4f8803e8293) (w 0xfa14ec9ff007d 0x2acc01f426184c2 0x85e10b803e855b 0xfa157ca2f007d)) (q (w 0x29cc01f42b7938e 0xb0610489b8857f 0xfa169caf9007d 0x2e2401f42d996c2) (w 0xbae5bc803e85d3 0xfa17ac977007d 0x2c5401f43038fce 0xc76620803e862f))) (q (q (w 0xfa18fc3d9007d 0x307c01f432d93f6 0x2e005803e865f 0xfa198cc4b007d) (w 0x2f4c01f43358f9a 0xd0624d803e867f 0xfa1a2c3cd007d 0x325401f43518cee)) (q (w 0xd762c5803e86b3 0xfa031c063007d 0x2f7c01f435f86fe 0xd9e52c803e86c3) (w 0xfa1b8c6b9007d 0x15401f405380a6 0xdce337803e80ab 0xe820a7c14f007d))))) (q (q (q (q (w 0x106c01f43798412 0x196032803e86f7 0xfa077c0ef007d 0x19c01f4035806a) (w 0xc16182803e80cf 0xfa1bec399007d 0x25401f41418282 0x86010803e812b)) (q (w 0xfa1bfc54f007d 0x23c01f438195ee 0x7560ea803e811f 0xfa0cfc19f007d) (w 0x15c01f41df83be 0x1e603c803e80af 0xfa0a6c14d007d 0x64401f41a7834e))) (q (q (w 0x2d610480b4807f 0x646444840300dd 0x9d20f8c11b03e1 0x994123843f011a) (w 0x2224061801710da 0x46c44180270322 0x644284806e8323 0x2684026805c8323)) (q (w 0xa32026ca3100fa 0x1474026407d887e 0x28c408d81911136 0x2dbc452404d83e2) (w 0xaec62d817f0502 0x28c40fa811b0812 0x64644188a3009a 0x227440780091135)))) (q (q (q (w 0xc44282850d0a12 0x18341b280688413 0x1a2c476879702de 0x6dc3c0877b064a) (w 0xa0402e88dd0332 0x227c06189a10faa 0x5c3da85b710b2 0x434436824708de)) (q (w 0x5fc0b288a50bd6 0x228c026811b08ba 0x6441f88a311106 0x5e02680b90412) (w 0x242c5de40699132 0x1f4a05cc63f0baa 0x3ba061c0370076 0x102400f40ef86e6))) (q (q (w 0x5962dc8500803f 0x540bfc231107d 0x1ecc28385d70402 0x9d608b80d28323) (w 0x8da012c03b0049 0x2b62146c453088e 0xc52192c5c104aa 0xd9605b83158096)) (q (w 0x85418d83191245 0x192c00083f50776 0x1e2210ac0250866 0x246c07e875517e2) (w 0x3f623c810f06ca 0x7143d380090f71 0x17641fa82348633 0x8d601284330c96))))))) (q (q (q (q (q (q (w 0x103c2ec80fd0631 0x10cc10a8083046a 0x941dd864b08f2 0xf1c00385bb07ea) (w 0x4284850d0622 0x229c00488a881fb 0x1c18880fd1022 0x428285090a1a)) (q (w 0x39e09e80e68013 0x226207ec04d11ad 0x4f61e38433009a 0x43c4c582010f69) (w 0x91c5f742159082 0x1454079810f056a 0x2a1460d846f09fa 0x1a45af80710476))) (q (q (w 0x8bc4074235852a 0x324c42d423b8a42 0x11bc3ff80fd13de 0x48c451824700d2) (w 0x7cc5c240fd8ff6 0x3f454186950bf6 0x21e400a823b0ff6 0x48c45182150872)) (q (w 0x92400b80690562 0x43c3da80f3046a 0x5e42081170f2e 0x21e444d806b10b5) (w 0x141c10484ff101e 0x2274158801709fa 0x210414a82350212 0x5c62d80cc802f)))) (q (q (q (w 0x5e4208295046a 0x2022035c0990585 0x2d2066c34b0816 0xe9c0c340b58a36) (w 0xf0c06680fd86d2 0xe2c0c340b5816a 0x147c49d833906d6 0x16b420582e50b9e)) (q (w 0x2d4066834b0786 0x2d407e831c816b 0xcca05ac3c3019a 0x8b442040cd8596) (w 0x11ac028837881fb 0xb2c1a982cf0672 0x146c06683690762 0xab4035826f0426))) (q (q (w 0xb942e7840b016a 0x2d6449852c80d7 0x336457863f1161 0x334322864b1199) (w 0x48e1e18186819b 0xbd20c3c8c70c6d 0x238c31b41f3848e 0x32623b80c88413)) (q (w 0x84e1e9806b04ed 0x1ea10ac47b10c1 0x56c10f407b8b82 0x4dc10d423584d6) (w 0x27c09684dc8477 0xe8c115426f83aa 0x155c240838284ef 0xac647e86210612))))) (q (q (q (q (w 0x282161c3fd02c9 0x64c3e0405580aa 0xec45241938516 0x40c26242e5912e) (w 0x40e08181d68633 0x75e3ca803b0f2d 0x5218dc0171149 0x4fa18ec841080a)) (q (w 0x5203cc08f00f2 0x4fe047889b06be 0x1e418e81f31361 0x4fc444809f04e2) (w 0x1e614f831b0baa 0x10a421c83710f69 0x4fc444833f011e 0x124c14f831b0baa))) (q (q (w 0x15c451407980f2 0x28202bc06900f2 0x254379407982fa 0x143428487290142) (w 0x282047c4fd0a0a 0x4e4050409583ea 0x4fe08780d28273 0x2da20f9c50d0029)) (q (w 0x192c0798117174e 0x63c3ca41f58b6e 0x14045b4875b073e 0x23c074418f8a12) (w 0x21d4388870f0f9e 0xfec23b88e6863b 0x167c2d5821e8667 0x3cc0c780148697)))) (q (q (q (w 0x176409380d304ea 0x520c7c64b00ae 0x63c44687d90012 0x2601080570326) (w 0x222c000854907d9 0x4fc02b88d70012 0x8d41bd821b06ce 0x80c10f82730b6a)) (q (w 0x222c23c87d28013 0x63e18e874a827f 0x2400280b30432 0x86c00e81df0042) (w 0x103c13882f4803b 0xb1200ec01d016e 0x1e544c4813f0322 0x179c00087590242))) (q (q (w 0x4c11d80a10792 0x9cc0668015031e 0xdec10f80210b6a 0x1414f8203046a) (w 0x7408b810f0436 0x15c08580090bb2 0x17ac3208ae28013 0x241888014803b)) (q (w 0x34c44b400983e2 0x64646b87fe831f 0x1f5c3db80f50f31 0xc2452040f59802) (w 0x1d6447e83fd0902 0x10540cf84ae83bf 0x454092800109fa 0x80c00480571116)))))) (q (q (q (q (q (w 0x14e0298008833f 0x544d881f5031d 0x91c08a81250a66 0xfec02985d90406) (w 0x56c010828b00ae 0x20c7c00903fa 0x14c050818f03e6 0x2b92029c057033e)) (q (w 0x26c430681210bd2 0x179c3ad88ed0406 0x176432585b707f6 0x14e419788b0831f) (w 0x1740ad8021153e 0x49419f821304ce 0x80c0048053022a 0x67e02b801507fa))) (q (q (w 0xa40cf81d10ccd 0x754133835d0a46 0x96c5d1833f02b6 0x14c08a81250622) (w 0x1cc00a82030012 0x34c05881a680e7 0x1d643dd81570242 0x63c0e084290872)) (q (w 0x84c00a80730c96 0x7f412380570b6e 0xcfc1e3815b0042 0x494133805d03aa) (w 0x80c0048053022a 0x141c000400983e2 0x1ce122800080a7 0x54004809b011d)))) (q (q (q (w 0x2418f80570002 0x15e1aa87ba8013 0x1e1200fc099003d 0x5e4050408f96ee) (w 0x8bc4d080a081a7 0x4520bcc00902b7 0x16ac20982b5024a 0x31e2092ca850c6e)) (q (w 0x2a1451d8b4f188e 0x157c14a86370bf6 0x157c14a8124831f 0x9da092c18f0a2e) (w 0x8fc00d82b702aa 0x4dc101826b05a6 0x8ac0aa82608037 0x10403a418f8406))) (q (q (w 0x8ac0e787cf00b2 0x984463818f14fe 0x1f5203ac20304d2 0x1f4c186819f8002) (w 0x1d410f837b04e6 0x1e8c04b87870406 0x3cc08280ff020e 0x69e176879080eb)) (q (w 0x634134805b01cd 0x1ecc00087b480b7 0x3dc0cf87d281cf 0x2c0a784fd01ce) (w 0x62c0f6813102fa 0x352005c04b0406 0x1f644a387d3087e 0x18c1a083510042))))) (q (q (q (q (w 0x1f6c3ea87cf0036 0x6e03a80f301ee 0x3563d180670f9d 0x19e03382650f6d) (w 0xd340fb8a3d14dd 0x19a025c04b0e96 0x6c025806786a2 0x80c00588c70456)) (q (w 0x99407a400b80ea 0xdfc0018229031e 0x80c09b8351008a 0x1d5407d87ce8007) (w 0x3dc3c340038006 0xe00580030202 0x2e3ea80070fa5 0x102428180010fa5))) (q (q (w 0x1f3c03183410fb2 0x1f5c3ed87870faa 0x1d4079810101ee 0x1f5a00dc0030142) (w 0xe24388404b9462 0x1e52073c0110592 0x2dc0738341029a 0xd0442d40f592a6)) (q (w 0x3d607a80070f2e 0x32e20bec0031461 0x231c53f822b1446 0x25c02c805b0082) (w 0x5f43db87990e96 0x6c02580fb0406 0xe07980750006 0x61a00dc46f05b5)))) (q (q (q (w 0x37c1a580c5031a 0x28c0a7826115da 0x7ec0a08203012e 0x12e00180f30abe) (w 0x1684165832d0701 0x56458586610a2e 0x3d2025c0030096 0x3dc07d82650812)) (q (w 0xd0202dc04b01e6 0x1c3c387d30812 0x1e8c3ea87cf0202 0x12e025805b01e6) (w 0x37c5a3829908c1 0xc5c20b8aed13de 0x984181814f0696 0xd8404b80a301de))) (q (q (w 0xc0a080f30406 0x3fc3d140038096 0x3dc3db405b820a 0xc025805b0fae) (w 0x4407b87ce8007 0x3dc005404b8136 0x1e1a02dc40904ca 0x1e8c3e781010082)) (q (w 0x44020878480eb 0x2dc03a80f701f6 0x12e02d804b01e6 0x16e3cb80070f29) (w 0x39a03ac25100f5 0x18c040807b800e 0x1ee03d885a818b 0x53402d80fb0015))))))))) (q (q (q (q (q (q (q (q (w 0x12c063807b0082 0x2bf424284e48017 0x1da020c0070fa6 0x16411e83b5069e) (w 0x3ec1a2805b0852 0x1f5444d88891256 0x2bfc03d825f0082 0x842498003021a)) (q (w 0xfc406380c506c2 0x2c05b840d0812 0x2e025809701e6 0x1063a580ff0f9d) (w 0x82025c9e10445 0x121414483ed11ce 0x22c444c806701b2 0x18c00180f701fe))) (q (q (w 0x104025834107e2 0xcba02cc0f30016 0x1f4c1dc81d516ca 0x841e8800106de) (w 0x2f6c06185b901aa 0x1f543ec8649020a 0xfc402c87e30fae 0x104031804b0682)) (q (w 0x2c00180f30406 0x1c9c01b885a8007 0xd341a38353034a 0x1484050400b8e4e) (w 0x12e11687188083 0x2202cc75f0049 0x9c401f405b8d1a 0x19e14b8b92807f)))) (q (q (q (w 0x9203bc5d90585 0x1ac032407b82da 0x30e08981e680cb 0x93a062c5c90285) (w 0x80c05e40d58b7e 0x37e2ee83aa817b 0x2e2044c3f90111 0x11b401240b98b6e)) (q (w 0x3be32483fe81cf 0x245207ac5b907ad 0x149c5bd40f78a52 0x3fe091837c81f7) (w 0xac2080c3f30545 0x66c1a541058602 0x44e2d5859f042e 0x2820a1c1eb0141))) (q (q (w 0x4cc050416d83de 0x4c609880a08267 0x2820bec1e10141 0x144c050418b8a3a) (w 0x63e28f80a0831b 0x2820cdc5170141 0x7dc050419f8a32 0x59e0b380a0834b)) (q (w 0x2820e7c1e50141 0x144050404f809e 0x11602280a080a3 0x28209bc1370141) (w 0x564050415582aa 0x4d609a80a082b3 0x28209dc13b0141 0x5a405040498092))))) (q (q (q (q (w 0x5ae0b580a082d3 0x2820bac1750141 0x5ec050417382e6 0x2860bb80a082f7) (w 0x51a0a2c15f0289 0x17640ef414782be 0x9cc09c84da82bf 0x74604a817a82ef)) (q (w 0x1c620efc15909ed 0x8bc0f0c2310012 0x77e0ef872883cb 0x13e020804f16c5) (w 0x79e02880410671 0x7ae0c585cf09b5 0x7b6087805d0571 0x40c00881550096))) (q (q (w 0x1d2c3aa81350c96 0x235c03c817b0736 0x14419b8869009e 0x1414379870f02ee) (w 0xb2400584fd09fe 0x40e38882cb059e 0x40c0f7c00110b5 0x52410183030e22)) (q (w 0x7c60ac872902aa 0x7c40f9c22d0261 0x102408f83b683e3 0x47e1a683470816) (w 0xaf40fac11b0e95 0x1cd43ac80770c96 0x79c387885b02c6 0x7cc38c8581023e)))) (q (q (q (w 0xb2400581b50362 0x5ac0a582cb0de6 0x1d840b1411f82ce 0x10240f8846a836b) (w 0x2415683050e32 0x1804164811f0292 0xd4c1a382cd0016 0x102c19c411f82ce)) (q (w 0x7ce1fe885a83e3 0x4d408f81590e51 0x7f62aa82fe83ef 0x1cd40b784eb0242) (w 0x175c3ad875911da 0x192c0fa82ba8427 0x4412a82130382 0x8b438c805d03da))) (q (q (w 0xcac0bb82fd0a6e 0x1ca408f850510b6 0x16dc0fb815902aa 0x52c1e382cf0016) (w 0x5ac0f8870f02ce 0x47e16482cb02d2 0x1d8c390827b0f9d 0x16dc28285e702d3)) (q (w 0x5ae1fd85d90016 0x102c156814703cd 0x13fc0f7414780d6 0x25408141f18de6) (w 0x4283822d0e32 0xb2c0a3871110b6 0x216a0fac2c9059a 0x7d40f8813900a6)))))) (q (q (q (q (q (w 0xb3416481470e22 0xb3c1658bcb0e52 0x51e0bb86f280a7 0x7bc27e84ff0a0e) (w 0xb2c5e587290592 0x15c410441f1859e 0xcdc38c859f0a8e 0x14411684db09b2)) (q (w 0x13f427f85070de6 0xb2c5e587290592 0x7bc0f88053059e 0xab411781e680a7) (w 0xb2402987110816 0x8aa029c2cb059a 0x3ac02541ef9496 0xd240b185550296))) (q (q (w 0x179c3ac873510b6 0x192c2eb85b70a0a 0x14c38784050016 0x5ac42d40eb8e96) (w 0x3ac11380090e32 0x14c38782cd0592 0x3ae3a5800b0c96 0xaf415d823904fd)) (q (w 0xc620b5c3890236 0xf820f8c2550872 0x7c400880990166 0x5ac3a5864b073e) (w 0x2540bd83150eaa 0x14dc166822d0e32 0x135408f813503e6 0x173c0c581eb0e1e)))) (q (q (q (w 0x180416782c900d6 0x1ca2008c00b0b6e 0xb2c16780eb01c2 0x15543f2885a81c3) (w 0x2c16582cf09e6 0x21d4303885a823f 0x2c249872901d6 0x47a075c0110de6)) (q (w 0x17540b2875911fa 0x3ac0cd80e110ea 0x192c24980110de6 0x79a070c4050016) (w 0x25402540eb8816 0xa5465988748097 0xff43e782810016 0x1c6408d82bb10b6))) (q (q (w 0x3843a5804b045a 0xb2c075870f0a12 0x8bc16480110de6 0x12e101837a8023) (w 0x51a070c01103c1 0xb242f3807709fa 0x176400585b7059e 0x1c3c3a580e102d2)) (q (w 0xc1420584090852 0xd1c1a680ff07c2 0x1c6442d864d059a 0x441388009013e) (w 0x1332008c00b0592 0x14242c6858f0b8e 0x10042db835f05ae 0x17ac07787ce81c3))))) (q (q (q (q (w 0x1c3c0298875021a 0x49c09c86f301c2 0x91c12b80970436 0xd4c1a3834d0e32) (w 0x100400586010012 0x25e00887110e96 0x21d442d810708f9 0xb2402780530eaa)) (q (w 0xb2c38c800b0b6e 0x13e00887110802 0xf2a029c18b02ed 0xb5c284858f0fd6) (w 0x25c027870f06be 0x1c442db874b0802 0x2438c864d0022 0xb3c02986f30016))) (q (q (w 0xd1c008826d0592 0x1d2a027c34d06a6 0x1c44027843304da 0xd4c1a3800b0022) (w 0x2438c8231069a 0x25408181de8017 0x427e822d0e32 0x4438882cf10b6)) (q (w 0x2e0f282cb0016 0xbbc18784070ce9 0x13e116884c8023 0x2dc22d81a50239) (w 0x102c649817b14d6 0x5ea029c1d105ce 0x144069409780a2 0x8ac099805c816f)))) (q (q (q (w 0x73c0cb40e181a6 0x5640bd40eb82da 0x3fe20581f881df 0x40e02880410675) (w 0x4a2083c045197d 0xe208fc2fd14d2 0x175455f803982b2 0x51e03488408267)) (q (w 0x25454d4169845a 0x2dd20b5c64d1086 0x167c2d485fb0152 0x8bc00484fa82ef) (w 0xbdc02982ca834b 0x67c26181591032 0x3fc57941df80a2 0x7520f0c05101ff))) (q (q (w 0x1040f041e5826e 0x22620efc1df03d7 0xfc40d281df0216 0x4ec50841a591ae) (w 0x1420efc18d0976 0x22640858009045e 0x5640e841f19086 0x13f428584af03e7)) (q (w 0x81c07041f5914e 0x50c0be8149032e 0x67c0ac817b01a6 0x52602080fe81c3) (w 0x7c41f8800901c2 0x226408588d700d6 0x210c004822f1086 0x2a0cbc22d01c3))))))) (q (q (q (q (q (q (w 0x65c11888d703ca 0x330c00540e181c2 0x26c09b821a832f 0x21ec49481ea83e3) (w 0x7520fbc88b03d7 0x7e6453822d0272 0x8cc19080eb12b9 0x10442aa8559005e)) (q (w 0x17ac0b1834901aa 0x14dc0fc802f85fa 0x23b4445825102de 0x1d8c37087350eb6) (w 0x188417183430d3a 0x7dc17e8313020a 0x1d64455885d0462 0x16dc2ec863f0bce))) (q (q (w 0x22bc270800101c2 0xbc07d40d581b2 0x110c1918c390a6e 0xc4c1a1869d01aa) (w 0x17ac0fb82fd05c6 0x1d6c476800109c2 0x1b8408287350c42 0x179c42e87590ec6)) (q (w 0x16dc45580e10bb2 0x8c406c88af0c7e 0x1d640ff8290805f 0x16dc2ec863f0bce) (w 0x7ac07080d9115e 0x8bc000888b09c2 0xbe01788430012 0x210c3b983250011)))) (q (q (q (w 0x38402c80751306 0x36445785eb0c7e 0x4e419a40598776 0x164041808d00eb) (w 0x141443d806b1116 0xbc28384e1095e 0x1e409d800a80b3 0x8b442180950107)) (q (w 0x1643db80cb00ea 0x12bc283887b00a2 0x138401784fd0a0a 0x7d409d80d2805f) (w 0x1f5c242813309fa 0x18fc2db80e10e96 0x22a40ac80d9115e 0x7944454059805e))) (q (q (w 0xa043a587d701ce 0x22bc31f82030456 0xbc454815901b2 0x8b402c88428197) (w 0x11400540598196 0x50202cc0590197 0x38415388a7045e 0x210c36a87d681ab)) (q (w 0x3543ac88fd0012 0x18fc01788a900b2 0x8bc2ec80d9115e 0x564268402f80b2) (w 0x12bc284850b10f6 0x222c1398001114e 0x22c4101804b043e 0x26c0054059805e))))) (q (q (q (q (w 0x8ac0d888c68137 0x12bc43d8159016e 0x3842f3807709fa 0x36445785b70bb2) (w 0x356453802f1162 0x22a40cd831501dd 0x6f40ee84b90f32 0x1cd415481d9037e)) (q (w 0x3543b287590d96 0x22bc3268075114e 0x26c02c824701b2 0x1f5c14282030006) (w 0x66c0bd40598462 0x8b402c409b82b2 0x49445840599086 0x5dc43840d5805e))) (q (q (w 0xbf4073c0b107d2 0x78207dc98d01df 0x2634077887b1252 0x1d642f3822f02d6) (w 0x1cf439a888b0e5a 0x229c25784b90002 0x22bc2db85d901c2 0xa7c01788b101b2)) (q (w 0x5e2077c8a90012 0x2b1c39e872d01f6 0x384035887b0a0a 0xbc45880d90bb2) (w 0x3be07788a9053e 0x3ee21f85e302e1 0x22082c43f02e1 0x50602c8133845e)))) (q (q (q (w 0x96415d80b102ed 0x6ec2aa80950c6e 0x49c02d810482ef 0x222c15d82470f6e) (w 0x254084825900f2 0x178c43d805100d6 0x38427e8505095e 0x16e00482951152)) (q (w 0x416028840b0291 0x5dc077814b03a1 0x6ec02d80011116 0x1640a08295115e) (w 0x52606c802f1162 0xd2439e872d01cd 0x3840a4818b114e 0x41443d82fd02ee))) (q (q (w 0x22bc02d80011116 0x6ec12c88a901b2 0xbc45882950576 0x2bc02c8141012a) (w 0x22c414a80950576 0x4940a08059005e 0x16601788b100b2 0x2540e8844d02e5)) (q (w 0x1d2c02281790162 0x14e452981050986 0x35401788b1052a 0x52c000888b0266) (w 0x49602881d080b7 0x16c27e850510f6 0x4cc06a88a90296 0x95404680fa80b7)))))) (q (q (q (q (q (w 0x130403c87b7024e 0x12bc03580951116 0x36445780e109fa 0x354004802f1162) (w 0x222a07dc13300a2 0x21ec07d8001020a 0x7f207dc13301aa 0x4240aa80ef0362)) (q (w 0x16c0bd8079052a 0x3ec28280011116 0x22c409980d51152 0xa5407340ef805e) (w 0x1cb43ac85e702d6 0x229c0b1873d0e6a 0x16dc2ec80e10316 0x444582fd00b6))) (q (q (w 0x35445480fb0a0a 0xbc45881330982 0x3ba02dc0d9115e 0x254099805b0196) (w 0x47c454405b8266 0x1d6439a814b02b2 0x16c421864d0bce 0x36445785b70bb2)) (q (w 0x3459940d581c2 0x1d1c0cc86af0312 0xe140f7855d118e 0x4a43b48555077e) (w 0x23b43ac82fd0ff2 0x179c3b186e10eb6 0x362db85d90c9a 0x26c5b680450595)))) (q (q (q (w 0x35400688a90336 0x22bc07088ab10ba 0x16c421805901b2 0x3fa006c02f1162) (w 0x24a402880410136 0x4445800d10f6 0x21ec0288082801b 0x56445484af0a0a)) (q (w 0x32c0bd405989fa 0x3600684fd00b2 0x8b40f280630061 0x16c42181590016) (w 0xbc04988b08063 0x340b680eb0062 0x16c4218231001b 0x5640c68a50805f))) (q (q (w 0xa5410180328063 0x4540aa80bc8067 0xbc44c405984ce 0x59c04980ea80b7) (w 0x2f600c81528127 0x16c05e813316e1 0x366098817481ab 0x39e22c806b0391)) (q (w 0x2dc2033c2c100cd 0x35404a82b5052a 0x3be05e805b16e2 0xbf416883631451) (w 0x5c04e802b08f2 0xa54108800b18e6 0x101406581730296 0x66c02088c1110a))))) (q (q (q (q (w 0x2543f0865109fa 0x1e2015cb710c96 0x6dc01580fb8196 0x1e207fcb71012a) (w 0x2c41ee40af815e 0x8c1ba805f013a 0x45c057802b00c2 0x130407f82950576)) (q (w 0xf72011cb71012a 0x159405880a913de 0xaec318818716ca 0x254260806713d6) (w 0x2401181b1052a 0x2f45b880ef01aa 0x66c038402380b6 0x2f401180268057))) (q (q (w 0x312011c05b0c96 0x150c112896101ae 0x334023884e80bf 0x16c32286510046) (w 0x7a4287805e8047 0x15f462c80ea808f 0x5b42c0405f8aee 0x82030c18b0a8e)) (q (w 0x19e05e864d045a 0x8c013864d0a7d 0x90c060409d817a 0x8dc09185fb084e) (w 0x12b42558111075e 0x8c20480b5160a 0x8bc03040af817a 0x106410d40c18d2a)))) (q (q (q (w 0x27c068818b0272 0x8c05e80b50182 0x11fc10540c1813a 0x1dc439a82910e5e) (w 0x17a429b86110ed6 0x95414c863500be 0x14142db83fd000a 0x211c42284b7107a)) (q (w 0x27c10182ae80bf 0x2b443e580c100be 0xea460685650f56 0x10a4146845706ee) (w 0x8c44980b5015e 0x54c05e884d013a 0x72c38c405f80ce 0x17c2448487046e))) (q (q (w 0x8c05e809d016a 0x21c177405f80ce 0x2d40338b2d051a 0x2f402f809d00d6) (w 0x1ac00840af8046 0x121c11b82e1010e 0x17c03380af0912 0x2f405a8023013a)) (q (w 0x2f432680268023 0xe2c0e6808480bf 0x143c4508a610616 0x19e2af863b157a) (w 0x194c22983af03b5 0x44326805f03f6 0x21605e8023016a 0x19c042838f05dd)))))))) (q (q (q (q (q (q (w 0x2f401180b50022 0x16b420483da80cf 0x157c66483270b42 0xebc02f84530652) (w 0x193403384890ca6 0x8c05a801103f6 0x8c008838f017a 0x27940c1818680bf)) (q (w 0x17c1d885150496 0x2d4008855f0046 0x27940c1405f817a 0xb1a033c55f169e) (w 0x4405a802301a2 0x61a042c05f017a 0x157c0cd89e500ce 0x2142448237075e))) (q (q (w 0x2d400881fb00be 0x8c06880bd0046 0x3e007800a8023 0x2545a78a3b0752) (w 0x3442af81fb0336 0xa5408d815a80bf 0x3162033c0230022 0x159c51d857d0a8a)) (q (w 0x96c02c81151746 0x3c1d780670066 0x4414a80ed181a 0x44011805f0046) (w 0x97c31f8026801f 0x3e00780bd0046 0x344019c1070015 0x3e00780110046)))) (q (q (q (w 0xad4149813100b9 0x8a02ec09500b2 0x3c188801100de 0x4646781a4801f) (w 0x8e10182bf0015 0x20202fc2f3107d 0x2a401140678002 0x8e1398075015a)) (q (w 0x19e033821d045a 0x80c463801b0329 0x8b4175802305d2 0x4fc148401b9112) (w 0x2abc2f3875900eb 0x4400788890036 0x21dc44785050bae 0x141402f401180ce))) (q (q (w 0x46008883d108e 0x19e00880070101 0x21623f84830155 0x223425b829105aa) (w 0x1cd442a86230046 0x1d6c3ac88e9045a 0x6c55788950382 0x2224282800f0fa6)) (q (w 0x19c43b888f1466 0x1f2008c0110a7e 0x3ea00dc00f011a 0x23412a8171024e) (w 0x342608433038a 0x13f40128095001e 0x4414f80170002 0x1d443b400d9466))))) (q (q (q (q (w 0x222428285e70eb2 0x3c0068877111e 0x362de8a330492 0x50c0be89eb060d) (w 0x1d6408d82950576 0x21dc17e85050bce 0x340268279000e 0x924008800f0b7a)) (q (w 0x9cc02e400d9466 0xa7c00b8001043a 0x12a202ec011001a 0x1540a5888d036a) (w 0x3c1018059153e 0x17443b888f1112 0x36008800d1466 0x2a008c4010349))) (q (q (w 0x15620681111502 0x14dc26c813b0e31 0x23b41ad81e305a2 0x1c141f540598866) (w 0x1f2c23c805d8776 0x1d6107815080cf 0x3c033893500b2 0x210c27e80f1004e)) (q (w 0x17c0e9884111a6 0x166124822d0a7e 0x9b421780930351 0x231c34a8c0d090e) (w 0x1082030c3b100c2 0x20402f405980b2 0x13fc44d40678002 0x53c0e7807880fb)))) (q (q (q (w 0x34028800b026e 0x21e03384fd00b2 0xec067806500f9 0x2041dd808a80cb) (w 0x64c124800f061a 0x21c0328023095e 0x440338059001a 0x4401180f08023)) (q (w 0x226a008c06700b2 0x1c13c84ff00c2 0x4600680670022 0x5ca030c1370e21) (w 0x642032c229035a 0x2224445813f0326 0x103416f810280cf 0x98c16c80670762))) (q (q (w 0x53c0898221048e 0x73c075831f03e2 0x223403c871109fe 0x80c001802300c2) (w 0x223c41f805900a2 0x4600680410022 0x1e45b280b103cd 0xa5415d804100a2)) (q (w 0x1043fd830f012a 0x360088095001a 0x5ec0d588c70549 0x5640cf8051016e) (w 0x8e50c8a608023 0xa6406580eb0135 0x66c0ac84df0456 0x8c42240598abe)))))) (q (q (q (q (w 0x17c008883d0a12 0x32008c00d045a 0x362008c0110056 0x8ac14c88c701d6) (w 0x440cd820302b2 0x1b413e4011801a 0xfa400985930782 0x2244388815d07d6)) (q (w 0x8e11880108027 0x211a015c22f0021 0xa54426405780ae 0x44118801680c3) (w 0x8bc00a40178002 0x442868507108e 0xac03881c6802b 0x142c27e8023002a))) (q (q (w 0x211200ac011002e 0x4cc41f40178012 0x4600880150046 0x1240c7813b00f1) (w 0x8e1168180802b 0x1e2015c24d144d 0x43c1594049826a 0x1c604c87ba80cf)) (q (w 0x213203ec13b0141 0x20fc043c8430866 0x2304219888e8117 0x27621688968127) (w 0x13d2024c18f0091 0x28625d8159031a 0x8542ac82530555 0x2ae2e185eb0fca)))) (q (q (q (w 0x1f2056c0950981 0x9040c2407d8316 0x324c173804308e6 0x122a021c3b30816) (w 0x1252057cc0d0aca 0x101407040b1840a 0x2f606788c0816b 0x16f4007807f0ed1)) (q (w 0x220c420407f85fa 0x31617888948183 0x222a060c0c11145 0xb442040c5818a) (w 0x33e018888c819b 0x35643c802510ed 0x225a06bc01105c9 0x1bc41e40d98022))) (q (q (w 0x136026884081c3 0x10402884a314d5 0x142444d40eb880e 0x1dbc18540ed90f2) (w 0x216c02289b681df 0xff40158a3881f7 0x384095898d025a 0x114075819701a6)) (w 0x5640198719109a 0x66c0178409006e 0x1c3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,4362502177),(2,67),(3,15100207189),(4,1581108),(5,132),(6,140203169316904),(7,129),(8,2089172),(9,284381915408837761295978441087246894669318147174752340),(10,1031434827398684712),(11,125351036977204),(12,16979599447),(13,4612154441172850745373),(14,2576175540340474259280834415018016),(15,15101239453),(16,16912449588),(17,1035937878343753781),(18,8322211925),(19,16913170556),(21,864776898751209525),(22,139654956851272),(23,15033172055),(24,127008962560040),(25,123709353893928),(26,139102986289204),(27,16980287575),(28,1022608292638745343606789955624),(29,16979255381),(30,65894427067769522454855813),(31,990910679572586548),(32,15638011944),(33,76170591736443891904290949),(34,9195003944),(35,1139537714687410369),(36,8449514106052710301736),(37,14295728180),(38,123709285908544),(39,138551351017525),(40,13490004008),(41,4706046452771019159302814194245672),(42,15101141149),(43,126450682822684),(44,17114652712),(45,1835104),(46,15348222545765329461333),(47,116561118298176),(48,1148556456263385152),(49,15369019444),(50,860291443683557416),(51,869299194305052829),(52,12952797270),(53,15369674953),(54,63145469524914422841368397206182887501),(55,15101075528),(56,1035945022283628572),(57,9371981927318366642261),(58,12544222867120810598453),(59,1693423835414192201),(60,1044931881580167208),(61,106390194929471083759968288),(62,8449401510561984847912),(63,8377266573155989247411776689610805),(64,704577),(65,1044961019443609640),(66,59485508650031222397925618275825762335),(67,9298167925025503092800),(68,106390194929467234932301856),(69,9298167936027263213632),(71,58489196226999888587862570776110817308),(72,2576175538225075449395465035399212),(73,9298194957618987671645),(74,12953460776),(75,1044945626281066536),(77,127005405282344),(78,9372081013107238641757),(79,14295408692),(80,130857387728936),(81,140203236147375),(82,8376952117345392140848850285371423),(83,117107988668468),(85,2341937547895066642171441669351033517076581760233600622623),(86,140200685838376),(87,1148545463429497039),(88,3925388515712146973255925296431443451532812321),(90,15033114697),(91,1044945625609961512),(92,4686036005155767042136),(93,1572950),(94,15436054630),(95,990910679573143700),(96,123703380328512),(97,12953297041),(98,954831297166606400),(100,21104029996760719920021728880931274781),(101,1122344),(102,1144053399344971840),(103,8523350634033178116136),(104,1843241),(105,1044926384022028328),(106,116561655332936),(107,16980279422),(108,14228111444),(109,16980410468),(111,115457138711705834492715055),(112,4685801183481435801204292105707560),(113,16980123793),(114,68623991745300102137103029644802318418),(115,1135033564229763177),(116,38388006927210596950097951),(118,125357748199510),(119,1031448023552024709),(120,1035953271506542656),(122,126035202730826948493983789),(123,33551455035463848864268334),(125,972865490979045416),(126,12885606453),(128,2576175536411686719970224013582368),(129,972891882211819560),(130,126458133028904),(133,123158724812887),(134,2080887),(140,68176164077632),(144,139649050722388),(145,117112150016204),(146,1044945627421917224),(149,1026930679089012800),(151,117110941655092),(155,90718635196456),(157,125905155432488),(158,869263453801070677),(162,1026915284114505769),(163,6443155520),(166,117107183362100),(170,11745419304),(171,15237582618668124790857),(172,15503515688),(175,4204022622071227701919227094065830941015220294),(176,1612345298226036774),(178,13872528069059850993737),(180,6443155509),(183,1711437685778645052),(184,2596457942085776020266374077382676),(191,116561118134313),(192,1035937878343753792),(203,118761551298696),(205,15638257704),(206,309516445471746786130017910813),(207,128108608430120),(208,129757942767783),(209,109964048269365),(211,517267251252733694098107097837843275219004),(215,119860794826885),(217,871548477895258300936769232925),(220,316948317206095650113022328861),(224,13872528067960540684361),(226,1035937875927834652),(228,1135033563357347945),(231,11879702568),(232,1044941227563221032),(233,139102449565760),(234,14295531572),(235,139102449172496),(239,1040457422299242536),(242,117106914263080),(246,869291496784101533),(248,103363018915880),(249,1044962120096088104),(256,37783285762986249623412753),(257,1466420),(262,3914940856760319666265607539228760),(264,106115624206481),(267,1098976177224319028),(270,126459139653737),(271,1098981675118002228),(272,1098976176620339252),(292,1884279),(302,106115557081245),(303,139653077958782),(306,123709286481948),(309,16980549684),(311,120960776314932),(312,16443416628),(316,126458938425446),(323,14905541226988472623148),(327,9261238419633185267764),(328,15237474527328661594185),(334,7084401000295847854108),(339,13872528069059850993705),(347,139100905914420),(351,9002983983357046595636),(356,1613956),(362,107599010100150317097787465),(364,134698496589876),(365,470471015927901549889426481225),(366,9371648620261259255829),(367,140204511641799),(369,103367843513966311968006217),(379,127007486189734),(385,959364588843016244),(391,15436726471),(397,8456421440),(399,9999908916),(408,959382182840803380),(409,4686036001856762339390),(420,13208364209366677250121),(427,125359158239381),(428,8117526774614707970100),(438,7707630123939939599821518391328796),(548,309521886338924840862033125405),(562,1144040764491153513),(574,2576175539736011340464121482543136),(595,1148548761762906278),(615,1099005318041018564),(668,14161526950),(671,123709286776896),(684,314470321470415540720478142508),(771,4686036001307006525513),(784,3383639),(829,131407143305415),(874,14093884498192089227295),(882,3318097),(903,13422854216),(904,14228160596),(908,12885983296),(912,3514721),(922,3383655),(924,3449191),(948,4722888957057577967689),(978,38388006895680449608409117),(994,14020097521897922011165),(1010,14093884498193632993367),(1019,314474552120375782775898505247),(1020,124825649627337670391423046),(1069,1081430),(1123,17114325164),(1129,123158187941952),(1131,15034122329),(1139,4686036001856561020990),(1140,3416421),(1142,3416445),(1150,3383679),(1178,3416405),(1180,977386677893398592),(1192,106113676853276),(1222,88521222914112),(1292,1040437078246555688),(1305,14228717657),(1321,16443228326),(1333,8560302678878136598664),(1344,972888031169323141),(1353,127006345150639),(1357,140200685994144),(1364,954832946366963796),(1380,115457138711704184554004511),(1385,314474553190408551085539557407),(1401,1044953874295750788),(1405,1144039663100477545),(1406,1026937276695650388),(1408,188022797295701),(1444,106389051217826615373864992),(1467,871548476862227118710610714641),(1480,12618036865563303231561),(1514,604182749218571719067553030340),(1517,17046446175),(1554,13422567513),(1567,108205022599511867673821254),(1580,1049465172316979241),(1609,120960574890117)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x66c0ac80cb03a1 0x8b4070853f01d7 0x1f2a070c169005e 0x32c06940ff8066) (w 0x66c0ac80590242 0xbc00380e101a7 0x48c5ea40e182d2 0xc41648561099e)) (q (w 0x10240ef85cf0142 0x41e0b4802f01c2 0x2841ca80ef0e21 0x38408384bf019e) (w 0x33e0b4802f000e 0x10419d80af061d 0x2be02884090762 0x9e41168033108d))) (q (q (w 0xbe0b4802f019e 0x43c08b8479011d 0x23e1fd800f12a2 0x1661168059109d) (w 0x1c62067c3c701a5 0x34e116812b03be 0x14417b805315e5 0x13f404c80d30816)) (q (w 0x1d643e285e70f56 0x213450c80390ed6 0xfec2ea85bd001e 0xbc0678477006e) (w 0x14e075822d09c2 0x66c0e8804510b5 0x56411680531082 0x33e11681d280a7)))) (q (q (q (w 0x1d430640d3804e 0x3863b586f700eb 0x8b441f808b0072 0x235c2de800f08ee) (w 0x17ac270802f0926 0x3f402c8053004e 0x28202cc053019e 0x49457d80310cf6)) (q (w 0x2294000815909fa 0x1640298011112e 0x74402287108063 0x16402981590336) (w 0x24d447680748117 0x1d621985bd001e 0x17ac03a87051601 0xc423b8053004e))) (q (q (w 0xec04584e1005e 0x1440f9403b8116 0x43c07d408b833e 0x9c02380ec8143) (w 0x1ed43d280f90372 0x1f545ed840f0142 0xc401d88890116 0x3c08688d700b2)) (q (w 0x44270802f0926 0xa7c18d403180a6 0x1f2c23c87688077 0xc442385bd001e) (w 0x14e0658196808f 0x1cd400280850ed1 0x1d6c47482d50eb2 0x12dc00785bd0382))))) (q (q (q (q (w 0x2a409d81a680b3 0xac02c88450e32 0x102407f8053131a 0x1d6c476804700b6) (w 0x211c0c0883d0382 0x8b401885bd001e 0x2fa015c037009e 0x12643d584290132)) (q (w 0x1d8c3908479033a 0x16f400783fb0bce 0x65c0798037109a 0x2bc02d40478816) (w 0x213c07887cb008e 0x14403580310492 0x1e6a015c22d0056 0x11e43f87bb0402))) (q (q (w 0x1ec43e884790339 0x844079804700fe 0xc414a80ad1536 0x3c2de85e70eb2) (w 0x2f6c3b44047812a 0xcc02d85bd001e 0x221c01888c30056 0xc4124805b008e)) (q (w 0x11e01580330216 0x165c2aa8c3f094d 0x1da45c887f908de 0x1d6439a862105fa) (w 0x16600785bd0bce 0x87404a80cb0105 0xac018804709fa 0x1841fe8058808f)))) (q (q (q (w 0x72405e88cd110a 0xdc0188249008e 0xc4082802b053e 0xac01d80fd0057) (w 0xee11688468057 0x181c0d140478062 0x1214148875880b3 0x20f407f83fd0382)) (q (w 0x8c11685bd001e 0xc4023805900b6 0xc408240238056 0x294c0af40238046) (w 0x97407b815505f6 0x83415984290856 0x23c03887bb012a 0x23b439087c500da))) (q (q (w 0xa043ad87630386 0x3c19985e70172 0xfec2f580050b7a 0x11e018887f08ee) (w 0x43c02980b30105 0x2543ed87a5038a 0xc402384fd043a 0x1f4387404787f6)) (q (w 0x554055887d0166 0x8343e8825d0856 0x1ec4087806700a6 0x23f439087c500da) (w 0x1d6c3ac876311da 0x3c19985e70502 0x16f404a85eb000a 0x11c303847707f6)))))) (q (q (q (q (q (w 0x43c059805280b3 0xfec3e887a50f62 0x1c3a029c0470c0e 0x87402980790276) (w 0x181c04a805909fa 0x16c0828031008e 0xc412480230066 0xdc02780238056)) (q (w 0x55c0828884808f 0x16c1fd85e70eb2 0x2f407380470066 0x16f400780370046) (w 0x8e01580310492 0x2f6c5bb80c30f2d 0x1c843e287b50faa 0x179c3ad876311da))) (q (q (w 0x3c43c8c250a0a 0xac31182490b7a 0x21040348031113a 0xc40828023045a) (w 0x2ddc07187968067 0x1d8c39087d517b6 0x30408c80b50bce 0x21e4282822d1082)) (q (w 0x188c12485bd001e 0x228c018889d0056 0x332023c0330046 0x228c0238311045a) (w 0xac31180230066 0xae03988968047 0xeec019c0e501c1 0x13e12a8170808f)))) (q (q (q (w 0x7b409382dd0f86 0x2540aa804900f2 0x274116884f03a2 0x16c02884fd08ca) (w 0xac1fb8001004a 0x3c44b80d704be 0xae0188023001a 0x20fc02f8087008d)) (q (w 0x17ac30085bd001e 0x8b423b83fb0926 0xac01180310076 0x16c116853e8077) (w 0x8c06980230076 0x11dc03a805c8077 0x924017888f07f6 0xac2f580230062))) (q (q (w 0x18843908012805f 0x1d6c3ac876311da 0xc4124800f0bce 0xfec2de84770046) (w 0x1c42009c02f0056 0x4c27f888d002a 0x181c04a802310ee 0x4e01d802f0056)) (q (w 0xeec00084330065 0x3c1fd84770026 0xbc01585eb0b7a 0x1d6455482908027) (w 0x16f400785050382 0x16c003802f0056 0xec03780230026 0x1ba00ac01300b6))))) (q (q (q (q (w 0x4c02d801507fa 0x55c3ac40138076 0x31401685050382 0x4c01380bd004a) (w 0x3c015803b053e 0xc4011800d0b7a 0x28400d87b48027 0x222443c840f0a0a)) (q (w 0x235c4208031113a 0x8c009822d009a 0x1407487d4802b 0x13a00dc05b114a) (w 0x49c0f687b5011a 0x74403c804902aa 0x13f427f889b012a 0x4f400a80510036))) (q (q (w 0x8b4026884111ae 0x8c444800d001e 0x560188013113a 0x3340718b7703ad) (w 0x13446b81d3001e 0x1d8c39087d517b6 0x9242de800f0bce 0x4640138031001a)) (q (w 0x4c116804d11ae 0xb200dc0150046 0x8b40e9801b0a0a 0x4c44e8015004e) (w 0x360188023001a 0x4e1a482e30ab1 0x3da006c22f0019 0x22406f842b0522)))) (q (q (q (w 0x11dc3f2806d0932 0x23b41fe85b7001e 0x1c843ac88fd0eb6 0x210200ac5eb0ec6) (w 0x88200dc00d0012 0x3410f4023801a 0xae00680a6804f 0x9c2016c00d04d5)) (q (w 0x34101402f801a 0xce006828e8063 0x85a01dc00d0539 0x3415b4047801a) (w 0x13600682be8093 0xc0a027c00d05b1 0x341984053801a 0x176006835880b3))) (q (q (w 0xd2030c00d00c5 0x341b64035801a 0x19e00681d480c7 0x532010c00d0041) (w 0x340644069801a 0x1be006812e80d7 0x27a038c00d063d 0x3401f4073801a)) (q (w 0x260068008807f 0xa03ac00d026d 0x341374003801a 0x12e006804a80f3) (w 0x79203ec00d03e1 0x3400b407f801a 0x5e00888a4801b 0x20fa030c0610015))))))) (q (q (q (q (q (q (w 0x1d401140838012 0x6a015c02f0056 0x1c4200dc0bb053e 0xc4038802300ea) (w 0x840168025006e 0x1c603f800a805b 0x25a016c02d0035 0x5540e780858082)) (q (w 0x181c029887d010f 0x2d22044c0610062 0x24400986e50162 0x1cd4390806d050e) (w 0x155c47680f50c42 0x1d643b182830a52 0x179c47380b90eb6 0x11dc2ee84ff096e))) (q (q (w 0x4e2db83fb0bd6 0x2232036c1010001 0x1ee4001806d0112 0x11dc22480050026) (w 0x1842f583fb0b6e 0x177400a81648027 0x1c6c03d401587f6 0x22cc44680390006)) (q (w 0x11f2036c06108ee 0x1774049801d0542 0x16dc1fd860108ee 0x22603a80b6803b) (w 0x1c6c03d871110ee 0x7401c81590336 0x1b423b8003002a 0x14009807107f6)))) (q (q (q (w 0x1040288af28027 0x17c41e893900fe 0x211427f86070002 0x22441e401580c2) (w 0x66c3ac80770e32 0x54423803902b2 0x11dc1fd8013108a 0x6c322802d00c2)) (q (w 0x6c01b80208027 0x6c009802502fe 0x2a0406e803e802b 0x14dc0d08538803b) (w 0xa4649805d18b2 0x91c0a28a9302de 0x12c033804700a6 0x23b403184290062))) (q (q (w 0x1d6c14081c30f56 0x1cc473806b0172 0x2124469850b054e 0x17740028231108a) (w 0x6c322801308ee 0x16030802f002a 0x184422850b00bd 0x1600980050462)) (q (w 0x12009c0470289 0x36c45c40058012 0xe405e401580c2 0x16002805a8037) (w 0x1f62016c0611135 0x1e4128842915a6 0x34204801f0f72 0x1c44680150b6e))))) (q (q (q (q (w 0x56030802d000a 0x142498081028d 0x14fc03f8718803f 0x1f2a016c0050012) (w 0x243d540398012 0x1840098022807f 0x1406880708027 0x1241ab80268047)) (q (w 0x940278021006a 0x584447402780c2 0x1ce4042809b0296 0x1b543fb877d03b2) (w 0x7c00a80070fa6 0xec408182f90006 0x1420680d100a2 0x29ac043802704a2))) (q (q (w 0x154206805104ca 0x14068801f0082 0x6a001c0230062 0x1dc2428759014a) (w 0x3543e9801907fa 0x7c00a80250042 0x1f4a00cc00501a2 0x179c3ac88fd1592)) (q (w 0x17740038afd1466 0x16fc2f58005003e 0x640308643002a 0xb2001c0230006) (w 0xe002800301a2 0x20a002c07500c9 0xac42d40078096 0x5600180170062)))) (q (q (q (w 0x36400884650001 0x184270801500e2 0x1c400840018006 0x1f200ac0031186) (w 0x8ac0058045000a 0x4018801502b2 0x1609080668003 0x362005c003112e)) (q (w 0x13bc16f40158006 0xf0c0d7803d067a 0x8ac20580590066 0xa403488c710f2) (w 0x1cc0338013008e 0x5e0008031005e 0x200cc40b0039 0x10c08e401b8462))) (q (q (w 0x24e441e804d0032 0x12c00b80370036 0x1cc01780090026 0x4018800b002a) (w 0x12005c00101a2 0xb6c02b40058006 0x1c01d829b0146 0x3401880c700de)) (q (w 0x6cc01f400780c2 0x1c8401c8479000e 0xdc03b80210ec6 0x3c05a805b0636) (w 0x2c00d800d000a 0xc06c80610006 0x161e3800101a2 0xc0008231109d)))))) (w 0x480050022 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h60 h75 h76 h81 h91 h120 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u73 := (R u91 (R u76 (R u75 Z541 75) 76) 91)
  have u79 := (R u91 (R u76 (R u75 Z544 75) 76) 91)
  have u67 := (R u91 (R u76 (R u75 Z546 75) 76) 91)
  have u107 := (R u91 (R u76 (R u75 Z548 75) 76) 91)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4015,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1256 u27 27),(R u60 Z2235 60),Z3158⟩,⟨⟨(R Z429 u11 11),Z4108,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1553,Z2399,Z3441⟩,⟨Z791,Z1782,Z2650,Z3715⟩,⟨(R u21 Z1045 21),(R u37 Z1970 37),(R (R u120 Z2911 120) u128 128),Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1338 u92 92),(R u101 Z2313 101),(R Z3210 u128 128)⟩,⟨⟨Z502,(R Z4128 u107 107),Z502,Z502⟩,(R u28 Z1607 28),Z2462,Z3515⟩,⟨(R u21 (R u1 Z842 1) 21),Z1843,(R u120 Z2692 120),Z3762⟩,⟨(R u21 Z1081 21),(R Z2034 u56 56),(R u121 Z2932 121),Z3917⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4069 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1487 85),Z2349,Z3267⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),Z4152,(R (R (R Z665 u69 69) u73 73) u79 79),(R (R (R Z665 u69 69) u73 73) u79 79)⟩,(R u37 (R u1 Z1666 1) 37),Z2547,Z3603⟩,⟨Z929,(R u37 Z1880 37),(R Z2777 u56 56),Z3814⟩,⟨(R u21 Z1142 21),(R u57 Z2080 57),(R u57 Z2952 57),Z3959⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4087,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1532,Z2373,Z3328⟩,⟨Z719,Z1749,Z2594,Z3658⟩,⟨(R u28 Z991 28),(R u37 Z1911 37),(R u120 Z2838 120),Z3862⟩,⟨Z1213,Z2167,(R u60 (R u28 Z3068 28) 60),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1288,(R u76 Z2262 76),Z3179⟩,⟨⟨Z469,(R Z4114 u107 107),Z469,Z469⟩,Z1563,Z2416,Z3463⟩,⟨(R Z798 u12 12),Z1797,(R u60 Z2661 60),Z3721⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1983,(R u57 Z2917 57),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4040 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 (R u75 Z1384 75) 91),Z2329,Z3232⟩,⟨⟨(R u76 (R u75 Z592 75) 76),Z4134,(R u76 (R u75 Z592 75) 76),(R u76 (R u75 Z592 75) 76)⟩,Z1630,Z2476,Z3524⟩,⟨Z896,Z1849,(R u37 (R u21 Z2716 21) 37),Z3774⟩,⟨Z1102,(R u120 Z2045 120),(R u121 Z2940 121),Z3944⟩⟩,⟨⟨⟨Z183,Z4073,Z183,Z183⟩,Z1504,Z2358,Z3274⟩,⟨⟨Z674,Z4160,Z674,Z674⟩,(R u101 (R u65 Z1692 65) 101),Z2562,Z3615⟩,⟨(R Z934 u81 81),(R u101 Z1891 101),(R u120 Z2793 120),Z3821⟩,⟨(R u85 Z1158 85),Z2135,(R u121 Z2977 121),(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z309,Z4092,Z309,Z309⟩,Z1538,Z2377,Z3339⟩,⟨Z727,Z1754,Z2618,Z3666⟩,⟨Z1018,(R u101 Z1933 101),(R u120 Z2842 120),Z3868⟩,⟨(R u120 Z1217 120),(R Z2192 u11 11),Z3105,Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),Z4025,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81)⟩,(R u28 Z1302 28),(R u37 Z2278 37),Z3183⟩,⟨⟨(R Z480 u12 12),Z4118,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1583,(R (R Z2434 u79 79) u107 107),Z3493⟩,⟨(R u76 Z816 76),Z1818,Z2676,Z3737⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),(R u57 Z2923 57),Z3905⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u60 (R u28 Z1412 28) 60),Z2336,Z3236⟩,⟨⟨(R u76 (R u75 Z598 75) 76),Z4140,(R u76 (R u75 Z598 75) 76),(R u76 (R u75 Z598 75) 76)⟩,Z1646,(R Z2486 u128 128),Z3560⟩,⟨Z920,Z1857,(R u101 (R u85 Z2742 85) 101),Z3780⟩,⟨(R u85 Z1107 85),(R u120 Z2054 120),(R u121 Z2944 121),Z3949⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4079,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1516,Z2365,(R u60 Z3283 60)⟩,⟨Z684,Z1712,Z2583,Z3635⟩,⟨(R Z957 u27 27),(R u101 Z1896 101),Z2797,Z3833⟩,⟨(R u85 Z1168 85),Z2141,(R u121 Z2981 121),(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z371,Z4100,Z371,Z371⟩,Z1542,Z2383,Z3399⟩,⟨(R Z749 u11 11),Z1760,Z2639,Z3689⟩,⟨Z1028,(R u101 Z1938 101),(R u120 Z2888 120),Z3876⟩,⟨Z1222,Z2223,(R u57 Z3117 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4029,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1334,(R u101 Z2304 101),(R Z3205 u128 128)⟩,⟨⟨(R u76 Z498 76),(R Z4124 u107 107),(R u76 Z498 76),(R u76 Z498 76)⟩,(R u91 Z1592 91),Z2458,Z3501⟩,⟨(R u76 Z821 76),Z1824,Z2683,Z3756⟩,⟨Z1076,(R u101 Z1998 101),(R u57 Z2927 57),Z3909⟩⟩,⟨⟨⟨Z147,Z4065,Z147,Z147⟩,(R u85 Z1475 85),Z2345,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z619,Z4146,Z619,Z619⟩,(R Z1656 u128 128),Z2511,Z3569⟩,⟨Z924,Z1868,Z2770,Z3787⟩,⟨(R u85 Z1111 85),Z2064,(R u60 (R u57 Z2948 57) 60),Z3953⟩⟩,⟨⟨⟨Z284,(R Z4083 u107 107),Z284,Z284⟩,Z1521,Z2369,Z3319⟩,⟨Z698,Z1727,Z2590,Z3652⟩,⟨(R u91 Z971 91),(R u37 Z1906 37),Z2824,Z3858⟩,⟨Z1182,Z2161,(R u60 (R u57 Z3002 57) 60),(R Z3973 u79 79)⟩⟩,⟨⟨⟨Z404,(R Z4104 u107 107),Z404,Z404⟩,Z1546,Z2389,Z3415⟩,⟨Z781,Z1765,(R Z2645 u123 123),Z3708⟩,⟨(R Z1039 u92 92),(R u37 Z1959 37),(R (R u120 Z2907 120) u128 128),Z3881⟩,⟨(R u120 Z1228 120),Z2228,(R u121 Z3138 121),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4017,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u60 Z2237 60),Z3160⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,Z1557,Z2400,Z3454⟩,⟨Z792,Z1783,Z2651,Z3716⟩,⟨(R u21 Z1048 21),(R u37 Z1971 37),(R u57 Z2914 57),Z3891⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1339,(R u101 Z2316 101),Z3211⟩,⟨⟨Z503,(R Z4131 u107 107),Z503,Z503⟩,Z1609,Z2465,Z3517⟩,⟨(R u21 (R u1 Z847 1) 21),Z1844,(R Z2697 u124 124),Z3763⟩,⟨(R u21 Z1083 21),(R Z2035 u56 56),(R u121 Z2933 121),(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z180,Z4070,Z180,Z180⟩,(R u85 Z1493 85),Z2351,Z3268⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),Z4153,(R (R (R Z666 u69 69) u73 73) u79 79),(R (R (R Z666 u69 69) u73 73) u79 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2548,Z3604⟩,⟨(R Z930 u81 81),(R u37 (R Z1888 u5 5) 37),(R u120 Z2790 120),Z3816⟩,⟨(R u21 Z1144 21),(R u121 Z2096 121),(R u57 Z2953 57),Z3960⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4088,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1533,Z2374,Z3331⟩,⟨Z720,Z1750,Z2600,Z3661⟩,⟨(R u28 Z994 28),(R u37 Z1912 37),(R u120 Z2839 120),Z3863⟩,⟨Z1214,Z2168,(R u60 (R u28 Z3070 28) 60),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u28 Z1290 28),(R u76 Z2264 76),Z3180⟩,⟨⟨Z477,Z4115,Z477,Z477⟩,Z1569,(R (R Z2430 u79 79) u107 107),Z3467⟩,⟨(R Z803 u12 12),(R (R Z1813 u67 67) u107 107),(R u60 Z2662 60),Z3722⟩,⟨(R u85 Z1060 85),(R u101 Z1985 101),(R u57 Z2919 57),Z3901⟩⟩,⟨⟨⟨Z87,Z4041,Z87,Z87⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2332,Z3233⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z4135,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1634,(R Z2482 u128 128),Z3525⟩,⟨Z901,Z1851,(R u37 (R u21 Z2719 21) 37),Z3775⟩,⟨(R u85 Z1103 85),Z2048,(R u121 Z2941 121),Z3946⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4074,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1510,Z2359,(R u60 Z3276 60)⟩,⟨⟨Z678,Z4161,Z678,Z678⟩,(R u101 (R u65 Z1698 65) 101),Z2563,Z3619⟩,⟨Z936,(R u101 Z1892 101),(R u120 Z2794 120),Z3823⟩,⟨(R u85 Z1159 85),Z2138,(R u121 Z2978 121),(R Z3966 u79 79)⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4093,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1539,Z2379,Z3341⟩,⟨(R Z745 u11 11),Z1756,Z2619,Z3668⟩,⟨Z1019,(R u101 Z1934 101),Z2850,Z3873⟩,⟨Z1219,(R Z2193 u11 11),(R u57 Z3106 57),Z3989⟩⟩⟩,⟨⟨⟨⟨Z35,Z4026,Z35,Z35⟩,Z1313,(R u37 Z2285 37),Z3184⟩,⟨⟨(R Z481 u12 12),Z4119,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u91 Z1584 91),Z2435,Z3495⟩,⟨Z817,Z1819,Z2677,Z3742⟩,⟨(R u85 Z1068 85),(R u101 Z1995 101),(R u57 Z2924 57),Z3906⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4045,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1447,Z2341,Z3237⟩,⟨⟨(R u76 (R u75 Z600 75) 76),Z4141,(R u76 (R u75 Z600 75) 76),(R u76 (R u75 Z600 75) 76)⟩,(R Z1653 u92 92),(R Z2487 u128 128),Z3561⟩,⟨Z921,Z1865,(R u101 (R u85 Z2745 85) 101),Z3782⟩,⟨(R u85 Z1108 85),(R u120 Z2056 120),(R (R u121 Z2945 121) u123 123),Z3950⟩⟩,⟨⟨⟨Z258,Z4080,Z258,Z258⟩,Z1518,Z2366,(R Z3288 u56 56)⟩,⟨Z687,Z1723,Z2586,Z3644⟩,⟨(R Z962 u27 27),(R u101 Z1898 101),Z2804,Z3835⟩,⟨(R u85 Z1169 85),Z2142,(R u121 Z2982 121),(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z376,Z4101,Z376,Z376⟩,Z1543,Z2385,Z3401⟩,⟨Z777,Z1761,(R Z2641 u123 123),Z3694⟩,⟨(R Z1036 u92 92),(R u101 Z1939 101),(R u120 Z2889 120),Z3878⟩,⟨(R u120 Z1223 120),Z2224,(R u57 Z3118 57),(R Z3997 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1335 u92 92),(R u101 Z2307 101),(R Z3206 u128 128)⟩,⟨⟨(R u76 Z499 76),(R Z4125 u107 107),(R u76 Z499 76),(R u76 Z499 76)⟩,(R u91 Z1597 91),Z2459,Z3503⟩,⟨(R u76 Z822 76),Z1830,(R u120 Z2685 120),Z3758⟩,⟨(R u21 Z1077 21),Z2011,(R u57 Z2928 57),Z3911⟩⟩,⟨⟨⟨Z148,Z4066,Z148,Z148⟩,(R u85 Z1478 85),Z2346,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z621,Z4147,Z621,Z621⟩,(R (R Z1657 u92 92) u128 128),(R u121 Z2516 121),Z3570⟩,⟨Z925,Z1869,Z2771,Z3789⟩,⟨Z1129,(R u57 Z2067 57),(R u60 (R u57 Z2949 57) 60),Z3954⟩⟩,⟨⟨⟨Z287,(R Z4084 u107 107),Z287,Z287⟩,Z1527,Z2370,Z3321⟩,⟨Z710,Z1729,Z2591,Z3653⟩,⟨(R u91 Z980 91),(R u37 Z1907 37),(R Z2829 u56 56),Z3859⟩,⟨Z1188,Z2164,(R u57 Z3010 57),(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z405,Z4105,Z405,Z405⟩,Z1547,Z2392,Z3417⟩,⟨Z785,Z1770,(R Z2646 u123 123),Z3710⟩,⟨(R Z1040 u92 92),(R u37 Z1960 37),(R u120 Z2908 120),Z3882⟩,⟨Z1229,(R u60 Z2229 60),(R u121 Z3143 121),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4019,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1268 121),(R u60 Z2240 60),Z3161⟩,⟨⟨Z465,Z4112,Z465,Z465⟩,Z1561,Z2401,Z3458⟩,⟨Z793,Z1785,(R u60 Z2655 60),Z3718⟩,⟨(R u21 Z1052 21),(R u37 Z1972 37),(R u57 Z2915 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4038,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1340 u92 92),(R u101 Z2317 101),Z3220⟩,⟨⟨Z504,(R Z4132 u107 107),Z504,Z504⟩,(R u28 Z1613 28),Z2470,Z3519⟩,⟨(R u21 (R u1 Z849 1) 21),Z1845,Z2700,Z3764⟩,⟨(R u21 Z1084 21),Z2042,(R u121 Z2934 121),Z3941⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4071,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1496,Z2353,(R u60 Z3270 60)⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z4158,(R (R (R Z670 u69 69) u73 73) u79 79),(R (R (R Z670 u69 69) u73 73) u79 79)⟩,(R u37 (R u1 Z1677 1) 37),Z2553,Z3613⟩,⟨(R Z932 u81 81),(R u101 Z1889 101),(R u120 Z2791 120),Z3817⟩,⟨(R u85 Z1156 85),(R (R Z2112 u73 73) u107 107),(R u57 Z2954 57),(R Z3961 u79 79)⟩⟩,⟨⟨⟨Z305,Z4089,Z305,Z305⟩,Z1536,Z2375,Z3333⟩,⟨Z722,Z1752,Z2615,Z3663⟩,⟨Z1012,(R u37 Z1913 37),(R u120 Z2840 120),Z3864⟩,⟨(R u120 Z1215 120),Z2169,(R u60 (R u28 Z3072 28) 60),Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u28 Z1291 28),(R u76 Z2267 76),Z3181⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,Z1573,(R (R Z2431 u79 79) u107 107),Z3471⟩,⟨(R u76 Z814 76),(R (R Z1815 u67 67) u107 107),(R u60 Z2667 60),Z3724⟩,⟨(R u85 Z1062 85),(R u101 Z1986 101),(R u57 Z2920 57),Z3903⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u60 (R u28 Z1407 28) 60),Z2333,Z3234⟩,⟨⟨(R u76 (R u75 Z595 75) 76),Z4136,(R u76 (R u75 Z595 75) 76),(R u76 (R u75 Z595 75) 76)⟩,Z1635,(R Z2484 u128 128),Z3527⟩,⟨Z904,Z1854,(R u37 (R u21 Z2720 21) 37),Z3776⟩,⟨(R u85 Z1104 85),(R u120 Z2049 120),(R u121 Z2942 121),Z3947⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4077,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1513,Z2361,(R u60 Z3277 60)⟩,⟨⟨Z681,Z4167,Z681,Z681⟩,(R u101 (R u65 Z1703 65) 101),Z2565,Z3620⟩,⟨Z942,(R u101 Z1894 101),(R u120 Z2795 120),Z3825⟩,⟨(R u85 Z1166 85),Z2139,(R u121 Z2979 121),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),Z4094,(R (R (R Z352 u67 67) u69 69) u79 79),(R (R (R Z352 u67 67) u69 69) u79 79)⟩,Z1540,Z2380,Z3352⟩,⟨(R Z746 u11 11),Z1758,Z2627,Z3670⟩,⟨Z1021,(R u101 Z1936 101),Z2858,Z3874⟩,⟨Z1220,(R Z2194 u11 11),(R u57 Z3111 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4027,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1331,(R u37 Z2290 37),Z3203⟩,⟨⟨(R u76 Z496 76),Z4122,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u91 Z1586 91),Z2456,Z3496⟩,⟨Z819,Z1821,(R u120 Z2679 120),Z3746⟩,⟨(R u85 Z1073 85),(R u101 Z1996 101),(R u57 Z2925 57),Z3907⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4048,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1449 21),Z2342,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R u76 Z602 76),Z4142,(R u76 Z602 76),(R u76 Z602 76)⟩,(R (R Z1654 u92 92) u128 128),Z2488,Z3564⟩,⟨Z922,Z1866,(R u101 (R u85 Z2746 85) 101),Z3784⟩,⟨(R u85 Z1109 85),(R u120 Z2057 120),Z2946,(R Z3951 u107 107)⟩⟩,⟨⟨⟨Z261,Z4081,Z261,Z261⟩,Z1519,Z2367,Z3317⟩,⟨Z694,Z1724,Z2588,Z3645⟩,⟨(R u91 Z967 91),(R u101 Z1901 101),Z2806,Z3840⟩,⟨(R u85 Z1170 85),Z2143,(R u60 (R u57 Z3000 57) 60),(R (R Z3971 u79 79) u107 107)⟩⟩,⟨⟨⟨Z400,Z4102,Z400,Z400⟩,Z1544,Z2387,Z3410⟩,⟨Z779,Z1762,(R Z2642 u123 123),Z3696⟩,⟨(R Z1037 u92 92),(R u101 Z1940 101),(R u120 Z2897 120),Z3879⟩,⟨(R u120 Z1226 120),Z2225,(R u121 Z3132 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4033,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1336 u92 92),(R u101 Z2310 101),(R Z3207 u128 128)⟩,⟨⟨(R u76 Z500 76),(R Z4126 u107 107),(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1603 u79 79),Z2460,Z3506⟩,⟨(R Z827 u79 79),Z1839,(R u120 Z2686 120),Z3759⟩,⟨(R u21 Z1078 21),Z2016,(R u57 Z2929 57),Z3913⟩⟩,⟨⟨⟨Z160,Z4067,Z160,Z160⟩,(R u85 Z1481 85),Z2347,(R Z3263 u123 123)⟩,⟨⟨Z622,Z4148,Z622,Z622⟩,(R (R Z1658 u92 92) u128 128),(R Z2537 u81 81),Z3598⟩,⟨Z926,Z1870,Z2773,Z3791⟩,⟨(R u21 Z1130 21),(R u57 Z2070 57),(R u60 (R u57 Z2950 57) 60),Z3955⟩⟩,⟨⟨⟨Z291,Z4085,Z291,Z291⟩,Z1529,Z2371,Z3322⟩,⟨Z713,Z1732,Z2592,Z3654⟩,⟨(R (R Z985 u67 67) u81 81),(R u37 Z1908 37),(R Z2830 u56 56),Z3860⟩,⟨Z1190,Z2165,(R u57 Z3011 57),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4106,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1550,Z2394,Z3418⟩,⟨Z786,Z1773,Z2647,Z3712⟩,⟨(R Z1041 u92 92),(R u37 Z1961 37),(R (R u120 Z2909 120) u128 128),Z3883⟩,⟨Z1235,(R u60 Z2231 60),(R u121 Z3144 121),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4020,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 (R u91 Z1274 91) 121),Z2260,Z3178⟩,⟨⟨Z466,Z4113,Z466,Z466⟩,Z1562,Z2411,Z3462⟩,⟨Z797,Z1788,(R u60 Z2656 60),Z3719⟩,⟨(R u21 Z1057 21),(R u37 Z1974 37),(R u57 Z2916 57),(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4039,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 (R u75 Z1381 75) 91),Z2325,Z3231⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,(R u28 Z1625 28),Z2472,Z3521⟩,⟨Z883,Z1848,(R u37 (R u21 Z2710 21) 37),Z3769⟩,⟨(R u21 Z1085 21),(R u120 Z2043 120),(R u121 Z2939 121),Z3943⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4072,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1500,Z2356,(R u60 Z3271 60)⟩,⟨⟨Z671,Z4159,Z671,Z671⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3614⟩,⟨(R Z933 u81 81),(R u101 Z1890 101),(R u120 Z2792 120),Z3820⟩,⟨(R u85 Z1157 85),Z2117,(R u57 Z2956 57),(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z308,Z4090,Z308,Z308⟩,Z1537,Z2376,Z3337⟩,⟨Z723,Z1753,Z2616,Z3665⟩,⟨Z1016,(R u101 Z1932 101),(R u120 Z2841 120),Z3866⟩,⟨Z1216,Z2191,(R u60 Z3073 60),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4024 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u28 Z1300 28),(R (R Z2270 u107 107) u124 124),Z3182⟩,⟨⟨Z479,Z4117,Z479,Z479⟩,(R u91 Z1580 91),(R (R Z2433 u79 79) u107 107),Z3475⟩,⟨(R u76 Z815 76),(R (R Z1817 u67 67) u107 107),(R u120 Z2674 120),Z3735⟩,⟨(R u85 Z1064 85),(R u101 Z1987 101),(R u57 Z2921 57),Z3904⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u60 (R u28 Z1409 28) 60),Z2335,Z3235⟩,⟨⟨(R u76 (R u75 Z596 75) 76),Z4139,(R u76 (R u75 Z596 75) 76),(R u76 (R u75 Z596 75) 76)⟩,Z1640,(R Z2485 u128 128),Z3559⟩,⟨Z908,Z1855,(R u101 (R u85 Z2736 85) 101),Z3778⟩,⟨(R u85 Z1106 85),(R u120 Z2051 120),(R u121 Z2943 121),Z3948⟩⟩,⟨⟨⟨Z186,Z4078,Z186,Z186⟩,Z1515,Z2362,Z3280⟩,⟨Z683,(R u101 (R u65 Z1704 65) 101),Z2567,Z3632⟩,⟨Z943,(R u101 Z1895 101),Z2796,Z3830⟩,⟨(R u85 Z1167 85),Z2140,(R u121 Z2980 121),(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z360,Z4099,Z360,Z360⟩,Z1541,Z2382,Z3390⟩,⟨(R Z747 u11 11),Z1759,Z2630,Z3680⟩,⟨Z1022,(R u101 Z1937 101),(R u120 Z2886 120),Z3875⟩,⟨(R u120 Z1221 120),(R Z2195 u11 11),(R u57 Z3112 57),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4028,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1332,Z2299,Z3204⟩,⟨⟨(R u76 Z497 76),Z4123,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1588,Z2457,Z3500⟩,⟨(R u76 Z820 76),Z1822,(R u120 Z2680 120),Z3749⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1997 101),(R u57 Z2926 57),(R Z3908 u107 107)⟩⟩,⟨⟨⟨Z141,Z4049,Z141,Z141⟩,(R u21 Z1461 21),Z2343,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4143,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,(R (R Z1655 u92 92) u128 128),(R u57 Z2490 57),Z3566⟩,⟨Z923,Z1867,Z2753,Z3786⟩,⟨(R u85 Z1110 85),Z2059,(R u60 (R u57 Z2947 57) 60),Z3952⟩⟩,⟨⟨⟨Z262,Z4082,Z262,Z262⟩,Z1520,Z2368,Z3318⟩,⟨Z697,Z1726,Z2589,Z3647⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),Z2823,Z3854⟩,⟨Z1180,Z2154,(R u60 (R u57 Z3001 57) 60),(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z401,Z4103,Z401,Z401⟩,Z1545,Z2388,Z3412⟩,⟨Z780,Z1763,(R Z2644 u123 123),Z3707⟩,⟨Z1038,Z1958,(R (R u120 Z2906 120) u128 128),Z3880⟩,⟨(R u120 Z1227 120),(R u60 Z2226 60),(R u121 Z3137 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1337 u92 92),(R u101 Z2311 101),(R Z3208 u128 128)⟩,⟨⟨(R u76 Z501 76),(R Z4127 u107 107),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1606,Z2461,Z3508⟩,⟨(R u21 (R u1 Z836 1) 21),Z1842,Z2689,Z3760⟩,⟨(R u21 Z1080 21),Z2029,(R u121 Z2931 121),Z3916⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4068,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u85 Z1482 85),Z2348,(R u60 Z3265 60)⟩,⟨⟨(R Z643 u5 5),Z4149,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1659,Z2541,Z3599⟩,⟨Z927,(R u37 Z1879 37),(R Z2776 u56 56),Z3810⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),(R u57 Z2951 57),Z3956⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4086,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1530,Z2372,Z3327⟩,⟨Z718,Z1735,Z2593,Z3656⟩,⟨Z989,(R u37 Z1910 37),(R u120 Z2837 120),Z3861⟩,⟨Z1194,Z2166,(R u57 Z3013 57),(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4107,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1551,Z2395,Z3420⟩,⟨Z787,Z1774,(R u60 Z2649 60),Z3713⟩,⟨(R u21 Z1044 21),(R u37 Z1969 37),(R (R u120 Z2910 120) u128 128),Z3885⟩,⟨(R u57 Z1245 57),Z2234,Z3155,Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

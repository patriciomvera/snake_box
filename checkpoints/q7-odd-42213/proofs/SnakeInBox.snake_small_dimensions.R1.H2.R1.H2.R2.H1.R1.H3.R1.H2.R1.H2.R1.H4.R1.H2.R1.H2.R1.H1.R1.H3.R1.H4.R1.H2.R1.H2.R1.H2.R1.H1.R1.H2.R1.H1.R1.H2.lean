import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2506713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214632502) (lf 57349) (lf 57349)) (lf 25841275035655) (lf 745551) (lf 3473689)) (node (node (lf 110511187370117) (lf 983147) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 51132995510293) (lf 3227975)) (node (lf 1237015) (lf 66524279136281) (lf 123710025097375) (lf 3506559)) (node (lf 981886983952621714) (lf 96716463925156082222497824) (lf 16040911023) (lf 15771877406))) (node (node (node (lf 2483101701) (lf 13422362691) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 7315497029) (lf 3244321)) (node (lf 112710479126669) (lf 26941189333009) (lf 122060287959190) (lf 3490133)) (node (lf 87421443301523) (lf 12685107355) (lf 106993846205060452603936802) (lf 86871619387416)) (node (lf 52229017165847) (lf 55531042054213) (lf 679987) (lf 1335380))) (node (node (node (lf 4764803079) (lf 13422461000) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 14027448519) (lf 3309867)) (node (lf 44531361898505) (lf 12953460881) (lf 14967087323) (lf 3309923)) (node (lf 7896026205551422750854) (lf 12684992669) (lf 127558852591782) (lf 15771828248)) (node (lf 53328528793617) (lf 98531217821735768159698950) (lf 1720442135247568958) (lf 105564391079976))) (node (node (node (lf 13745036271621) (lf 14362116182) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 123709085556937) (lf 3522871)) (node (lf 29139004497941) (lf 1499191) (lf 15101304989) (lf 3359091)) (node (lf 32437673631771) (lf 96111964126363120197550110) (lf 128108541313192) (lf 126454307012636)) (node (lf 1351843) (lf 12101532530700077023300) (lf 3547567) (lf 13422362676)))) (node (node (node (node (lf 1106053) (lf 12214796342) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 1794253) (lf 3277083)) (node (lf 110512261177481) (lf 7449600047) (lf 12544200348022960848916) (lf 3457353)) (node (lf 47830836387863) (lf 31339638497305) (lf 1004422578034032798) (lf 92368640737296)) (node (lf 51129505521685) (lf 106115624304816) (lf 16040960177) (lf 426019))) (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 57727112241189) (lf 14027432077) (lf 3309861)) (node (lf 918828892453707908) (lf 11215908654132681342992) (lf 123709622509721) (lf 3424599)) (node (lf 100615985504407) (lf 35738222026805) (lf 13134568226422340206660) (lf 10200973336)) (node (lf 86441664369572614550765582) (lf 97926090784102505085681668) (lf 1007707) (lf 15033720928))) (node (node (node (lf 10134560903) (lf 126457259802696) (lf 10134560903) (lf 10134560903)) (lf 876603) (lf 16040714439) (lf 3277107)) (node (lf 792713258540826760) (lf 3959873587) (lf 1810525) (lf 3457381)) (node (lf 10330428896601853558792) (lf 4362592315) (lf 57731273498697) (lf 10940022812)) (node (lf 53328528777233) (lf 118210990497927) (lf 8120967233) (lf 11274977320))) (node (node (node (lf 40133852274697) (lf 15033204832) (lf 40133852274697) (lf 40133852274697)) (lf 4094009357) (lf 14027432081) (lf 3277117)) (node (lf 46732801155093) (lf 11437260579666835849238) (lf 53332690001999) (lf 3375481)) (node (lf 10404369013426366930962) (lf 106115691372703) (lf 876643) (lf 92369580261406)) (node (lf 55528357437477) (lf 12101532530700077006856) (lf 3326217) (lf 819252)))) (node (node (node (node (lf 1204359) (lf 12885590080) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 1925327) (lf 3490077)) (node (lf 7379454317793767399558) (lf 16040468655) (lf 1540282755446358086) (lf 3260747)) (node (lf 30238650327059) (lf 66524279021593) (lf 123709890961617) (lf 13087408144)) (node (lf 85837127663781805736230924) (lf 565315) (lf 130857723297968) (lf 12885426211))) (node (node (node (lf 13221568645) (lf 1597540) (lf 13221568645) (lf 13221568645)) (lf 89464347826477860678582280) (lf 1695823) (lf 3408169)) (node (lf 9961593105864873598982) (lf 12953460911) (lf 123159866687640) (lf 3359067)) (node (lf 118209782161559) (lf 33538661785629) (lf 1892455) (lf 13087473688)) (node (lf 18144022470681) (lf 1630279) (lf 15839494332) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 14362001492) (lf 13355901063) (lf 13355901063)) (lf 1532077) (lf 53331750395977) (lf 3424565)) (node (lf 82814444134824463330082835) (lf 29140480991253) (lf 53332555767837) (lf 3457383)) (node (lf 119307280507017) (lf 4362592303) (lf 66527500738633) (lf 105563585773596)) (node (lf 87046201075363972919820312) (lf 127008023044231) (lf 3227907) (lf 126455112319016))) (node (node (node (lf 79791760533807327459983364) (lf 15033368672) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906250925) (lf 15101206673) (lf 3440961)) (node (lf 46732801122309) (lf 12282282134) (lf 52232909938719) (lf 3506553)) (node (lf 120407060603027) (lf 864796144299262110) (lf 1941613) (lf 10603749406)) (node (lf 55528894341157) (lf 119310502109321) (lf 3244303) (lf 983092)))) (node (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (lf 127004935774343) (lf 1679437) (lf 3490079)) (node (lf 42333143965709) (lf 12819226767) (lf 122610110881943) (lf 3375445)) (node (lf 47830836371463) (lf 8254890043) (lf 123709958095056) (lf 9664495632)) (node (lf 990895282651873428) (lf 1614019) (lf 1007715) (lf 1597603))) (node (node (node (lf 7231862348606289805445) (lf 1597547) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 6375989319) (lf 3162411)) (node (lf 783713206245908614) (lf 12953460909) (lf 8255152219) (lf 3342685)) (node (lf 118209782210711) (lf 12685107357) (lf 13208364209916567142438) (lf 123155503644696)) (node (lf 18144022437905) (lf 47833655336967) (lf 909407) (lf 983075))) (node (node (node (lf 40133315338247) (lf 876628) (lf 40133315338247) (lf 40133315338247)) (lf 1532067) (lf 14027448521) (lf 3359031)) (node (lf 1220629) (lf 11363464596172608782356) (lf 123709890977949) (lf 3244399)) (node (lf 972861642219094152) (lf 34638307647519) (lf 15638257865) (lf 10469670940)) (node (lf 303139) (lf 44535120453701) (lf 3326211) (lf 12214255668))) (node (node (node (lf 110511187370119) (lf 983140) (lf 110511187370119) (lf 110511187370119)) (lf 15906218125) (lf 6107619411) (lf 3178821)) (node (lf 85772108734610) (lf 31339772813337) (lf 123710025195735) (lf 3416479)) (node (lf 120409073868947) (lf 4362592317) (lf 1957999) (lf 123155906297886)) (node (lf 94569275629730) (lf 8560262138234951729288) (lf 3211543) (lf 109963377180726))))) (node (node (node (node (node (lf 548869) (lf 126456051843126) (lf 548869) (lf 548869)) (lf 56628003282983) (lf 876635) (lf 3490073)) (node (node (lf 110512261111941) (lf 1925240) (lf 110512261111941) (lf 110512261111941)) (lf 4228243495) (lf 1531274456545771588) (lf 3342663)) (node (lf 30238247673875) (lf 35737953542185) (lf 122610245099679) (lf 85771570872336)) (node (lf 1286173) (lf 106115691421873) (lf 1076488969238724782) (lf 10604183582))) (node (node (node (lf 4630585349) (lf 13423370312) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 7315628109) (lf 3326241)) (node (lf 112710479093893) (lf 35737416622097) (lf 118761685827734) (lf 3539285)) (node (lf 100615582834835) (lf 12819325083) (lf 57731139264549) (lf 10200834072)) (node (lf 52231030448159) (lf 46734143692805) (lf 1666398938913718322) (lf 14362001443))) (node (node (node (lf 2617434119) (lf 117661166649416) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 14966989007) (lf 3326251)) (node (lf 44532435656713) (lf 3691421747) (lf 14832853147) (lf 3342691)) (node (lf 1253401) (lf 864795044787617948) (lf 130857387475110) (lf 10201530392)) (node (lf 18143888220177) (lf 118211393167559) (lf 991329) (lf 11274838056))) (node (node (node (lf 22541666164741) (lf 126458199326806) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 14027432137) (lf 3359035)) (node (lf 46731190542357) (lf 11437260579666835947558) (lf 14832738461) (lf 3391859)) (node (lf 50029859676187) (lf 106115691405495) (lf 1925227) (lf 15771861020)) (node (lf 1368227) (lf 12101424440460528091144) (lf 3383707) (lf 688180)))) (node (node (node (node (lf 1204357) (lf 12885450816) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 1925325) (lf 3326235)) (node (lf 110512261243017) (lf 91277957943850287122137102) (lf 1531274456545656852) (lf 3490121)) (node (lf 30238247673863) (lf 66524279119913) (lf 1843297) (lf 9664102416)) (node (lf 51131384602653) (lf 12953567408) (lf 15906709713) (lf 1335348))) (node (node (node (lf 9463472261) (lf 15033172035) (lf 9463472261) (lf 9463472261)) (lf 57727112224777) (lf 14832738501) (lf 3211559)) (node (lf 1171471) (lf 106114751783081) (lf 119311441666201) (lf 3473751)) (node (lf 118208171548823) (lf 33539064504349) (lf 13134568226422340206628) (lf 100065759117336)) (node (lf 999886538786652302) (lf 97926681079912863791333380) (lf 1007675) (lf 819235))) (node (node (node (lf 13355786375) (lf 13422649416) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 3309875)) (node (lf 936845489248256136) (lf 3691405331) (lf 53332555817045) (lf 3506533)) (node (lf 10330428900450345598984) (lf 35738356211759) (lf 57731273498665) (lf 92369446043676)) (node (lf 35736342700049) (lf 127007083520135) (lf 3162371) (lf 117659019165736))) (node (node (node (lf 40134926016521) (lf 126458870415456) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 15101206729) (lf 3309885)) (node (lf 29139004465157) (lf 104465886920854) (lf 6510338135) (lf 3408249)) (node (lf 87421711769747) (lf 106115691307167) (lf 1007723) (lf 10603626526)) (node (lf 29139809902597) (lf 119311039013063) (lf 3178765) (lf 15435874356)))) (node (node (node (node (lf 1335431) (lf 117660629778496) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1794243) (lf 3522845)) (node (lf 7379454317793767399556) (lf 12819226791) (lf 1540282755446358038) (lf 3293515)) (node (lf 47830836371475) (lf 1531963) (lf 1013431976714764496) (lf 109960827043856)) (node (lf 121506572230805) (lf 581699) (lf 130857723101360) (lf 12886237248))) (node (node (node (lf 11074117765) (lf 15435874371) (lf 11074117765) (lf 11074117765)) (lf 89464347826477860678565896) (lf 5436465223) (lf 3457321)) (node (lf 96217938927759) (lf 106114751766697) (lf 119311374549144) (lf 3178845)) (node (lf 118209782145171) (lf 11658630518499585654812) (lf 13208364209916567371846) (lf 109961363914776)) (node (lf 18144022470673) (lf 47834058006599) (lf 1007727) (lf 1925155))) (node (node (node (lf 13356032135) (lf 15033172052) (lf 13356032135) (lf 13356032135)) (lf 1925293) (lf 53331750363153) (lf 3473717)) (node (lf 10134659219) (lf 31339638464533) (lf 51132995575837) (lf 3178861)) (node (lf 84122707067016) (lf 4362592287) (lf 66527500738601) (lf 10469531676)) (node (lf 87046201075363972919820304) (lf 7896134315035445444742) (lf 3252619) (lf 11275165736))) (node (node (node (lf 79791760605864921497911300) (lf 15435874404) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906218149) (lf 5839167571) (lf 3506497)) (node (lf 83417800140907063963435012) (lf 104465886920854) (lf 6376054863) (lf 3539321)) (node (lf 120409073885339) (lf 860289795624386718) (lf 1639370194860736556) (lf 13087522846)) (node (lf 55528894275589) (lf 8560262142083443769540) (lf 3522833) (lf 105565330604086)))) (node (node (node (node (lf 873787397950718084) (lf 12885778496) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875364007) (lf 5436448837) (lf 3522847)) (node (lf 9887797121270329483268) (lf 16040583343) (lf 122609976533143) (lf 3391829)) (node (lf 47832447049751) (lf 4228341787) (lf 123709958062288) (lf 15771762704)) (node (lf 990895282651873420) (lf 1630403) (lf 1007667) (lf 13422362659))) (node (node (node (lf 1006706695) (lf 1925315) (lf 1006706695) (lf 1006706695)) (lf 1044928033423917192) (lf 7449731143) (lf 3195179)) (node (lf 927837190414786694) (lf 106114751733905) (lf 6241869851) (lf 3318163)) (node (lf 118209782145159) (lf 106115557073053) (lf 130857454854342) (lf 10201366552)) (node (lf 35736342749209) (lf 56630687948871) (lf 778303) (lf 1335416))) (node (node (node (lf 22541666164743) (lf 1925204) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 15101206735) (lf 3408183)) (node (lf 29139004465171) (lf 11363446580124630417428) (lf 14832853149) (lf 3285391)) (node (lf 118757524684936) (lf 4228309039) (lf 15638257833) (lf 117658213859356)) (node (lf 319523) (lf 40136939708425) (lf 3350935) (lf 12885426228))) (node (node (node (lf 110512261111943) (lf 15435915366) (lf 110512261111943) (lf 110512261111943)) (lf 1433647) (lf 5839151123) (lf 3227973)) (node (lf 83572884127876) (lf 66524279136309) (lf 123710025195679) (lf 3359103)) (node (lf 837756402579759250) (lf 35738221944865) (lf 7449927759) (lf 10604019742)) (node (lf 94569074278532) (lf 8560262142083443769480) (lf 3277079) (lf 12214501430))))) (node (node (node (node (node (lf 155655) (lf 12214689846) (lf 155655) (lf 155655)) (lf 30239321546759) (lf 12175328519692063703106) (lf 3522841)) (node (lf 92919001391241) (lf 3154436111) (lf 1531274456545771540) (lf 3375433)) (node (lf 47830433718291) (lf 35737953542169) (lf 122609976598687) (lf 86871082516496)) (node (lf 51129237069845) (lf 106115624304816) (lf 16040960233) (lf 11274616867))) (node (node (node (lf 2483200005) (lf 688195) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 7315496973) (lf 3178789)) (node (lf 918828891648401540) (lf 35737416605737) (lf 122060220711062) (lf 3359063)) (node (lf 118207768879251) (lf 104466222637210) (lf 55531981545509) (lf 10939990040)) (node (lf 86441664234464075638292494) (lf 55531042086981) (lf 8121032761) (lf 14362632278))) (node (node (node (lf 4764917767) (lf 123158724870216) (lf 4764917767) (lf 4764917767)) (lf 483375) (lf 16040730831) (lf 3457327)) (node (lf 82209907429028706310520840) (lf 3959857203) (lf 14967070875) (lf 3375461)) (node (lf 10330320810210796666888) (lf 1564735) (lf 1908841) (lf 86871887822876)) (node (lf 35736342732825) (lf 127007486189767) (lf 991297) (lf 13087604776))) (node (node (node (lf 40133852209157) (lf 15772336214) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 15101206733) (lf 3178813)) (node (lf 29138736029701) (lf 11437260579666835947542) (lf 1826911) (lf 3539315)) (node (lf 10404368998033204142098) (lf 106115691405471) (lf 893035) (lf 10469965852)) (node (lf 1351717) (lf 12101532526851584983048) (lf 3178761) (lf 14362001460)))) (node (node (node (node (lf 1335429) (lf 13087801408) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 1695939) (lf 3375389)) (node (lf 7379382255801213173892) (lf 11879702695) (lf 1761367) (lf 3162443)) (node (lf 47830433718279) (lf 66524279119897) (lf 12986944728738600452128) (lf 105562780467216)) (node (lf 85837127537679366701088780) (lf 12953551024) (lf 15906513073) (lf 12214255651))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (lf 89464347826477860678582308) (lf 15906480325) (lf 3309863)) (node (lf 25840603766799) (lf 11879702697) (lf 123709622395033) (lf 3490135)) (node (lf 100615582834823) (lf 35738221977645) (lf 13134550210374361710628) (lf 105563317338136)) (node (lf 999903581552459926) (lf 112163609419970) (lf 8255135803) (lf 1335396))) (node (node (node (lf 11208351879) (lf 15772221512) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 1712209) (lf 3375413)) (node (lf 936845489248239752) (lf 92484965266054652776169490) (lf 51133398294557) (lf 3539301)) (node (lf 10330428900450345582600) (lf 35738356211743) (lf 66527500755017) (lf 10469408796)) (node (lf 53328528744465) (lf 127008023109831) (lf 3187075) (lf 123156577386536))) (node (node (node (lf 40134926082057) (lf 15033262176) (lf 40134926082057) (lf 40134926082057)) (lf 7315234829) (lf 123709085524113) (lf 3211583)) (node (lf 46731190509573) (lf 12752183462) (lf 6510338079) (lf 3449251)) (node (lf 102815008792731) (lf 105015911309471) (lf 1941739) (lf 100066161770526)) (node (lf 55528894308389) (lf 114912455614601) (lf 3244301) (lf 876596)))) (node (node (node (node (lf 1597575) (lf 123158187999296) (lf 1597575) (lf 1597575)) (lf 127005338443943) (lf 1925339) (lf 3359007)) (node (lf 15944059559941) (lf 11745419407) (lf 1540278906820018198) (lf 3342667)) (node (lf 47832446984211) (lf 4228358203) (lf 1013431976714764496) (lf 9664364560)) (node (lf 846763051944411276) (lf 680003) (lf 130857454665904) (lf 1597475))) (node (node (node (lf 11074183301) (lf 15436636262) (lf 11074183301) (lf 11074183301)) (lf 792726454291169416) (lf 6376005711) (lf 3506473)) (node (lf 113810124972175) (lf 11879686313) (lf 1794139) (lf 3277149)) (node (lf 100615985488007) (lf 106115557187741) (lf 13208364209916567371814) (lf 10201235480)) (node (lf 35736342749213) (lf 56630151028807) (lf 1007711) (lf 1335403))) (node (node (node (lf 1122313) (lf 819284) (lf 1122313) (lf 1122313)) (lf 1532079) (lf 12396644407632502292496) (lf 3506485)) (node (lf 10403094675) (lf 33538661720085) (lf 12839366271999406604316) (lf 3244397)) (node (lf 972861642219094152) (lf 34638576148511) (lf 57731139051561) (lf 13087506460)) (node (lf 87046201075363972785569808) (lf 8486430125394151096454) (lf 3260675) (lf 15771959336))) (node (node (node (lf 110510650499207) (lf 876644) (lf 110510650499207) (lf 110510650499207)) (lf 12684992653) (lf 6107603027) (lf 3522881)) (node (lf 86321931657363) (lf 35737953558581) (lf 52232641437727) (lf 3187075)) (node (lf 102815008776339) (lf 1581121) (lf 1941709) (lf 109961766567966)) (node (lf 88255274378863047984037892) (lf 7969930299079227113608) (lf 3490067) (lf 12214362166)))) (node (node (node (node (lf 1089541) (lf 15772155968) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 6241787981) (lf 3178785)) (node (lf 9887797121271134789636) (lf 1450033) (lf 122060287959238) (lf 3424597)) (node (lf 47832446984199) (lf 94905178124558541550665754) (lf 123709823844560) (lf 9664659472)) (node (lf 990895282651824268) (lf 1613893) (lf 811091) (lf 13423108168))) (node (node (node (lf 1543577607) (lf 983107) (lf 1543577607) (lf 1543577607)) (lf 1044931881915957384) (lf 5302181903) (lf 3244331)) (node (lf 927837191354310790) (lf 12953460905) (lf 6376087635) (lf 3408225)) (node (lf 6715326495144419672198) (lf 12953559213) (lf 130857454854310) (lf 126454038577176)) (node (lf 53328528793625) (lf 56630687883271) (lf 8255168575) (lf 11274715176))) (node (node (node (lf 40133852209159) (lf 983124) (lf 40133852209159) (lf 40133852209159)) (lf 1053944579064430754) (lf 123709085573265) (lf 3473719)) (node (lf 46731190509587) (lf 11363464594523139899412) (lf 15101305037) (lf 3342703)) (node (lf 118757524668552) (lf 4228309023) (lf 128108608430249) (lf 123155772080156)) (node (lf 417827) (lf 57729259986953) (lf 3416479) (lf 548916))) (node (node (node (lf 110510650499205) (lf 15772467302) (lf 110510650499205) (lf 110510650499205)) (lf 3288719399) (lf 6107586579) (lf 3260741)) (node (lf 85771907383428) (lf 35737953558553) (lf 123710025162959) (lf 3383707)) (node (lf 981871590655615122) (lf 4362575921) (lf 13503516619794991923246) (lf 126454441230366)) (node (lf 1368103) (lf 8560262142083443753096) (lf 3375385) (lf 117659958689846))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15772074038) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 1679555) (lf 3162395)) (node (lf 110511187435657) (lf 7449468967) (lf 1531270608053633044) (lf 3408201)) (node (lf 30238650343447) (lf 66524816023605) (lf 1008928926708908190) (lf 10939924496)) (node (lf 51131384569883) (lf 12953567420) (lf 16040960209) (lf 11275624488))) (node (node (node (lf 4630683653) (lf 1597524) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 15906513101) (lf 3227941)) (node (lf 918828892453732493) (lf 35737416572945) (lf 123709622509769) (lf 3408215)) (node (lf 87421443301511) (lf 1548349) (lf 57731139018789) (lf 92369177608216)) (node (lf 86441664369572614550798358) (lf 55531042021381) (lf 206716307046456) (lf 15033172003))) (node (node (node (lf 4765048839) (lf 13422592072) (lf 4765048839) (lf 4765048839)) (lf 876591) (lf 14966972615) (lf 3178801)) (node (lf 82209907429036952849072140) (lf 3557187603) (lf 122060556427418) (lf 3391845)) (node (lf 10330428900450345598996) (lf 35738356244535) (lf 66527500755045) (lf 10469269532)) (node (lf 53328528777241) (lf 127008023060679) (lf 794689) (lf 109962437656616))) (node (node (node (lf 22541666230281) (lf 14362280022) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 123709085556881) (lf 3244349)) (node (lf 46730922074117) (lf 11437233557518980268054) (lf 53332690034775) (lf 3252619)) (node (lf 10404369013426501156891) (lf 106115691372719) (lf 909419) (lf 10940039198)) (node (lf 29140078370853) (lf 12101532530700077023240) (lf 3211529) (lf 15033172020)))) (node (node (node (node (lf 1597573) (lf 109964048269376) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 1794255) (lf 3440925)) (node (lf 7379454313395251101828) (lf 12819243183) (lf 52232641372183) (lf 3244363)) (node (lf 47832447000599) (lf 66524816023593) (lf 123710025212113) (lf 9664225296)) (node (lf 85837127663781805736280084) (lf 1597507) (lf 130857723298000) (lf 12215148598))) (node (node (node (lf 11074084997) (lf 819267) (lf 11074084997) (lf 11074084997)) (lf 89464347826474012186542088) (lf 15906480269) (lf 3375401)) (node (lf 43432789811215) (lf 106114751783057) (lf 123159866687688) (lf 3539287)) (node (lf 118207768879239) (lf 35738221977629) (lf 13134568226422339960868) (lf 10201096216)) (node (lf 999903581552427150) (lf 112163408068740) (lf 1810621) (lf 15435874339))) (node (node (node (lf 11208417415) (lf 13422755912) (lf 11208417415) (lf 11208417415)) (lf 1417379) (lf 53331750412361) (lf 3391797)) (node (lf 1543675923) (lf 31339638579221) (lf 53332555767885) (lf 3359079)) (node (lf 84122774184073) (lf 4362592311) (lf 66527500754985) (lf 100066027552796)) (node (lf 53330676293657) (lf 118211393151111) (lf 3195139) (lf 11275108392))) (node (node (node (lf 79790579942186610048679940) (lf 15772418144) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 14027399313) (lf 3350935)) (node (lf 46732801187861) (lf 12752183446) (lf 6376087639) (lf 3473785)) (node (lf 120407194837147) (lf 105015642808479) (lf 1958123) (lf 105563719991326)) (node (lf 55528088969221) (lf 119311039013061) (lf 3211535) (lf 1925172)))) (node (node (node (node (lf 1335443) (lf 12885721152) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1053962173398220994) (lf 3440927)) (node (lf 24740957921293) (lf 16040452263) (lf 1540282755446259734) (lf 3342673)) (node (lf 30238650327047) (lf 4094124083) (lf 123709958095064) (lf 123154966773776)) (node (lf 990878240020267148) (lf 811075) (lf 129757943038128) (lf 1335363))) (node (node (node (lf 13221798021) (lf 1925187) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 7449747535) (lf 3522857)) (node (lf 113810124955783) (lf 106114751766673) (lf 6376104027) (lf 3293533)) (node (lf 118208171532423) (lf 12953559227) (lf 13208337187768711561254) (lf 117657945423896)) (node (lf 53328528793629) (lf 56630687899719) (lf 1007679) (lf 1925283))) (node (node (node (lf 22541129293831) (lf 15435874388) (lf 22541129293831) (lf 22541129293831)) (lf 1925295) (lf 123709085573321) (lf 3522869)) (node (lf 10403111059) (lf 11363464596172608782372) (lf 15101305051) (lf 3342701)) (node (lf 118757524684948) (lf 4228341815) (lf 66527500509225) (lf 109961632350236)) (node (lf 1335331) (lf 1646665) (lf 3293443) (lf 11275272232))) (node (node (node (lf 92919001325703) (lf 1925220) (lf 92919001325703) (lf 92919001325703)) (lf 15906349229) (lf 5704933395) (lf 3547567)) (node (lf 86321931657349) (lf 31339772813353) (lf 6376054815) (lf 3219847)) (node (lf 120409073901723) (lf 35738356260897) (lf 1941677) (lf 10603888670)) (node (lf 88255274414894044026257412) (lf 8560226109437932765320) (lf 3178773) (lf 13087719478)))) (node (node (node (node (lf 1409359877) (lf 12885884992) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 6241755205) (lf 3211553)) (node (lf 86321394720901) (lf 35737416622121) (lf 999917878962077846) (lf 3473749)) (node (lf 84022336846697872777953286) (lf 12819341499) (lf 6913040483) (lf 85772107743256)) (node (lf 1302559) (lf 46734412161093) (lf 811059) (lf 688163))) (node (node (node (lf 2617319431) (lf 1597560) (lf 2617319431) (lf 2617319431)) (lf 1044931881915941000) (lf 7449862223) (lf 3260715)) (node (lf 26939175854089) (lf 11879653521) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 7895918115861830975622) (lf 12953559197) (lf 1071984270166769830) (lf 10201423896)) (node (lf 35736342749201) (lf 98531217785703672605851654) (lf 7449862207) (lf 100066832859176))) (node (node (node (lf 40134925950983) (lf 123159664394326) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 14027448465) (lf 3506487)) (node (lf 46732801122323) (lf 11363464596172608667668) (lf 123709890863261) (lf 3482023)) (node (lf 1269787) (lf 4228243487) (lf 15638012073) (lf 10469802012)) (node (lf 811043) (lf 57729259970569) (lf 3514795) (lf 1597492))) (node (node (node (lf 92919001325701) (lf 15436021862) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 51132995625029) (lf 3342661)) (node (lf 85772108734596) (lf 66524279136297) (lf 123710025162911) (lf 3408255)) (node (lf 981886983818403986) (lf 4362477601) (lf 16040911055) (lf 10604077086)) (node (lf 30239724216359) (lf 647245) (lf 3408153) (lf 123157516910646))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1a442c4730925 0x3a416c46c78df2 0x1a92444c2c3110f 0x2236342888b8dfa) (w 0x17f4447c6fd0cb1 0xb0c0a382e51123 0xb8a44ac0e91127 0x7d4125835b03fe)) (q (w 0x17342e986250c7a 0x189600385cb0ba2 0x60244bc10f028d 0x22660cb819d0642) (w 0x124a2fec88b0bf9 0xb0c172489b8b42 0x11cc242489d8236 0x1bee37e86fa913f))) (q (q (w 0x127a450c11b0929 0x1702451c4fd0786 0xdac12e48a58b32 0x12b442748a786ca) (w 0x1a62454c74310e2 0x14ca455c6a50dfa 0x1bb430748a5914a 0x22ac24348ad8ca2)) (q (w 0x22c62398491115f 0x1b862f186e10b45 0x217a328c6ed0ca1 0x210a459c8450956) (w 0x22ce45984a9095a 0x22d636886df0d55 0x1a6a45bc59d0a59 0xbec16d48b98df2)))) (q (q (q (w 0x64445682dc9177 0x22f610b8540915b 0x1a7245fc3c70945 0x644244860f0dda) (w 0x183e27f84a08913 0x1a7640784ad1029 0x47a460c54710d1 0x194416f45f98bf2)) (q (w 0x972328c3810ce2 0xaf41c646718566 0x196632c82e29187 0x22ea462c46b0a39) (w 0x177c30848bb8586 0x190435d86928bbf 0xe12308c24b080a 0x176c32148c7857a))) (q (q (w 0x1be437546438496 0x167c29648c98c9e 0x233637c864e9197 0x20fe3dd883f0035) (w 0x138c467c5750b61 0x1a8435f865491a3 0x121c46ac2db11a7 0x236616182f511af)) (q (w 0x236e42784ab10cd 0x237636486df0d3d 0x1a8246fc52d090e 0x78c11d46a18d7e) (w 0x15c42d8423b83c2 0x238e45c86ea91c3 0x1b3a472c27104b9 0x157c11d46cf8dfa))))) (q (q (q (q (w 0x23a626e851291cf 0x92a475c5a1090d 0x171440a46418c82 0x23be261851691db) (w 0xbc2224c4490b05 0x10ac20b48f1842e 0x146c28e84470982 0x23ce15e838a8857)) (q (w 0x23d62bb82b50b2d 0x196a47bc5c50e59 0xb0c32782e50bba 0x6a2eec8bb05f6) (w 0x1e3a3b9c7670ee6 0x8f247cc1e305e2 0xe3247dc55f057a 0x21c0aa48fd867e))) (q (q (w 0x240607b815c91ff 0xb62481c4eb0921 0x1b9c2e849058b42 0x2426003863d120f) (w 0x101400389070d1d 0x242e16182d6920f 0x240a486c6e70d1d 0x243e34c85e30d4a)) (q (w 0x1a6e34d86f90d0d 0x24460b784db098d 0xbd4489c2c305c5 0xce41a0825c922b) (w 0x24660f6852c922f 0x14a22ecc5db0bb1 0x1afc35645db8b3a 0x8b248dc65f0d5b)))) (q (q (q (w 0xd3c48a491d83da 0x13440778484922b 0x7b42aa852c923f 0x248e1b183869243) (w 0x249640b83a1101d 0x1242493c3270711 0xbe444e492988e6 0x246e48d82e69257)) (q (w 0x18d4345c6bf0d15 0x18162f08604925b 0xe341c5833b114d 0x24c61d08482925f) (w 0x1a499c0e30e99 0x19622e8c5d30ba2 0x243c24245d38bc6 0xa341c245e388e6))) (q (q (w 0x168424246598526 0x1fa249ac2db121f 0x1fe249bc7e10742 0x18da49cc8010742) (w 0x178433046378bc2 0x24ee10a825c8cc3 0x3a417c82c305b5 0x17862f08656927b)) (q (w 0x92a32bc9090495 0x85c3fc463d8c7a 0x1a3c20249098f8e 0x24fe0b784c68d1f) (w 0x17fa4a0c0550299 0xb6a327c64f0df2 0xd7444a494381d2 0x1b7c3444945820e)))))) (q (q (q (q (q (w 0x24ce07489328d13 0x17fa04fc09f0339 0x172c00349479172 0x1b7c31945cb8b9a) (w 0x225c2fe84948b9b 0x1252319c473021e 0xda41c3491b9236 0x252e2f089429293)) (q (w 0x25362428947028d 0x253e0ec81dd1285 0x181a072c0e50299 0x85c3e046078dea) (w 0x13442f149518fe6 0xa5405d45e381de 0x254e045815c8177 0x8b2448c891028d))) (q (q (w 0x1bf436249558c6e 0xb6c2cf852a92af 0x256e14a80bc92b3 0x257624a859d0a65) (w 0xe324afc0e30e9d 0xd8c1b3825d0572 0x5840b1861092c3 0x934128837092c7)) (q (w 0x1a6e34d83e886e3 0x12724b2c28d0715 0x4cc251496789f2 0xcd419d825c8267) (w 0xcee149838a866b 0x24942434969851a 0x14402982f092d7 0x223644683e492db)))) (q (q (q (w 0xbbc4b682930441 0x25b609884a305e2 0xe2c1c683670669 0x97419a892292df) (w 0x25be4b782b90562 0x25c626e84610a39 0x14a24b9c163097d 0x1bf430648dd91ba)) (q (w 0x58c4b9818f0d62 0xae4453447988f2 0x1b42306c387071a 0x24dc24346d18dbe) (w 0x25d61eb847312e7 0x23e24bbc4ff0a35 0x25b64b689798262 0x25ee22d84fd0a35))) (q (q (w 0x25f627c84d90a2d 0x258a4bfc0811201 0x166c2e040ad815a 0x26061d8854292c7) (w 0x55a364c6df0d91 0x229a4c1c15b005a 0x26161c3838d056e 0xbb24b0c961070d)) (q (w 0x222c37449878436 0x262e1b1825c9313 0x6624c6c16d0649 0x238c242498f82da) (w 0x14b44ab86a49323 0x147c1db83a1092a 0x227c455888492af 0x22ae158838a913f))))) (q (q (q (q (w 0x1a213c4270a39 0x13e424f45d98bb2 0x265603583e89327 0x25961b3896505d9) (w 0x121c2418185034d 0x1bf437686990c2e 0xe8424986a50d52 0x116c2ca418588e6)) (q (w 0x14d628f85348c2f 0x6ba33ac6770ce9 0xa561b782eb052a 0x14da146c28d05d5) (w 0x1aa61db86a58a3e 0x1bb6235855907f5 0x25e24cbc8a70715 0x259412e497985c2))) (q (q (w 0x1f6c4b2c33d066e 0x266618587ef061e 0x266e19e833704b9 0x1fbc18789610fb5) (w 0x2592187c9990616 0x1fc4181881f1106 0x207c4418961061e 0xc3e18787f10606)) (q (w 0xa361b3828d0715 0xbaa4ccc39d07e5 0x19dc30d499d86d2 0x1fc417f87d88c37) (w 0xc2c17b8808933f 0xc3c4cfc99f1343 0x1ca418887f0861f 0xc2c18487429347)))) (q (q (q (w 0x1eea4d1c9a3134b 0xc3e187878b0616 0x19ea376c3cb0dd9 0x19ee1d58405121a) (w 0x2ea486c04d12b5 0x15bc2c140bb809a 0xf561cd83d48b07 0xeb21e9c39b07a5)) (q (w 0xe641d743ad8732 0x228e25388a2875f 0x88a10fc1e3043d 0x78c110422383c6) (w 0x7ee0f081fa8443 0x11220fcc1e103f1 0x15942b944498ade 0x8360ed820c8ae7))) (q (q (w 0x83a108c1db0421 0x774166420f83b6 0xeae1c883aa859b 0xefa1e0c3930781) (w 0xe441d443bf8726 0x15f62b3857c8753 0x7d2290c5690a41 0x7640fb41f583b2)) (q (w 0x222617c888883ef 0x10aa354c5490d51 0xbe44a2442b8732 0x225617c8894928b) (w 0x25b223cc4f108f1 0x764312495b85c2 0x175e2eb80068c4b 0x1a2e7c5cf000d))))))) (q (q (q (q (q (q (w 0x17d406840078baa 0x175631c824a81a3 0x92a2fac63b0495 0x1914145424b8c7e) (w 0x18e632482cc8517 0xc72166c64b0599 0x1a34202431d8cc6 0x18fe34884048c77)) (q (w 0x1012322c6930809 0x1ac425f44058d2a 0x19263618520897f 0x168a290c6c10a41) (w 0x1b942d1464b8dc6 0x185637e86148b47 0x12fa18ec6fd0639 0x1be432544bf8dfa))) (q (q (w 0xa2e36f828a8c97 0x1862301c6bf0c05 0x1afc06846198d7e 0x184e33b861281a3) (w 0x17522f9c6770be5 0x1bd431d45d58dea 0x173e37b85ce8c77 0x189a2fac6f70be9)) (q (w 0x1b9c34046278dce 0x19de36d867c8cc7 0x92a003c6db000d 0x1b6c31f424b8db6) (w 0x19f635d86b68c7f 0x19122ebc6bb0bad 0x19bc30546458d76 0x17a633785e88c17)))) (q (q (q (w 0x6a311c66f0c45 0x103400d466f9076 0xe661cc801a881b 0x6a340c7950035) (w 0xe3c00d468d9072 0xe6e1cd801a871f 0x6a203c4070035 0x1f1400d44138826)) (q (w 0x1a4e418801a8d23 0x6a34ac8230035 0x203400d46b1904e 0x1aee3fb801a8d6f) (w 0x6a35fc8350035 0x20b400d46c18e62 0x1b6e3ef801a8d87 0x6a36fc7110035))) (q (q (w 0x6420b401b8eaa 0x1b8e3cc84168033 0x105a007c00f082d 0x1edc3714015802a) (w 0x19be3db866e882f 0x1a32340c1d70d01 0x1e5c1c7468d8f6a 0x19260ef8648871f)) (q (w 0x1a42290c1df0a41 0x1eb434946918f0e 0x1a563ce86948d27 0x1ada358c7a10d61) (w 0x1e3c35d46b78f26 0x1afe3d886be8d77 0x1b0a360c7250d81 0x1e2c36d46c38f52))))) (q (q (q (q (w 0x1b7e38386de8db7 0x255a00dc7490035 0x7b44ac46e38a92 0x1b9e0f6852e8dcb) (w 0x1bd60f688cb05ad 0x211a376c0790dd9 0x1be62ab86f78aa6 0x1bf616382c50cad)) (q (w 0x1c1e16f82d903d6 0x1bd646686c70de9 0x3c00a8019107d 0x48c41f47119106) (w 0x46c1724731825a 0x1984172434d869a 0xd7417d889c8eab 0x1e6646482d88f2b))) (q (q (w 0x1ede235855f07f5 0x125c23d83b90ba1 0x13c4322447b8926 0x15443ba47c589ea) (w 0x15443fc47df8ef6 0x154442047f79002 0x116c289480d90aa 0x1f842a887e89047)) (q (w 0x69c05681a8904f 0x262a056c1a9015e 0xe341c382af056e 0x20b61b3838a815f) (w 0x20c6057899b055e 0x32614782990191 0x241a41ac6790751 0x122a41cc47708ea)))) (q (q (q (w 0x251c245483b81c6 0xb624abc14d1197 0x23ae46688b911d6 0x80e10182090cad) (w 0xade15b82af04b9 0x14d24acc1030ba1 0x764116496d840e 0x140c488498b83b6)) (q (w 0x220c15b871c8a07 0xb2c17249118f76 0x23824d4c103134f 0x6435b49ab8992) (w 0xfa24d6c00f002a 0xb9a4d7c06d0742 0x14ac3d549b1840a 0x25624d9c1d903be))) (q (q (w 0x41c17249598216 0x26de282849e936b 0x26e61ca83910905 0x159431d86d30ae5) (w 0xaa42ea86469377 0x191e1e3849c8553 0x19fa4dec2650ae5 0xe4401383a90bb2)) (q (w 0x26fe2b4852a8753 0x14da4e0c27f05c5 0x9f429a49c3808a 0x39c0a649c58502) (w 0x1b2437749c780c6 0x1bbe28f85a70a56 0x121424583a51071 0x10c4e149c99372)))))) (q (q (q (q (q (w 0x272e30286f29387 0x26ea4e6c51f0a51 0x108c29749cf8846 0x15dc45349d1883e) (w 0x108e211852893a7 0x270a4eac3c70a75 0x11bc1fb49d78a3e 0x276e03683e693b3)) (q (w 0xe624dfc565137d 0x1b40a649dd806e 0x278610d82f293bf 0x1a4a4f1c025045d) (w 0x27960078019002a 0x6940d4831b02d1 0x27760f089dc93cf 0x27a617980530949))) (q (q (w 0x14a24d6c81d1359 0x112a4f5c5650ad2 0x2d422f857f079a 0x7f4179445f8a0a) (w 0xe6a4f6c1010a0b 0x274c2cb49ef8032 0xa9432049d38712 0x86c29e429f853e)) (q (w 0x27b411749f18b02 0x138c26d871093db 0x170c2e3881e89c7 0x27d6160838893e7) (w 0x274e160846f13a5 0x152c4b6843b0a6d 0xfea4fbc2070a3e 0x17024fcc559078e)))) (q (q (q (w 0x1c424fdc59b0af2 0x8c24fec45908c6 0x174c31742018402 0xae4158825c8ba7) (w 0x28061d884a493ff 0xf244f74a038202 0xa5c10f43c98786 0xfca10fc5410a76)) (q (w 0xfca018c3fb0062 0xdbc4c343fb875e 0x26e64dc8824930f 0x27be1a5820b05c5) (w 0x10de21b84330a65 0xe4c1c883e11041 0x111c24d83d2940b 0x115c28d405180a2))) (q (q (w 0x44047449b8a02 0x260c0ab815b01fa 0x25964b28960940f 0x1ef43eb83070f82) (w 0x1f5a504c7870faa 0x28243df87bd05f6 0x282e09881569413 0x128c27e804b07a9)) (q (w 0x4ac3074a0d8942 0x178416e460f8952 0x170c3eb4a0f83ca 0x284e09884a29423) (w 0x57250ac11b1109 0xeaa50bc1570092 0x221233cc5cb0cf2 0xe8441d4a199116))))) (q (q (q (q (w 0x13e02782209077 0x11ec082810d0bb1 0x14ca23dc68f080a 0x1a3a24bc497116a) (w 0x57c0c746278c4e 0x222c367895c916b 0x286e235859692bb 0x121a46ec8dd090d)) (q (w 0xe842454a1d8bb6 0x2886235851a943f 0x12f625b84bd0909 0x288e0ed81dd05c5) (w 0x1c3a512c10f0929 0x113423883e300d2 0x1ba2387c3910726 0xb0c16c4a27911e))) (q (q (w 0x28ae1a782e49453 0x51a516c0e1028d 0xf8a17ec2fd039e 0x1462517c519089a) (w 0xe4c5124a31889a 0x234c16c4a33872a 0x28de4818828946b 0x222c37085b51251)) (q (w 0x28e61cb83950726 0x5bc0b8814102a5 0x15406c80ef0ea6 0x1a1434c83e3090e) (w 0x208428c844d1472 0x12a42568829104a 0xe541c982c30a2e 0x20f42e1882b0722)))) (q (q (q (w 0x1f743fa84c50986 0x11ac25385128283 0x20bc2a8882102e3 0x1bac51985a71052) (w 0x121c34c88b91116 0xc041c8839501d2 0x130c262882507c7 0x1fd40a0872f0fba)) (q (w 0x170c4154141907a 0x50641e81410a27 0x15c441785510a51 0x146251cc3970722) (w 0x17144054a3b88e2 0x28fe2358820947b 0x2282520c5c51079 0x14ea450c3950726))) (q (q (w 0x154c2964a43878a 0x3c0518898948b 0x28e41b838f02fa 0x1fc1f285570f85) (w 0x22661c8839300aa 0xc84523c323070d 0x3540c98a4982fe 0x29262708a488327)) (q (w 0x12a441485b50921 0x35c1ca839302ae 0x293607782d89497 0x1a644458a4b0dc1) (w 0x120c1618397072a 0x20942648391072a 0x144c0c98a490fba 0x226644c88208327)))))))) (q (q (q (q (q (q (q (w 0x1fd40a081931479 0xe440f68a448327 0xf1c10f4a45872e 0x153c4108833043f) (w 0x29263e185450aae 0x146251bca371055 0x20a4257849109ca 0xe54374888b0726)) (q (w 0x293e19f85b09497 0x20ac26887531472 0xf842268a4b0952 0xe441c983d70aae) (w 0x2094378868b0d8e 0x292e37588b91372 0x28de25684ab146d 0xe541c98a4b1042))) (q (q (w 0x28da525c6e91116 0x1ba444583950726 0x54c02a8a2e946f 0x1254248810109ca) (w 0xe541c98829095e 0x1a2c374888b0722 0x23f2517c8210de2 0x13443a98a51857a)) (q (w 0x28bc254882b14a7 0x26e424380d9146e 0x22e41c88395104a 0x28be52587c30dd6) (w 0x22641c7808102b9 0x55c0ae80d7071e 0x28bc378868b1133 0x121a51bca3d0326)))) (q (q (q (w 0x22e44128a3701b2 0x28de1c883950dd6 0x13f427f80d70145 0x20ac254851702ae) (w 0x169c06c8a4914a6 0xe441ca89b9090e 0x28dc0c98a3d0282 0x292625485128147)) (q (w 0x3dc4c1812b02f9 0x292444c80d5071e 0x2094051869f0d12 0x1a2444c40a38282) (w 0x145c27284910d56 0x20ba06ac3950726 0x12b441081418aa2 0x139406c88b0871f))) (q (q (w 0xe4c1c7851701aa 0x169c41285130722 0x64c51b80a31052 0x35617d87dc8147) (w 0xfea051c7f50146 0xe3e2ba81938062 0xfee50d846b094e 0x20cc15e83c70a26)) (q (w 0x15142a885471042 0x29142d388290f86 0x222c36486eb1466 0x121c34c869f1172) (w 0xe54417882501d2 0x28c39783010722 0x28fa051c7dd0fea 0x1d54357470f8e1e))))) (q (q (q (q (w 0x28e0518a3c8eab 0x55244cc9550d99 0xae07b819d0056 0x1b324aac45d0a35) (w 0x28c41e4a378bc2 0x128422384a28147 0xe3414788e4947f 0xa3e41b8797070e)) (q (w 0xb0c08382f905c9 0x2926042815291cb 0x2392525c2c30c95 0xf3c24f48e586ba) (w 0x13740be8015026e 0x197a1e7c01109c2 0x3a4243449f8c32 0x6ba30cc391072a))) (q (q (w 0x1a40a54a53824e 0x26e626489b894ab 0x20f252bc0770479 0x155c2d34a598b86) (w 0x26e645c89b894b7 0xe5407188af1465 0x50450248af8722 0x145c22684ad1042)) (q (w 0x2dc5294a058a32 0x13740bf80150646 0x22843b88a050986 0x1a7c272888b0d12) (w 0xe4c24388b10d32 0x441c88395106e 0x1dc63a988af0e5e 0x1d4c3b880ef0fb9)))) (q (q (q (w 0x1fd441e80a3104a 0xa3a3b8ca591056 0x202c19f85b1148e 0x20ac3b884e11482) (w 0x10bc00a428f94b2 0xf8c0ce84c509fa 0x16c43ee882501f6 0x4441b84e1067e)) (q (w 0x5f23b8c72f0012 0x1f72450c4c509fe 0x44450882507c6 0xc8c05b81ae87c7) (w 0x5f40bf8015026e 0x22841f184c309ba 0x1cbc00888370ee2 0x20f41478829147a))) (q (q (w 0x296441587f50146 0x69c24f82e4816f 0x5f621385b0826f 0x60400a84e10642) (w 0x131427f84fd1142 0x5fe2548011106e 0x12a441b83cf0a2d 0x2dc254817f11de)) (q (w 0x20ac051828f1052 0x18643ee40a394b2 0x289435388b9016f 0xe4c2538829104a) (w 0x20920bfc7f5072a 0xaf42cb40b7816e 0x15142ab87c31472 0x1b24375870f0b4e)))))) (q (q (q (q (q (w 0x208434f88b90d12 0x5fc3fa8301016e 0x28ba05bc5c51016 0x169a0bfc6eb1372) (w 0x12b441080d50282 0x2dc3978a3d02fe 0x154c2d340b78fea 0xcec11b40d585fe)) (q (w 0x60627c84c682ff 0x22c3db842b07f9 0x11ac4178a450f86 0x5044108545106e) (w 0x3fc46883ae851f 0x27e41e3802d07e6 0x151c51288331052 0x11ac147882f0e5e))) (q (q (w 0xc9c2a281411042 0x1b2437582d90b4e 0x1a7c45c85e11116 0x36424386a30d32) (w 0xb0c1c883950726 0xc8641287dd05f6 0x20c1f98971075d 0x289441489f9078e)) (q (w 0x1a7c364828f0e5e 0xe441ca8393090e 0x151c4198545104a 0x11ac41785530f86) (w 0x6620a0c1411042 0xa3e077875309c2 0x222c37581410b4d 0xa3c24386991172)))) (q (q (q (w 0xbec0518391072a 0x2dc19088250fba 0x28d424340a38fea 0x5061c88395016f) (w 0x3bc3a9833f1479 0xb0c05183270282 0x20943ee87f505f6 0x28406640a3907a)) (q (w 0x28c28940a188d2 0x11ac1fe40a3907a 0x20dc3cb8964819b 0x56a0a0ca3d0146) (w 0x169a03cc12d00f2 0x1394518428f8dd6 0xb46168864a8643 0x20f21e7c4c10a0d))) (q (q (w 0x12c50941418282 0xf8e045815a8097 0x5d419243fd895a 0x11a60748896884f) (w 0x5400780190d61 0xaac338449f90b6 0x160415685908987 0x8f2283c5b1122e)) (q (w 0x1842289c215055a 0x83230cc35706b6 0x8362998537050e 0x19c606f80f10bb1) (w 0x3c00a80190d81 0x135c0c046c18e82 0x115c23080148303 0x1cbe18685a68e1f))))) (q (q (q (q (w 0x9723a9c89b05c9 0x6c45164771863e 0xd401682348f2f 0x1bf637e82d8805b) (w 0x222c17380470929 0x47437986e90cc2 0x10ce21983be8feb 0x46c32f86ad1109)) (q (w 0x272c2d34821913a 0x11cc3714829828e 0x7641d0852c8dc7 0x170c3dc483383be) (w 0x22764e5814c9137 0x1eba450c4710195 0x76c1d883c70d4a 0x22be033814c8d4b))) (q (q (w 0x1eba025c04b02b5 0x155c2a7879b043e 0xb9a10fc5450f0a 0x7740ed85a7144e) (w 0x5400c868091df 0x43c17349b9801e 0x4b403b81529397 0x2816173878c93f3)) (q (w 0x7740ed82f91395 0xbec2d349cb8f12 0x17144b287909427 0x272c3c687b303ae) (w 0x154c3d549cb911e 0x1e341a28a22944f 0x1e4447e8746945b 0xb6c14e837d01de)))) (q (q (q (w 0x18dc2f0898b05ae 0xc2c51385a70de6 0xdf63c481dd03b2 0xd141bc83870f21) (w 0x248c2614379864e 0x248e3d981d711fa 0x1e9c27088e11365 0x1e3449187910b92)) (q (w 0x3bc3a383791446 0x1b1c16b82db064e 0x169c37986eb0bc2 0x262e3c481d903ba) (w 0x1e343d981d712c9 0x1e24183879105f6 0x247c5288746945f 0x28b41c34a338f12))) (q (q (w 0x2312516c33f1246 0x28e63cd8a35895a 0x132451ec7ab0aa2 0x28b43a380ef090a) (w 0x28bc3c48a330f4e 0x22c25680cc945b 0xe743d585510f36 0x1eaa519c545090e)) (q (w 0x28f2520c79b0aa2 0x28cc077874709c2 0x28b43c885c90f4e 0xdf43c28a2f1316) (w 0x1c8c2398789111e 0x3bc3a3437d9396 0x1e2426484e1090a 0x272e19388e09317))))))) (q (q (q (q (q (q (w 0x12ba4a9c4ad12a5 0x28b60ab81530116 0x28e21bec37d0f71 0xc8c2614a338aae) (w 0x28cc3c288fd070e 0x170c3d3898b0332 0x3643c887b303ae 0x3bc19387470b8a)) (q (w 0xb6c16b85a70e46 0x19343748a2f129e 0x11cc0ec81dd06fa 0x29021bec7b90f12) (w 0x1e442e487a712a6 0xde4511878d1246 0xc9c3a38a270f0a 0x169c39180d901de))) (q (q (w 0x7744a782db05ae 0x1bac517878903b2 0x1a8c45c86610bc2 0xde63cf87b906fa) (w 0x14721bec08b02a9 0x192a221c5170886 0x234c24245c98b52 0x248e03f815c91a7)) (q (w 0x1e3434088ef043e 0x404098812f024a 0x1ee41bc87a302ae 0x1a062708a34843f) (w 0x77416d80d9043d 0x26e210fc78903b2 0x154441948ef8f66 0x4c450248338f72)))) (q (q (q (w 0x7740ed88bf0202 0x26620edc3790f46 0x1ebc2a3852d0d4a 0x77c0ec846b03b6) (w 0x1e9c3dc83790f46 0x1b24419879b1136 0x1934329888f0d9e 0x76e3cf87ab043e)) (q (w 0xd8c4cd84c30719 0x4c417882ef0426 0xc1c3c2878d0f22 0x75c0ed830b05f6) (w 0xde43d187890f66 0xc9c4d541d78f72 0x77e09288be83b7 0x16442cb84450b05))) (q (q (w 0x111644d87a6843f 0xde43d181d70952 0xc344a7879e83af 0xfea352c7890f72) (w 0x1ebc3c283c7057a 0x15442a385530f36 0x293c2b887ab1366 0x17143d3879109c2)) (q (w 0x1ee41bc87a30b86 0x1b342f086a487f7 0xfee0eb872307f6 0x1e162ba84650b2d) (w 0x15443cd84a71189 0x1e9c1bc87a30f56 0x2334375872f1136 0x3840ec81dd05b6))))) (q (q (q (q (w 0x1c8c18683fb0e8e 0x1e363dc878903ae 0x1e461bc897b0f45 0x23bc3c884a71481) (w 0x1cbc3c684dd09ae 0xde43d1889b0f4e 0x38416d88cd0dd6 0x1c8c18683fb0e8e)) (q (w 0x1e240ee87b903ae 0xa7447e41d783b2 0x77625588be83b3 0x23ba0bec4dd02f9) (w 0x145c4bd84dd09ae 0xde43d184450952 0xfec352872287f7 0x1d1e466828e888b))) (q (q (w 0xfec391830d088a 0x75c2a287890f72 0xc343a386a487f7 0x75c2a287890f72) (w 0x111619f88d083af 0x1374352c4650a39 0x13f427c88ef0e8f 0x1c8c44d87a70952)) (q (w 0xde43d183fb03ae 0xde61cb852083af 0x77a1cbc3970c91 0x12b437641df8956) (w 0x14862a3853487f7 0x144a29ac54713ad 0x151c37745138ab6 0x11a617c84688c93)))) (q (q (q (w 0x5fa376c555135d 0x156c283417f8556 0x24400480928a0f 0x3e400580fe8123) (w 0x24e2a5896c8017 0x3e62a7855310e5 0x3fe26584cf0809 0x121a265c51f1231)) (q (w 0x76c37342d185a2 0x22e436386f51262 0x154418585a70dd6 0x1c8e47586ea8ddf) (w 0x1e623c4c72f061a 0x195a3c6c72f061a 0x9fc18a80cf1386 0xb9c11682db05ae))) (q (q (w 0x198431b85e11226 0x195e0eb82070586 0x195c116826305ad 0x81c16186370bc2) (w 0xa242e9822c8caf 0x24c103854b138a 0x270c06785d68513 0xb6c29682e7004e)) (q (w 0x18bc46686c7111e 0xb8405182c30c62 0x81c2a581ed0a3e 0x7c16d45d383ae) (w 0x28c16185e10cae 0x10844de465785c2 0x195c366852d0a56 0x1b4c2e9822f045a)))))) (q (q (q (q (q (w 0x81c2a586410baa 0x7b416182890a3e 0xa260eb80930ace 0x11f62d6847d0b45) (w 0x20d22e9c4211375 0x11f42d185cb08ea 0x99414485d30b5a 0x14b429583db0842)) (q (w 0xb8405186570d9a 0x8b4049856713ee 0x152c29b822f0082 0x24e0eb851f040e) (w 0xb6a23ec3970dc1 0x1a6c24145a383e6 0x8ba2d6c4730742 0x19e2104c20900b6))) (q (q (w 0x13843a845d383ae 0x121c33880fe8caf 0x14b233cc1d71262 0x12ca34dc2db146e) (w 0x1b4e28b851908d6 0x17f60a385fd1109 0x1e4628f83b70a65 0x1e66180810f0291)) (q (w 0x27923cdc5c310d1 0x2407e479f90ee 0xeec48347a38022 0x75c4428491020a) (w 0x1eae1db84948f4f 0x1ebe08a82cb05cd 0x75c2e585f701e5 0x98613081f681e7)))) (q (q (q (w 0x17de44289890b4d 0x72638281c90e89 0x7240db81c10e05 0x3c00c86de8393) (w 0x1462381c71b002a 0x1b92382c46509be 0x1bcc37585e10d8e 0x1ece18580e90e5e)) (q (w 0x66414c82750ee1 0x65e0d681ab032e 0xefa13ac3c712cd 0xf8c50447718d06) (w 0x18423dcc4ad061e 0x20ce0eb84ef09e6 0x3a41ac2c5110d 0x1c1a443c46708ba))) (q (q (w 0x75c101470783ae 0x172e0eb85ca8407 0x173a003c1d7000d 0x75c41c45cf83ae) (w 0x17660eb85d89073 0x175a2e8c1d70ba1 0x75c32045d783ae 0x2b60eb80ac8c83)) (q (w 0x18f2321c1d70c85 0x75c2ea463d83ae 0x17d60eb85f48bab 0x2722125c1d70495) (w 0x75c308489b83ae 0xa7e0eb829e8c23 0xea2154c1d70551 0x75c4ac43a983ae))))) (q (q (q (q (w 0x11ee0eb847a918b 0x1bf230cc1d70c31 0x75c33846fd83ae 0x3d407b883e83af) (w 0x21840f687ca8ce3 0x14ac210857291df 0x241e0f6851f0996 0x17f248cc5cb0bc9)) (q (w 0x54361494f821e 0x25664378019001e 0x259e2ba84630b1d 0xf824b6c5d90809) (w 0xe324c4c44f0766 0xc2c52d498b866a 0x26be0f682da9333 0xbe11e802f046d))) (q (q (w 0x28224d9c1b11289 0x3843ac49b99346 0x12a428e49c581d2 0x9e413b819c9393) (w 0x24ee0f1893a84f3 0x9c41c449d78a7e 0xecc248427184ee 0x75c1cb427789e6)) (q (w 0x17e24f2c3b70772 0x4242fe45f98b9e 0x9541a149f78376 0xf442a04a05849a) (w 0x33c0794a238432 0x13a4273868e944f 0x28be1978a4c89cf 0xb92519c39f12d9)))) (q (q (q (w 0x28de16182f9021e 0x1b2416d859f1241 0x122c351869f0bc2 0x1324270876301de) (w 0x7b41d0856d0b62 0x1ac160871a9473 0x154414e86370466 0x169a51ec1ed0616)) (q (w 0x15441858a3d0de6 0x290610b8542947b 0x28f4522c2bd0fa9 0x26445094a3d9106) (w 0x85c432880708e6 0x15bc2ae853d13aa 0x22e449a4a479106 0x24d637986eb0bc2))) (q (q (w 0xc2c529c1ed0b4e 0x291e4418a470faa 0x65252cc5531489 0x19bc04380d7014a) (w 0x25fc50b815d02ae 0x3a407787410ec6 0x656205825301b2 0x15b452384c90b61)) (q (w 0x21340ca888314b2 0x27520cac383147a 0x11ac2c742538ab2 0x21da4bfc56d0ade) (w 0x24b41194195832a 0x1e7c1d081ed07d2 0xb04381845300d6 0x256414e87d50616))))))))) (q (q (q (q (q (q (q (q (w 0x220c20a840b0822 0x2912496c2bd109a 0x21344968a3d8aae 0x65442d492d9106) (w 0x163c1f5853a832b 0x15bc2a28a3d109a 0x7b443b43eb8ada 0x14f40fe8a47845a)) (q (w 0x169c37986370ade 0x220c3ea85590616 0x6541f5829d057a 0x28e449641959106) (w 0x1044205885b0f3e 0x6544268383082a 0x220c15e87d50616 0xfae0f68232832b))) (q (q (w 0xefa0cac1950fdd 0x1f52331c68f0cc6 0x1ba4509492d861e 0xb0c10382e3111e) (w 0x1e7a51cc54f0616 0x1bcc31b823303da 0x21340ad80551332 0x28e44038079025a)) (q (w 0x1044205830b0a9e 0xa745228345082a 0x1e63f7819510fa 0x5724ccc12305e1) (w 0x8c402a815b01a6 0x81c489865d0b9a 0xc2c2a78999100e 0x19bc15e87d50442)))) (q (q (q (w 0xd1412b829d00f2 0x220c3f7819510fa 0x153c2fb885a80f3 0x260c08088830616) (w 0x1e0443284f7148a 0x65443e83690262 0x34e03c89830fde 0x1734441854f148d)) (q (w 0xbdc10382e50cba 0x201c16182bd0faa 0x1e44c1810101a6 0x65443e8345053a) (w 0x81c48940798fde 0x102c2e1895881a7 0x16c2110c4150822 0x15b42b7858f0a22))) (q (q (w 0x220c03c83830442 0x158425682208a23 0x1e40ca82bd1106 0x7b449a40798a22) (w 0x102c2d884c90f3e 0x29142b684150822 0x3a42a3830d0e5e 0xe0c42d879f0fde)) (q (w 0x104420a80790d82 0x220c0ca887d0816 0x6560dc814a80f3 0x522110c0e90291) (w 0x144637983838c0a 0xb5c1ab826b0511 0x223c46682c301a6 0x1b1c295862f0d9e))))) (q (q (q (q (w 0x152c28f81ed0c62 0xbb402782ee8513 0x158644c852a809f 0x14c403c8257009d) (w 0x18be301879680f3 0xbdc337c2890459 0x7b403c8807040e 0x21dc2a5829d0fde)) (q (w 0x14fa03cc2bd0faa 0x1dc244cc1fd0762 0xe8442d47718bb2 0x28e62e188829333) (w 0x291617385a11449 0x24b62d382bd1259 0x21342e1897f10dd 0x220c4968545147a))) (q (q (w 0x1e7c03583ea925b 0x102c2a28559109a 0xf9a523c4150822 0x28f403582311132) (w 0x163c4bf844d109a 0x1f5418787ef148e 0x21bc16082bd0e06 0x15bc14e88830b86)) (q (w 0x15b420a84110816 0x1bcc31b807910fa 0x1e649686f10d16 0x2072205c30f1411) (w 0x1e603c858f8b8a 0x1a3a2c7c58f1105 0x220a3eac4cd09a6 0x15bc520407980f2)))) (q (q (q (w 0x12b4094815a9133 0xb54245492d8116 0x99c135852a92ff 0x81c0f6866e947b) (w 0xe84265466f8a96 0x1c648c80709483 0x2132029c05307a9 0x12a42568865076e)) (q (w 0x15bc03c85909233 0x79411b4a478ada 0x3a44754a598a56 0x7b416b4a5b860a) (w 0x297e51c886e94bb 0x11ac426899910ed 0x1e42b6856f0b26 0x1cbc378868b07d2))) (q (q (w 0x213438d80690fde 0x113452f846b08e2 0x15bc2c885930a8a 0x220c3a080790ada) (w 0x3a41d088ea8adf 0x7bc1d3852c8e37 0x1d06279840483df 0x17423c4c0e90f11)) (q (w 0x17624ccc63d040a 0x16c252fc105021a 0xb642648a61864e 0xfc5224a63890a) (w 0x21f2522c10f0082 0x11b4259487d9132 0x59a44cc5190a2e 0xd2432041678636)))))) (q (q (q (q (q (w 0xda41c5431b86a2 0x12a4506815a8693 0x6721a8c56f0262 0x79c3834a0d814a) (w 0x10ec2024a6585be 0x107c26685c10bb2 0x1214248859b0052 0x222c37d82d905be)) (q (w 0x46408985e11172 0x1bcc37586e911d6 0x13dc23985a70bee 0x3bc44188370ac6) (w 0xe8439185a68ac7 0x21dc4e483ed109a 0x55c07e81330b5e 0x12a4098815b1306))) (q (q (w 0x1e04077856310ca 0xd141b48763064e 0x1e41c588fd071a 0x216c2b788830fde) (w 0x158e2708a4e8267 0x1bac2f088b914c5 0x15b450984730de6 0x284a391c2c31106)) (q (w 0x220c16c88cd0dd6 0xdca41bc7ef0586 0x20dc19383890c1e 0x1d8c077872310ca) (w 0x216c09988070ac6 0x1e42b6825b04ae 0x21bc2c7856f0fde 0x22c41d088768267)))) (q (q (q (w 0xec448c887c84af 0x13dc12b425b8ade 0xd243b1878101de 0x213403c856d0ac6) (w 0x96c2b7885b095a 0x16b443b42578fde 0x1ee40ad884d00aa 0x1324226889f0202)) (q (w 0x3bc27b85170a36 0x1d8c42d87810a12 0x105420885630692 0x12342b780790ada) (w 0x207417d880704ae 0x102c44187ef060e 0x1ee4478835080f3 0x201c03c88650262))) (q (q (w 0x4cc20587ef05f6 0x1e6437856f1106 0x291a099c4710b25 0x1e651c80790a8a) (w 0x174212bc3a1116d 0x4340a4425b81e2 0x114513435180b6 0x222c23985f70922)) (q (w 0xdce0a085a70dd2 0x297c2ec83bd0929 0x92431c86e08823 0x72c03942498ad6) (w 0x18fc35a84d4882b 0x12f435c84d48a13 0x222c24a849114be 0x121c20f83910dd2))))) (q (q (q (q (w 0x1bac45c8473090a 0xfdc23584b08adb 0x100426a44b187f2 0x135420083be8adf) (w 0x297c0e286830d72 0x1540a4814d021a 0x50c24683b10962 0x163e52f8740877f)) (q (w 0x120a124c5690491 0x14044d64593874a 0x1b822d6c6d311a2 0x9f4108460f8b52) (w 0x146231cc22f0466 0x10e431d463f88da 0x12f426a856d0d66 0x11cc2428487083e))) (q (q (w 0x522391c6eb1172 0x1d8e52f85d900b6 0x3423c0c047045d 0xb2c0e181b902ce) (w 0x17a42ec80731352 0xe9c52284050c16 0x1e6425e841f0742 0x10e42428487112e)) (q (w 0x43c4428473144a 0xb2e27086d282cf 0x1b840fb82430599 0x18ac31484b90c72) (w 0xe5c03683b308f6 0x297c2e985cf0bae 0xe4c0868105021e 0x92420f888b0922)))) (q (q (q (w 0x434082810f000e 0x90e44584910726 0x7dc11882410421 0x174a0fbc63904c2) (w 0x4340828243076e 0x107c44584910726 0x276c21a84048487 0x297c00385d30492)) (q (w 0x123c082810f0722 0x18ac31481f68493 0x21b20fbc5cf0bae 0xf6c2e942618a2a) (w 0xf6c33d460b8046 0x12540a484390046 0x107c44284bd07b7 0x18a62398485090e))) (q (q (w 0xcca33dc5c50f81 0x7b416f82c5147a 0x147c37085c50fb6 0x135420084b90ee2) (w 0x1ee61c985d70cd6 0x43436385e10742 0x22e42428487083e 0xe4c3b186b90dd6)) (q (w 0x1ba444584730922 0x1bcc30285f7020a 0x8c23f7c1830b4e 0x171440b4807850e) (w 0x17023f7c7ef103b 0x250c2cd82ef068a 0x1fcc20281ed0876 0x12441c9881b0fb6))))))) (q (q (q (q (q (q (w 0x1ee426685c508e6 0x40437d86c70bc2 0x434242841f021e 0x12441c987630d72) (w 0x17dc08286e91116 0x121c1d086f30c0a 0x169c37588b908e6 0x20de2e287508f73)) (q (w 0x13340e2881b08f5 0x11cc24883b30726 0x182c2e9814d106e 0x1bcc30287ef0f72) (w 0xe4c2fb810d020a 0x107c374888b0922 0x22e42398485090e 0x19a23dcc5a70dd6))) (q (q (w 0x98c125c3330496 0x1f6c4a182df058a 0x62c16f46699036 0xdfc3ed86690fdf) (w 0x11cc24286f30bc2 0x9f42d386eb1172 0xa44e3822f0466 0x11cc24387b90046)) (q (w 0x22e437986370c0a 0x1f6a1bfc5a70dd6 0xdfc07486698b8a 0x105a1bfc1431372) (w 0x111436989ff0a02 0x147c37082cd0626 0x12e419f87710712 0x13543a68401096a)))) (q (q (q (w 0xe4c2eb8473091a 0x1f9c3ec83690992 0x6436d42cd80f2 0x1e1403e80750f73) (w 0x13ec160855907ee 0x70c385846d0a32 0x1e43f5839d029a 0x11b42ac83f680eb)) (q (w 0x1d402a80670e16 0x1e9c20287eb0862 0x1f9c49b82cd099a 0x18140a187ed0ed6) (w 0xec4084810f0de6 0x4140868a5f0d72 0x222c24883930bee 0x107c1ce84c90dd2))) (q (q (w 0x11cc24383a1090a 0x1d62d386eb1172 0x1f616f826b0ae5 0x178403a87b303da) (w 0xe4c52f86d70de6 0x17dc374888b0922 0x11cc2428487083e 0x1d62d386eb1172)) (q (w 0xa8411882850189 0x12e437082c50c82 0x135404e81d30806 0x159c1b085c0813b) (w 0x11ec41a856b048e 0x79c04e84cd0316 0xf641d983790c72 0x182c2e9814d076e))))) (q (q (q (q (w 0x18dc30280750486 0x1bec37985f30bc2 0x175c1ba8109021e 0x18ac30f8a5f0d72) (w 0x172c2f585cf0cda 0x222c2488393020a 0x107c2fb810d0dd2 0x22e42398485090e)) (q (w 0x29203ac5a70dd6 0x10bc16089ff001a 0xe240cc819d02da 0x13842b1833f04e2) (w 0x1dac3ec83690fce 0x364074893300f2 0x17dc084810f00ea 0x19f420184d480eb))) (q (q (w 0xccc332866b0baa 0xb7c162818b04c6 0x9f41ba87e91286 0xe9c014822f0466) (w 0x271c2428487083e 0xdfc03a80e700c6 0x178431b860508e6 0x169c37588b90de6)) (q (w 0x1d0203ac1431372 0x250c2b282c70ec6 0xf6a04ec7b303da 0xd4444587ed0492) (w 0xb1c37040c58722 0x18a4305856b0ad2 0x163a0e9c4950292 0x98420242318fda)))) (q (q (q (w 0x276c259844d086a 0x123c52f85d307ae 0x13940a1848d020a 0x3140e9839106a2) (w 0x132425e83511116 0x1214243841f0722 0x18fc38540c588e6 0x24dc118814900ce)) (q (w 0x132425e84e50fce 0x1214243841f0722 0x181437588b908e6 0x178404e85a70de6) (w 0x121c20f8391097a 0x1a2c0628473090a 0x181437588b90de2 0x26e42d386e90de6))) (q (q (w 0x1d0204ec0750286 0x123416540c589de 0x1f9c49984e50286 0x543dc41d381d2) (w 0x74c04e4231801e 0xe9c3f4409d80ea 0x22e423980e7090e 0x50c4dc85a70dd6)) (q (w 0x206c41941d3813a 0x18ac29986388487 0x9f430885f5087e 0x1dfa123c22f0466) (w 0x90c1238805133a 0x167c162837b04c6 0x9f40e9894305be 0x123c117823303fa)))))) (q (q (q (q (q (w 0x68420f80290202 0x121c25e87990292 0x39c03189c7090a 0x1d404e80030002) (w 0x178431b860508e6 0x1b3c37588b90de6 0x50c4dc85a70dd2 0x174c1d984048003)) (q (w 0xe4c086810514be 0x62e180008007 0x1d619681f105bd 0x27fa04ec0010cf5) (w 0x1d2c19f8389131a 0xda42428787099a 0x1da408787bf013a 0x1ef407485f70212))) (q (q (w 0x1bac45c84730002 0x1e40a189b90b4e 0x266c2ac89d281cf 0x20d40f8864104f6) (w 0x70c0c5870905be 0x1f1c07487870fa6 0x12c20d0c0790742 0x5340e9c0550ab2)) (q (w 0x1e9c3e884d50342 0x1784302848d01ce 0x107c1ce87d30de6 0x222c24883b1090a) (w 0x27408487690dd2 0x1f1c08681050bae 0xe9c52f86b90742 0x11cc3de80e9090e)))) (q (q (q (w 0x17dc2d386eb1172 0x43e181431372 0x105204ec0010f9e 0x12540a488290082) (w 0xe843a085e914be 0x222c3798605074e 0x107c3e987c30dd2 0x12f42398485090e)) (q (w 0x169c37588b9013a 0x3a40a189b90f82 0x1352073c0010f7a 0x1acc01180e5038a) (w 0x13cc202863b14be 0x18143e080e70c52 0x1f0c374888b0de6 0x1214243841f0fa6))) (q (q (w 0x3a404e84bd08e6 0x1bac45c80010f7a 0x39e0a189b90b4e 0x10403981c30e45) (w 0x297c24a81491052 0x181427984050bd2 0x107c374888b0de6 0xe841d384bd090a)) (q (w 0x22e423980e9090e 0x1f0c039c5a70dd6 0x50c4dc87bd0fa6 0xbca0d0c09d0002) (w 0x1d2c0b58691009a 0xa407282df0316 0x1f0c52f801d0046 0x43c3df810101d2))))) (q (q (q (q (w 0x6bc3a081090ed2 0x1efc3b48369035a 0x18a4080810f0212 0x139425e80e70342) (w 0x1bcc2f08605013a 0x1f4c3e186e91116 0x3a42428487083e 0x22e423980010f7a)) (q (w 0x50c4dc85a70dd6 0x11ac1f9404d8b86 0x28d449b409d8ab2 0x39e02687290fce) (w 0x22e424384850992 0x68623985a70dd6 0x81c2e98029045d 0x25b2121c60b076e))) (q (q (w 0x23fa123c3a30766 0x28d43f04249895a 0x9c618c86e084c3 0x1f9a0d0c5c30341) (w 0xc3c0d0427d8b86 0xd9c0f1825c8343 0x1e417782f106c6 0x1334269896c850b)) (q (w 0x7c4f142cd81da 0x7c012823286a3 0x15ac2b486e0804b 0x16a42be85c086c3) (w 0xcb416f43798802 0x13447b437b83ce 0xf66239896a86ff 0x241c02a82650465)))) (q (q (q (w 0xfd440c81ed0dca 0x12b4235809d0756 0x18dc2e283d907ae 0xec436386f30bc2) (w 0x1214243841f073a 0x1b5c33f86eb1172 0x222c24880450bb2 0x17dc23985a70dd2)) (q (w 0x7b440e42658282 0x178413282c705b6 0xde2132c5a70de6 0x1894123824506ae) (w 0x79c36e85d30486 0x45445d85d903da 0x178431b86610586 0x124402286fb0de6))) (q (q (w 0x107c2fb86e91116 0x22e42398485090e 0x23b21ecc5a70dd6 0xe9c40e426584ca) (w 0x1bac45c848704ca 0x205a132c5a708e6 0x11cc51a880f0dde 0x3bc3a8848109c2)) (q (w 0x138451a892487b7 0x22e43a883db0906 0x3bc2d384730dd6 0x183a132c2650b8a) (w 0xe841cf824713ca 0x23b21edc0df08e6 0x9961bf866904ca 0x7de01383a103ed)))))))) (q (q (q (q (q (q (q (w 0xdcc3a681d90049 0xedc0fb8483059a 0x12b402a87e10766 0x4040a0815702a6) (w 0x1bac45c86f30c6e 0x1ba44458491008a 0x1fb439484730b4e 0x7662fb80cf01b2)) (q (w 0x1704103843b0af9 0xd5c16485ab05c6 0x135c11841f7848a 0x39c25689710936) (w 0x76450a876b126e 0x1340d087e70e52 0x1e42d386e91116 0xecc13040e784ca))) (q (q (w 0x1140a08a27059a 0x169c374888b0922 0x33c3f6872908e6 0x1b6a118c4c90bee) (w 0x664453816b0026 0x158c19f838904f2 0x3b4012874d053a 0x120c2648231003a)) (q (w 0x76450a876b01ce 0x11cc0d087e701b2 0x22e43798637009a 0x169c374888b0dd6) (w 0x1b92012c07904ca 0x1cec03ec1ed00fa 0x17840a085d90dae 0x124402286c70de6)))) (q (q (q (w 0x107c2fb86e91116 0x22e42398485090e 0x1cea073c5a70dd6 0x3b616382db03da) (w 0x3b407383a70e75 0x11cc24386f30bc2 0x39e2d386eb1172 0x22ec076c1eb07b1)) (q (w 0x1cf40e986388343 0x7b449886490e66 0x7b4297839d0902 0x3c42e7862b0e76) (w 0x158c2b8814101be 0xe1a0e9c0ef0e3e 0x74c50a8721114e 0x158c19f84e104f2))) (q (q (w 0x39c06c80ef0e3e 0x18dc026848d0e4a 0x1bac36388b90de6 0x222c24880450762) (w 0x17dc23985a70dd2 0xa0440340e780f2 0xb1431e835f0b82 0xe5c25c81e70dc2)) (q (w 0x182c1db82470c72 0x178431b807d0ba6 0x107c37d86c70de6 0x1bac45c8485090e) (w 0x18ac2ec86d70ba2 0x222c24880450b9e 0x17dc23985a70dd2 0x1ed44b2880483a7))))) (q (q (q (q (w 0x74c2fc41d980f2 0x222c24880450282 0x17dc23985a70dd2 0x20043d6896083a7) (w 0x7b4118c32700f2 0x74c16382db05b2 0x169c0ec86f30bc2 0xe9c11882de83b3)) (q (w 0x1bcc2f081d903d6 0x1bac45c8473090e 0xd8407641d98b4e 0x11cc0ec82c31176) (w 0x1bcc2f086e90282 0x26f432440ed8b4e 0x54c02a86390466 0x169c3798637074a))) (q (q (w 0x76c37a41d98dae 0x7b40ec84830dce 0x1bac36388b908e6 0x1eb44b241d98b4e) (w 0x7640edc0791002 0x37c07885cf0c56 0x124402280d903ae 0x11cc2d386e91116)) (q (w 0x50407685f70202 0x8cc063807083b3 0x1c60a0826304d2 0xccc1ab85ab0b81) (w 0x1dc421d843d00e2 0x5042e886670866 0x31c1d086ee818f 0xb0c0f6809305ae)))) (q (q (q (w 0x79c03882d68463 0xd6c1ab863d0162 0xffc20d877101a6 0x75c33f83db0756) (w 0x37c07885d10be2 0x11cc16183610282 0xb0c0f38624848b 0x1c6445389f484c3)) (q (w 0x31c03587ad0ef6 0x98c119822d040e 0xb5c193833304be 0xd8411881f704c2) (w 0x76450a82c303a2 0x1a0c36e86210cce 0x3c406f81d70ba2 0x50407380ed01de))) (q (q (w 0x178431b8661009a 0x1bec36786f30be6 0x1ba44458491008a 0xdd42fb84730b4e) (w 0x39e03c802504ca 0xe9c16d82c703a5 0x121c37985e103da 0x169c37588b908e6)) (q (w 0x5040d0886d10d2 0x21b42d386f30bc2 0x1ea44b287fe81db 0x7b413041a180f2) (w 0x31c1eb84ae83a7 0x8b402a820702aa 0xb5c19982630466 0xb0c0fb81d103a6)))))) (q (q (q (q (q (w 0x188433381a1142a 0x75c2e886830dba 0x36407780f101be 0x39c436873901da) (w 0x12341328375004a 0x1984080804d0282 0x1bcc2f985e10c6e 0x222c24880450df6)) (q (w 0x17dc23985a70dd2 0x31e2d4868e804b 0x962e1830f0049 0x18ec33b83b30755) (w 0x107c26a86b30d6a 0x21a4270875e81cf 0x2114270875681db 0x76632b88148343))) (q (q (w 0x203c40c869d0139 0x15ba0fbc8150e5a 0x107c2e9423187fe 0xe22119c485090e) (w 0x7ac45d4261867e 0x76c40b426581e2 0xe7c1dc824683b7 0x125408c81d6848f)) (q (w 0x11cc1cf8247080a 0x12b4510428181be 0x13d42788280858b 0xb8e02087808503) (w 0x1254021803d045d 0x27442c942e385c6 0x174436a435f880a 0x27441d382c700fa)))) (q (q (q (w 0x7b4242848705b6 0x13bc279835e86e7 0x26fc171837303ae 0x11cc2e281db03da) (w 0x178431b80250282 0x1bac36388b90de6 0xc2c2d386e91116 0xdce0f182ec86bf)) (q (w 0xdfe0f3833105bd 0x1acc24a81150b95 0x39e20f84d501ce 0x61c0e9811501a1) (w 0x99433086f10656 0xb643fa86e906c2 0x22e423984850586 0x1bcc2f088bb0dd6))) (q (q (w 0x39a068c30b0b4e 0x121c25e80d109d6 0x222c37588b9090a 0xd8437985e104ca) (w 0x169c16187f50dd2 0x1dc2068c30b08e6 0xa0424a82e7040e 0xb0c239811b09ea)) (q (w 0x16ac18e40e781be 0x79c16a862506ae 0x16fc29c41878586 0x1c2140c20701a6) (w 0xc6419982410162 0x1c614083970dc2 0xe7c20d818705ae 0x13bc2798165080a))))) (q (q (q (q (w 0x222c07381d1048a 0x11cc16183610d9e 0x199430e81d701de 0x17bc00386090b96) (w 0x2c60a080df0b9e 0xb9410385bd08f9 0xf8403840e785ce 0x61c16b80e7091e)) (q (w 0x107427b81d102ca 0x120c25b84d50462 0x18dc33085c50162 0x1b3c37588b90be6) (w 0x1ba41b086f10d16 0x18740eb86b901de 0x1c30485cb0cca 0x34406f85cf0bde))) (q (q (w 0x1bcc2f08265004a 0x11cc2d382c30fea 0x1340a0835f0616 0x1352038c02509d6) (w 0x312058c9d1096e 0xd840588483074a 0x3bc0f684730586 0x3160a081d70d72)) (q (w 0x13a427380ff0b25 0x37c0eb85d1018a 0x1fd403881ed1176 0xd7c161826506c2) (w 0x1ba4012814108e6 0x1b1c45c86f30bc2 0x1c618585a70dd6 0x1cb440a82c5101d)))) (q (q (q (w 0x13d408f8494818b 0x1c20285fb0872 0x3c40a0847303ae 0x17c1f240d181be) (w 0x1b4c39c40e78772 0x5962758024823f 0x269a06ec0dd0599 0x7c1f44187822a)) (q (w 0x91603c825c83a3 0x229a12ec0790855 0x1e4497426580f2 0xb3603c89168503) (w 0x183216ac0790669 0x1e44b0431980f2 0xcce03c8984863b 0x266a19ac079132d))) (q (q (w 0x1e4007435f80f2 0x2be03c80ae801f 0x5215bc079056d 0x1e400c401580f2) (w 0xeae03c89d28033 0x25921ecc07913fd 0x1e44b743f380f2 0xf2603c83c887eb)) (q (w 0x130a1ffc0791061 0x1e4283440380f2 0x106e03c870e882b 0x65a215c079110d) (w 0x1e44c5419780f2 0x10d603c89d68867 0x74203cc0791275 0x37428480f3083a))))))) (q (q (q (q (q (w 0x1fa2079c14101ce 0x9c20e8c22500e2 0x8940b242718592 0x50406785f882cb) (w 0x10ee00786da819f 0x55a21ec4ef0cc5 0x24dc3b584ad0252 0x13dc3f387290fb2)) (q (w 0x4038802509d6 0x22e424280d9044a 0x11cc18785a70dd6 0x169c37588b90906) (w 0x10f221fc473061e 0x1ebc24a82070872 0x5042398005022a 0xd6c419400585fe))) (q (q (w 0xb8c16482e903d2 0x174408e87f5040a 0x1427784f30d1e 0x24c424183a7074a) (w 0x198431b88b91116 0x35437986eb0dd2 0x94239843f05fe 0x160e882250282)) (q (w 0xe1c17581e306bd 0x1dac0948369051a 0x13dc3ed87290fb2 0x89401280710002) (w 0xb2606e848683d3 0x1ebc284822713a1 0xfa44ba80f301ba 0x11343f0893701ce)))) (q (q (q (w 0x1ca428b8519095a 0x40a080710fce 0x1425b84c909ca 0x22e4379866105fe) (w 0x1bc434586eb0d8e 0x5940e881e901aa 0x6112802509e6 0x1600780190d75)) (q (w 0x1afa000c5c50001 0x960078019002a 0x89403887ed0001 0x402687268003) (w 0x3a44c8872e80e3 0x3ce3ed872d01bb 0x59616182fb0fe9 0x157c06641d183ae))) (q (q (w 0x5421d40cd8116 0xb2c49941e98032 0xcdc20142278fce 0x3c00c869085d3) (w 0xe1c1b1840285d7 0x100c41642ff871a 0x10ee17f833706be 0x1caa21ec51f0a55)) (q (w 0x74221fc7d901d2 0x12b41be41d188e6 0x1ce407487e686fb 0x12b404587b688db) (w 0x11f61dc849488f7 0x332257c9530ead 0x3bc39440cd895a 0x11f225bc9330e3e))))) (q (q (q (q (w 0x343b9447d823a 0x20434844bd802e 0x12b428a81550836 0x59c08786288103) (w 0x1a741f1880e82ab 0xdbc1b6824482cf 0x83628f820c86db 0xd221f1c33f05fd)) (q (w 0x10bc05242e985d2 0xe9c3d388188693 0x203c23988170aba 0x33e07880ce8837) (w 0x130e08783010bed 0x6a273c2cd0331 0x141e0078019002a 0x65a28ac95f0e55))) (q (q (w 0x157c2ca416b82d6 0x91c164453388d6 0x91e26684730766 0xcb4164c1f105ad) (w 0x159647888188abb 0x12175c01505d5 0xd8c1224567802a 0x15be1d3896c8ad7)) (q (w 0xa3617f828d06bd 0x163e166898f0489 0x5522c9c0010f79 0x22e444581558602) (w 0x1ba437886610c0a 0xc042d386f30dd6 0x89c39445bd8002 0xba617482fe844f)))) (q (q (q (w 0x1dac11385bd0fb2 0x1f743c587db0e52 0x13942e18593091a 0x85c22442ff89ee) (w 0x15bc39d44498426 0x1e2c1f184b68adf 0x1ca426187d90fb6 0x23ec22484b08b7b)) (q (w 0xe743f0855f0a66 0x514243805500d2 0x1a9c30288b9057a 0x1dac08488850d5e) (w 0x1c2c3a681c305d2 0x1f642de83ff07c6 0x1f9c3ed87290986 0x12342e182ff0f16))) (w 0xa2c59308e6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,17614299407966004495187798652459606020),(2,8043708269823003770934),(3,1805979735667294212),(5,10470228117),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,1035947774888738918),(21,66498889919007499012456581),(22,792726454291046533),(23,1044931881915957381),(24,8560262142083443769477),(37,7969961814377993781383),(38,6198651001501764984857),(39,1035932380182200488),(40,122608969900183),(41,1035941177416278183),(56,6198790622437203173461),(57,11053788213384723531845610159441991285306841956377),(58,93091014645394101443600404),(60,1040433780048076967),(62,60487095108635072209482983411508650004),(64,306291020768397563947727377179864202362920),(72,900812294652559497),(73,487333532955966191557898434356806246760452),(78,8523409190730717511876),(79,8117414155483744444549),(80,923334691171475592),(81,1491011),(86,3189150858733424164177580376726053472253952017),(87,869298094457766033),(88,7221399456603135280277596391374876),(91,210474592166844187422956601364),(93,113260906021007),(98,8191219112636886548504),(99,14610375307411482837058),(100,860283745827127432),(102,1013420430231675033),(103,210466129132569437224426446854),(104,3813571724458719117348580249998586405498036230),(105,93695551328666912121331753),(106,1693419987123232809),(110,36573843380487764587225113),(114,84626873647068671813681157),(115,99135754523020228232028167),(118,121502746542108),(121,475414918731311872252100362304),(124,126451958226985),(127,123314344747336099095494722),(143,8191345278303007932440),(153,1071986468787191953),(155,1906700024235119248655621244010518),(160,67),(162,376370345859977111924000686132),(170,321047155025504792638101754159215139189909801022988308),(178,113945723002602888676941831),(179,58034675030132327017152576),(181,549711874340248885204196950163),(184,1013431976714756297),(190,123709555318972),(191,1044941228167471268),(192,123709756727450),(194,16783410208714565355257269412828520470),(195,11437373172956122243091),(201,8560262142083645120710),(202,84626873547985631519580168),(203,549711874340248885204465402004),(208,995405475254698012),(228,711654512695975969),(232,8296438971256370539775313614118933),(233,3456759796463128548495021636956875970997960708),(235,15089819494550180372486),(236,995401077208121372),(237,6711410742),(238,1040449724912705686),(239,1040449724912705683),(244,119860593524788),(247,107598235323386772274356229),(250,10773348923201055662084),(251,490283500006180849937463902232),(252,11544101029),(253,11544076420),(256,732891937394506637977682247687),(257,2150190453584585897409895756611588),(260,732891939128536606404528775175),(262,7261830578286269609536348251029510),(263,10847144907794660253702),(264,10847144912193109417990),(271,1062977070844739758),(272,84627943571747290721992712),(273,1035927981531652230),(275,67103278879675392507412501),(280,1567305453124837404),(281,56494218272293882079899336603882012676),(285,127554691555464),(289,221502997050040155056564727992885249834809685857943558),(290,102266259734690),(291,462801633169899980844313658383171229728774),(292,8301940140817106763921),(293,32038895677780574146494492),(297,130857387614409),(299,107598235323379625314820132),(301,119989023840511190087385094),(302,1013428677374435525),(304,106115624206493),(306,869299742987010207),(312,15237452002731642806327),(314,8523409192380991725769),(315,1540278906820091977),(316,1067474069576982676),(318,15033376820),(320,869291495978688669),(322,106115154411670),(324,89766542590559752770986025),(325,128452426897000134244352014),(326,869295344739172502),(327,228706539601976),(330,999899734335545494),(335,14905446628855839596585),(340,32038895664264827462058000),(347,869296994543485073),(354,123709957939353),(356,93091014622876103306788909),(357,1013431976311627928),(358,103915527094429),(360,8458606640825314068308624958464037),(362,869298643609600157),(369,6937316976387409642887842747416583),(372,869295344739172511),(373,981897982156013608),(382,84628386334138555909193748),(391,466985),(396,106115489874079),(397,1819512527936544812),(398,106115490046114),(400,123709822853201),(409,869298093048455313),(410,869291496649801887),(413,106114684674215),(420,1067447679351627908),(422,93694961046367352297766943),(424,89464347826474012186419205),(431,106115557081250),(432,227056332455986),(438,860288145685758111),(440,105565935476894),(441,12752183459),(444,115465919249277886721933358),(445,93089686439286747905204244),(446,8301940149613401129108),(447,93089354384378223936118804),(449,15975132583156976353288),(455,8744801644813093511366),(459,224307217989731),(460,887298196832829572),(461,896305396087570564),(468,25390246441303524251942918),(469,70125113998064216421163153),(470,13691846853),(471,13691822212),(479,115196970545578389416973095247475558930809720218292641855673892868),(480,12027736550504854511622),(484,65894390187793823386845316),(487,1008928926910234782),(489,963883583378350214),(490,1035941177416278150),(492,106115355779234),(493,4605248177677226796373611518862003708476170246),(497,869295344739172509),(501,732891939054749636707565772808),(505,12953510050),(506,106115154329757),(509,1040455222470844551),(510,1013420428419604630),(511,106115154329745),(513,869296994543542434),(514,15053020595190753755202),(515,923326993851793540),(517,1376313),(518,932334193106534532),(520,8296352310013454361379438493581316),(521,986377388634980484),(522,8707903655262452727965),(523,119860593524899),(525,17175578777548940827559554622159071671257717391293689530359814),(529,107598235323386772811522116),(531,855787295844065427),(533,1013429776952729733),(537,869291496784019613),(538,71939646596761015184359593),(539,13208337187768711651407),(541,106115154387106),(542,13134568226422474448932),(543,819738700769837077),(545,123709823844559),(546,13758898333),(559,1040449725315408017),(564,84628017489329076144701465),(566,1008889885857849365),(572,2474681780119004701627357191184404),(573,1013420430365892761),(574,12617964804669790674951),(580,1866192158128120523177374324523020),(587,272378244514564324466885181462),(589,1013428677307343007),(591,119860593524820),(599,68008313055465469347692572),(600,70125593649444429728252040),(603,85772108210197),(606,89620801962014),(607,124826092304153396034289690),(609,36573843389496063554936857),(613,107598235332395619655786537),(625,121509860581496),(627,8117351107838344380564),(641,120410952949917),(642,104465886789671),(643,981897982155915292),(644,262472305979671133941301526556),(648,13909097246901506572296),(649,127005338443912),(650,6715317487940734992405),(656,13208413752811003355174),(665,1071980419862626473),(666,13208413748962577801223),(686,93091014645394101443641389),(688,2190757759251544524219286053765156),(689,129757473153181),(690,7084373975955076333632),(691,981897982156128310),(693,7121303500597706981538),(694,7646706131361495381218978296922116),(695,206909293184502073633234287933181795647494),(697,200118431744044),(702,1648378493358686254),(705,131407076245678),(711,66497340320450462553972884),(713,6198651001501764984884),(721,93091014604860055328292869),(726,37389000051370104037084512938657775680),(740,1878054926790836274),(741,1751936540138848260),(742,3481897),(743,1769950938648330244),(744,1787965337157812228),(745,247610980104290664207699984388),(747,1823994134176776196),(748,1842008532686258180),(749,13134568226422340083780),(750,36572293687334791498874900),(751,3514653),(752,3547445),(753,3579060210201176481821),(763,36573843389496063554945046),(766,232759024658426821569205682196),(769,3514649),(770,3547417),(771,3186971),(776,262470492037476332793191841836),(777,3547421),(778,3383583),(779,1071984269764190384),(780,262470492037476332793527459884),(781,3547423),(785,3350817),(786,28317776298905680239081928889019472716925268705284),(787,10810269458237556883522),(788,3813890259492879069017265772683596599147020308),(791,129659360427713059084247062),(793,215427259092119380839597547540),(795,3547433),(796,49187399129987718734583325122975825926),(798,1783483730447679532),(800,1819512527466643500),(801,1842030525603495980),(802,14942340130748496445506),(803,1040453574210543817),(805,1878068121400131634),(807,2531609),(808,1318510146938183532983522861252628),(812,106115489980583),(816,3547447),(820,12885893172),(823,31133566349611409837785129),(824,707149264137011320),(826,3547457),(828,3791270980257251462960290220463081835398078470),(832,123708548292761),(836,3481929),(837,3514697),(838,80273342496875),(839,14610298737421724516418),(840,756685010740740136),(841,80273342496868),(842,900800198816596040),(845,2109620692288900960889202582781972),(846,8006751703237483102272),(848,3514709),(850,123709823844557),(852,13208332683068834390054),(854,3514711),(856,80273342496852),(859,864771401797632064),(861,819735405523927094),(864,981897982155882520),(865,1008886589873487968),(867,3416421),(868,3481957),(871,3383655),(872,3481959),(873,1013431976714748056),(877,80273342496820),(879,657604719426961424),(881,31133566489239492302766102),(882,7221300422609028972431230869250068),(883,107598382910851808959569961),(886,99135643833552435346219033),(890,1032473428561865710277509947433),(891,900786452974600233),(892,109959283810345),(893,3383679),(894,419245489656327940694835022079388746301444),(897,981897982155816976),(898,123709957972125),(899,419245489656327940694835022079390155702278),(904,119860593524856),(909,1032472521277227706945060118553),(919,1693419987324543001),(920,824242854582845560),(931,15101264077),(937,846844682090599974905636642838),(938,12654745688531666354198),(952,252563344724350999821138575364),(953,711649014467035166),(962,127558449995952),(964,36573843348953219870400537),(966,36573843236354982177611796),(968,108202919607636520111628361),(970,11437526309087281061919),(971,84626873647068122326442006),(973,15033376868),(975,119860593524836),(977,10470203527),(979,31240779577655527425639675988981227375052806209540),(981,12618036865013211799574),(994,122407650373614628820762655),(1002,119687567270473414545522717),(1007,900806795013726238),(1015,762599173791374336295316987924),(1019,900819989153259574),(1030,109959283810388),(1040,232759024658453856363122958367),(1041,1013431976714764495),(1043,109959283810356),(1044,36573843218329037118291988),(1049,262472003526792244406432153644),(1050,93090424327067394069930009),(1052,262468981064678267941168398340),(1053,102762421323924269040902169),(1055,80273342496888),(1090,1540282755446382614),(1092,11363577188362450542617),(1093,3383639),(1094,12654934849062871531528),(1095,3383607),(1096,11474127033020337799188),(1097,153521491862242315378102550548),(1098,25691961310803128658108438),(1099,84628017358724685541613588),(1100,8302034753247216074897),(1101,6896281739058667973788143892611076),(1102,13909097250749998596104),(1103,3468402264857574031380),(1104,1013406682913554568),(1105,1013428127551529110),(1106,945894392933638166542572634174),(1108,977347096280104984),(1109,12953567407),(1110,1866130252360779871084523250941964),(1111,84626873593025476285333521),(1112,3468379745758919294996),(1113,977365238222078024),(1114,85839452097665674579779604),(1116,3416405),(1117,11363739315200122454036),(1118,1044962120432017577),(1119,1040450275608436886),(1120,1008872844031746144),(1121,12953551017),(1122,14647012062339038109700),(1123,106115624304809),(1124,3088693),(1125,1265562078530797588),(1126,3416373),(1127,14765629628),(1128,13758857373),(1129,1391662868097286164),(1130,12580931688989460824084),(1131,210474592166826171374978236436),(1132,210474592166866704871337525268),(1133,977365239832690760),(1134,267426484283635822124312592404),(1135,257522057164249056065618214932),(1136,14765490285),(1137,3088725),(1138,1396146124611641369),(1139,110512261324936),(1140,1013431976446263501),(1141,126033652947595385855451156),(1142,123158188204128),(1143,963862685005815845),(1144,127005875314838),(1145,12953567401),(1146,127557308883113),(1148,10939973686),(1150,12953452701),(1152,972863841443577989),(1153,1540284404713799750),(1154,11363568181163262910484),(1155,901327946835089235745211514921),(1156,8523296573793340145704),(1157,11363464596172743024676),(1158,113260906135695),(1159,1531274456545517588),(1160,869296994543140880),(1161,11437260579666835972134),(1162,1396151622304178214),(1165,215426352397754669868924583958),(1166,732891939054749636707565772838),(1167,12544222866021097578525),(1168,107598124629397786098835497),(1169,972870438513442949),(1170,900825484295184448),(1171,106115624206397),(1172,1540282755446382662),(1173,93694961032856003525468185),(1174,8301940157311056339097),(1176,12544240884268099321929),(1177,85767611424789),(1178,113944653082425120482689044),(1179,109956867596340),(1180,900819986737045558),(1182,11363577185613537116185),(1183,999920078253449373),(1184,10330793705214771929108),(1185,93090424309049696622772249),(1186,3136194219649335025689),(1187,2793753),(1188,106115490046111),(1189,130869356172006858332340249),(1190,227806659927695028712764522516),(1191,232759024658426834214059188244),(1192,8523260544995784310824),(1193,1013420428419604628),(1194,1013431976446255249),(1195,227806659411186194648897060872),(1196,1008926177124515936),(1197,8486475169635688054937),(1198,124825649627337670324174870),(1201,1720435537103798323),(1203,130857454641353),(1204,12953444519),(1205,102766074229610826873438228),(1206,262470492037476332790507159556),(1208,123709555318985),(1209,12544686736782716731412),(1210,12544177830024219885588),(1211,1013428677844271263),(1212,118209782243481),(1213,123709555400911),(1214,1013430327178879133),(1215,102762089250996398223433765),(1216,130857387212871),(1217,118757524684933),(1219,127005875363999),(1220,99135754568063921825587268),(1222,855787295844065437),(1225,8302021240249378193558),(1226,99135754491495030840434705),(1228,17613609726801645310645872814238875652),(1230,869295344537821334),(1231,12214280233),(1232,100059383767081),(1233,10201014313),(1234,83566709350441),(1237,12617359453),(1238,981897982156210240),(1239,93091014604860055328464916),(1240,93693817303195486557224967),(1241,3136194219649267900441),(1242,93694038668630720082337817),(1243,7969961827575153287318),(1245,4021795574921199894572),(1246,200118431744049),(1248,93693817303195487094300710),(1249,13208337187768711176199),(1250,85765463941141),(1252,1013430876867526809),(1253,14764843069),(1254,13134568226422474448964),(1255,4021809092317285990444),(1256,13134550210374026240036),(1258,1071984270166909129),(1260,8560194582591139094664),(1262,108312969494662),(1263,84627500849882925092773908),(1264,1040435979809579158),(1267,47525620721578901624694724067850338318),(1268,8191322747112812363911),(1269,1603340298196131908),(1270,6004063715208016312353585914634248),(1271,93695551342177711003418671),(1272,127558852468911),(1273,1572961),(1275,232759024658467367160394227732),(1276,824251650810216583),(1277,1720506455603789875),(1278,119860794826872),(1280,122060220317767),(1281,122060219670551),(1282,105565801275548),(1283,65289373713509968828874896),(1284,11274756136),(1285,972895729294188692),(1286,544755279439118144215819878532),(1287,15975623494759893843988),(1288,11275083816),(1289,1693419987324559413),(1290,12617996332616766644255),(1291,118757524668551),(1292,1860038328989687830),(1293,1062977070509400240),(1294,881516070650823149021578166292),(1295,12544240884268099248148),(1297,1044962121572753543),(1300,11363464596172743024660),(1301,11437274090465718059030),(1302,8265105208261137842324),(1303,93090424349583742737989661),(1304,123709958094929),(1305,17614096571487847391846150224063021060),(1306,123709823721625),(1307,11437373172956055117849),(1309,123709958094993),(1311,118761685901462),(1312,881444743842984925567394422825),(1313,1071984270166843593),(1316,761192459732680849),(1317,15385134050509878386741),(1318,93090424327065744601137181),(1319,129757137608861),(1320,12953395357),(1321,2454429084098795009410503851450388),(1322,84627500849877976820662289),(1323,8560081976655523029127),(1324,7221112276277194897570290918531170),(1325,126033652947598134902956057),(1326,93091014622876103306788905),(1327,15089828501747556081668),(1328,15839494205),(1330,51177427936563469323099978280974057478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2506713,get4 s2506713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2506713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x49e03b812702a5 0x992090c12102d5 0x5ae1c3838d0566 0xcf419b84030669) (w 0x1f6c3b5816b82d6 0xace2c984f70f16 0x1f6217fc3670ad5 0x8d2224c28d0236)) (q (w 0x6244ba456b83f6 0x22e43f48931030a 0xd1408d8a150d4e 0x23f41c587d90e9a) (w 0x5ac15e83f30ed6 0x11cc13e89530fc2 0x51415987db0f16 0x40422441858b26))) (q (q (w 0x28d44b941898f16 0x227c35384c91172 0x5ac3b58189110a 0x1f6c0c280d904fa) (w 0x164c0a282b30f16 0xa1c107414588e6 0x121c00f83e4830b 0xe8c51941898746)) (q (w 0x1cf429a820c841f 0x5c090420d8e76 0xf41f242878d2a 0x1ba444583b9092a) (w 0x622159c6f10d16 0x1bc434586eb1172 0x11261cb85c88313 0x1dba0a2c5c50289)))) (q (q (q (w 0xb722c9c76707e6 0x14bc2cf89bb0662 0x1b2435185e111be 0xba22dec4870d3e) (w 0x23c42dfc8190f62 0x17a609485c50bab 0x20542f5c7a907e5 0x14e402180ce8bdf)) (q (w 0x22e4367895d090e 0x11341f086870d0a 0x17bc2f48519076e 0x50c2e285b90b26) (w 0x13ac272814508e6 0x47a021c4c909ee 0x1cbc08f40cf81d2 0x33c24388b90dd6))) (q (q (w 0x13940a28473091a 0x1fca08fc4c909d6 0x1db42e2853982d6 0x47c02185e98f1e) (w 0xedc2ea404389ee 0x175609488f0823f 0x17542df879103b5 0x16fe2dc84f70b26)) (q (w 0x3cc39282e90e41 0x1b3c06e84f70b7e 0x5142d383070d32 0x10c24188b90dd6) (w 0x14e43b645bf88e6 0x169c18385bf0f1e 0x10c24188b90dd6 0x10e27b814508e6))))) (q (q (q (q (w 0x4a40a9807f050d 0x27e44a984af0eea 0x2672143c0d901de 0x12be0b382e903c6) (w 0x169c18385930252 0x121c29cc8b90dd6 0x13940a28473050e 0x10c26484f709d6)) (q (w 0x16fe06c8152850f 0x1bac2d383070bdd 0x4a42df84871172 0xa1c42287790116) (w 0x13dc275814508e6 0x14e424142878086 0x13ac0a28473050e 0x1cb2143c04309ee))) (q (q (w 0x1c94390853985d2 0x22e4375872f0be3 0x12342e280cf090e 0x13ac272814508e6) (w 0x17ce264828709ee 0x121c2fac8e30e5d 0xc1c17480f28bf3 0x1c8445c86eb0b4e)) (q (w 0x17cc06e84830e4a 0x13dc0a28473050e 0x1ffc27282c4850f 0x10fc2fc45f38ff2) (w 0xa1c2f985f98e56 0x13ac0a284730086 0xa1e22d85188087 0x10741f4805502a5)))) (q (q (q (w 0x2043e382b301a2 0x1d2c090819702de 0x120c06c80ef0992 0x22e4445868b090e) (w 0x4a437586e90de2 0x1efc3e687690b4e 0x134504878700e2 0x51400084730086)) (q (w 0x13bc27b84eb09ca 0x24943d682e88087 0x2062e28592809b 0xff41d085c50099) (w 0x12ba026c0430252 0x13ac094804d0b8a 0x17ba026c4f70102 0x17a4275804d0b8a))) (q (q (w 0x1c9429c404d89ee 0xa43f780e48103 0x1cc3148a5f0046 0x13ac0a28001061a) (w 0x13bc20f84050902 0x1784302839109e6 0x222c37588b90de6 0x1ce0a2872f0dd2)) (q (w 0x107c28485c50be2 0x13cc27784f709d6 0x34602680430722 0x13dc39085c50101) (w 0x11cc0a280d101ba 0x107c28440d1809a 0x1cac06e80730567 0x514239804d01a2)))))) (q (q (q (q (q (w 0xe4427984ef09d6 0xd7c1c340438086 0x1e1c3e0829506d2 0x1da42e287bf0252) (w 0x139427b804300e2 0x223424840438002 0x2522039c11f009b 0x1cc3ab880f067e)) (q (w 0x254c094815300aa 0x1e4c20a881880e7 0x23cc068c5c50ea2 0x15cc1208379068a) (w 0x192c1cb852f0ae2 0x142436b86dd0b52 0xee41d983b703ae 0xb4c07784c908e6))) (q (q (w 0x1b1c0a285f7059e 0x221435687010d4e 0x30c06081a4823f 0x179c26a806f0976) (w 0x5040eb85cf0d72 0x30607880ef01be 0x181c31181d513cd 0x30e26a86b30d72)) (q (w 0x69434b862303a9 0x30c20084bb08aa 0xf8406080590076 0x504000811f07ca) (w 0x51407780df0b8a 0x1aac34486af0c36 0x27440ed403b910a 0x17dc16985c50076)))) (q (q (q (w 0x221435386c7028a 0x341f1403b8086 0xec3ab880f0d2a 0x27e40a181010246) (w 0x3bc039859312a6 0x11cc02180d9028a 0x1ec201dc50b0b8a 0x1ce146805991e2)) (q (w 0xedc02640c18aca 0x1a5400b828c809b 0x1fc060804d101e 0x254c01d815300aa) (w 0x10c23980d913f2 0x17142b2403b8b8a 0x4041db8059051a 0x59c3ce828c80b3))) (q (q (w 0x164061c50b07fa 0x1a6444588850202 0x171401d84871162 0x17ba01dc04308e6) (w 0xec02cc5c50b86 0x200c2ad853e8077 0xa6c45883b1076e 0x1d3c1af829301de)) (q (w 0x23f41c6838b0ff2 0x17143f982bd146a 0x1e3c2648043028a 0x170c3ff411f8076) (w 0xee01d811f02cf 0x12dc39283e30e59 0x7cc2de411f81d2 0x133434785d10e76))))) (q (q (q (q (w 0x1c7c08983bb09a6 0x23c41f187210e7a 0x114392872d0102 0x1bac442872f0202) (w 0x1a6445c83931116 0x171408f84871162 0xec021814508e6 0x514239803b0bf2)) (q (w 0x6961d081da8077 0x341f941d58b8a 0xa562e2896a8483 0x1a52167c0cd101d) (w 0x239c21d42418482 0x48c09682410116 0x17140ea82cf0186 0x259a091c03b073a))) (q (q (w 0x75616687850522 0x13ec28085ad135a 0x4242af876f0da6 0x1e4c3968751101e) (w 0x70c3864241891a 0x12c402a8089029a 0x1cb4407841b061a 0xec41c8839d091a)) (q (w 0x15ba148c4730922 0x1c8439e81130776 0x4041c8808111e2 0x267425e42cf808a) (w 0xa341bcc01303c6 0x40414882cf0212 0x1162398491008a 0x171439685f50529)))) (q (q (q (w 0x1c941f1871e8523 0xedc0808072852b 0x1cbc186856d0bee 0x1242039c50b052a) (w 0x1ba42fb888b0006 0x133439d872f061a 0xe8c1d0829100e6 0x12040a2847307ae)) (q (w 0x148439e4003883e 0x8da039c1fd042e 0x1cc148c02f03f6 0x11ac29988f50af2) (w 0x1cec36882bd0abe 0xc3435587330e5a 0x112200c5f7110a 0x1bcc37486051116))) (q (q (w 0x1cb4120872f099a 0x107c24084c9028a 0x1b44478820c8483 0x175c248862d0d56) (w 0xe9c0898119059e 0xa5439d8721099a 0xe4400084730102 0x10041208101083e)) (q (w 0x48c2e28003028a 0x112040c0430076 0xf8c1748745099a 0x1ba41bc86051116) (w 0x20439781090de6 0xc20081010482 0x10c0a281230b8a 0xe01d841f0902))))))) (q (q (q (q (q (q (w 0x1164078a510ead 0x1cbc040c5c30e71 0xe00180588233 0xc01d83d71271) (w 0x8361ce80cc8247 0xc09187f90076 0x90652887f28247 0x48e001812302cd)) (q (w 0x13ec280807b0009 0x157c36987850962 0x17143f98939057a 0xec1ce84c9091a) (w 0xc342fb81090eda 0x1ba444584910762 0xc091872b0e5e 0x59c0218473028a))) (q (q (w 0xedc06140038006 0x169c08083070182 0x222c37588850922 0x51423986991172) (w 0x69402240058086 0x36407785c512a6 0xc0028483090a 0x160a002c473028a)) (q (w 0x1402c403b88b2 0x1cc28f8a58800b 0x286c2bc873b0ae2 0xedc399855f0a66) (w 0x1b2424888f10e7a 0x1a7c080888b0d9e 0x47c242889f0d32 0x170c0798739057a)))) (q (q (q (w 0x37402180050b8a 0x1623981450006 0xec4401855b0869 0x222c3fc8491076e) (w 0x121414d86990a66 0x3bc19e833706be 0xaf43a7838d0716 0x170c3f982410ffe)) (q (w 0xc002878f0b8a 0xe021814508e6 0x1efc2e283f30f81 0xe00080030f0e) (w 0xe8410785d90891 0xb2c25b40058746 0x67400683488087 0xcfc0b58a4904f2))) (q (q (w 0x1dd440781a10ac6 0x116516837d0eae 0x13ec0ce842f0d81 0x13842b1833f0a02) (w 0x1c8439684b70086 0x10e06c80450e72 0x25c401582791419 0x12b4124856309c2)) (q (w 0x1074202402b867e 0x83c0c483e10bb2 0x174a022c6f10d16 0xb6c20f80290a4a) (w 0x28d43e64059890e 0x33c02180738f8e 0x1324022805901de 0x28c0b28001091a))))) (q (q (q (q (w 0x1e5445c85e105c2 0x13bc27285c30b8a 0x11cc2da864b09e6 0x40451b81870dd6) (w 0xbec2dd82e5091e 0x284c37986610586 0x1f32022c1450006 0x1d2c06280710056)) (q (w 0x36407780430f8e 0x1142418485041e 0x61c1728a370202 0x139427784f30b76) (w 0xb0c17d8001091a 0xb84051847302ca 0x19843ca86eb1172 0xc0a28a130de6))) (q (q (w 0x1702015c5c30b8a 0x18f2022c913030a 0x7c4022835b06ae 0x205c294852f0b32) (w 0x171417d80d10ae2 0x18f419382c88183 0xd141ad8357070e 0x16a43258045072e)) (q (w 0x1541f4841d0a12 0x173c31580c10b7e 0x3c40e884810ba2 0x1b1c2f082c30002) (w 0x404378868b0df6 0x91c1db82770992 0x222c49486eb1172 0x45423981650dd2)))) (q (q (q (w 0x28c17d802b0bee 0x1bcc33085c305c2 0x30600181451426 0x140427d84450d81) (w 0x1c8439684b7019e 0xf641c440c38e72 0x15dc0cc826502da 0x1f343a5833f0ac6)) (q (w 0x3043c387690f82 0x1424380d90186 0x123413b83b7048e 0x11cc0b282c30002) (w 0x1bac45c82e10146 0x171437986610f2a 0x222c49484c30b86 0x17dc08a8a130dd2))) (q (q (w 0xc0a282fb0056 0x3bc02140058992 0x82c46181f68087 0x17442db863d1226) (w 0xc9c133864b04e2 0xb6402c839d0052 0x1234021848705b6 0xb8405182c308e6)) (q (w 0x1c202cc3b11172 0x1324002805900e6 0x1bac23981650002 0x1bcc33087950bc2) (w 0x24a426185c30b8a 0x40450986e91116 0xbec01585f7022a 0x1f1a002c003028a)))))) (q (q (q (q (q (w 0x1d2c03887cd0d02 0x121407783db0086 0x17dc08080050906 0x170c01584c31252) (w 0x22e444587950b8a 0x1bcc37586e90cc2 0xb0c50981650146 0x51400182e105f6)) (q (w 0x60008473091a 0xd8437440038fda 0xfca002c2c31426 0x20142e2881b0f6a) (w 0x11cc00180050057 0x38c3a140018002 0x26424440038eca 0x14f2002c4d3074a))) (q (q (w 0x136438840438b02 0x145c382845b00b3 0x251c44b40718a36 0x1c72039c473090e) (w 0x11c428e40c18576 0x31628087108187 0xa1a067c3a50a11 0x7144a640d18a02)) (q (w 0xe3a187650006 0x22e430186ad0c51 0x20fa06ec65b0cbe 0x3ce093815300fe) (w 0x1aba08fc65b05c9 0x5bc38841238706 0x5962708516828b 0x1ab436887011149)))) (q (q (q (w 0x13cc2bd84910d56 0x11ac12e41678776 0x1620b6c0cd08f6 0x70c4a6405989be) (w 0x91403c8042830b 0x135c26e81e8830f 0x68600087f08313 0x1b8c35388b905a1)) (q (w 0x147c1d084730f56 0x74602e8148834b 0x3ca0fbc3b10921 0x18a2079c7bb0242) (w 0x195444586030d42 0x43c44481218c9a 0x90606c837c8417 0x7f410b86a910fd))) (q (q (w 0x9262928486848f 0x14640b7845b0e21 0x65e38287bb032e 0x21fa12ec36f05e5) (w 0x9c624883b711e2 0x1d0c43888a902d9 0x1643524277909e 0x1c427d85010e22)) (q (w 0x1c60dc871c80b3 0x24aa13cc4630b2d 0x253435181a30cc2 0x3a42398485113e) (w 0x233451741a38212 0x82e074820a852b 0xb260f081e3046d 0xb2e1de83bb12d9))))) (q (q (q (q (w 0x196a167c03f07cd 0xa42434295852a 0x233445c82db0466 0xba6266848485a3) (w 0x1aac48d8689059d 0x1212167c47d0772 0x22e45178487019e 0x1d5444240cf919a)) (q (w 0x1e0c09480f2860f 0x3ce27084e509ee 0x17541a4c4f70f05 0x1a6444587ab10fe) (w 0x11cc42783a1090e 0xde4496834886f3 0xd3c067811e86f3 0xb0c23984f309de))) (q (q (w 0x139a067c80905ea 0x1c440a8851302de 0x1064143819710fe 0x16d42028783034a) (w 0x75c27984f709de 0x22a416182f5059e 0x146428b8809089a 0x3bc3b284e101e6)) (q (w 0x20f40d0847301b2 0x21c427287430f76 0x1374388411f8002 0xde43a1415189ae) (w 0x33c08f800110e2 0x441e81a1023e 0x207c0b58348819f 0x65c3c1411f8f76)))) (q (q (q (w 0x138407988090236 0x406c80ef0eca 0xbc2079c10109ca 0x121c34c86cf048e) (w 0x11cc1fe884f0742 0x1d0c43880f30202 0x11341f042cf8002 0x13840b285191152)) (q (w 0x1a7c19786890eca 0xbc64388487016e 0x145c24d84d70e21 0xd2642788a912e2) (w 0x46c3c182f10742 0xb3c40482c305ea 0x47c067848f01e6 0x1d0c0d0847310e2))) (q (q (w 0x33e27584e50002 0x28aa079c1290b7d 0xe02094c2c305ea 0x142419489d105a6) (w 0x69c05f84bb02d2 0x1e0c1a981bf0352 0x1bc094880901e6 0x172c00385e50c12)) (q (w 0xfa41dc83b300aa 0x1b1c344893107c2 0x19d4330861b1172 0x221435786a70d56) (w 0x33c41e822508e6 0x146422680f101be 0x138428b88a90742 0x1d0c0d080ef0eca)))))))) (q (q (q (q (q (q (q (w 0x21fa003c00110e2 0x13602a88f1009a 0x14401785890a7d 0x23c42ad84150e62) (w 0x16cc0d240518f76 0x21fc28f83b7092e 0x254c427824700a2 0x198436881291012)) (q (w 0x36444286af0d56 0x684077876509c2 0x1d0c003800110e2 0x213a003c001019e) (w 0x1be1ce83a1019a 0x221435388b9090e 0x25c205fc00108e6 0x336438884f1152))) (q (q (w 0x33c3a18007017d 0x1d92003c00110e2 0x3ce07780bf94a2 0x3cc24383a104ed) (w 0x207c44286a71172 0x33c0d08473000e 0x1340a940078002 0x10142e486a6809b)) (q (w 0x147c1db81671252 0x10642ba841510fe 0x3440cb84fb0e22 0xd3c08e878303ae) (w 0x13440482c30236 0x33c3dd883d08e6 0x3bc3b284e101b2 0x404120884f0742)))) (q (q (q (w 0x6843a18871000e 0x3cc40f404d8002 0x13600081a1009a 0x121c34c888b04e1) (w 0x11ea079c4730742 0x1a6444584910762 0x213c1068473090e 0x408080f302cf)) (q (w 0x23742cc804482d3 0x1904315857113de 0x1bec2e785d70b62 0x7cc19383290cc2) (w 0x2dc351869903e2 0xbd4161848711b2 0x13ec3884045869e 0x3340b281a58936))) (q (q (w 0x1141d0884f1152 0x116438883d09c2 0x1d94197806f016d 0x47408a8783008a) (w 0x2024161811b05ea 0x684112847302d2 0x443880cf0e86 0x2022022c04d000e)) (q (w 0x5ac14687830236 0x1c0808045103e 0x2fa003c0010f76 0x221435388b9123e) (w 0x171c40f804588e6 0x1c06780010342 0x1eec1468808809b 0x5ac3c1406f8002))))) (q (q (q (q (w 0x207c037811b017f 0x1c02681010b8e 0x443c80010f76 0x1361a48870800f) (w 0x22a402680cd0349 0x28ba026c871109e 0x13843b280ef11a6 0x46c022406f8992)) (q (w 0x75446840458f06 0x12cc27d855f0e22 0x1eec06880590da6 0x50c246805989c2) (w 0x3360008871000e 0xaca067c4f713ed 0x1e0a0b4c4f109ea 0x3a406681a5819e))) (q (q (w 0x40d08007060a 0x190c1518380819b 0x19cc03a88350636 0x3a42ff8603119a) (w 0x1d60e2832f060a 0x51c0a6806114bd 0x14202864500ea 0xcbc18280e908e6)) (q (w 0x1627784f3038a 0x2d430988b50355 0x121438881010d46 0x132426b84dd0006) (w 0x1394002871d1132 0x50c41e8473091a 0x714197830501d2 0x85c17940038eca)))) (q (q (q (w 0x259c47a858306da 0x16c42598a050abe 0x1c4423285750a3a 0x1eec36980d109f6) (w 0x6b447a836c800b 0x63c259815f0abe 0x140422d86130a36 0x137424287110d46)) (q (w 0x123400284c909ae 0x4043b287bb08e6 0x50c001c0030bfa 0x21c4182837501d2) (w 0x1d940e281a1065e 0x6940038001019a 0x1c18280e90002 0xdb417940058342))) (q (q (w 0x20242e3800480c3 0x1600088790002 0x253425a84390565 0x72c38880730c66) (w 0x12cc38e846108ae 0x13940b288990a32 0x50c41e8473091a 0x1d64388183021e)) (q (w 0xddc35785e11111 0x3a44a78885060e 0x33608782c3060a 0x714517864f08d1) (w 0x1d20a3c2c3060a 0x3a4239887100de 0x1d9406682c3060a 0xcb44444075828e)))))) (q (q (q (q (q (w 0xd1c1a588cd0c86 0x22544a685ff01fe 0x1d40e782fd09d2 0xc14002810f019a) (w 0x3a4000883d08e6 0x10ea002c1a1000e 0x1440f80cd8f76 0xcc444441478002)) (q (w 0x10e4466861902cb 0x22544a685ff083e 0x70c23480730c66 0x1c4425a893f0eca) (w 0x12cc38e846108ae 0x123428b88990a32 0x3a40a1883d08e6 0x21c427282f9021e))) (q (q (w 0xaec1a28926834b 0x178438e8a371112 0x1d9435181c30cc2 0x1324270894d090a) (w 0x21c40748473034a 0x1ca0d2c2f9021e 0x60c0b4889900e2 0x21c40a1883d091a)) (q (w 0x1902038c4c909ca 0xd541ac88cd02ca 0x134c44a85ff0f8a 0x1c43b281b10f2e) (w 0x20f40d287830346 0x1c617c810f01d2 0xc54039c2670495 0x222449e82830316)))) (q (q (q (w 0x1abc33085e105ce 0x253c442889f060e 0xb0c08782f900e2 0x1c07481471012) (w 0x4002881f0342 0x59617f8384828f 0x62e15e81698aee 0x68e26881c71299)) (q (w 0x7341a280c10711 0xcfc275894f060e 0x43c17c81a30eca 0x51c06688090586) (w 0x1c0748005103e 0x1e0d0800108e6 0x24a060c265070d 0x19341d380cd8d9e))) (q (q (w 0x147c14482db0d36 0x51e17b82c303da 0x90c35084cf0909 0x11cc16c80b70caa) (w 0x74a0d0c2f70586 0xe1414e822d03d6 0xd141ab81a1064e 0x18c435380d31206)) (q (w 0x45408e82d10cb6 0xbdc10382c308e6 0xe8446b4115828e 0x235424241a183da) (w 0x16c42b886e6834b 0x26520d3c4c90902 0x58c25f41a988a6 0x58e08982cb0b52))))) (q (q (q (q (w 0x1b3436286370199 0xb0c28f81ed0a56 0x3bc46a891e819b 0x6b60e688ae8357) (w 0x237a0dfc3091411 0x6860d081cd8b3e 0x37446681ed1279 0x43c51b81cf8cb6)) (q (w 0x48c44241d381d2 0x7b41d081a08247 0x42427b81228343 0x8361c8820e83ab) (w 0x42427b81b10bf9 0x13dc1ae8306841f 0xbb432c804e8483 0x17841bf8706809f))) (q (q (w 0xb9a121c10d0d46 0x73e08782c3039e 0x178436385710dc9 0x132435786a70b62) (w 0x91e239889f0926 0x48c090805b14c9 0x178416f427181d2 0x91c44283270d5e)) (q (w 0x272c372424783da 0x3a40e7428d85be 0xa8e2bf853e839f 0x121a167c98d0489) (w 0x178445c893d0a4e 0x43c44286af0d4e 0x24f2168c0e908e6 0x43c0e781210452)))) (q (q (q (w 0x15fc2ca412181d2 0xe244c683d8839f 0x3440a2422984ca 0x46c12041458f06) (w 0x90418c87828483 0x6ac3b2833f0f76 0x11cc17b81ed0586 0xfca169c0010357)) (q (w 0xbc640482db8f76 0x400387d705a6 0x1d92169c0010fe2 0xb0c12042fd89a2) (w 0x202400082da8483 0xc3c02687830482 0xc8c1ec432d8002 0x23f427083870332))) (q (q (w 0x3640778765067e 0xc3c3f8832d0342 0x1eec23982d310e2 0x21e400080070fae) (w 0x5ac02242d38002 0x13ac3dd81ab0fae 0x2022022c87905e2 0x90440441ab8876)) (q (w 0x1eec13b83f30816 0x11413bc04d0f06 0xcb62aa8878808b 0x283c35743478fae) (w 0xd7c44280ef02fe 0xe3408d8765064e 0x47c15e878311fa 0x2024161834702d6))))))) (q (q (q (q (q (q (w 0x1143dd854507e6 0xe22022c7f105a6 0xbec120411f86be 0xd1e17f82ec82ff) (w 0x154c3a584e10f99 0x15dc50d40ed81da 0xd263bd886904ca 0x21a21a5c6f90f8d)) (q (w 0xd663e683558aa6 0xdde2a2859508d6 0x1dea185c30b1411 0x76e06081db0482) (w 0xfcc3b4817f0f7d 0xae40ed85530182 0x154c3d640c18616 0xe321bcc78703b7))) (q (q (w 0xb4c02283790182 0x16042e183768183 0xcdc1af837d87b2 0xb4c1a583790182) (w 0x1e414840c1808a 0xaf4461833d066e 0x8ec201823c8703 0x15141c080c08707)) (q (w 0x3e43e840c185a6 0x5fc21d88028703 0x1ec41c0816b0efa 0x30602282d30182) (w 0x8ee3ce808b0475 0xe5e3f485530f79 0xe8e060804505a6 0x22c1c143b99186)))) (q (q (q (w 0xcdc03c87290fc2 0x15141d183b9067a 0x3043f580c105a6 0xe8e46187ce8183) (w 0xf4a1dcc5570aa2 0x10d4220873b14ae 0xb241af85810b2a 0xcdc19e8079057a)) (q (w 0x1f3c1dc8873091a 0x3041eb85570aa2 0x11602282d30a8a 0x21d2060c0790705) (w 0x230c3e942d38aa6 0x114440800105a6 0x30604580c08773 0xcdc06082d30fa5))) (q (q (w 0x1cfc42583b9067a 0x2204000854510f6 0x154443a40c1808a 0x11444080010182) (w 0x20244cf866e808b 0x30647e82db053a 0xe944a481630f05 0x1a6444f8809074e)) (q (w 0x178c268814711be 0x3043b280ef123e 0x11cc0f6827709d6 0x220400387d70282) (w 0x30643c87f10a3e 0x173436881ef0125 0x147c32d865d0d8e 0x21e20b1c2c303da))))) (q (q (q (q (w 0x230c3eb41ef8a96 0x11406081ef0773 0x153c2a383a28183 0x30602280c10002) (w 0x4541d1c3f31011 0x9dc27584d1113e 0x1f5c07787bb0282 0x1d940228881000e)) (q (w 0x45606087f1067e 0x100c045833b0705 0x1eec3a181ef0fae 0x11408a8545109e) (w 0x3043dd835f066e 0xa5c2998868822b 0x1fe213bc08b0706 0x9dc3ba817f0876))) (q (q (w 0xf642e187cf02d6 0xcdc1af80010a8a 0x9dc11d878684ef 0x153c2a280c10e76) (w 0x11408a80010a8e 0x45400085470fd2 0x9043c140c1808a 0xc7418c8809133e)) (q (w 0x13dc41041158f76 0x99417f87831012 0xee211dc3450f76 0x22aa08ac7f1022a) (w 0x1fc4112840b0476 0x9de2a488788477 0xd7c11d87d7000e 0x3040228115067a)))) (q (q (q (w 0x208ac7bb1102 0x11406081150a9a 0x12144d586e4808b 0x30646688b90d8e) (w 0x1c743c1806703a9 0x74c40480af06d2 0x20f44408387068a 0x50c4d180e90f76)) (q (w 0x13ac03840af808a 0xb4443c40719102 0x1c6440800700e2 0x45617683630705) (w 0x1143dd80710355 0x2be3f880af0fae 0x233444489871011 0x19c0e1814d0bfe))) (q (q (w 0x1e0c132838b1222 0xcf4193887f041e 0x24cc3dd835f066e 0x268c3f8833f0eca) (w 0x7560228143015e 0x1e403883471011 0xcdc3f881d50fae 0x1eec02280af067a)) (q (w 0x86c167407190fe 0xbe40d541d585e6 0x68c121891e8357 0x91c13841a388e6) (w 0x1a8417487a68477 0xe9432686551116 0x7b446f82df074e 0x43443c84730a3e)))))) (q (q (q (q (q (w 0x1eec1af827b0476 0x220441e83270fe2 0x268c19f87651266 0x16bc369423b8286) (w 0x7bc11d84e5091a 0x50c4d181a310e2 0x1fc43dd835f04f6 0xc9c19f89330eca)) (q (w 0x2bc0228881107a 0xcd43c1407180e2 0x114499833d041e 0x1eec201833f0eca) (w 0x1c43eb81ab066e 0x2bc3f880450f76 0x504163823280e3 0x8ac2f088b91286))) (q (q (w 0x1abc353806300b6 0xc4423988850246 0x16e07480010aa6 0x740a689470465) (w 0x8743af86930386 0xc940ba806103aa 0x1c641ec82b900ce 0x1dec1b483ab0712)) (q (w 0x154c188854501f2 0xe4c1c888b080c7 0x200437b8063015f 0x43c08681050212) (w 0x11cc074805b0202 0x16e00081db0aa6 0x16c0d1c225072d 0x3a40d1405b8002)))) (q (q (q (w 0x48440041ab8002 0x61407641218146 0xeac36987190992 0x50c239848d0ef6) (w 0x6ac27283110a8a 0x1bdc275886909ee 0x154c0ed805b044a 0x41403141858002)) (q (w 0x6144178101021a 0x1bdc16984f70242 0x76c2a9831108e6 0x68c02d81ab0002) (w 0x16041bb405b8002 0x76c112838107b2 0x42a785c30dee 0x76c02d833706be))) (q (q (w 0x1314192405b8002 0xe241e283d905d6 0x15d41ce82ff07ee 0x16c436984870aee) (w 0x1a9c26480551172 0x1234442889f0246 0xc342a2814308e6 0x151c3e8846b01d2)) (q (w 0x18e00082d10f7e 0x10c444587710921 0x137424282eb0d32 0xbaa090c4730992) (w 0x4842d880d10aea 0x18410e8691003a 0xae4192817502ee 0x1da41b4838907b2))))) (q (q (q (q (w 0x40408681050212 0xb443e887bf00c6 0x1f1c3e787cd0a8e 0x3a4057805b0002) (w 0x250c4fd8532803b 0x62c1a285270ffe 0x1c042d88389090e 0x1ab426485e11172)) (q (w 0x221444f86af0d4e 0xaf4074830d08e6 0x992031c00105a2 0x1db41c4846b11ea) (w 0x1de2057c2bd0ffe 0x62c1c28a1b06d2 0x15140318109015e 0x18e00082d1057a))) (q (q (w 0x8f401780490119 0x24243fb83ff11e2 0x50c16880631092 0x12615e80010a8a) (w 0x20040bf83490711 0x42a28a1b0316 0x18e4238869057a 0x5434a40498092)) (q (w 0x18a046c019001e 0x400e80490a8e 0x258c183401d80b6 0x1ab43808389068a) (w 0x1f64180810f110a 0x286c299818b0af2 0x1ef43f087e7057a 0x42a285c3003a)))) (q (q (q (w 0xaf4164401d80b6 0x42a2801d0f0e 0xc643b4401d80b6 0x50c07482268093) (w 0x196c291864a80c7 0x16ec2da8a370bba 0x423982c3021e 0x1b4c2bf8188820b)) (q (w 0x1f843f587e70a66 0x50c02482bd020a 0x13ac03184f700b6 0x151c246801d09ca) (w 0xa2c41940498002 0x9a404c85bb0b72 0x6340fe80ab031e 0x184c29f844b02be))) (q (q (w 0x1a7c1e2857f064a 0x70c17583130d46 0x135c14e83d9090a 0xe2426484dd01da) (w 0xeac1b485190e12 0x1f343df876908d6 0x1f4c3e387c30fa2 0x1394000854508e6)) (q (w 0x1fe2055c4eb09ee 0x124055831d015e 0x16c00085450a8e 0x1394275806309ee) (w 0x1e7a024c48d003a 0x135c13288f508b6 0xaf43c286d30712 0x1243e788690ef6))))))))) (q (q (q (q (q (q (q (q (w 0x42a28143091a 0x13ac27b84e500b6 0xda41b94049803a 0x1d9c08280ab8f1e) (w 0x1e2c03187ad09ee 0x18e27584e5091a 0x114038801d0092 0x1f1c1be87d0803b)) (q (w 0x160429940498a8e 0x1f843f587e7015f 0x151c16885c301db 0x2bc401410d8002) (w 0xa42090c7f70ffe 0x170c09041758426 0x15140ba8547021a 0x414076410d8002))) (q (q (w 0x13ac00085470242 0x1242018175021a 0x12649980010a8a 0x1fa2076c1751001) (w 0xb8405188750416 0x42a280ed0602 0xd7c02487cf0806 0xcfc19b833d064e)) (q (w 0x416880aa8093 0xc3410787670f5a 0x1243c5874900c6 0x12619f893300b6) (w 0xd8430186a102a9 0x193432a888f1116 0x16e23982c31112 0x1c402280490039)))) (q (q (q (w 0x1262aa81a0803b 0x48c1ef83dd1161 0x18e08783010002 0x196c06e85690c95) (w 0x18c2dd85b5146e 0x154423980e90586 0x28c08783010002 0x10ec400406385c2)) (q (w 0x15442ab87cf0f5a 0x441380630002 0x741eb804500e2 0xb84051805a803b) (w 0x154c40b404581d2 0x205434e816c80b7 0x16c3e085c3101e 0x7440f872d0002))) (q (q (w 0x408282d080c7 0x5dc09f407181d2 0xbcc19289ad02f2 0x17042d883450aea) (w 0x250c242859b0992 0x1ab42f088b90e02 0x124429386af0d4e 0xec41e582451162)) (q (w 0x150402185790afe 0x1e4c239848d0a7a 0x3a418681430a8a 0x1fcc00085471032) (w 0x2ae00e881f00e2 0x26b206ec3c50545 0x37436984d709ba 0x11ac47a80ab09ca))))) (q (q (q (q (w 0x1c44a885c3102a 0x151424685471032 0x402d87c10fb6 0x50c00e880f103e) (w 0x1c600e881700c6 0x1c4055c551102d 0x1c600e881f0002 0x1784475852705bd)) (q (w 0x1dba06ec6af0d4e 0x1e4c080810900c2 0x12541d888bc81db 0x11ac47a80dd01da) (w 0x1fcc4a885c3102a 0x18c18680e9008a 0x151423985471032 0x402d87c10fb6))) (q (q (w 0x203c0388327103e 0x11600e8817003a 0x11202dc2fb1451 0x7440f80010156) (w 0x7622c81ce8003 0x213a022c5c70001 0x139436940638ab2 0x21c41df849100e3)) (q (w 0xe9c1d284c90b8e 0x1a842438485073a 0x193432a888b0c06 0x12340a180e905be) (w 0x20f4031853108e6 0x2ae0f680010606 0x1c7405e80871141 0x194414e82a7003a)))) (q (q (q (w 0x28141a980ef036a 0x1a041fd87830eca 0x18c1ba8871009a 0x1d0c3f88303064e) (w 0xf4a043c0ab0b8e 0x34429f8061026a 0x131a030c2cd0436 0x15fc52140bd82e6)) (q (w 0x1e0c27d80bc81bb 0x3a42bb80cf048a 0x23443a185b10e22 0x1fc4000868109c2) (w 0xec404e40ed8f76 0x121c27b839d0922 0x13444586a10f06 0x2ac32686551152))) (q (q (w 0x1d94077832f05be 0x27c4022887101da 0x7b4000830308e6 0x18c42780dd0fe2) (w 0x1e0c2e3804c80c7 0x20241a7824103a6 0xc0c41e888100c6 0x21a031c7f10002)) (q (w 0x213c0008063064e 0x18e43c87f103da 0x1b2420886d700f9 0x1a8c34f82c70bc2) (w 0xe941d38485034a 0x11cc0f6851f11be 0x34a03ec54b01d2 0x152c21e408782c6)))))) (q (q (q (q (q (w 0x80c14f85608157 0x250c19482c70bae 0x1b342f082df06f6 0x13242d885710156) (w 0x147c46f83a700fa 0x18c40f686a705c6 0x11cc00083030182 0x16a423c407d8a96)) (q (w 0x124408982cb099a 0x13dc19781b5048e 0x13434087830eca 0xe9c1d2807d0e86) (w 0x11cc06088df0d4e 0xc0c427883d1102 0x147c2a581ed0002 0x1a043b2404d90e2))) (q (q (w 0x1f607480ef0e86 0x213c0228871009a 0x8b41b68504809b 0x1b5c48389bd04be) (w 0x152c0f6810114be 0x30403888848183 0x12340a180cf0f06 0x418187bb107a)) (q (w 0x11cc46f83a5074e 0x7b4055854b0a3e 0x28d43a140718fe2 0x1a8424284c900e2) (w 0x195444585cd0d92 0x11cc16f864d0ca6 0x7b40008303109e 0x1340228871064e)))) (q (q (q (w 0x1fc443c806310fe 0x1fc4022887100fa 0x58c48a404d909e 0x152c0268809040e) (w 0x1fc443c887f0606 0x1363eb800100c6 0xb341a0858100c1 0x2624073867880c3)) (q (w 0x1554239868b0d42 0x26041f040638742 0x15cc48e845103fa 0x75c2eb86d7053e) (w 0x222c344857f05c6 0x136c34c869f0e22 0x23440d385b11262 0x3bc3b280df01e2))) (q (q (w 0x21fc31a84730092 0x155429785711482 0xb5c19483270aba 0xe8436589210b3e) (w 0x20f403186550606 0x18e00081ed1102 0x1a9c29f84f703ed 0x1bd410d85810f06)) (q (w 0x123419382cd00c2 0x14ea030c4e10f76 0x1c442bf8287088e 0x15dc4f8824502e6) (w 0x18446885b10332 0x15f2030c4e10f76 0x13942e084910766 0xa7c51d831b0b56))))) (q (q (q (q (w 0x1ac48e871d054a 0x1b7431686390422 0x1bfc07381d70bae 0x9ec31886870d4e) (w 0x220419382cd0dea 0x7b42aa87bb107a 0x138406f80f10742 0x3bc3b2806310e2)) (q (w 0x11cc00083030092 0xc4c14f406b85c2 0x7f410d891d048a 0xb8c1d885d70a86) (w 0x139431b888b0922 0x1b9c28c86cd0d8a 0x15c42bb858b0b0a 0xf5c030806b0b62))) (q (q (w 0x15543dd883d1102 0x3c406c83a103da 0x18c43884e101be 0xc0c02480ef0eca) (w 0x18629884730002 0x8c42be834f0b81 0x1ae436e85990162 0x1a840eb89211262)) (q (w 0x194c32a80e70d92 0xb5c13d86870dfe 0x20f419382cd0dea 0xe840f685550f76) (w 0xc0c02480ef0eca 0xb0c29884730002 0x19841a6814480d7 0x6642b886e70d9a)))) (q (q (q (w 0xb0c03588d10b62 0xe842aa80611012 0x18c43884e101b2 0xc0c02480ef0eca) (w 0xf82030c4730002 0x222c34584910642 0xedc52086c50d96 0x21c4270806110fe)) (q (w 0x124077876500c6 0xc0c23985550742 0x11443840498002 0x1f5c0248878808b) (w 0x51a024c04d0fe2 0xc7c1a1404d8a96 0x18e10d825c80c3 0x27a035c2c3145d))) (q (q (w 0x129c13a407181ee 0x27e2a584ca80fb 0x20e2058c55901b9 0x155452040c1872a) (w 0x37617b866e81a7 0xa22073c4ad02d9 0xe4415940ed85ee 0x3362a580cc820b)) (q (w 0x2b2049c1ed0125 0xbdc04940ad8366 0x4261d084868127 0x4360e580690299) (w 0x43e36785cd0125 0x1d440483750005 0xcbc0e2850b1102 0x33c3c180590eca))))))) (q (q (q (q (q (q (w 0x42468049060a 0x11443c87f10e86 0x16627d80c48007 0x21fa03ac5c710e1) (w 0x213c43c85490baa 0x140018045125a 0x1644080010092 0x1140378a350005)) (q (w 0x11cc3f882c305ea 0x31600288090002 0x5bc07b80a50335 0x1c442bb81971476) (w 0x23442d8810100b2 0x198406887650252 0x2dc3518327065e 0x31442783a10212))) (q (q (w 0xbd4022806f0006 0x1440482c30002 0x1643c84730fe2 0x3cc34c81011431) (w 0x1140b384730212 0x13dc02480031012 0x902001c0050f06 0xc43c405985ea)) (q (w 0x4002878300b2 0x115c00740038fe2 0x38c3a5400588c2 0x117428c406f8e4e) (w 0x1fa4077875e816f 0xbc2c68518818b 0x23c410b873100a2 0x14627087bb082a)))) (q (q (q (w 0x1514028827710fd 0x10d2028c953109e 0x15dc2c782550b02 0xf4c2a4887f082a) (w 0x1eec068812710f2 0x254c42784e10a8a 0x33c02c8782819f 0x424680511012)) (q (w 0x3bc3b28881000e 0x1d0c06c8049008a 0xe3f8800301d2 0x3e43e785470fa1) (w 0xc2e28000800f 0xd2c2a887ce8003 0x155c3e740458df2 0x230443540498aa2))) (q (q (w 0x15442a3884880a3 0x211c2a6887280b3 0x643b9405980b2 0x2334363828c819f) (w 0xb0413040f383da 0x140405a81ae81ef 0x135c26e849e816b 0xbc13981fa81f3)) (q (w 0x62c2cb402f846e 0x13843ac4113857a 0x127c27d86d28243 0xcac19886408247) (w 0xb7c0f886fc824f 0x4fe011852c826b 0x5161868305103d 0x51e1ad81ff1225))))) (q (q (q (q (w 0x175a08ec11d1361 0x127a0aac0db01d6 0x554093416382de 0x11140b18198824f) (w 0x49c090875901a2 0x346193885901b2 0xd7a090c2c314b9 0x5561c5838d0526)) (q (w 0x24a0b1c0eb0b45 0x173436889af01d6 0xb0c32d865d119a 0xbc2c840eb85ee) (w 0x197a03cc55b00f2 0x46c51b82f90c5e 0x1984445875282cf 0x5b62d386f30dd2))) (q (q (w 0x5be38e8069109d 0x26ba0b3c35d02cd 0x1b3431b85e106a2 0x152c0f680cd0156) (w 0x5b2066c2070586 0x46e08d84f706ba 0x70c52a416d85f6 0x214c2e1885c82eb)) (q (w 0x474068417f8002 0x51c16188bb05ae 0x1ddc000882503da 0x198400087c90236) (w 0x102c2d386f30bc2 0x3441f987fa81a3 0x21042a887a10fc6 0x5fc000885d10aa)))) (q (q (q (w 0x4762e288108237 0x46e000885d0236 0x5b6000816d0fc5 0x20440b6816b0eed) (w 0x154400087a10b8a 0x17141f9881082db 0x43d0816d0ff6 0x2154420885d0236)) (q (w 0x3440bf411b8002 0x43e488550aa6 0x442e80010fc6 0x5b63d083f281a3) (w 0x34600080d10ff6 0x4720c2c2b106bd 0x442e800101a2 0x14840fe802e81a3))) (q (q (w 0xaf439786e90d9e 0x21542a387350abe 0x15e42af8a1b0fc6 0x204407382bd0a66) (w 0x46c0bf80d10b8a 0x10cc3ac402f8002 0x1fec091877702ce 0x1f8c07c835f0316)) (q (w 0xbc42b801d0b02 0x14cc3c280e70e6a 0x204415e855f1436 0x43d0848d0b8a) (w 0x2174068817f0236 0x7cc09f401d8002 0x384414402f81ca 0xd8c19240d1861a)))))) (q (q (q (q (q (w 0x1eb42a8879c81cb 0x47609881dc8237 0xe8434d85a111bd 0x1a32091c1ed0aaa) (w 0x4fe00a800f0032 0x169a015c02b1101 0x4e405a4167913a 0x5fe1d089ea816b)) (q (w 0x4fe26b84dd027d 0x26620c5c9050909 0x109404d418d83fe 0x65e12c817a8137) (w 0x204a0cdc1071051 0xa5409441a18b8a 0x4a640482c305ea 0x145a0d1c01d10a1))) (q (q (w 0x280c1f341a589ae 0x1bc4302868b0296 0x2104034872f0de6 0xc34226846b0da6) (w 0x1c540dc84d70fc6 0x28ec26b85190e6a 0x68a0d3c4d70eee 0x20320d3c1a70a06)) (q (w 0x69c00e8851094e 0x18c02941a7834a 0x18e51d871480a7 0x384186816700d2) (w 0x6ae40688410fc6 0x1d640d581c300c5 0x69c0d184a70e6a 0x68a031c1a509ae)))) (q (q (q (w 0x18e0d280630952 0x12a43d283f30341 0x6860318001034a 0x68e0d084d70da5) (w 0x205c49285510f11 0xcf4407872d0fb6 0x69e2bb85b1064e 0x6ae49b8a1d0fd1)) (q (w 0x129c26b85c5034d 0x9140d08063034a 0x69e0d1818102ee 0x1e4c1d0832f0f11) (w 0xda43d6811b0f16 0x1c943ce874905e6 0x140c09c81a703c6 0x18c0d281a3094e))) (q (q (w 0x14c17941a38342 0xdbc2538139094a 0x69426b840f0da6 0x1ef2029c1a30342) (w 0x6c40b3806d0876 0x1f843b5878b0e9a 0x65e00b81968343 0xe4209813b13d1)) (q (w 0xc8c05383ad03f2 0x65c204817b04a2 0xbfc4f082448073 0x15dc19e85b0814f) (w 0x12941ea80a70277 0xe400880d702f2 0xffc005840f0122 0x69425384a90302))))) (q (q (q (q (w 0x2e21d84f909ae 0x4605982b7023d 0x6bc00880bb05e5 0x103c0bb83690272) (w 0x5cc1ec81688023 0x44005833f0ac6 0x292005c4f90302 0x65c19f819d1476)) (q (w 0x343dd80fb00a6 0x1024005824f002e 0x694254818109ae 0xc42e400b89f2) (w 0x154c430400390ce 0x2c3d283f28023 0xf0c24e400b803a 0x14e27e82868073))) (q (q (w 0x1cba048c3a11399 0x8d42a280550a22 0xc340f181e10592 0x1eec0748101057a) (w 0xb8421d878b11f2 0x1c9421d40a582da 0x3a43f240a5814a 0x24d439740a78002)) (q (w 0x102c00884c90167 0x1f2c39b80a710ce 0x43f280a511de 0x1bac39740bb82da) (w 0x4443080bb01e6 0x2943e5840b10ce 0x43f28737014e 0x129c01c40a782da)))) (q (q (q (w 0x1324487403989fa 0x233445c80f3135e 0x3a40dc814d0bfe 0x19c3f8878310f2) (w 0xda4052840b02da 0x184415082008177 0xcac427839f041a 0x11dc23a82d90072)) (q (w 0x17341bf84850b42 0x17fc30088cd1172 0x10c40e1814d12ae 0x132427081510eca) (w 0x35e0748067107a 0x17fc31889ed0291 0x3a406b81ed01e6 0xac05d87f110f2))) (q (q (w 0x29420582e102da 0x2ee053871d00ce 0x2ea05ac3690169 0x2943eb87bb07fe) (w 0x35e253851c8177 0x21e42aa884f13fa 0xcb442740fb8fae 0x2ec07d81510072)) (q (w 0x29400587d70e86 0x2d43bd40bb814e 0x59c0e181b10e32 0xa3a05ac75f01c6) (w 0x24cc24580fb9172 0x47c5298936823f 0x1b405a411f9266 0x4e608f80b5908e)))))))) (q (q (q (q (q (w 0x1f1c3e780fb1075 0x11420581390e96 0x1c9c529873a81f7 0x102c07d8729096e) (w 0x29c052816d008a 0x3ee27084c90176 0xbac360811f0f3d 0x132426e84e101f6)) (q (w 0x1140b6840b0016 0xa3a07dc0a50176 0x1c9c39d872901e6 0x1bb427f8a30823f) (w 0x3cc34581a10fc2 0x12dc08f86eb0de2 0x2ec0b6804501f6 0x169c052840b014e))) (q (q (w 0x29405d80450816 0x119c27f85188273 0x70c0d887190ef6 0x1d7c3cf806d02ce) (w 0x47c0058139108e 0x5b402280fb096e 0x29420580a70176 0x121c2b885da829b)) (q (w 0xc9c45c86c70b62 0xe842d387890dd6 0x1143de87c70f9e 0x4e405a814c82d3) (w 0x102c25b811f02d2 0x2ec022816d014e 0x1e7a05ac0a501f6 0xcfc005805311a2)))) (q (q (q (w 0x4e605380fb016a 0x22e436380f30355 0x47c0b48139051e 0x2ec022816d0816) (w 0x158c2b880a501f6 0x3a40f4411f816a 0x67421780530d82 0xcfc2b1811f01b2)) (q (w 0x5b400580fb016a 0x19c0ca4053814e 0x19c1ff86de80cf 0x13fc08086050ee6) (w 0x169c24e84a30de6 0x5400c800f0792 0x25c401c82eb082e 0x129c052840b0016))) (q (q (w 0x19e05d80a700a6 0x941cc83c90139 0x129c00a8019001e 0x129c2a78971004b) (w 0x2744b882ea813b 0x29400583790072 0x29c02984a70176 0x2962538970813b)) (q (w 0x1b0205ac0a700a6 0x27403380b50072 0x2e00580a700a6 0x219a029c9790f49) (w 0x14a008c7cb0022 0x2e00583f3003a 0x14e07e808f02b9 0x494029897b001d))))) (q (q (w 0x13742548a07025e 0x127a029c4d709c2 0x13e422189c908ca 0x312033c4a90a2e) (w 0x16c077874b14ba 0x23e193833f0586 0x265404ec3a10f3d 0x5f404682eb0e06)) (w 0x1bc42f0868b011e 0x110c2058a130de6 0x47c045089a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,1753208),(2,1013429776953188485),(3,126455112474729),(5,15101075639),(7,119860593524869),(8,117659019321430),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,87),(18,557138912068617926376649146470),(21,876598),(22,792726454291046533),(23,59156325144639835976056555143925276677),(24,8560262142083443769477),(28,123709488226505),(29,1076486768806142126),(33,127558852403366),(34,109962438058089),(36,92367097765961),(37,7969961814377993781383),(38,31133566480215799031472148),(39,8486371573100698853544),(40,1035951067718557792),(41,68010231782587353022013584),(44,126457259958377),(45,11363739317949035880468),(48,864796144500572316),(49,1013431976646877268),(51,1013430876867076180),(53,93090424349583742872231965),(55,6198808653876867432469),(56,8117414155484079988869),(57,32038895677780574146437148),(58,15033368641),(60,8781690612866063106217),(62,1040455223679312073),(64,123155503849496),(67,2109625644956379683443027552411689),(70,981897982156275784),(71,20554820153699778006248261273496603469238415843381),(72,107598382910852910686052425),(73,7261835529744121302002566739337220),(77,9887945740058032709636),(78,8043708269816493711429),(79,13134545706772720951337),(80,923334691171475592),(81,1491011),(82,123709488210121),(85,13134568225872583925796),(86,389300641935232441916208542080267184160785),(87,8523409182482702393513),(88,15503843529),(89,2454429081378453530254516672471060),(91,1013431976714690705),(94,999920078253678749),(95,869287647687671838),(96,32039670540121858879045636),(97,123709823844497),(99,14610375307411482837058),(100,860283745827127432),(102,32644797613768524266119209),(103,65894058146376852752597022),(104,36573843204818238504640534),(105,107598198429891477224464425),(106,1693419987123232809),(107,1013430876867526857),(110,3800484172986658979881),(114,869298094726373530),(115,123708548391065),(117,93997782959210404992327709),(118,10957829906074121445417),(121,1032508487521463615554312282132),(123,106115624050833),(124,123709890871380),(127,123314344747336099095494722),(130,32040076413534073967386652),(132,12544240880419607224340),(134,84627500890423567606513681),(135,8621046651157975999391358970568708),(137,70125372252481249764253858),(138,8560158545545971155080),(140,13872960433317118541877),(141,109962102513769),(142,1040449724912951449),(144,93091014622876103441031209),(145,250093509754502660037707898900),(147,262463237855265752723526688774),(148,55010552393885023752921110),(153,1071986468787191953),(154,419245490366227133312151443086209666039812),(155,1906700024235119248655621244010518),(157,14765531309),(159,123709890871403),(160,67),(162,105556941905945),(163,11437233557519181668393),(168,123709890871416),(170,106114684608674),(177,93091014604860055328366597),(178,7121289989798959087778),(179,36573843218329037118275592),(181,106114214805663),(183,900799098364567561),(184,1013431976714756297),(186,84627500849876327553220625),(191,13134563722822712729673),(192,123709756727450),(194,106115557105826),(195,8560329683981280026786),(196,123709890871348),(197,841892317396752661897848201236),(198,2150098843603716459575852614696964),(201,8560262142083645120710),(205,299612923644655058713372205076),(210,123709958086872),(212,99135754568056224505733137),(214,84628386293598462681448465),(223,92362802372633),(228,711654512695975969),(230,257522056684620191652565516308),(232,84627500849874128328622087),(235,15089819494550180372486),(236,995401077208121372),(238,1040449724912705686),(239,1040449724912705683),(244,119860593524788),(250,10773348923201055662084),(253,11544076420),(260,732891939128536606404528775175),(262,262470492295739760873408970758),(271,1062977070844739758),(272,84627943571747290721992712),(273,1035927981531652230),(276,7121289983750705504413),(290,102266259734690),(292,102762421355449467036540948),(293,32038895677780574146494492),(297,130857387614409),(299,107598235323379625314820132),(301,119989023840511190087385094),(306,869299742987010207),(316,1062977069167222960),(318,15033376820),(320,869291495978688669),(322,106115154411670),(323,123709958095055),(340,32038895664264827462058000),(354,123709957939353),(358,103915527094429),(359,57430913191187504625344669),(362,869298643609600157),(365,12953510008),(373,981897982156013608),(376,12952993846),(382,702627519077785685),(383,869299743725289634),(389,92367097372725),(391,466985),(396,106115489874079),(409,869298093048455313),(426,1008872844031688745),(428,1008898683628757088),(431,106115557081250),(440,105565935476894),(455,8744801644813093511366),(461,896305396087570564),(465,106113744699446),(468,25390246441303524251942918),(469,70125113998064216421163153),(471,13691822212),(480,12027736550504854511622),(484,65894390187793823386845316),(487,1008928926910234782),(490,1035941177416278150),(492,106115355779234),(501,732891939054749636707565772808),(505,12953510050),(506,106115154329757),(509,1040455222470844551),(515,923326993851793540),(517,1376313),(518,932334193106534532),(521,986377388634980484),(523,119860593524899),(529,107598235323386772811522116),(531,855787295844065427),(533,1013429776952729733),(539,13208337187768711651407),(541,106115154387106),(543,819738700769837077),(545,123709823844559),(546,13758898333),(559,1040449725315408017),(566,1008889885857849365),(591,119860593524820),(603,85772108210197),(625,121509860581496),(641,120410952949917),(643,981897982155915292),(650,6715317487940734992405),(666,13208413748962577801223),(689,129757473153181),(691,981897982156128310),(693,6494028626001543626884),(702,1648378493358686254),(744,1787965337157812228),(747,1823994134176776196),(749,13134568226422340083780),(750,36572293687334791498874900),(751,3514653),(752,3547445),(757,123158255820896),(769,3514649),(770,3547417),(777,3547421),(778,3383583),(779,1071984269764190384),(786,28317776298905680239081928889019472716925268705284),(787,10810269458237556883522),(795,3547433),(800,1819512527466643500),(803,1040453574210543817),(812,106115489980583),(816,3547447),(820,12885893172),(824,707149264137011320),(832,123708548292761),(837,3514697),(845,2109620692288900960889202582781972),(850,123709823844557),(856,80273342496852),(859,864771401797632064),(861,819735405523927094),(864,981897982155882520),(865,1008886589873487968),(867,3416421),(868,3481957),(871,3383655),(877,80273342496820),(883,107598382910851808959569961),(890,1032473428561865710277509947433),(893,3383679),(898,123709957972125),(904,119860593524856),(909,1032472521277227706945060118553),(919,1693419987324543001),(931,15101264077),(953,711649014467035166),(962,127558449995952),(964,36573843348953219870400537),(966,36573843236354982177611796),(973,15033376868),(975,119860593524836),(977,10470203527),(1002,119687567270473414545522717),(1007,900806795013726238),(1019,900819989153259574),(1030,109959283810388),(1041,1013431976714764495),(1043,109959283810356),(1053,102762421323924269040902169),(1055,80273342496888),(1092,11363577188362450542617),(1095,3383607),(1096,11474127033020337799188),(1097,153521491862242315378102550548),(1098,25691961310803128658108438),(1101,6896281739058667973788143892611076),(1105,1013428127551529110),(1110,1866130252360779871084523250941964),(1113,977365238222078024),(1116,3416405),(1117,11363739315200122454036),(1119,1040450275608436886),(1121,12953551017),(1122,14647012062339038109700),(1123,106115624304809),(1124,3088693),(1125,1265562078530797588),(1126,3416373),(1127,14765629628),(1128,13758857373),(1131,210474592166826171374978236436),(1133,977365239832690760),(1136,14765490285),(1138,1396146124611641369),(1140,1013431976446263501),(1142,123158188204128),(1143,963862685005815845),(1150,12953452701),(1152,972863841443577989),(1157,11363464596172743024676),(1158,113260906135695),(1161,11437260579666835972134),(1166,732891939054749636707565772838),(1169,972870438513442949),(1170,900825484295184448),(1177,85767611424789),(1178,113944653082425120482689044),(1179,109956867596340),(1180,900819986737045558),(1182,11363577185613537116185),(1184,10330793705214771929108),(1185,93090424309049696622772249),(1186,3136194219649335025689),(1189,130869356172006858332340249),(1194,1013431976446255249),(1195,227806659411186194648897060872),(1196,1008926177124515936),(1197,8486475169635688054937),(1204,12953444519),(1205,102766074229610826873438228),(1208,123709555318985),(1211,1013428677844271263),(1213,123709555400911),(1214,1013430327178879133),(1215,102762089250996398223433765),(1217,118757524684933),(1225,8302021240249378193558),(1232,100059383767081),(1234,83566709350441),(1238,981897982156210240),(1239,93091014604860055328464916),(1241,3136194219649267900441),(1242,93694038668630720082337817),(1243,7969961827575153287318),(1248,93693817303195487094300710),(1249,13208337187768711176199),(1250,85765463941141),(1252,1013430876867526809),(1254,13134568226422474448964),(1255,4021809092317285990444),(1258,1071984270166909129),(1260,8560194582591139094664),(1262,108312969494662),(1263,84627500849882925092773908),(1269,1603340298196131908),(1272,127558852468911),(1273,1572961),(1278,119860794826872),(1280,122060220317767),(1284,11274756136),(1285,972895729294188692),(1288,11275083816),(1289,1693419987324559413),(1291,118757524668551),(1295,12544240884268099248148),(1297,1044962121572753543),(1303,93090424349583742737989661),(1306,123709823721625),(1309,123709958094993),(1311,118761685901462),(1317,15385134050509878386741),(1318,93090424327065744601137181),(1319,129757137608861),(1325,126033652947598134902956057),(1326,93091014622876103306788905),(1328,15839494205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2506713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x272404784650e21 0x12a428b84f90886 0x11942b3408f80ce 0x2724221800b011e) (w 0x23e254851709f2 0x23c053c46503d1 0x272428b844309f2 0x119c029c4a900a6)) (q (w 0x13e422189c903d2 0x23a05ac4a90a2e 0x23e25480b50186 0x6420b839b0939) (w 0x1174287842b002a 0x2d626b84dd0952 0x814088832b0c49 0x79c48982e500b6))) (q (q (w 0x19842f081eb03da 0xd7450986f3126a 0x1dcc2ab82c301de 0x3c17585670a0e) (w 0x4fc04680150032 0x146c4bb84fd02a2 0x102c254800b0146 0x135c27084dd0992)) (q (w 0x23c05a80528177 0x2ec27e8188816b 0x12a404780b50a36 0x13f44aa8052811f) (w 0x19c04784a901f2 0x264c00c4053811e 0x1e8c07e814f07aa 0x934254856b00f2)))) (q (q (q (w 0xa6c47e896904aa 0x19e02982ab0716 0x137403cc4651391 0x16a033c067011f) (w 0x1ac432d80ef119a 0x1b6c17d82c305ca 0x49435d883f0036 0x19c0ab8a170202)) (q (w 0xc9c47e84a90016 0xaac1c58345071a 0xb4491401b80a6 0x12a415589690036) (w 0x13e40d2401b80a6 0x105c1af88c2805b 0x14c016801b011e 0x6e254897b0952))) (q (q (w 0x7a4075835d1225 0x13fc3cf82070ee6 0x94283840b05d6 0x159c34080e7058a) (w 0x105c0078019002a 0xb400d89710072 0x4f200dc00b0952 0x2c24e84a309fe)) (q (w 0x129c01683c90036 0x9401c8014804b 0x105a012c4a7005a 0x129c01680250072) (w 0x6400784a712e2 0x9601c84a7005a 0x109a029c33d04c9 0x10429b4067866e))))) (q (q (q (q (w 0xfe29a814b007e 0x18a047c5c50d6d 0x167408440b589f6 0x743f240bb8246) (w 0x4c006808e818b 0xf82073c7bb002e 0x96a075c437076a 0x170c3d440df81be)) (q (w 0x3ee2a785a681f3 0x2ea07ec5c3107d 0x43c32940bb81d2 0x14a2087c2c30c9a) (w 0x1674264811f91c2 0x4e608483270916 0x4f6184806d0441 0x22e436382570905))) (q (q (w 0x9bc139821e8297 0x167408f414d849a 0x1b1c52d8487064e 0x1a940f4414f9172) (w 0x576016897b0312 0x1742053c45b014d 0x1fc202ec06500ba 0x27741fc41698b8a)) (q (w 0x5e62e187f082db 0x3143f384a702b9 0x994167417982f2 0x5ee1668a4f0aee) (w 0xf841f480410781 0x5f61e884a28083 0x14ba099c2c10265 0x9f43f8419584ce)))) (q (q (q (w 0x13e427e81e8832f 0x77c1e3816c833b 0x4ac0ad416d8956 0x5d60ba870a8343) (w 0x1cda0d1c075103d 0x8820d2c7350002 0x9b404d41a7861a 0x33617b80cc8137)) (q (w 0x19a0d5c4e11475 0x78c0aa406786ca 0x51e17b814682ab 0x12a05dc3090175) (w 0xb0c049404b825a 0x4b61d0814a8127 0x53a01fc547007d 0x1534401414b81d2))) (q (q (w 0x5cc072414f8ff2 0x116c22540e585aa 0x6d615e8044835f 0x1b0a0e5c9c10459) (w 0xb920e7c125025e 0x1a6a0e9c317062a 0x8bc0878023003e 0xb0c10380ed1216)) (q (w 0x42200fc1ed0a3e 0x15541f5410981d2 0x30e26f80c2821f 0x48c351859f1295) (w 0x2ee07481ed0176 0x22ea0e6c1cd11ad 0x49e17d890b024e 0x121423a84770419)))))) (q (q (q (q (q (w 0x6fc05d41d58916 0x85c08a41bf844a 0x5a400587da822b 0x5720b4c7f104fa) (w 0x5760cb80c50952 0x65a0edc6690fe1 0x5d43a641e18a32 0x15d422285790266)) (q (w 0x41c4da859b0b82 0x13fc0ce876b06ba 0x181437d81e109ca 0x169c37986e90cc2) (w 0x1f6418081db032e 0x4ce06287f102d2 0x3160cb84f90189 0x65c3f8893700c5))) (q (q (w 0x169c378868b07d2 0x29c3858069018a 0x1f84099844d08e2 0x1f643f88301032e) (w 0x1fc2031c17902d2 0x18e0bc8063104e 0x754053c10b03a1 0x1bcc37586051172)) (q (w 0x10c449988270b4e 0x65c3f6818909c2 0x13240b487d90602 0x1f8c0bc87e100c6) (w 0x57439440638fe2 0x10a4054406380c6 0x93415780c90196 0x198431b81ca8153)))) (q (q (q (w 0x3bc42840c583fe 0x2bc42141338eb6 0x21842a3855110c6 0x1e9419b83d906be) (w 0x233437585a70022 0xc9c19f813300b6 0x2be00587fd05f6 0x250c4218a350e6d)) (q (w 0x15c437388510742 0x26bc09984e10ac6 0x1bcc37585e10d8e 0x218400888ef01aa) (w 0x1ff416182fb0f96 0x2bc46140118016 0x204c42f80630022 0x5f2008c5c50b86))) (q (q (w 0xa4c11140af825e 0x165c01d859081ab 0x74c14180728077 0xc2039c2e705ca) (w 0x24d2099c559078e 0xb04065415d81d2 0x2c2e188448197 0x1ce423680b282d3)) (q (w 0x12ac08e895a8167 0x214c42f81ed0166 0x743e6835910d2 0x7400840b38616) (w 0x2ce2e180b282eb 0x18c26481690016 0x5e617f85770b62 0x45410b83ed0a81))))) (q (q (q (q (w 0x5e42af81130076 0x5a417f83d90aee 0x3e41af836706c6 0x217a01dc00b06ce) (w 0x231c0274113803a 0x4c40ba404f8076 0x27540ba411585de 0x16c41c485590b12)) (q (w 0x132446380b282f3 0x18c005804f02f2 0xea2027c1690076 0x14ac3b084210412) (w 0x167c16380e901c2 0x7b452e86f505be 0x1b1c37985e10c6e 0xbc09a40b38dd6))) (q (q (w 0x147c0e380e1007e 0x1f4c3e187d10e96 0x178436386cf0166 0x1bcc37586e90c0a) (w 0x169a017c30b0b4e 0x1e6c01787cd0166 0x9ec19f8327000e 0x5d2003c30b06be)) (q (w 0x160410d853f078e 0x1e1af80070ab2 0x2c00381150101 0x18c027803b02d2) (w 0x1e00580f90876 0x176c21f8939090d 0x203a017c8011272 0xee40b8811037e)))) (q (q (q (w 0xfe091859d0399 0xfa01dc03b0e59 0xfe1d0855503da 0x13e0d4812d0d0d) (w 0x1f22040c12b136d 0xc2059c7c70742 0x6f44a24005800a 0x3e617c88928063)) (q (w 0x4561c58185070d 0x167c2ce82491285 0x1bac45c86f30bc2 0x1d1c175412381d2) (w 0x13f4411413592f6 0x5e623288e882d3 0x1e1209ac02d0269 0xf64161878d0a8a))) (q (q (w 0x16c4193833700c6 0x111426e857500de 0x2c3df87270f0e 0x754264828682fb) (w 0x28240378185814e 0x1be21887270fa6 0x22e403784e10a31 0x169c37986eb0c0a)) (q (w 0x282427e804508b6 0x11600587bf0f8e 0xc9c037c6c7023d 0x48c059878d0dd6) (w 0x12416180e90e5e 0xbac26b80630f9e 0x2c3df817d008a 0x1f1c50485c50f82))))))) (q (q (q (q (q (q (w 0x1f242548727094e 0x743e587d7026a 0x11450887cc808b 0x121c2d08942808b) (w 0x2932010c0230042 0x3c06740238586 0x277c4274049802a 0xb0c17d82e68167)) (q (w 0x233445c818a819f 0x25ec0a8851c823f 0x4540298318826b 0x27c013809280a7) (w 0x287a013c2c3135e 0x304084409f9172 0x426074810c8183 0x7d423a839f0c4d))) (q (q (w 0x574242848b0052 0xa637588b901d2 0x4b2086c26b0329 0x233a0aec8b912fe) (w 0x232445d417d89ba 0x198403941899426 0x66c3c686f30362 0x41c1808a130312)) (q (w 0x4008418b8586 0x960528024832b 0x96012800302ea 0x8a052c01b02e9) (w 0xe8438f84b70272 0x4e427082868273 0x178445c86c70e76 0xbec2d386f30dd6)))) (q (q (q (w 0x13f439a80250e66 0x1cea0cbc0a5034a 0x29439981970aa2 0x66e3a18197804a) (w 0x65c0cd801b0005 0x1c7427080b6832f 0x25140d881b90eca 0x1143dd80be816f)) (q (w 0x213c43c885d0176 0x2dc0cb82f9004a 0x65c001885d09fa 0x1ddc3d0816a816f) (w 0xa7414089c48177 0x114036810f135e 0xbe416187770176 0x1bcc2f086370f42))) (q (q (w 0x65c05b85510e5e 0x1cbc379866111ca 0x215405b81970aa2 0x27ac21180c08177) (w 0xe8409181f302ba 0x2fe37586c71172 0x29c05f88750309 0x1bcc37586051172)) (q (w 0xb0c2d3878d0312 0x65c27e80e905f2 0x2dc05d81950862 0x6d42bf8616814f) (w 0x29c05dc54500b2 0x292a053c0b7004a 0x14a423f81050972 0x211c09181f31136))))) (q (q (q (q (w 0x1cc2b1810b0ae2 0x1e34218850b0eae 0x1bcc33081890586 0x169c37586c71172) (w 0x3a405b884b05f2 0x29c1ba81971082 0xccc3894073804a 0x1e34193879d0386)) (q (w 0x212c0c587750586 0x21041ba819701d2 0x1cc0538025016e 0x18943ea889a817f) (w 0xf40108103118a 0xcac05f816701a2 0x19842f088b900e6 0x62437986eb04ce))) (q (q (w 0xb8405185a70f1a 0x212c17c84310586 0x29c42080e9016e 0x2dc05d8197004a) (w 0x24340654021804a 0x11415d823908e2 0x7940d380550456 0x197c2ee87130c06)) (q (w 0x2514472835d0372 0x1dd408380e90a8a 0x213c02980250042 0x6c39980250f3a) (w 0x9442080011086 0x1d7c4d987de8003 0x4ec0c380bd02ee 0x1e7c26b84f90302)))) (q (q (q (w 0x154401080250236 0x155c02282bd0f0a 0x9402c80010a8a 0x9400d873b101a) (w 0xf60ba80010aa2 0x5dc3b289b30f05 0x1d0c43f8187017a 0x13e40c0813b0f76)) (q (w 0x152442e871109ae 0x84000803d0036 0x1142a282bd0f0a 0xf400088790aaa) (w 0x401e80028003 0xf627c87108003 0x1d9438e84450356 0x844a281b10372))) (q (q (w 0xc00d874310ba 0x164029878280b3 0x12dc39a40598f76 0x16c4193805b138a) (w 0x178426e8575088a 0x417d85a70de6 0x23943bb405b80b2 0x1ce24f8735016a)) (q (w 0x29e1d081230a51 0x1bac36387750ef6 0x212c0bf8874816b 0x16c42b880b50316) (w 0x1bac363802506ea 0x1784444832701d2 0x417d85a70de6 0x62c02440b580b2)))))) (q (q (q (q (q (w 0xdd405a84d7027e 0x3a402c80010042 0x122c04e808c8093 0xe32046c4c909ae) (w 0x2342d885190b1a 0x3a4193804909fe 0x178401080251112 0x169c37588b90de6)) (q (w 0x12602c800105f6 0x24432c80430e79 0x5cc2b8858b048a 0x4e42b1833f0a32) (w 0x13e40c0813b0e76 0x1ccc39286c109ae 0x178401080250092 0x1bac36388b90de6))) (q (q (w 0x16400082fb0b4e 0x198402d8073032a 0x401085a70de6 0x164052805905f6) (w 0x288c022400180c6 0x3e2010c5450aaa 0x960de810706ba 0x242024c35f0b61)) (q (w 0x11c1f240598a92 0x16e08f86ea808f 0x20fa039c23f0089 0x13a046c125025e) (w 0x1c5a027c5550742 0x7243bc875d0366 0x1de03b80448123 0x1b1407886cf0125)))) (q (q (q (w 0x24e069804d01da 0x1d0a03cc4df00f1 0x1d0a04ec7830376 0x6ba052c765038a) (w 0x40425140b58afe 0x2c00086ba816f 0x2fc07e86c2817f 0x2fc04740c181ce)) (q (w 0x2fe2af8044811f 0x1c442e1808f0d85 0x30420684070826 0x30612c80e4811f) (w 0x1aa065c2f70241 0xbdc043406b85ea 0x2a614c80a8810f 0x9a00fc54b003d))) (q (q (w 0xad4022402785ee 0x34e15e804481a3 0x112072c55b0089 0xab402240e7857e) (w 0x216042804481db 0x112044c0890089 0x1fc022408b8116 0x1ee03d804480ff)) (q (w 0x112078c2150089 0x85c02240f98432 0x20e041804481fb 0x112081c2350089) (w 0x8e40224105847a 0x12ac04583f8808b 0x2fc04489d88217 0x3f407280448113))))) (q (q (q (q (w 0x38c0e18166808b 0x344076824481fb 0x3b61ba89f281a3 0x18c402f8047045d) (w 0x13f401e40478d0e 0x12c07a808e807b 0x12e0988a0b1306 0x94c2c085870091)) (q (w 0x1263d485c5102a 0x4cc22c849d079e 0x17e1e384ab033e 0x17e02f81cf03b9) (w 0x18a087c05500e5 0xfc4039411b85f6 0x4402883c70326 0x15142cb842d003a))) (q (q (w 0x48401b83ae8243 0x34c2a28597085a 0x18a01bc5c5102a 0xd7408381b9112a) (w 0x214c04780670ef2 0x1ce438b808300f6 0x914085808907ee 0x1ffc0288581078e)) (q (w 0x1ea408980070aee 0x165c2ca803707ae 0x171440a835501a6 0x224406740378a8a) (w 0x12943ae81010386 0x214c23684c109b6 0x161c1af80630b62 0x15044ea81fd01e2)))) (q (q (q (w 0x1441e3810b0e72 0x1ea408980070ffe 0x171440a85a50a8a 0x1164231895907ae) (w 0xd5401b846f0e2e 0x191c260804880cf 0x116423189590226 0xdc03383ef00a2)) (q (w 0x21142a88868806f 0x34c1c44037806e 0x15dc4348265135e 0x1de416183010f52) (w 0xc9c074866111ca 0x46437985e11112 0x3f2028c0630286 0x256426d875d021e))) (q (q (w 0x165c38b846308b2 0x34c42280bf0756 0x122c43489af0742 0x79402885b10992) (w 0x3a4444893d064e 0x178416183010f52 0x23943bc86eb1172 0x50c08c86f30cc2)) (q (w 0x14601b885300c6 0x122c033c3a110d1 0x1ee37588b901d2 0x16c44348571014d) (w 0x1bac363807b0992 0xc340a18119000e 0xdc02888530ffe 0x1c033878880f7)))))))) (q (q (q (q (q (q (q (w 0xdc429807b064e 0x1e3f380510ffe 0x1de2028c0d311f9 0x2114459808100be) (w 0x136c4ac812d079a 0x44c429801d0992 0x1564024838e80bf 0xe8442288b3078e)) (q (w 0x17c2d885710a5e 0x14401381ed10d6 0x44c00e88d110a6 0x1b1c37985e10c6e) (w 0x21a437486cf0dd6 0xdc2f587ff1426 0x9e003873900c6 0x247411780570551))) (q (q (w 0xcac09380db031a 0x7b44d780c50662 0x17840b186370196 0x34c1c640498586) (w 0x21a4013875d0092 0x1ffc08d8a130de6 0xdc436882b0bd6 0x214a013c06306ea)) (q (w 0x284c37985e10046 0x1d7419380630236 0x4c41424023867e 0x44c19e80230ffe) (w 0xdc0038739004e 0x51402d400791da 0xcf41c640238e5e 0x3940788042804f)))) (q (q (q (w 0x10e05f8278806f 0x23a003c5c3000d 0x3e00780150032 0x127200ac4dd09ae) (w 0x6627e83cd0952 0x4f4024c59d1385 0x15e014848503aa 0x2044000800b0ff5)) (q (w 0x147423289ac80b7 0x12a4016805f92f6 0x171400e80110036 0x4344e74067800e) (w 0x164245847501d6 0x24944b5851f0e36 0x1b1c367868b102e 0x1bac37486f11172))) (q (q (w 0x202c18680e90e5e 0x1cb4031880f0a9a 0x1c2e2805b1032 0x298438d405980ce) (w 0x1b1c01788010ae2 0xc3439786eb1172 0xbe03187f90e56 0x164000800b029e)) (q (w 0x1c2e2805b00ce 0x54254897a80b3 0x164003801d0022 0x1b3c41d805680cf) (w 0x1ba419886051172 0x1cbc01186f30dd6 0x8e071854d061a 0x524242804903a9))))) (q (q (q (q (w 0x1ba430288b90d9e 0x1b407d86f30dd6 0x18a024c54d061e 0x764033872d0046) (w 0x202c40d880f1032 0x13242e2805b0a16 0x1c02c80150862 0x20ec19880288047)) (q (w 0x1cbc37588b9023e 0x1240318029861a 0x53c401874f0a2a 0xac051872b0ff2) (w 0x8c000801b0016 0x132427080150862 0x16c00e801100b2 0x17a011c0070b8a))) (q (q (w 0x44254802d0b8a 0x1ba024c007003a 0x1cbc19386eb0246 0x205c49285510f12) (w 0x1c02d880f061a 0x18c2e280490e5a 0x2c3fb802e8093 0x16c02480010036)) (q (w 0x7400880070b8a 0xec2a88028805f 0x203c0ec88170e5a 0xee264880b1036) (w 0x1d3c40081bf0051 0xac051872b0ff2 0xec000800b0176 0x171402d850b096e)))) (q (q (q (w 0x6421884e10992 0x44011802f002a 0x660318007003a 0x11ac00e80d70021) (w 0x52011c0070032 0x1c00c80230072 0x3a003c01d0022 0x464bd897d00f2)) (q (w 0x5603b807f011d 0x5c0068013011d 0x4e1d0814a801b 0x4b200bc00d00a5) (w 0x1c6c43c401983da 0x1c442328134803b 0x3a011c02d02d2 0xa627f8705050e))) (q (q (w 0x129c42781bf10f1 0x422015c7430046 0x21e442780130bfe 0x3443c280430a8a) (w 0x15d406183390e3a 0xb40b4871111a2 0x2502009c00d060a 0x13fc01e80a1013a)) (q (w 0x42438e81ab01ce 0xbe3a180e9060a 0x3c05c83cd0169 0x6ac12280bd0052) (w 0xf42bb80370042 0x15240be85b110fe 0x17fc00e814b064e 0x213c43c83a1005e)))))) (q (q (q (q (q (w 0xc140158013094e 0x1324009c00d0e86 0x8642e85c710e2 0x84014c4a90045) (w 0x8626485c710e2 0x2024177837100c1 0x5f424c885d128a 0x13fc3c1803d0046)) (q (w 0x8e1ba8743014a 0x5e40168169001d 0x171c43880210046 0x28ec38e400f8992) (w 0x213c00e85ff0212 0xcbc00784a710ba 0x8c3b28743060a 0x13242e388710042))) (q (q (w 0x4040988128801f 0x3c2648028803b 0xe22007c5c710e2 0x943c1402186d6) (w 0xcfc010817a804b 0x5944044021801a 0x34c01087830062 0x86006813b067e)) (q (w 0x3409d833f0451 0x91406087108057 0x151443f89f10162 0x17fc36380f30156) (w 0xbfc07b871d035a 0xac3c180311012 0x26940f6803f109e 0x11142b888790042)))) (q (q (q (w 0x3a4264813b149e 0x217426887650e86 0x34007881f10e2 0x400588088043) (w 0x3c40f80210003 0x6000881e8017 0xbf442e4021801e 0x1314500402d80a2)) (q (w 0x113c38883e10063 0x75c08080ff0862 0x1984345804705ca 0x1b3436586c70332) (w 0xe8401f852f01b2 0x132424688db0aaa 0x1d940f688810282 0xde161800b09a2))) (q (q (w 0x28fc25084c50e21 0x1c40e0871c8077 0xec080808d026e 0x2bc338819902be) (w 0xb0c066887f006e 0x20244d0835d09da 0xac1fa85710f06 0x1d9419f8445149e)) (q (w 0xb443c885d09a2 0x3c40f800b0992 0x2e010800d10e2 0xfca007c4a90021) (w 0x3a442e4011801a 0x8400b80248043 0x341d1874310e2 0xd7a010c87113e6))))) (q (q (q (q (w 0x3408a4025801a 0x60008020801b 0x21fc04d85491399 0x79402e80450bda) (w 0x6440738809058e 0x1a40358a2f05be 0x1b2402a816f00ca 0x1a7c4ab85e10c26)) (q (w 0x20f441d83a10d46 0x1d0c070884f060a 0x29443c885d065e 0xae000800b0eca) (w 0x3a41d088cb005d 0x843a1800b10ba 0x213c01588790002 0x2cc08f85fe8057))) (q (q (w 0x294070832f10ba 0x4182800b0eca 0x2172015c7430056 0x401084e10026) (w 0x8c0b8402b8056 0x84015803902a2 0x138400940238002 0x84011885d0002)) (q (w 0xb0c17b89ae8003 0x9401a80a88027 0x341c681530206 0x86069808502aa) (w 0x40c01280330191 0x554006838d011a 0x3606980850042 0x143443c809f0d79)))) (q (q (q (w 0x13b4229885d01de 0x343c1871d0122 0x21c43b2800b002e 0x21e200bc81f0002) (w 0x1d9442e80ef007e 0x213c00b89a1109e 0x207c00d881f05b6 0x54200bc5c70002)) (q (w 0x4254802912f6 0xa200bc01710e2 0x9ec111402182a2 0x5642eb87a30c82) (w 0x40408b811102c2 0x18542ef80ad031e 0x195404b8099012a 0xb0c16e88ad0c9a))) (q (q (w 0x7ec00480d48047 0x1c740118327070a 0x2174006802701de 0x20f4005880906ba) (w 0x1cc0f281051102 0x1d940db80bf01a6 0x22c0d0878309da 0x2600080170956)) (q (w 0x24098814d0509 0x22c05f80d300e6 0x2640f8001002e 0x2174077804d10f1) (w 0x24404887f0eca 0x3b440f801110e2 0x3e40b6400990e2 0x34c0458073020a))))))) (q (q (q (q (w 0x4ac45f400d8ab2 0x2dc17240238956 0x21e4009864d111e 0xb0c1ae885d01de) (w 0x12ac3b288091342 0x341e380230f06 0x400b8009103e 0x24438811d0b8e)) (q (w 0x2004c001002e 0x82006c0090036 0x1d94000801d1146 0x207c00b800910ba) (w 0x3d400a4009801a 0x2402006c15b02ae 0x34092808d002a 0x4e0288008801b))) (q (q (w 0x36000800d0011 0x21e2009c013103d 0x21fc42e82f10126 0x3b4009881f109e) (w 0xd5c125401590e2 0x21c00f827f04c6 0x217443c80dd0a96 0x268440481831102)) (q (w 0x3400080090096 0x400a84ab10fe 0x4004800f00ea 0x21c40768012801b) (w 0x7b4027871c8027 0x140c388887908be 0x34004800b088a 0x4c438884f10ba)))) (q (q (q (w 0x31c2e040158346 0x1b64020857d08a2 0xf840188198802f 0x10c422784e30e22) (w 0xb943418101002e 0x36406f81d7028e 0x11c32d86870dfe 0x15541d08019007e)) (q (w 0xb0c1ae84ed03da 0x217440489a110f2 0x1234008833f088a 0x14c4440883d0016) (w 0x1e0c40f8009001a 0x213c4388013002a 0x24000800f00ea 0x293c2c389d48017))) (q (q (w 0x11140c989fd09b6 0x27cc2ac83c70956 0x4005800d0012 0x1441f400990e2) (w 0x1564004807d07f6 0x2c25581df078e 0x1c0018001001a 0xc6)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h44 h59 h63 h64 h80 h92 h120 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2506713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4057 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,Z942,(R u37 Z1879 37),Z3436⟩,⟨⟨Z182,(R Z4156 u124 124),Z182,Z182⟩,(R u21 Z1133 21),Z2135,Z3645⟩,⟨Z512,Z1404,Z2417,Z3885⟩,⟨(R Z670 u69 69),Z1627,(R u120 Z2839 120),Z3976⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,Z985,(R u37 Z1911 37),Z3471⟩,⟨Z288,Z1188,(R (R Z2219 u105 105) u123 123),Z3713⟩,⟨Z539,(R u85 Z1481 85),Z2511,Z3919⟩,⟨Z731,Z1726,(R u57 Z2928 57),(R Z3996 u106 106)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4103 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u101 Z1985 101),Z3524⟩,⟨Z360,(R u120 Z1228 120),(R u101 Z2304 101),Z3773⟩,⟨Z564,(R u126 Z1546 126),(R (R Z2644 u113 113) u123 123),Z3935⟩,⟨Z786,Z1791,(R u63 (R Z3237 u59 59) 63),Z4019⟩⟩,⟨⟨⟨Z152,(R Z4125 u114 114),Z152,Z152⟩,(R u21 Z1077 21),Z2048,Z3579⟩,⟨Z471,Z1341,(R u126 Z2371 126),Z3833⟩,⟨Z621,Z1574,(R (R Z2697 u114 114) u124 124),Z3954⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1839 u44 44),Z3339,(R Z4038 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4062 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,(R u101 Z1891 101),Z3446⟩,⟨Z186,(R u21 Z1144 21),(R Z2142 u58 58),Z3656⟩,⟨Z519,Z1408,(R Z2434 u127 127),Z3900⟩,⟨Z684,(R (R Z1656 u80 80) u128 128),(R u120 Z2889 120),(R Z3983 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4083,(R u1 Z45 1),(R u1 Z45 1)⟩,Z993,(R u101 Z1935 101),Z3495⟩,⟨(R Z298 u69 69),(R Z1206 u56 56),Z2256,Z3719⟩,⟨Z544,Z1501,(R Z2562 u58 58),(R Z3923 u90 90)⟩,⟨Z749,Z1734,(R u63 (R u57 Z3117 57) 63),Z4000⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1057 21),(R u101 Z1996 101),Z3559⟩,⟨(R Z400 u80 80),(R u57 Z1248 57),Z2329,Z3780⟩,⟨(R Z589 u44 44),(R u63 Z1557 63),Z2650,Z3942⟩,⟨Z792,Z1800,(R u64 Z3283 64),(R Z4023 u106 106)⟩⟩,⟨⟨⟨Z159,(R Z4133 u114 114),Z159,Z159⟩,(R u21 Z1084 21),(R u120 Z2053 120),Z3602⟩,⟨Z475,(R Z1366 u59 59),Z2387,Z3858⟩,⟨(R Z643 u5 5),Z1585,(R u37 (R u21 Z2719 21) 37),Z3963⟩,⟨Z896,(R Z1844 u44 44),Z3359,(R (R Z4042 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4068 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u101 Z1896 101),Z3456⟩,⟨Z192,(R u85 Z1159 85),(R (R Z2191 u44 44) u59 59),Z3666⟩,⟨Z524,Z1414,Z2472,Z3905⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),(R (R u120 Z2907 120) u128 128),Z3987⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4088 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1014,Z1958,Z3509⟩,⟨(R Z326 u5 5),(R u120 Z1217 120),(R (R Z2272 u106 106) u124 124),Z3733⟩,⟨Z548,Z1517,Z2594,Z3927⟩,⟨Z778,Z1765,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4114 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1062 85),Z2022,Z3566⟩,⟨Z429,Z1296,Z2342,Z3789⟩,⟨Z600,(R u63 Z1562 63),Z2661,Z3946⟩,⟨Z800,Z1811,Z3321,Z4027⟩⟩,⟨⟨⟨Z163,(R Z4138 u124 124),Z163,Z163⟩,(R u85 Z1106 85),(R u120 Z2057 120),Z3616⟩,⟨Z479,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2395,Z3863⟩,⟨Z651,(R Z1603 u127 127),Z2753,Z3967⟩,⟨Z901,Z1859,Z3385,(R (R Z4047 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4072,(R u65 Z32 65),(R u65 Z32 65)⟩,Z972,Z1905,Z3465⟩,⟨Z262,(R u85 Z1169 85),Z2203,Z3707⟩,⟨Z530,(R u21 Z1456 21),(R (R Z2485 u80 80) u128 128),(R Z3910 u114 114)⟩,⟨(R Z720 u80 80),(R u101 (R u65 Z1692 65) 101),(R u57 Z2923 57),Z3992⟩⟩,⟨⟨⟨Z87,Z4093,Z87,Z87⟩,Z1038,(R u37 Z1969 37),Z3517⟩,⟨(R Z347 u69 69),(R u120 Z1223 120),(R u37 Z2284 37),Z3749⟩,⟨Z557,(R u126 Z1536 126),(R Z2619 u59 59),Z3931⟩,⟨Z782,Z1774,(R u64 (R u63 Z3219 63) 64),(R Z4011 u124 124)⟩⟩,⟨⟨⟨Z148,(R Z4118 u106 106),Z148,Z148⟩,(R u85 Z1069 85),(R u120 Z2043 120),Z3572⟩,⟨Z459,(R Z1311 u58 58),Z2359,Z3821⟩,⟨(R Z615 u92 92),Z1570,(R u120 Z2679 120),(R Z3950 u106 106)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1819,Z3327,(R Z4034 u90 90)⟩⟩,⟨⟨⟨Z176,(R (R Z4145 u114 114) u124 124),Z176,Z176⟩,(R u85 Z1112 85),(R u57 Z2076 57),Z3632⟩,⟨(R (R Z508 u90 90) u106 106),Z1397,Z2409,Z3875⟩,⟨Z663,(R u64 Z1610 64),Z2806,Z3972⟩,⟨(R (R Z931 u90 90) u114 114),Z1868,Z3424,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4058,(R u1 Z7 1),(R u1 Z7 1)⟩,Z943,(R u37 Z1885 37),Z3437⟩,⟨⟨Z183,(R Z4157 u124 124),Z183,Z183⟩,(R u21 Z1140 21),(R (R Z2138 u44 44) u58 58),Z3651⟩,⟨Z515,Z1405,Z2421,Z3896⟩,⟨Z671,Z1634,(R Z2858 u127 127),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4080,(R u1 Z39 1),(R u1 Z39 1)⟩,Z988,(R u37 Z1913 37),Z3475⟩,⟨Z291,Z1190,(R (R Z2220 u105 105) u123 123),Z3715⟩,⟨Z541,(R u85 Z1487 85),Z2545,Z3920⟩,⟨Z734,Z1727,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3997⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R u101 Z1986 101),Z3525⟩,⟨Z371,(R u57 Z1239 57),(R u101 Z2311 101),Z3774⟩,⟨Z565,(R Z1547 u90 90),(R (R Z2646 u113 113) u123 123),(R Z3937 u124 124)⟩,⟨Z788,Z1796,(R u64 (R u63 Z3270 63) 64),Z4020⟩⟩,⟨⟨⟨Z155,Z4126,Z155,Z155⟩,(R u21 Z1078 21),(R u120 Z2049 120),Z3589⟩,⟨Z472,(R Z1363 u59 59),(R u126 Z2375 126),Z3835⟩,⟨Z622,Z1580,Z2700,Z3956⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1840 u44 44),Z3341,(R (R Z4039 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4065,(R u65 Z21 65),(R u65 Z21 65)⟩,Z954,(R u101 Z1892 101),Z3449⟩,⟨Z187,Z1154,(R (R Z2143 u44 44) u58 58),Z3658⟩,⟨Z520,Z1409,Z2435,(R Z3901 u90 90)⟩,⟨Z687,(R (R (R Z1657 u80 80) u92 92) u128 128),(R u120 Z2897 120),(R Z3984 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4085,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1005,(R u101 Z1936 101),Z3500⟩,⟨Z300,Z1213,Z2258,Z3721⟩,⟨Z545,Z1506,(R Z2563 u58 58),Z3924⟩,⟨(R Z772 u80 80),Z1735,(R u63 (R u57 Z3118 57) 63),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4108,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,Z3560⟩,⟨(R Z404 u80 80),(R u57 Z1251 57),Z2330,Z3782⟩,⟨(R Z590 u44 44),Z1558,Z2651,Z3943⟩,⟨Z794,Z1801,Z3317,Z4024⟩⟩,⟨⟨⟨Z160,Z4134,Z160,Z160⟩,(R u21 Z1085 21),(R u120 Z2054 120),Z3603⟩,⟨Z476,(R (R Z1388 u89 89) u92 92),(R u63 Z2388 63),Z3859⟩,⟨Z645,Z1587,(R u37 (R u21 Z2720 21) 37),(R Z3964 u90 90)⟩,⟨Z897,Z1849,Z3372,(R Z4043 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4069,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R u101 Z1898 101),Z3458⟩,⟨Z193,(R u85 Z1166 85),(R (R Z2193 u44 44) u59 59),Z3668⟩,⟨Z525,Z1447,(R Z2482 u128 128),Z3906⟩,⟨Z704,(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2909 120) u128 128),Z3988⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4089,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1015,(R u37 Z1959 37),Z3512⟩,⟨Z334,Z1219,(R (R Z2273 u106 106) u124 124),Z3742⟩,⟨Z554,(R Z1524 u62 62),(R Z2615 u59 59),Z3928⟩,⟨Z779,Z1770,(R u64 (R u63 Z3213 63) 64),Z4006⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4115 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1064 85),Z2029,Z3568⟩,⟨(R u65 Z434 65),Z1302,Z2347,Z3810⟩,⟨(R (R Z612 u80 80) u92 92),(R u63 Z1563 63),Z2662,Z3947⟩,⟨Z801,Z1813,Z3322,Z4028⟩⟩,⟨⟨⟨Z164,(R Z4141 u114 114),Z164,Z164⟩,(R u85 Z1109 85),(R u57 Z2067 57),Z3618⟩,⟨Z480,(R (R Z1393 u89 89) u123 123),(R u63 Z2399 63),Z3864⟩,⟨Z654,(R Z1605 u127 127),(R (R Z2777 u56 56) u62 62),Z3968⟩,⟨Z903,Z1865,Z3399,Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4073,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u37 Z1906 37),Z3467⟩,⟨(R Z270 u5 5),(R u85 Z1170 85),Z2214,Z3708⟩,⟨Z531,(R u21 Z1461 21),(R (R Z2486 u80 80) u128 128),Z3913⟩,⟨(R Z721 u80 80),(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),Z3993⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4094,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1039 u92 92),(R u37 Z1970 37),Z3519⟩,⟨(R Z349 u69 69),Z1225,(R u37 Z2285 37),Z3756⟩,⟨Z558,Z1540,(R (R Z2641 u113 113) u123 123),(R Z3932 u114 114)⟩,⟨Z783,Z1782,(R u64 (R u63 Z3221 63) 64),(R Z4012 u124 124)⟩⟩,⟨⟨⟨Z149,(R Z4119 u106 106),Z149,Z149⟩,(R u85 Z1073 85),(R u120 Z2045 120),Z3574⟩,⟨Z465,(R Z1312 u58 58),(R u126 Z2365 126),Z3823⟩,⟨(R (R Z616 u80 80) u92 92),(R u63 Z1571 63),(R u120 Z2680 120),Z3951⟩,⟨(R u21 (R u1 Z842 1) 21),Z1822,Z3328,(R Z4035 u90 90)⟩⟩,⟨⟨⟨Z177,Z4148,Z177,Z177⟩,Z1129,(R u57 Z2080 57),Z3635⟩,⟨(R (R Z509 u90 90) u106 106),Z1398,Z2412,Z3880⟩,⟨(R Z665 u69 69),Z1620,(R u63 Z2823 63),(R Z3973 u114 114)⟩,⟨(R (R Z934 u90 90) u114 114),Z1869,Z3427,(R Z4054 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4059,(R u1 Z9 1),(R u1 Z9 1)⟩,Z944,(R u37 (R Z1888 u5 5) 37),Z3439⟩,⟨Z184,(R u21 Z1141 21),(R (R Z2140 u44 44) u58 58),Z3652⟩,⟨Z516,Z1406,Z2426,Z3897⟩,⟨Z678,(R (R Z1654 u92 92) u128 128),(R u120 Z2886 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4081 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,(R u37 Z1915 37),Z3488⟩,⟨(R Z296 u69 69),Z1193,(R (R Z2222 u105 105) u123 123),Z3716⟩,⟨Z542,(R (R Z1496 u89 89) u125 125),Z2551,Z3921⟩,⟨Z746,Z1729,(R u64 Z3070 64),Z3998⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1050 21),(R u101 Z1987 101),Z3540⟩,⟨Z376,(R u57 Z1242 57),(R u101 Z2317 101),Z3775⟩,⟨(R Z587 u44 44),Z1553,Z2647,Z3940⟩,⟨Z789,Z1797,(R u64 (R u63 Z3271 63) 64),Z4021⟩⟩,⟨⟨⟨Z156,Z4128,Z156,Z156⟩,(R u21 Z1080 21),(R u120 Z2051 120),Z3598⟩,⟨Z473,(R Z1364 u59 59),Z2382,Z3841⟩,⟨(R Z640 u5 5),Z1582,(R u37 (R u21 Z2710 21) 37),(R Z3958 u124 124)⟩,⟨Z883,(R Z1842 u44 44),Z3351,(R Z4040 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4066,(R u65 Z22 65),(R u65 Z22 65)⟩,Z957,(R u101 Z1894 101),Z3451⟩,⟨Z189,(R u85 Z1156 85),Z2170,Z3661⟩,⟨Z521,Z1410,(R Z2457 u44 44),Z3903⟩,⟨Z693,(R (R (R Z1658 u80 80) u92 92) u128 128),(R u120 Z2901 120),Z3985⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4086,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1011,(R u101 Z1937 101),Z3505⟩,⟨Z308,(R u120 Z1215 120),Z2267,Z3722⟩,⟨Z546,Z1511,(R Z2565 u58 58),Z3925⟩,⟨(R Z773 u80 80),(R (R Z1759 u106 106) u114 114),(R u57 Z3124 57),(R Z4002 u114 114)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4109,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),Z2011,Z3563⟩,⟨(R Z405 u80 80),Z1256,Z2336,Z3783⟩,⟨(R Z591 u44 44),Z1559,Z2655,(R Z3944 u90 90)⟩,⟨Z795,Z1808,Z3318,Z4025⟩⟩,⟨⟨⟨Z161,Z4135,Z161,Z161⟩,(R u21 Z1086 21),Z2055,Z3608⟩,⟨Z477,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u63 Z2392 63),Z3861⟩,⟨Z647,Z1591,(R u101 (R u85 Z2736 85) 101),Z3965⟩,⟨Z898,Z1851,Z3375,(R Z4044 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4070,(R u65 Z27 65),(R u65 Z27 65)⟩,Z969,(R u101 Z1901 101),Z3460⟩,⟨Z258,(R u85 Z1167 85),(R (R Z2194 u44 44) u59 59),Z3670⟩,⟨Z528,(R u21 Z1449 21),(R Z2483 u80 80),(R Z3907 u106 106)⟩,⟨(R Z718 u80 80),(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2910 120) u128 128),Z3990⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4090,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1036 u92 92),(R u37 Z1960 37),Z3514⟩,⟨Z335,(R u120 Z1221 120),Z2276,Z3746⟩,⟨Z555,Z1529,(R Z2616 u59 59),(R Z3929 u106 106)⟩,⟨Z780,Z1771,(R u64 (R u63 Z3214 63) 64),Z4007⟩⟩,⟨⟨⟨Z141,(R (R Z4116 u106 106) u114 114),Z141,Z141⟩,(R u85 Z1066 85),(R Z2035 u56 56),Z3569⟩,⟨(R u65 Z437 65),Z1305,(R Z2353 u62 62),Z3813⟩,⟨(R Z613 u80 80),Z1565,Z2663,Z3948⟩,⟨Z803,Z1814,Z3323,Z4029⟩⟩,⟨⟨⟨Z174,(R Z4142 u114 114),Z174,Z174⟩,(R u85 Z1110 85),(R u57 Z2070 57),Z3619⟩,⟨Z486,Z1395,Z2400,Z3866⟩,⟨Z656,Z1606,(R u126 (R u120 Z2793 120) 126),Z3969⟩,⟨Z906,Z1866,Z3408,Z4051⟩⟩⟩,⟨⟨⟨⟨Z35,Z4074,Z35,Z35⟩,Z982,(R u37 Z1907 37),Z3469⟩,⟨(R Z272 u5 5),Z1182,(R (R Z2217 u105 105) u123 123),Z3710⟩,⟨Z532,Z1470,(R (R Z2487 u80 80) u128 128),(R Z3915 u124 124)⟩,⟨(R Z723 u80 80),Z1712,(R u57 Z2926 57),Z3994⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4097 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1040 u92 92),(R u37 Z1971 37),Z3521⟩,⟨(R Z352 u69 69),(R u120 Z1226 120),(R u37 Z2287 37),Z3759⟩,⟨Z559,(R u126 Z1541 126),(R (R Z2642 u113 113) u123 123),Z3933⟩,⟨Z784,Z1785,(R u63 Z3227 63),(R Z4017 u90 90)⟩⟩,⟨⟨⟨Z150,(R (R Z4121 u106 106) u124 124),Z150,Z150⟩,(R u85 (R Z1075 u69 69) 85),Z2046,Z3577⟩,⟨Z466,(R Z1313 u58 58),(R u126 Z2369 126),Z3825⟩,⟨(R (R Z617 u80 80) u92 92),(R u63 Z1572 63),Z2683,Z3952⟩,⟨(R u21 (R u1 Z847 1) 21),Z1828,Z3331,(R Z4036 u90 90)⟩⟩,⟨⟨⟨Z180,Z4149,Z180,Z180⟩,(R u21 Z1130 21),(R u57 Z2083 57),Z3637⟩,⟨(R (R Z510 u90 90) u106 106),Z1400,Z2413,Z3881⟩,⟨(R Z666 u69 69),(R u64 Z1621 64),(R Z2829 u56 56),Z3974⟩,⟨Z936,Z1870,Z3432,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4060,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R u101 Z1890 101),Z3441⟩,⟨Z185,(R u21 Z1142 21),(R (R Z2141 u44 44) u58 58),Z3653⟩,⟨Z518,Z1407,(R Z2432 u127 127),Z3899⟩,⟨Z681,(R (R (R Z1655 u80 80) u92 92) u128 128),(R u120 Z2888 120),Z3982⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4082 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u101 Z1934 101),Z3491⟩,⟨(R Z297 u69 69),Z1199,Z2254,Z3718⟩,⟨Z543,Z1500,Z2557,Z3922⟩,⟨Z747,Z1732,(R (R (R Z3076 u44 44) u58 58) u59 59),Z3999⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4106 u114 114),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1052 21),(R u101 Z1995 101),Z3545⟩,⟨Z377,(R u57 Z1245 57),(R (R Z2325 u105 105) u125 125),Z3776⟩,⟨(R Z588 u44 44),Z1554,Z2649,Z3941⟩,⟨Z790,Z1799,(R u64 (R u63 Z3274 63) 64),Z4022⟩⟩,⟨⟨⟨Z158,(R Z4130 u124 124),Z158,Z158⟩,(R u21 Z1081 21),Z2052,Z3601⟩,⟨Z474,(R Z1365 u59 59),Z2383,Z3854⟩,⟨(R Z642 u5 5),Z1584,(R u37 (R u21 Z2716 21) 37),Z3962⟩,⟨Z894,(R Z1843 u44 44),Z3352,(R Z4041 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4067,(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,(R u101 Z1895 101),Z3454⟩,⟨Z190,(R u85 Z1157 85),Z2188,Z3665⟩,⟨Z522,Z1412,Z2463,Z3904⟩,⟨Z694,Z1659,(R (R u120 Z2906 120) u128 128),Z3986⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4087 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1013,(R u101 Z1941 101),Z3508⟩,⟨Z309,Z1216,(R (R Z2270 u106 106) u124 124),Z3724⟩,⟨Z547,Z1512,(R Z2567 u58 58),Z3926⟩,⟨(R Z775 u80 80),(R (R Z1763 u106 106) u114 114),(R u126 (R u122 Z3203 122) 126),Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4111 u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1061 85),Z2016,Z3564⟩,⟨(R u1 Z408 1),Z1291,Z2340,Z3784⟩,⟨Z593,(R u63 Z1560 63),Z2656,Z3945⟩,⟨Z796,Z1809,Z3319,(R Z4026 u114 114)⟩⟩,⟨⟨⟨Z162,Z4136,Z162,Z162⟩,(R u85 Z1103 85),(R u120 Z2056 120),Z3613⟩,⟨Z478,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u63 Z2394 63),Z3862⟩,⟨Z648,Z1596,(R u101 (R u85 Z2742 85) 101),Z3966⟩,⟨Z899,Z1855,Z3384,(R Z4045 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4071 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z971,(R u101 (R Z1904 u69 69) 101),Z3463⟩,⟨Z261,(R u85 Z1168 85),(R (R Z2195 u44 44) u59 59),Z3696⟩,⟨Z529,(R u21 Z1452 21),(R (R Z2484 u80 80) u128 128),Z3909⟩,⟨(R Z719 u80 80),(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2911 120) u128 128),Z3991⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4092,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1037 u92 92),(R u37 Z1961 37),Z3515⟩,⟨Z344,Z1222,(R u37 Z2278 37),Z3747⟩,⟨Z556,(R u126 Z1530 126),(R Z2618 u59 59),Z3930⟩,⟨Z781,Z1773,(R u64 (R u63 Z3215 63) 64),Z4008⟩⟩,⟨⟨⟨Z147,(R Z4117 u106 106),Z147,Z147⟩,(R u85 Z1068 85),Z2042,Z3570⟩,⟨(R u65 Z443 65),(R Z1310 u58 58),(R u126 Z2358 126),Z3817⟩,⟨(R (R Z614 u80 80) u92 92),(R u63 Z1566 63),Z2667,Z3949⟩,⟨Z830,Z1818,Z3325,(R Z4031 u124 124)⟩⟩,⟨⟨⟨Z175,(R Z4143 u114 114),Z175,Z175⟩,(R u85 Z1111 85),(R u57 Z2074 57),Z3620⟩,⟨Z496,Z1396,(R u63 Z2401 63),Z3868⟩,⟨Z660,Z1609,(R u126 (R u120 Z2794 120) 126),(R Z3970 u106 106)⟩,⟨Z908,Z1867,Z3412,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4076 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,(R u37 Z1910 37),Z3470⟩,⟨Z284,Z1187,(R Z2218 u105 105),Z3712⟩,⟨Z533,(R u85 Z1475 85),(R u57 Z2490 57),Z3918⟩,⟨Z724,Z1723,(R u57 Z2927 57),(R Z3995 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4098 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1041 u92 92),(R u37 Z1972 37),Z3522⟩,⟨Z359,(R u120 Z1227 120),Z2299,Z3763⟩,⟨Z560,(R u126 Z1542 126),(R Z2643 u113 113),Z3934⟩,⟨Z785,Z1788,(R u63 Z3231 63),Z4018⟩⟩,⟨⟨⟨Z151,Z4124,Z151,Z151⟩,Z1076,(R u120 Z2047 120),Z3578⟩,⟨Z469,(R Z1314 u58 58),Z2370,Z3830⟩,⟨Z618,(R u63 Z1573 63),(R u120 Z2692 120),(R Z3953 u114 114)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1834,Z3337,(R Z4037 u90 90)⟩⟩,⟨⟨⟨Z181,(R Z4151 u124 124),Z181,Z181⟩,(R u21 Z1131 21),Z2122,Z3641⟩,⟨(R (R Z511 u90 90) u106 106),Z1403,Z2415,Z3882⟩,⟨(R Z669 u69 69),(R u64 Z1626 64),(R u120 Z2838 120),Z3975⟩,⟨Z941,(R u37 Z1873 37),Z3433,Z4056⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

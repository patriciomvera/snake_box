import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 155653) (lf 1417261) (lf 136904298930377) (lf 3162439)) (node (lf 927837191354318991) (lf 103366241058964) (lf 13208364209916567371814) (lf 3449251)) (node (lf 88520954929289) (lf 1581121) (lf 131407143362735) (lf 109961766567966)) (node (lf 123705863954577) (lf 1925325) (lf 2072801) (lf 15436636262))) (node (node (lf 9463472261) (lf 4228259887) (lf 6241755165) (lf 3391829)) (node (lf 10403094675) (lf 8120705065) (lf 66527500754985) (lf 92368640737296)) (node (lf 102815008792731) (lf 6778593349) (lf 2023635) (lf 15435874339)) (node (lf 55528894308389) (lf 13758931085) (lf 3326211) (lf 139651399532616))) (node (node (lf 10134560903) (lf 35737416622097) (lf 8523603999) (lf 3408225)) (node (lf 83417800140907063963435012) (lf 103916399665309) (lf 128108608430249) (lf 10201096216)) (node (lf 34636696870935) (lf 6912794631) (lf 2056315) (lf 16912810024)) (node (lf 96218610196615) (lf 53331750395977) (lf 3244315) (lf 136354877866086))) (node (node (lf 92918464454789) (lf 11289668610479358230546) (lf 15504023779) (lf 3211625)) (node (lf 10256524826167014998022) (lf 69823350956063) (lf 1958123) (lf 10469531676)) (node (lf 35736342732825) (lf 114912455614661) (lf 14093884496544365527102) (lf 109964048269376)) (node (lf 97318121824393) (lf 188022797303878) (lf 3211569) (lf 97318121824393)))) (node (node (node (lf 1597573) (lf 3020201997) (lf 136354476007624) (lf 3424585)) (node (lf 82208726765350394861289480) (lf 135252682358950) (lf 131407143526599) (lf 3187075)) (node (lf 119307817394325) (lf 869299194305052832) (lf 1958065) (lf 10604077086)) (node (lf 123705863938201) (lf 1794243) (lf 2040001) (lf 16644595832))) (node (node (lf 11074117765) (lf 7449468943) (lf 1826911) (lf 3539285)) (node (lf 1220629) (lf 12819341499) (lf 57731139051561) (lf 13087408144)) (node (lf 981886983818403986) (lf 6778560517) (lf 1859795) (lf 17046683683)) (node (lf 95119098552453) (lf 5436465167) (lf 3383707) (lf 15772418144))) (node (node (lf 11208351879) (lf 11215841098488869093392) (lf 53332690051153) (lf 3539297)) (node (lf 86321931657349) (lf 106115557138589) (lf 136904835899593) (lf 125354526933016)) (node (lf 86441664369572614550765582) (lf 927851487757353094) (lf 16980599003) (lf 13087703092)) (node (lf 127004935774343) (lf 14027448521) (lf 3522847) (lf 16644923512))) (node (node (lf 92919001391241) (lf 1532083) (lf 13134568226422340206628) (lf 3211631)) (node (lf 10671562903) (lf 12953575611) (lf 1639370194860933196) (lf 125354795368476)) (node (lf 53330676293661) (lf 119310502125705) (lf 2089213) (lf 12885778496)) (node (lf 1044931881915957412) (lf 794713) (lf 3506485) (lf 1044931881915957412)))) (node (node (node (lf 106662426886276) (lf 11879686309) (lf 6241869851) (lf 3195211)) (node (lf 7674638247921714299016) (lf 1107989973884518550) (lf 9076843046387410583718) (lf 3383707)) (node (lf 7969714099905612644488) (lf 811075) (lf 1908913) (lf 139648580960286)) (node (lf 123708011454617) (lf 6241787981) (lf 3162371) (lf 17047249022))) (node (node (lf 13221798021) (lf 11745419407) (lf 6510338127) (lf 3473751)) (node (lf 3556941843) (lf 9224227824150620029082) (lf 15638257893) (lf 136349106503696)) (node (lf 6936696433977169445004) (lf 918844288368394372) (lf 16712130791) (lf 13087604776)) (node (lf 125905424130181) (lf 7449862223) (lf 3522833) (lf 126459138850916))) (node (node (lf 7305658333200028598407) (lf 11879686313) (lf 12986944728738600452128) (lf 3457381)) (node (lf 702645114753925252) (lf 103915996946589) (lf 16712016041) (lf 136349643374616)) (node (lf 1318945) (lf 44535120453701) (lf 16980484285) (lf 126455917625396)) (node (lf 1035923583082487942) (lf 14027399313) (lf 3309863) (lf 17047576702))) (node (node (lf 918828891648401540) (lf 4094074901) (lf 1062977070778040484) (lf 3342703)) (node (lf 711652314142883974) (lf 17114341567) (lf 139104127590573) (lf 136349911810076)) (node (lf 53330676293649) (lf 8560226109437932765320) (lf 17114800353) (lf 139650862661696)) (node (lf 1044931881915941000) (lf 6510288969) (lf 3350935) (lf 1044931881915941000)))) (node (node (node (lf 1409392645) (lf 12684992653) (lf 6510321755) (lf 3178833)) (node (lf 1543675923) (lf 3557105689) (lf 66527500755045) (lf 3539327)) (node (lf 972865490711117960) (lf 1859779) (lf 1007667) (lf 1597475)) (node (lf 319523) (lf 6241755149) (lf 3252619) (lf 13422649416))) (node (node (lf 1543626759) (lf 16040452239) (lf 8523604059) (lf 3178845)) (node (lf 29139004465157) (lf 35738221977629) (lf 16712016103) (lf 10200834072)) (node (lf 8117414155484147122316) (lf 5302198343) (lf 2023655) (lf 126455112319016)) (node (lf 1026919682631049348) (lf 16040714383) (lf 3277079) (lf 16913301604))) (node (node (lf 92919001325703) (lf 11879653521) (lf 15101206689) (lf 3424615)) (node (lf 2080579607) (lf 9298023808194401632412) (lf 909419) (lf 10469269532)) (node (lf 53328528793625) (lf 44535120437257) (lf 1720444884832075870) (lf 16912908340)) (node (lf 89464347790445215167578120) (lf 1531274456746983444) (lf 3244331) (lf 89464347790445215167578120))) (node (node (lf 96217938927759) (lf 103366241173668) (lf 61029942616135) (lf 3252619)) (node (lf 84628054144109948558278664) (lf 12819226783) (lf 13503516619794991923246) (lf 98966650126366)) (node (lf 123705863954589) (lf 745549) (lf 17114603713) (lf 15033983072)) (node (lf 1532077) (lf 6510288969) (lf 3506497) (lf 1532077))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288703013) (lf 123709622395033) (lf 3211591)) (node (lf 1187857) (lf 12819161239) (lf 13208337187768711561254) (lf 3473785)) (node (lf 119307817394327) (lf 4362592289) (lf 9372022478413690945710) (lf 123155906297886)) (node (lf 123708011454623) (lf 1695939) (lf 2072769) (lf 1925187))) (node (node (lf 10000343173) (lf 7449485359) (lf 12839366271999406604316) (lf 3424597)) (node (lf 14161191059) (lf 8120705049) (lf 57731273269289) (lf 98965710602256)) (node (lf 102814874558611) (lf 4899512325) (lf 2023603) (lf 1925155)) (node (lf 55528894341157) (lf 14832738445) (lf 3350935) (lf 125359358771296))) (node (node (lf 11208302727) (lf 35737416605737) (lf 105785658228184424664121374) (lf 3440993)) (node (lf 86321931657363) (lf 139100906021045) (lf 16712016101) (lf 13087473688)) (node (lf 34636696838159) (lf 98531217785703672605851654) (lf 8523833435) (lf 139649252048936)) (node (lf 127005338443943) (lf 53331750363153) (lf 3326235) (lf 16913317990))) (node (node (lf 92919001325701) (lf 1482931) (lf 1053968771944571074) (lf 3178861)) (node (lf 87421443301523) (lf 69823216705567) (lf 1925347) (lf 13087506460)) (node (lf 53328528777241) (lf 119310502125765) (lf 17114816703) (lf 123158187999296)) (node (lf 128104984289447) (lf 188022797303830) (lf 3309875) (lf 128104984289447)))) (node (node (node (lf 1204359) (lf 7315234853) (lf 123159866572952) (lf 3457353)) (node (lf 82209907429028706310520840) (lf 135252682358934) (lf 127008828350631) (lf 3219847)) (node (lf 119307280490633) (lf 1597507) (lf 1941737) (lf 15771877406)) (node (lf 123708011454621) (lf 1925339) (lf 16711950529) (lf 2064451))) (node (node (lf 13221601413) (lf 11879702695) (lf 6510338139) (lf 3359063)) (node (lf 1677893651) (lf 16845873339) (lf 66527500509225) (lf 109960827043856)) (node (lf 1286173) (lf 97926681079912863791333380) (lf 1859763) (lf 98967321215016)) (node (lf 125905692598437) (lf 6375989319) (lf 3244303) (lf 136354475212896))) (node (node (lf 11208417415) (lf 106114751783081) (lf 12986944728738600517712) (lf 3342691)) (node (lf 99516339658901) (lf 139101174472885) (lf 136904835899561) (lf 126454038577176)) (node (lf 8191210140627843104918) (lf 1035937878814244998) (lf 16980598971) (lf 109963242962996)) (node (lf 11745419399) (lf 14027432137) (lf 3244321) (lf 2064491))) (node (node (lf 110511187435657) (lf 1466515) (lf 13134550210374361710628) (lf 3244399)) (node (lf 10268893319) (lf 106115691405471) (lf 1639370194860736556) (lf 126454307012636)) (node (lf 35736342700049) (lf 119310502109321) (lf 17114833121) (lf 15772155968)) (node (lf 8560081976655523119240) (lf 729161) (lf 3522869) (lf 8560081976655523119240)))) (node (node (node (lf 1089541) (lf 12685025453) (lf 12765696389844770185242) (lf 3244363)) (node (lf 7674638256168252850312) (lf 4362510377) (lf 9076870068535266164902) (lf 3408255)) (node (lf 972865490711134356) (lf 1614019) (lf 1712305) (lf 11274616867)) (node (lf 8265006124671624773776) (lf 6241755205) (lf 3187075) (lf 123158724870216))) (node (node (lf 1105927) (lf 16040452263) (lf 8523620447) (lf 3490135)) (node (lf 1946361877) (lf 1548349) (lf 136904835916005) (lf 16912613392)) (node (lf 8117288054694580748428) (lf 1026930679425286276) (lf 2040055) (lf 109962437656616)) (node (lf 125906229502117) (lf 7449731087) (lf 3178773) (lf 15301697636))) (node (node (lf 1122313) (lf 106114751766673) (lf 12986944728738332016672) (lf 3506533)) (node (lf 810733704834072708) (lf 139100905971885) (lf 15638012073) (lf 16912678936)) (node (lf 35736342749213) (lf 57729259987013) (lf 1139548160517701820) (lf 12080472116)) (node (lf 1384489) (lf 119860928987282) (lf 3326247) (lf 16913465464))) (node (node (lf 918828892453707908) (lf 3557072917) (lf 1044961022799544484) (lf 3482023)) (node (lf 1253401) (lf 106115691307167) (lf 1957999) (lf 16912711708)) (node (lf 87045020344130017658339344) (lf 8560262138234951729288) (lf 17114800321) (lf 13422362691)) (node (lf 876591) (lf 8120967257) (lf 3375425) (lf 876591)))) (node (node (node (lf 2483200005) (lf 15906349229) (lf 6241869853) (lf 3211601)) (node (lf 1812111379) (lf 8120606761) (lf 57731273498697) (lf 83572547584016)) (node (lf 1269787) (lf 1613893) (lf 203417839222834) (lf 13422362659)) (node (lf 417827) (lf 14027432133) (lf 3260675) (lf 15772221512))) (node (node (lf 2617368583) (lf 8781505959783715618958) (lf 6376087583) (lf 3211615)) (node (lf 1946329093) (lf 35738221912093) (lf 15638257865) (lf 92369177608216)) (node (lf 8117414157133615890572) (lf 6912811079) (lf 2039929) (lf 11275165736)) (node (lf 1368103) (lf 1712209) (lf 3293463) (lf 139653278580836))) (node (node (lf 110511187370119) (lf 12953460881) (lf 8302034753247350751392) (lf 3457383)) (node (lf 1677910023) (lf 1564735) (lf 876643) (lf 92369446043676)) (node (lf 35736342749201) (lf 99135754527527676485877828) (lf 1720444884832075838) (lf 139650057355316)) (node (lf 97318121824421) (lf 186923151458324) (lf 3309867) (lf 97318121824421))) (node (node (lf 113810124955783) (lf 103366241173652) (lf 61029942616103) (lf 3375481)) (node (lf 88520954929301) (lf 17114325167) (lf 17114718439) (lf 105563719991326)) (node (lf 88521357598865) (lf 12175328519692063703106) (lf 2072825) (lf 15301640259)) (node (lf 1925295) (lf 8120967257) (lf 3522881) (lf 1925295))))) (node (node (node (node (lf 1106053) (lf 7315267629) (lf 136904298930329) (lf 3227975)) (node (lf 44531361898505) (lf 16577257623) (lf 13208364209916567142438) (lf 3506553)) (node (lf 119307280507017) (lf 11806208975238779502624) (lf 1958125) (lf 125354929586206)) (node (lf 88521223381137) (lf 1794255) (lf 16980385985) (lf 1925315))) (node (node (lf 11074084997) (lf 7449468967) (lf 139103053766813) (lf 3473749)) (node (lf 14161207443) (lf 8120508441) (lf 66527500738633) (lf 105562780467216)) (node (lf 102815008776339) (lf 55530236715013) (lf 2056419) (lf 16643981347)) (node (lf 88253503491431971867082756) (lf 5436465223) (lf 3416479) (lf 126458870415456))) (node (node (lf 13355786375) (lf 26941055115281) (lf 1144037465621479630) (lf 3490145)) (node (lf 99516071190675) (lf 139100906021021) (lf 15638241481) (lf 109961363914776)) (node (lf 86441664369572614550798358) (lf 127007486189767) (lf 8523833403) (lf 105565196386356)) (node (lf 11342766215) (lf 12396576851988690042896) (lf 3359007) (lf 139653412798566))) (node (node (lf 110511187370117) (lf 12550840499) (lf 1876069) (lf 3195245)) (node (lf 10268893331) (lf 69823216607263) (lf 2056427) (lf 109961632350236)) (node (lf 35736342732817) (lf 110514274869385) (lf 9408965512754617893054) (lf 125357211287616)) (node (lf 97318121808009) (lf 188022394503190) (lf 3375413) (lf 97318121808009)))) (node (node (node (lf 1597575) (lf 7315365933) (lf 136354476007576) (lf 3490121)) (node (lf 82209907429036952849055752) (lf 135251876954262) (lf 9076870068535266394310) (lf 3416479)) (node (lf 119307817394313) (lf 565315) (lf 1941713) (lf 136350046027806)) (node (lf 106113677861009) (lf 1053962173398220994) (lf 1843393) (lf 2064579))) (node (node (lf 11074183301) (lf 12819243183) (lf 69825498701915) (lf 3408215)) (node (lf 29139004465171) (lf 12819325083) (lf 13282128667113555558440) (lf 125353990062096)) (node (lf 51129237069845) (lf 125907840344261) (lf 1728691) (lf 105564391079976)) (node (lf 99517145063557) (lf 7449731143) (lf 3326223) (lf 16913268832))) (node (node (lf 13355901063) (lf 11879702697) (lf 106389051217826615441096736) (lf 3375461)) (node (lf 99516071190661) (lf 106115557073053) (lf 128108474212521) (lf 10201423896)) (node (lf 8191210140627843072142) (lf 1035941177349128326) (lf 17114816699) (lf 123157382692916)) (node (lf 15503581351) (lf 15101206729) (lf 3309861) (lf 2064619))) (node (node (lf 110512261177481) (lf 12550824083) (lf 130307497435301) (lf 3260783)) (node (lf 10671546515) (lf 12953575599) (lf 16980484325) (lf 10469859356)) (node (lf 53328528744465) (lf 8560262142083443769540) (lf 17114833089) (lf 136352327729216)) (node (lf 1044928033423917192) (lf 991321) (lf 3211577) (lf 1044928033423917192)))) (node (node (node (lf 1409359877) (lf 12684992677) (lf 14967070931) (lf 3293515)) (node (lf 7674638256168252833928) (lf 4362510361) (lf 9076870067985174806694) (lf 3441023)) (node (lf 972861642219094152) (lf 1630403) (lf 1071986469257216176) (lf 12080021539)) (node (lf 8265006124671624741008) (lf 7315497029) (lf 3195139) (lf 125357748158536))) (node (node (lf 1006706695) (lf 12819226767) (lf 6510338079) (lf 3539287)) (node (lf 1677893637) (lf 35738222026805) (lf 128108608659657) (lf 85772107743256)) (node (lf 8117414157133615939732) (lf 1026932878448541828) (lf 17114783975) (lf 123156577386536)) (node (lf 125906229436549) (lf 14027448519) (lf 3211543) (lf 15772450916))) (node (node (lf 13745036271623) (lf 106114751733905) (lf 12986944727638820388896) (lf 3359079)) (node (lf 1237015) (lf 139100905971869) (lf 136904835670185) (lf 139648178307096)) (node (lf 53328528793629) (lf 57729796874311) (lf 2089087) (lf 15772057652)) (node (lf 22542605918217) (lf 6241689621) (lf 3522857) (lf 139654620758136))) (node (node (lf 9961593105863934074886) (lf 11363464594523139899412) (lf 1062977070777794724) (lf 3359091)) (node (lf 18143619768341) (lf 12819325087) (lf 69826438291535) (lf 139648446742556)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 2089185) (lf 13423370312)) (node (lf 10994736881380318609442) (lf 8120901705) (lf 3408193) (lf 10994736881380318609442)))) (node (node (node (lf 4630683653) (lf 1433647) (lf 6510321741) (lf 3342673)) (node (lf 3422740499) (lf 8120606745) (lf 57731273498665) (lf 85771570872336)) (node (lf 17044376608787) (lf 5167980613) (lf 2056439) (lf 15033172003)) (node (lf 811043) (lf 14832738501) (lf 3293443) (lf 136352864600136))) (node (node (lf 2617434119) (lf 1450033) (lf 8523604047) (lf 3318163)) (node (lf 3557007381) (lf 106115557187765) (lf 15638257833) (lf 98966247473176)) (node (lf 1302559) (lf 4899528711) (lf 206716307046488) (lf 15771959336)) (node (lf 10846892702916925472774) (lf 53331750412361) (lf 3326231) (lf 15435915366))) (node (node (lf 110512261111943) (lf 1466419) (lf 6913040483) (lf 3506535)) (node (lf 2080563219) (lf 69823350956091) (lf 1007723) (lf 98966515908636)) (node (lf 53328528793617) (lf 99135754527523827993837576) (lf 1720444884831944766) (lf 12885450816)) (node (lf 92919941079177) (lf 186922882859028) (lf 3326251) (lf 92919941079177))) (node (node (lf 927828394321764486) (lf 99517749035156) (lf 61029808136231) (lf 3408249)) (node (lf 84122774184073) (lf 17114325151) (lf 16040911023) (lf 10603749406)) (node (lf 106113677910169) (lf 1695949) (lf 16980582625) (lf 15302418532)) (node (lf 1925307) (lf 8120901705) (lf 3547567) (lf 1925307))))) (node (node (node (node (lf 1204357) (lf 4094009381) (lf 136903761928345) (lf 3375433)) (node (lf 44533509398543) (lf 104465551376534) (lf 128108608413863) (lf 3539321)) (node (lf 88520954912905) (lf 12953575601) (lf 1958121) (lf 126454441230366)) (node (lf 106113677893785) (lf 1925327) (lf 2040033) (lf 16643981379))) (node (node (lf 13221568645) (lf 7449600047) (lf 1008927827197264028) (lf 3490133)) (node (lf 7748434236364146507923) (lf 1405158271601672216) (lf 66527500738601) (lf 9664225296)) (node (lf 981886983952629915) (lf 6778626117) (lf 2056371) (lf 2064419)) (node (lf 99517413531813) (lf 7449747535) (lf 3547567) (lf 15033262176))) (node (node (lf 10134610055) (lf 35737416605713) (lf 1843297) (lf 3514795)) (node (lf 99516339626131) (lf 106115557138605) (lf 15638241449) (lf 123155503644696)) (node (lf 86441664369572614550798350) (lf 127007083520135) (lf 17114833147) (lf 12080144436)) (node (lf 15503532199) (lf 123709085573321) (lf 3440927) (lf 16643981419))) (node (node (lf 110512261111941) (lf 12148170899) (lf 13134568226422340206660) (lf 3309933)) (node (lf 87421443301511) (lf 11732417495893935505438) (lf 1941613) (lf 123155772080156)) (node (lf 53328528777233) (lf 114912455614601) (lf 17114833145) (lf 126456722931776)) (node (lf 792726454291169416) (lf 1777753) (lf 3391797) (lf 792726454291169416)))) (node (node (node (lf 1597587) (lf 90673421238059478307602444) (lf 6376104027) (lf 3162443)) (node (lf 7674566190327676371080) (lf 135252682260630) (lf 9076870068535266394278) (lf 3359103)) (node (lf 720660063086346376) (lf 581699) (lf 1941681) (lf 16912728094)) (node (lf 123705863905425) (lf 5436448837) (lf 1144052860462039232) (lf 17046683715))) (node (node (lf 13221666949) (lf 12819226791) (lf 53332690034719) (lf 3424599)) (node (lf 1946329107) (lf 16845889723) (lf 13282196222757367775272) (lf 15771762704)) (node (lf 51129505521685) (lf 125907571875973) (lf 1126035161941164210) (lf 11274838056)) (node (lf 125906229469349) (lf 5302181903) (lf 3457297) (lf 139653010145376))) (node (node (lf 13356032135) (lf 106114751766697) (lf 12986944728738600517664) (lf 3391845)) (node (lf 99516339626117) (lf 139101174472861) (lf 16712016073) (lf 15771828248)) (node (lf 8191210140077751713934) (lf 1646665) (lf 16980598973) (lf 125356405981236)) (node (lf 15503515783) (lf 123709085524113) (lf 3227943) (lf 17046683755))) (node (node (lf 110512261243017) (lf 1482805) (lf 1062977070778040516) (lf 3285391)) (node (lf 10671546503) (lf 12953575583) (lf 15906676909) (lf 15771861020)) (node (lf 53330676293657) (lf 7969930299079227113608) (lf 2089209) (lf 16913006656)) (node (lf 1044931881915957384) (lf 729113) (lf 3309887) (lf 1044931881915957384)))) (node (node (node (lf 4630585349) (lf 11611185293) (lf 1810525) (lf 3342667)) (node (lf 1204243) (lf 8120705077) (lf 1908841) (lf 3506559)) (node (lf 972865490711134344) (lf 1728707) (lf 1007715) (lf 12885426211)) (node (lf 303139) (lf 7315628109) (lf 3227907) (lf 126457259802696))) (node (node (lf 1543577607) (lf 16040583343) (lf 69825498701855) (lf 3359067)) (node (lf 3556974613) (lf 35738221977645) (lf 128108608659625) (lf 86871619387416)) (node (lf 8117414157133615939724) (lf 1630279) (lf 2089207) (lf 125355600674856)) (node (lf 1026915284316102788) (lf 16040714439) (lf 3227927) (lf 136354743648356))) (node (node (lf 84122371432583) (lf 12953460905) (lf 15101272225) (lf 3408231)) (node (lf 1677910035) (lf 139100905906333) (lf 893035) (lf 86871887822876)) (node (lf 35736342749209) (lf 57729796874309) (lf 69827243663423) (lf 136351522422836)) (node (lf 2751782921) (lf 186923151458372) (lf 3195179) (lf 17047715966))) (node (node (lf 87420906365063) (lf 103915996881045) (lf 1892455) (lf 3391859)) (node (lf 2214797333) (lf 17114325179) (lf 69826438291503) (lf 92369580261406)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 2089153) (lf 15033172035)) (node (lf 1433773) (lf 8120901657) (lf 3473729) (lf 1433773)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 6510321693) (lf 3375445)) (node (lf 10134659219) (lf 4362412057) (lf 66527500755017) (lf 9663963152)) (node (lf 10404369013426366930962) (lf 55530505183301) (lf 2023651) (lf 15301640227)) (node (lf 1351717) (lf 15906480325) (lf 3318163) (lf 16913072200))) (node (node (lf 4764917767) (lf 35737416622121) (lf 6375989279) (lf 3375457)) (node (lf 3556941829) (lf 106115557187741) (lf 136904835915945) (lf 105563317338136)) (node (lf 34636831121431) (lf 6912860231) (lf 136905708339416) (lf 136350717116456)) (node (lf 11745435815) (lf 53331750412305) (lf 3522841) (lf 15772467302))) (node (node (lf 84122371432581) (lf 3959857203) (lf 106993846205060452603936802) (lf 3178857)) (node (lf 2080563207) (lf 69823350956079) (lf 1941739) (lf 105563585773596)) (node (lf 53330676293663) (lf 99135754527527676485861384) (lf 1720444884026638398) (lf 13087801408)) (node (lf 128104447402149) (lf 6375923735) (lf 3522861) (lf 128104447402149))) (node (node (lf 927837190414786694) (lf 846776247694688404) (lf 13208364209916567371846) (lf 3424633)) (node (lf 119307280507029) (lf 9371810785588751483038) (lf 140203773452463) (lf 13087522846)) (node (lf 123705863954585) (lf 1679555) (lf 16980582593) (lf 15435874371)) (node (lf 128655344124076) (lf 66526963769417) (lf 3227973) (lf 128655344124076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfc619d83f107c1 0xa1e1438523051d 0xa02147c2630515 0x193a3ecc0cf035a) (w 0xe84038464f8d1a 0x1f76164827a8fb7 0x181c3efc6910c55 0xe841ce81388c0f)) (q (w 0x7860f083088fc3 0x123a11cc23900fd 0x423f1c5230a56 0x1a3a3f2c0c5019a) (w 0x60c38747e78d22 0x45a3f4c7ad0ede 0xbcc0ff47eb82fe 0x5f408b42eb85d6))) (q (q (w 0x1fb622e847e85e7 0x187a3f7c57d0eb1 0x1fce31587f18d22 0x1fd62b985670edd) (w 0x1fd43eb857f0ee1 0x6440be87028feb 0x1fe6348863e8fef 0x1fcc1ee47fb8d1e)) (q (w 0xfb43ffc3e10ffb 0x16a433a851a9003 0x200e1f984528ceb 0x201632d86730c61) (w 0xa2a403c2fd050d 0x1882404c53705fa 0x2036320880b8d1a 0x1cb43b084cd0ec9)))) (q (q (q (w 0x1fe63fc862a901f 0x1fe41f04811889a 0x191632386449027 0x205618284530bf2) (w 0x188a40bc8090ee1 0x100c3b146238d02 0x100c3d748198ec2 0x1ed40ff481b8f42)) (q (w 0xac240ec1a7035e 0x12643d1481f8a96 0x208e0c386d69043 0x7fa412c5b501c1) (w 0x148c13d4827834e 0x20ae12781fe9053 0x14fa416c57b0edd 0x145c235482f8a66))) (q (q (w 0x167e2cf85ba9063 0xdec2ed863d0c29 0x99c13d45bb83ea 0x20d626a853e9067) (w 0x177241bc1a70501 0xa2a2eec1f50b46 0x71414348398a6e 0x43a41ec2ef1077)) (q (w 0x714028483f8186 0x16de33c85b69083 0x210e1b9839b06e9 0x7fa2dec5a30b79) (w 0x1a342f348458422 0x1e263c480108bcf 0xf7432886730c49 0x9ac008484788d6))))) (q (q (q (q (w 0x212e29c84929093 0xa1a426c2d504f5 0xbdc0ff484f837e 0x189e323862685ef) (w 0x21460c481870ec5 0x214e0c481750e05 0x19f233fc6810cfd 0x1a4432a48559016)) (q (w 0x215e2a1855c8cab 0x14b6290852d0519 0x7d242cc5370519 0x7240f745db8bb6) (w 0x2124146485b8982 0x21260e38539068e 0xf8a42ec25103e1 0x217e31f85a90c56))) (q (q (w 0x1bfc008486188a6 0x2136131884c8dff 0x218e07580e50021 0x2196269825703dd) (w 0x452433c79110c5 0x32408c48698152 0x21b6340862e90d7 0x1a04304486f8d2a)) (q (w 0x19e42cb46098c86 0xb0c16981fe90e3 0x184a43ac27b10e7 0x21c61bd800310e2) (w 0x9f243bc5270ac9 0x19e43094827904e 0x21ee131827c90f3 0x7c243ec43307c1)))) (q (q (q (w 0xb5c0ff406180c2 0x168c2d0487f858a 0x169431083d68b43 0xbd410a81fe8b47) (w 0x98c147827d04f6 0x220e06380109103 0x20ca319c6470c65 0x31c4264885818e)) (q (w 0x222613481fe910f 0x1b4a445c0cf1099 0x2f41ed488d8af6 0x204c227488f883e) (w 0x1d9419087609027 0x224e406844e9123 0x7fa44ac7f9089d 0x191c30648978a9a))) (q (q (w 0x16fe2d385be8c1b 0xa323c32107ad 0x21f22cbc5990b2e 0xf6a2ccc3db0fe6) (w 0xc843a746218c42 0x222414548998e96 0xc4199489b839a 0x227e1318278913b)) (q (w 0x1752450c2af0a5d 0x70c0ff45d58b4e 0x169e2d385ea9147 0x7d22f5c1b3113d) (w 0x71c39945d98bb2 0xa7c0e38742914b 0x184e309837a914f 0x7fa15ec2bd03fd)))))) (q (q (q (q (q (w 0x1b7c160c2d10582 0xaac41348a98ed6 0x1f5a413c4e50a4e 0x9ea455c56f0af6) (w 0x85413d48ad805a 0x182e339860a915f 0x1b7a278c4f108e1 0x1572458c16f02c6)) (q (w 0x10741eb48b38a32 0x164c2c88002916b 0x164e177870e8b23 0xa6445bc1c70e81) (w 0x22ee17783089173 0xf6a2d2c5a50c41 0xb44414621883e 0x98c160889f04f6))) (q (q (w 0x22f620f844e9107 0x1bcc20f8163089d 0x1fd421981cd1106 0x1f340e38741053e) (w 0x22da45cc8b90eb2 0x18ac43e87f5053e 0xc5445c863f0b52 0x22341f4804f066e)) (q (w 0x225e27288968b53 0x2252441c1cd1105 0x10cc2cc887d01ee 0x1fd645387f481ef) (w 0x1d1207bc33701ed 0x1dac36f82991106 0x1b6a14cc1c70e5a 0xa7c39e872b1106)))) (q (q (q (w 0xa660e38299052a 0xc5414c841f01ed 0x159c3fa83e9009e 0xcdc2cc40f78afe) (w 0x225443e429987d2 0xcdc43e47f58866 0x3dc2d4488387d2 0x98c43a40f7911a)) (q (w 0x1fe63fc84528b53 0x1cb243ac4330e85 0x3941e94895838e 0xaa4155828f0a5e) (w 0x21ec13d821503fe 0x1d62453c263039a 0x1f9445348b78af6 0xd241c38385116e))) (q (q (w 0xc54298853f080e 0x3dc2458487009e 0x2f420f859881ef 0x121e2c4876e870b) (w 0x122e2bd87410526 0x122a453c15f0ded 0x14fa07bc0f7038e 0x2a41ed448b880e)) (q (w 0x86010813a9173 0x1fa45fc89107ad 0x1bc08c407f8462 0xf92461c4071183) (w 0x21dc40448c581aa 0xaf243bc0e905fa 0x85416c42bd858e 0x232605283d2918f))))) (q (q (q (q (w 0x1932202c4050a7d 0xb842ae48cb8d22 0x3a414548cd8882 0xd161a2840a919f) (w 0x1582468c211036d 0x14ba2b0c47f0a2e 0xe2c27187851192 0x22b444f48c989ca)) (q (w 0x1a52469c263115b 0x7e417f48d58d02 0xbb40ff41f783ee 0x1407841f985d2) (w 0x98c13d48d7800e 0x236e19083dc91b3 0x23761f187f307b5 0x237e16587cd0579))) (q (q (w 0xafe15f82cd03fd 0xf72470c5bf01f1 0x205c37d48e39122 0x2396439876e902f) (w 0x205e06a80d9102d 0x13e026804f0519 0x239e27a84f70b75 0x123a303c60706b9)) (q (w 0x235432c48e988c2 0x1a3e3f8868e91ab 0x21aa32dc6730cb5 0x110438747f180ca) (w 0x19cc32848eb8fae 0x45c01181128ca3 0x9ec15488c691db 0x1e411d48c784fa)))) (q (q (q (w 0x8ee3ef867a80f3 0xf8a477c5850da5 0xfb411dc53d0476 0x6cc17481fe91e3) (w 0x23d618d836e91e7 0xa2247bc86f07c5 0xa0247cc53705e2 0xa3a47dc023004a)) (q (w 0xf6a47ec539013e 0x1f9242ac53d10aa 0x232c31547e58f1a 0xc841f288cb88d6) (w 0x218a47fc45d0676 0x8b442248638f1a 0x24060228490908b 0x9e2481c44111e1))) (q (q (w 0x14ac13e49058a56 0x16862d08002920f 0x35407489030e15 0x3a447588f09207) (w 0xaa417f490981aa 0xbde17d82f69217 0x512486c1b504f9 0x171c1ee83d7025a)) (q (w 0x18bc34886810c3e 0xfac19083e30c56 0x8ce11982888b8f 0x98c147822f0519) (w 0x14742a581ff045f 0x243e22e84808c5f 0x242a488c539051d 0x9f2485c28f045e))))))) (q (q (q (q (q (q (w 0x19f429e48af915e 0x24562c0876e9227 0x1e7248bc5810fa5 0xa8448b48f591ea) (w 0x24662c3858d122a 0x17ea48dc33b0ecd 0x8c40a645fb8bfa 0x5fc48ec2f9050e)) (q (w 0x248633d853c923f 0xf84315c62b0d22 0x249617b828e9247 0xcec493c45d0905) (w 0x110447b88cc9253 0x8bc440890a91ef 0x2492440c26304f6 0x14dc147490b8a6e))) (q (q (w 0x28c297492585e2 0x23963b588e49257 0x157a496c04b0511 0xfac1f148d591aa) (w 0x19663408658925f 0x1d14340c5850eb1 0x24ce19d83e09263 0x172249ac2ef050d)) (q (w 0x21e42ff45c98bfa 0x2022195c32b06f6 0x1ee22ffc26301d2 0x6da43cc79f0642) (w 0x8e249bc029042e 0xac3ed42398772 0x1fe024807e8fb7 0xd32281c4e10a05)))) (q (q (q (w 0xc64231434d862a 0xd2618a834888c7 0xcd21e9c31707a5 0xc4c19843358626) (w 0xcce18983328663 0xa3a1a5c3150695 0xc4c44e49398a66 0x1f7606587dc913b)) (q (w 0x13aa274c4d709d1 0x6640de44eb89ae 0x66e0cd8260837b 0x692130c30f0685) (w 0x136427c41a5832e 0x117e26d845e8687 0x216a27cc0ef1079 0xfa443e483d80ba))) (q (q (w 0x233e29988ce90b7 0x1662494c49b1251 0x14e444d459987d2 0x212618a88489137) (w 0xa473c4d911cd 0x1654001459d8b3a 0xe2cd80028b2b 0x83a0fac5d703e9)) (q (w 0x178c0cd420f8bbe 0x166e307837a8337 0xdea2ebc61106f5 0x185c1bd45df8c2a) (w 0x104e31b841286f7 0x146a22fc64b08bd 0x1a442e2451b8cee 0x104e34884128b8b))))) (q (q (q (q (w 0x16ba28dc68d0a35 0x17f42d845af8ce6 0x83e2fe820e8b63 0x166a2f1c6890c01) (w 0x1a2c332459b8d12 0x165634585948bfb 0x175a0fac68b03e9 0x19e42e745d78d16)) (q (w 0x180633c86048b9f 0xa302c66f0cd9 0x18f42ce40038cde 0x177e31e85de8b3b) (w 0x170a2d6c5f10b59 0x17c42e945c38be2 0x17c63c280108ba7 0x421c1c3830021))) (q (q (w 0xc4c0084317862e 0x183e38c80108627 0x42185c30b0021 0xc640084315862a) (w 0xdfe1bf80108633 0x421c4c3890021 0x1df400846118e62 0x185e3ba80108c2b)) (q (w 0x4231bc75f0021 0x1e44008463d8f1a 0x19963c080108c97 0x42336c6c30021) (w 0x1d24008466f8ef2 0x19de35480108ce7 0xe32008c6e30021 0x241c6400f801e)))) (q (q (q (w 0x36006838c8013 0xa1a1c6c19d08bd 0xfa41c2445f9136 0x19e624d88fe870b) (w 0x1a2607580e50c6d 0x9f44578025036d 0x340078788836f 0xdda345c7c90012)) (q (w 0x1a3626283cd065e 0x1a4607580e50625 0x1aa607580e50f11 0x71c361c5390921) (w 0x1c6646382888dc7 0x153445782d904f5 0x99c13e454d8a4e 0xbdc41c4731835e))) (q (q (w 0xf3426983748e93 0x8141ca85ba8ebf 0xe56234846b09ae 0x1dd63a5833b0ea1) (w 0x10ee21f843b0bbd 0x1de63dd83210f41 0x3ac348831506e5 0x6b413e477d81ca)) (q (w 0xa323c2c2630f03 0x1e5c13588a50a72 0x1e3625284990c2e 0xc5a3c8c3ed07c5) (w 0x1d3a296c52d038a 0x184241cc74b094a 0x19ca44dc0eb01ca 0x123a339c0eb01ca)))))) (q (q (q (q (q (w 0x4ea452c4fb038e 0xf7209dc281126e 0x10b442b48ff9016 0x10be217844e90af) (w 0x10b442b87fb089d 0x2a41ee47fb8832 0x24ee20c83d6926f 0x10b620c842d089d)) (q (w 0x24f617782f10e21 0x1902217c419085d 0x24fe22785a58b4a 0x94e1d0825300e5) (w 0x18da1d0c3a100e5 0x2506004800d001e 0x1c7a171c2e30ab9 0x250e0cb819d08d2))) (q (q (w 0x157a4a2c30d07ad 0x13aa110c2210446 0x198e26b859b0cc6 0x166c30c4947840a) (w 0xbe403c4619878a 0x252601f848280f3 0x87e111821f121d 0x252e16582c90de5)) (q (w 0x25224a6c2cb11b1 0x1174233403d807a 0x253e165889e9293 0x254626e84d90ab1) (w 0xb7616e85450ab9 0x254e2b485830ee1 0x254c3b785770fad 0x25561cb846692a7)))) (q (q (q (w 0xf24abc3d10a29 0xc4189495988ba 0x257627d856492b7 0x15724afc60d0d09) (w 0x1dac4a0496185b6 0x1a0e32d86829283 0x8fe11f82430bb5 0x90e27e81cd091d)) (q (w 0x1826229860906bd 0x154a4b1c2dd0b75 0xf2c34549658a96 0x13f4249468b8792) (w 0x210c19a83728927 0x118e27184629087 0x189e329862707ad 0x1dca329c19f04f9))) (q (q (w 0x259e187830d06b6 0x22924b4c1bf0511 0x2d41ec48a5897a 0x2941e943d98652) (w 0x25b6322868492d7 0xc6c23784ed0e81 0x21324b7c51f07ae 0x1d0436d89718196)) (q (w 0x126439b896f083e 0x1ce4311853d092e 0x19fc06c86bb0a72 0x16e4070462387d2) (w 0xf6c00e80990006 0x1cbc38980f307ae 0x22f61fd88bc8007 0x1d024b7c0cb04f5))))) (q (q (q (q (w 0xfb442a49738596 0x25d62c0874090ab 0x157a4bbc3d30a5d 0x226c14749798d2e) (w 0x25ee13188c7121a 0x24024bec3fd0a79 0x1cdc23085390086 0x1ce624f84a50e72)) (q (w 0x226c14680430229 0x217e42f844e9203 0x223a4bfc96d0a79 0x160c3a049819016) (w 0x32402f81189307 0x5540ae86db0d42 0x54444d80e90dee 0x1cfc2bf8740930b))) (q (q (w 0x262620f893e930f 0x1d024c5c7df07e1 0x263e39f898d8af6 0x26464c1872d052e) (w 0x261437b843510bd 0x26161fd80d501d2 0x1cac065884d0e81 0x17c30849939322)) (q (w 0x44c08c80e301ce 0x39c08b499582f6 0x20ba4cbc05702f6 0x31430844c98992) (w 0x26564cb8995019a 0x4524cbc5a90e81 0x23b4066819300be 0x25fe4bf88bc80bf)))) (q (q (q (w 0x1bdc1fd8169086a 0xa4ccc7350db6 0x217c320803f1016 0x107c43a88bd1026) (w 0xe2ff813d07f6 0x1cda45cc8b91201 0x64c035897b0f1a 0x31408981150b52)) (q (w 0x190440588b90c22 0x1cf41178435117a 0x1bdc13183fb02d2 0x1b6c20f898500be) (w 0x17e4cc83010e6a 0x22f4321862310bd 0xc37b805f086a 0x1cac4c6873f07f6))) (q (q (w 0x1cd40b4841f1322 0xe4c986db12ea 0x59c37b89950d41 0x10d43c8405f82aa) (w 0x1cde06a80e70dee 0x1e36396856d0e81 0x23ec08a48b98006 0x31441948fb819a)) (q (w 0x20ce4b988fb0c22 0x19fc29e84970e71 0x1ccc1e184550c86 0x45402b805b0d42) (w 0xfec49f405787f6 0x17c41980570152 0x217a02bc875083e 0x22e402b80d510ea)))))))) (q (q (q (q (q (q (q (w 0xc396841f07f6 0x1cac4c986db00be 0x261c4ba87351322 0x1bda001c0030e5a) (w 0x21d421a80578bfe 0x1cce4ba873500bf 0x1cd442f80e9114d 0x35400183e712ea)) (q (w 0x20ce48384728e73 0x1ce4453c9830e59 0x1cce032810f0e66 0x1ce60798301054d) (w 0x4f445cc3d10325 0x304095873901c2 0xdc42da85ed0b66 0x26424b85950b22))) (q (q (w 0xf5c1ed853d0636 0xcdc01f880b0cfe 0x113c40986410c86 0x3cc397871310be) (w 0x101c39f826f07ce 0x4c4ba87350006 0x17c399815100ca 0x1b6a032c9750e6a)) (q (w 0x1cce20f8741109a 0x1964ba873500ca 0x1cce4ba87330e69 0xc6c39cc3bb06e1) (w 0x23c41eb844b092e 0x1f7c21a880b0c7e 0x13439b86f70c5a 0x16c08780d501ce)))) (q (q (q (w 0x99c4b9827a8e6f 0x101c39f87370c22 0x1592133c73507ce 0x1ccc13342398472) (w 0x99e03289750006 0xf5c1ed801d0b29 0x1904153880b0bda 0x217c22780dd01be)) (q (w 0x5440be86f7086a 0x1cbc389830104ce 0xc13783e701e6 0x99e39989750e6a) (w 0x30409e812b1171 0xdc42da85b301c2 0x26424b85950b22 0xf6c29e831b003a))) (q (q (w 0xfc405867f07ae 0x204c3208643066e 0x1cbc389885f089e 0x3cc08681510e6a) (w 0x436203873f07ce 0x1cf429b822f132d 0xa9c3118880854f 0x742ca85b501c2)) (q (w 0xfc40583d707b6 0x113c40986410c86 0x25c350817110be 0x1cdc087861100d6) (w 0x1cb444d805f021a 0x1cf4032873304ce 0xf9c079872f0e26 0xc203873f04de))))) (q (q (q (q (w 0x113a032c9750e6a 0x202c320816900be 0x32c36d841f07b6 0x19405489750e6a) (w 0x23a02fc00307ce 0xdc403b809304a6 0x5541dd86a10dee 0x113c225833702ce)) (q (w 0x21d2047c6db07c2 0x17c396808f0aee 0x187c40587df0c82 0x107c42a83db092e) (w 0x32c06286db0c22 0x2a4084810b019a 0xf9c4ba873500ca 0x17e00184070e7e))) (q (q (w 0x17c3958297114d 0x17e00184070e7e 0xc22032c5270471 0x1f7c497408f859a) (w 0x43619085a28127 0x17c00189750811 0xf74139846a8007 0x123407b848e80bf)) (q (w 0x202c327805e81ef 0xe2bd800280bf 0x8e60af843508a5 0x191a129c05f0c59) (w 0x11c2133c3f10fe6 0xc3a0427388c2 0x8ce11b82328007 0x98c299892d1271)))) (q (q (q (w 0x1aec151898e854f 0x160c39640038006 0x198a001c7410006 0x36c2d0420b8416) (w 0xb361bd83e301ae 0x21122d1c321108d 0x17aa2dac89f05d2 0x18c43545eb85a2)) (q (w 0x107c0b4844e8bdb 0x21f2308c3e90866 0x129c23546238fbe 0x198e0d782808c87) (w 0x190a33fc95f06b9 0x686188830d0342 0xfec321c41f1289 0x6440c387770dc2))) (q (q (w 0x1b6e05488008d43 0x1dda37bc61f07b9 0x1a4087473387d2 0x18341ae417b82f6) (w 0x1fce0a881468e6f 0x1cba435c57b0f15 0x101c41a48759232 0x226e2308472906b)) (q (w 0xc34187867f0a79 0x6de03781b68cff 0x229e02c80630615 0x190a45cc435089d) (w 0x61435346439016 0xd6c45e83c30dc2 0x14f4342860d0c8a 0x5441ff830d061e)))))) (q (q (q (q (q (w 0xa1c134884486b7 0x71c0f681ef051a 0x127c255877f0e5e 0x9418546a78f06) (w 0x14ac135804308e6 0x1cc2021c28b050e 0x1d1c4538731818a 0x23ee15082970e5e)) (q (w 0x71c453826b0519 0x127c255877f0e5e 0x241e1e683769203 0x10d43c785ff0df9) (w 0x1b6c13e492d8866 0x24b4150872f035e 0xc3c14b874704c6 0x190c316495f861a))) (q (q (w 0x1f7449686e107c2 0x190e3bb830f04c6 0x354021c04305e5 0x1f7c21a83e50dfa) (w 0x187c400853705e2 0xe1444780bd0f1e 0xbce1f9830d061e 0x24f429b80e90085)) (q (w 0x10cc21a878f0dfa 0xc2c16780208087 0x10407284170f16 0x2a4089811907ae) (w 0xbcc37081871002 0x202c3218747061a 0x1d7402183e10c5a 0x1ddc1f9830f12be)))) (q (q (q (w 0x127c34687728043 0x6c40f681c70efe 0x19ec29e891912ea 0x3941f2830b0fbe) (w 0x10e18780d501d6 0xbce054830d0ded 0x9e4485821b08e9 0x25d43a38263035e)) (q (w 0x1e3c3c182971232 0xbcc3ef83e10882 0x1fac0c886fd0eba 0xc3c0218117022a) (w 0x24dc08940438042 0x190e47d804285e7 0xbca346c30d126d 0x202c321875d0322))) (q (q (w 0xbce010830d0cfa 0x2404321c5390efd 0x25d40378773093e 0x84179853d1232) (w 0x229c43a42f38086 0x8402182f301ca 0x10e0e381ec8043 0x127c397877f0362)) (q (w 0xfb401042f38956 0x8441787868043 0x45237bc4c30043 0x19f4029880b126e) (w 0xff4186897d0cfe 0x1a84150875c87fb 0x24b6262802091f7 0xff249bc9190eed))))) (q (q (q (q (w 0x24b43b98021092e 0xf921fec6f70f0e 0xfd41fe80d50c56 0x125c187892d0ee6) (w 0x8637b87870042 0x1d721fec4030ee5 0x21343a382970b06 0x251420f878b0dc2)) (q (w 0xbcc3b984030eee 0x18b4405810501fe 0x35418783e707ca 0x14f407580e50616) (w 0xf9c1f287df0cf6 0x14f237bc0d5061e 0x1f7c33d86f7092e 0x35418783e707ca))) (q (q (w 0x24b643587868def 0x117a4afc0210dee 0x1e2a22fc78305ee 0x2404353497389da) (w 0x11844b9846e8d4f 0xa5c3a349018962 0x7b44b9c75d035e 0x43c39786a1098e)) (q (w 0x120c05481bb03ae 0x14c405865507ba 0x25f433f867d0cf6 0x127c188830d061e) (w 0x25d62c2875c83af 0x1bf20ebc3e703ad 0x151c29b856505fa 0x1e3c214843509e6)))) (q (q (q (w 0x21f41f0847f0f16 0x14f433d87df0caa 0x11ba4bdc311061e 0x149c29585650a0a) (w 0x14dc37e82fd1012 0xf843c78429086a 0x1d724c1c30f10fa 0x1a843a38985852e)) (q (w 0x1e2c370810f109a 0x25141ee841f0152 0x1bc4c1862d1016 0x25ec24b84a10e5e) (w 0x75c3b984030eee 0x257c01083e7061a 0x8649689010efe 0x1e3c37e84fb10ed))) (q (q (w 0x14e42148433086a 0x3ac072830a89f7 0x9a43a3828d035a 0x9343ae81ff052e) (w 0x7bc43281ed04a2 0x1dcc39781c700de 0x14f424b84a5094e 0x13ec1f087df0cf6)) (q (w 0x1e0c187877f0a72 0x201c37e44fb87e6 0x1e3c21a80d50376 0x21f41f083e5124e) (w 0xfcc18787df0caa 0x13ec24c89210932 0x13ee3bd892d07e6 0x1a0c29e48078042))))))) (q (q (q (q (q (q (w 0x21de2be878a8d07 0xdda480c8070eee 0x1dcc39783cd00de 0x843bd84a5094e) (w 0x24043c388070eee 0xa5c4ba4921892e 0x24043c388070eee 0x194c23549278f16)) (q (w 0xc34405864f0d1a 0x98c010877b0622 0xa32346c9270e8e 0x1a344894927838e) (w 0x1e1a346c9010f0e 0x2482496c90107da 0x843bd84a507fa 0x24043c388070eee))) (q (q (w 0x452010c92d0d1a 0x1cca1fec027005e 0x1a361f6878710ee 0x125c24f86430d4d) (w 0x132620384c88c87 0xa1c134823703fd 0x1e0c0e381ab051a 0x11241ad810e8d4f)) (q (w 0xf741eb89670152 0x1a14029880b0c1a 0xc3429e867f0cfa 0x1e1c3b986430d1a) (w 0x23cc147435b90d6 0xa843a3875d09fa 0x1e1c29c87830536 0x10cc36d444990d6)))) (q (q (q (w 0xd6c1b18365022a 0x1e1c010830d061e 0xa4c3a3436390d6 0x117c17881b30eba) (w 0x9ac14583630f1e 0x123424781cf0616 0x1a4423085390892 0xaf21b1c9370042)) (q (w 0x1d1c3ae889f045e 0x1e0c1b1829b0542 0x1a4429c886b0f0e 0x229c0f643638042) (w 0x123c14686a704d6 0x1a441b1872f038e 0xd8e23085390042 0x9c018804310e9))) (q (q (w 0x1dda1b2c02106c6 0xd8c197836506b6 0x1a843ae43658042 0xa8408c84499016) (w 0x3541f286f70c5a 0xc4021872f06ca 0xc3c1b18027005e 0x21ac3c3868d0042)) (q (w 0x18b4150844886c7 0x9c017811907ca 0xc3c06a86910dee 0x21ac3c3868d0042) (w 0x75c1b5877286cb 0x1e1c0108113021e 0x1a3429e41d790d6 0x2a447d81d68893))))) (q (q (q (q (w 0x112433e880b07ba 0x1a3418684a106ca 0x1dca1b2c86b0f0e 0x229c197897b05e6) (w 0x1a3401080e50d22 0xd8c3bf83650e5e 0x25ca179c86b0f0e 0x9f2224c1ed10ca)) (q (w 0x75a22fc1af018a 0x200437080a9030e 0x1d243c78433070a 0x1d7412b81f10356) (w 0x9ac22f8747052e 0xc3c22481c50616 0x84197830d0f06 0x1e1c179835b00de))) (q (q (w 0x1dfc1b2872f10d6 0x1bc08b42f386c6 0x644224c40306b7 0xa5c321875d0ee6) (w 0x21ac3c3868d0a7a 0xf74405867d091b 0x1ddc346830d0152 0x9ac22f874705e6)) (q (w 0xd8c3bf83650e5e 0x19fe0c889848c87 0x117c3a3864303ae 0x84348830b04d6) (w 0xd94397886b0f0e 0xbcc3bb83630efe 0x195433d897c83af 0x7b424f81bb0906)))) (q (q (q (w 0x9c19780310ee6 0x1e1c0108311061e 0x1dfc1b2872f10d6 0xba44c242f386c6) (w 0x7bc0d788450e8e 0x71402c828703da 0x1cbc179869103ae 0x1e0c1b1877f06ca)) (q (w 0x75e43587870042 0x12c43bf42f3898e 0x75c179872f06ca 0x1d1a179c4fb03af) (w 0x1b841ee80bd10f6 0x46431681891016 0x256c013802f07ca 0x35407580e50d22))) (q (q (w 0x1a34010830d061e 0x9e17987770806 0x1e3a0dbc1b70229 0xc3c400856b0882) (w 0x16c3f586fd061a 0x6dc05480c50616 0x9c1fe886b0f0e 0x75c17987770806)) (q (w 0x16e3c582630042 0x21ac3c3867f0225 0x9c17987770806 0x1cba185c05b0e8e) (w 0x194433e81a1091a 0x2a41ee86251016 0x9c02d87470616 0x1a3418682f30eee)))))) (q (q (q (q (q (w 0x75c3bd886b0f0e 0xbc44e887a804f 0x840eb80270666 0x1dcc252897c8043) (w 0x1dec4358787004e 0x17c33e405b83ae 0xc34010874700b6 0x1dcc252868d0622)) (q (w 0x9c3bd886b0f0e 0xa74360402183ae 0x49415840278042 0x4960d7887a80b7) (w 0x9e20d0c3eb0f3d 0x216a0ebc1af04ca 0x92c41542f3867e 0x70c12681ee8497))) (q (q (w 0xcce29c82888617 0xddc1db80450699 0x554449436386da 0xd721b2c41f111e) (w 0x756494833b03aa 0x6f21fec2d50dbd 0x117e23f8483044a 0x2592246c4610dc5)) (q (w 0x168227dc1ff10fe 0x113a321c0b1017e 0x3a403e467f87e6 0x11e03f8287008e) (w 0x1f6016802303cd 0x1a361e1815d08a5 0x43c089806b0811 0x123625b848c80d7)))) (q (q (q (w 0x1c7a350c3a504c1 0x128424c8713024a 0x1b6e16987268d4f 0x183c370c0cd1219) (w 0x1bde13180eb01ca 0x79a37ec2af1255 0x84c03e472f8426 0x1dce17689688e67)) (q (w 0x6740cc833b0905 0x1dee2bd87268eef 0x65c3bfc32108d5 0x19f43278783833a) (w 0x1c7c38d83ff0a7a 0x1c9424b84c709a6 0xa8c38b43ff8ef6 0xffc1508712900f))) (q (q (w 0x2152415c77b0e4a 0x1f7405486d9083e 0x20ac38b894d0db3 0x1ae4393849704c6) (w 0x1c4c152877b0e4a 0xffe3bd872507fe 0x134c38f87830e35 0x19f43278497098e)) (q (w 0x20ae06687848f07 0x21ae07580e50c1d 0x1c4c1f687830a79 0x125c1ff871d1232) (w 0x250a1ffc77b0e4a 0x19f42a9864f09ce 0x2154393853d082e 0x9dc0d7871f0932))))) (q (q (q (q (w 0xfb40e2805903da 0x2a406280cd0c1e 0x14741ff877b0e4a 0x114a3c1c5390e42) (w 0x5441dd871d0866 0x43c1b883e70806 0x1c6c19b806f036e 0x11ac3bb84830636)) (q (w 0x1a1432786550c8a 0x65c0cc867d0cf6 0x1ca41ff8263033a 0x14e439086a70a6e) (w 0x1c943c181250e3e 0x6dc38d41978ef6 0x1c9413183e707ea 0x253439348758ef6))) (q (q (w 0x14f2449c71710ef 0x494353819710ea 0x1c843bd87250f06 0x3343c041978a72) (w 0x65e131819710d6 0x2202353c82b10d5 0x69c48581ff05d2 0xa3c117872310f6)) (q (w 0x183a3c1c1970d4e 0x1e0c43ac0c5019a 0x65c353828d038a 0x118c450419784c6) (w 0x1c8c0d381af03fe 0x98c15482788d4f 0x7fc36d82788f07 0x1c8c05186a70f06)))) (q (q (q (w 0xa340e3828f045e 0x84c45646a784c6 0x8c0f8878303fe 0x714353860f035a) (w 0x1c8c146822f051e 0x7b2353c3ff04c6 0x201a36dc1ad0046 0x7b40f782770b6a)) (q (w 0xa0c36d860f0082 0xffc3bd87250e46 0x16d604f81970d72 0xa8c38b894f0e4d) (w 0xa24025860f035a 0x98c353809f0b6a 0x65c35c877b0e4a 0xa8c12b87168b6b))) (q (q (w 0x1b6c307804103de 0x16d41ff809f050a 0x1dec39281970d72 0x10cc0b68452850b) (w 0xf441e6869f0e3a 0x13cc12b85150776 0x1ddc24084e70e36 0x193c32a86451286)) (q (w 0x14f433e867b0d0a 0x12641fb819d0332 0x1dec39281af0e3e 0x1ca40cb86b907fe) (w 0x16d429c87210a6e 0x676176884e8333 0x1c8c0cc8279057a 0x1c94403828504c6))))))))) (q (q (q (q (q (q (q (q (w 0x6660cb86b90ef6 0x1ae43bd82a30e49 0x65e0cc8893032e 0x1c4c43b82a10e2d) (w 0x6663bd8725032e 0x8ee2b284290475 0x1ae2142c1cd11d1 0x21ac14343cd854a)) (q (w 0x1ae438b80cd05da 0x1dec39282a50542 0xfde0cc81970e26 0xfdc0e588750799) (w 0x1c4c3bd87250332 0x139c2344199832e 0xa340e788748397 0x1c5c37b82bd11b2))) (q (q (w 0x14e415282a10d72 0x128425387210e3e 0x1dec39282630e46 0x6660cc81970e26) (w 0x66413186d910ed 0x246438e82a50d72 0x65c38982a10e2e 0x24fa0cbc77b0e4a)) (q (w 0x66620f843702aa 0x120215ec1b309e1 0xe7c19843cd91aa 0x70e0e18492873f) (w 0xfde0758059021d 0x1c5a1ffc1591171 0x65c38a82970b06 0x100c46041978e4e)))) (q (q (q (w 0x43c03784088927 0x65c39245b58226 0x4420cbc7270af6 0x150c28d411180de) (w 0xa1629c82848c1f 0x1b0234fc05310d1 0xc441c640218042 0xe3624c890e8623)) (q (w 0x3da353c49912b1 0x14d445240f78a62 0xc2e25e830a8a63 0x15320e1c4bd0385) (w 0xfac33c454d8a8e 0x1ae629a895c8cf3 0xa360c43310c1 0xfb446e42a18542))) (q (q (w 0xdcc01788428db3 0x1cfc02e87888def 0x1c560d3894e8e27 0x1c5e20c841d06f5) (w 0x182c32881d508d5 0x191c30f86250caa 0x1a220eac45d07d6 0xcec23f471b819a)) (q (w 0x14ba38fc45d0e3b 0x1c3a390c5470a6e 0x1d6436987d70bfe 0x1640e281ec8e47) (w 0x14f44b684548e4b 0x35c19f88708e4f 0x1ca60cb83e307c2 0x110e2eb863b0885))))) (q (q (q (q (w 0x4a231dc33b07c9 0x4a60a6814f02ea 0x65c2c885b30181 0x10d421987108183) (w 0x150c21c8558829f 0x114c1c8844e8b23 0x1dde0cb88e68b67 0x16521cac1970729)) (q (w 0x65c2d04595832e 0x165e0cb85968b43 0x176a2cec1970b39 0x65c2ee45db832e) (w 0x17660cb85d88bbb 0x258a0fac19703e9 0x65c2dd477b832e 0x8fe0cb823e8b77))) (q (q (w 0x190a166c1970599 0xfc41a14197832e 0x186c3348247078a 0x16cc1d385d70b76) (w 0x88c01084d908a6 0x1e0e0e281ee8c87 0x7dc0dc480780b2 0xc141f486429087)) (q (w 0x179c3ef86450bea 0x157c0af85e50bd2 0x10dc2ae854510ae 0x188c31f45e585c2) (w 0xd0c1df83ad08a6 0x24fa2f3c4370abe 0x9242f384f50e2e 0xa4c14a802102be)))) (q (q (q (w 0x7d433485e10bba 0x15142af84d90446 0xfa417084370aba 0xa542f282750406) (w 0x177617084371166 0x101c3cf835110b5 0x15ec1f383dd0da6 0x1f7c14a83e7102a)) (q (w 0xc142fa880b0be6 0xc2ee84d1105e 0xb8421b815f0526 0x119c1cb84508bbb) (w 0x68c2dd831f0782 0x1e743db84f509ee 0x12f426984c70f82 0x17d42fc864f0c8a))) (q (q (w 0x68e24b84d9060a 0xc7e21b83e90d19 0xc7c1cbc98b0c7d 0x134c18fc7c10f3a) (w 0x7d42f08249097a 0x15142af822309b2 0x80c17084370aba 0x145c42b855f0346)) (q (w 0x179413a80210a8a 0x177414a82930006 0x10dc459855d052e 0x1ac20d1c2e102be) (w 0x1a403781c7063e 0x10dc11e81f103d2 0x8242dd431f8da2 0xf0c228808d0732)))))) (q (q (q (q (q (w 0x236029806f0f3a 0x64c06180c90f11 0xf8a104c115022e 0x111c10480d507d2) (w 0x37400f85968413 0xf8c1ee8613007e 0x8241f385b310fa 0x4f427a84f7011a)) (q (w 0x1c9401084d9086e 0x7e041819f0da2 0x1f8c03186a90519 0x20e29c81c70086) (w 0x1ac4034825903e1 0x191404187c1003e 0x17e43ef880b0b5e 0xc142f985f50bee))) (q (q (w 0x177436881a3063e 0xc2f28275033e 0xc0414b82950526 0x157c27988b302be) (w 0x10dc2ae854510ae 0xe42d0401f85c2 0x4b40568145028e 0xe40a340838172)) (q (w 0xe60cb811f028a 0xdec2e180830162 0x113c22985b3074e 0x19142f985c509b2) (w 0xa4c00140838bf2 0x16742e881bc811b 0xf604c803d015b 0x52404d803b0159)))) (q (q (q (w 0xee23d803d028a 0xe9c1bd85c30071 0x172431f84530b66 0x2f426c86350fbe) (w 0x165c33540398162 0x21f41d6833d0686 0x2fc058822307e2 0x10dc2af80210072)) (q (w 0x186412385ba807b 0x2b622985b30137 0x47c1238075028d 0x16ac2e085d90b92) (w 0xfc05685970c92 0xf443e83e3075a 0x2c405e822309b2 0x15140108039017e))) (q (q (w 0x57c2af88570aba 0x20c18282e1086e 0x157c0af82950042 0x10dc2ae854510ae) (w 0x7e1f4801f05c2 0x123a01cc7e30519 0xf623081c7096e 0x10bc190894708cd)) (q (w 0x1344046408388ba 0x68e12f82748173 0x113a104c2951119 0x14cc41a422387d2) (w 0x1acc0c2883e84bf 0x107c07283c30de6 0x97c2bd863d0f3e 0xc7e11e81ef038a))))) (q (q (q (q (w 0x1ee41de849b0105 0x6c42bd879f0f86 0x7c40f781c7063e 0xa5411180210c9e) (w 0x114c12f85b30d26 0x82421b86970c8a 0xc1411e808d0172 0xb8400f86990bf6)) (q (w 0xf0c359408382be 0x1a42bd80b98f3e 0x1914229825f0106 0x23410484370d2e) (w 0x20e1f4815f003e 0xdea104c3f90f39 0xbcc1a083dd032e 0xdc418d87fb10b6))) (q (q (w 0x1f043e38021069a 0x1f4c27d86f08447 0xcd420f81ab08da 0x105c3e483710062) (w 0xdf444186d100de 0x7bc0e381bf0446 0x1b44403806f03e2 0x1cc1dc80908447)) (q (w 0xdf427684fb0a2a 0xd4424140738372 0x193c24d845d08d6 0x24634a86590d26) (w 0x13b403985030a29 0x2443db81ab0362 0x71c0df87c10fa6 0x7c40f7819f0376)))) (q (q (q (w 0x1e7434686b100d2 0x16cc20b83bb0446 0x9bc1f4844f08a6 0x1a4c40584370aaa) (w 0x1a5c322869510da 0x1f240468305047a 0xa5414b80830da2 0xb8400f86990bf6)) (q (w 0x68c0fa407382be 0x92423f85e10076 0x11ac102832506a2 0x1174048821f08d2) (w 0x10dc1e184bd0f82 0x193c34c85a70b92 0x1f1c34a86590d26 0xee26387b7092e))) (q (q (w 0xee01d84d30f39 0x178423385fd09d5 0x87c241824906a2 0x1f040f3845d0376) (w 0xf0435884bd00d2 0x80c269879d0786 0x131c3db803b033e 0x1a5432c86930c9e)) (q (w 0x82201dc497047a 0x1cc01d845309a6 0x23401080830da2 0xc1414b82950526) (w 0x1a6434b85fb0c8a 0x57c21b82e1003e 0x149c0df828c803f 0xee2a984fb0a3a))))))) (q (q (q (q (q (q (w 0x152c14681bf03fd 0xea039c51d0a4e 0x1a408b408389da 0x1bc436886b1030a) (w 0x10cc1f4893e8123 0x17e02f86568347 0x80e2158419127d 0x1aa43c48059022d)) (q (w 0x11742d142058bda 0x24006866e8413 0xdea10fc7a9001e 0x154c36942238b42) (w 0x940f44249882e 0xfd41f0402583de 0xc7e451884a84bf 0x97a192c3ef07c5))) (q (q (w 0xc4212fc43d0672 0xc4619d833d032e 0x3021bec5951049 0x6fc44443998132) (w 0x14cc143828b0773 0xa1c1dc8748877b 0xf0617b85648773 0x249a1fac31d0445)) (q (w 0x71c24a442f8a72 0xf629c803c88a3 0x1252236c0450691 0x138c27081cf009e) (w 0x184c300826088f7 0x45c04f811888ff 0x39407585f08233 0x13ae2c187cc8907)))) (q (q (q (w 0x123a281c56d0f99 0x71c27084e30a72 0x168e064810e8b2b 0x16ae06280cd0be1) (w 0x2c02580490251 0x16be48c80028253 0x170620b85530f99 0x1f342c284270aa5)) (q (w 0x137c1c5838109ca 0x3dc2c387a88703 0x1c2a07bc4e309c2 0x10a421a856505fa) (w 0x1f22213c4e109ca 0x1dac07b85c58542 0xa843b540f789d6 0x13ac07b84b90f92))) (q (q (w 0x1ed440e847081ef 0x138c26f81fd03f6 0x178614b87548bbb 0x1f241a4847b04c6) (w 0x165424a84bb097e 0xe1c2708539038e 0x3dc275876b09c6 0x138429c845081ef)) (q (w 0x3a43f5445189c6 0x1b3c23dc06f0806 0x96435744958546 0x1dac3d481710977) (w 0x12543cd45e589d6 0x67c14382ff0412 0x227c24c84830152 0x1b3c2ee88ad04f6))))) (q (q (q (q (w 0x7ec14b82a30eaa 0x1efc275876b03fa 0x1256159852301ee 0x179421985c10cfd) (w 0x139415984950f52 0x9f224ac55509be 0x3a4065810f03ca 0x1c2c37786cf0eaa)) (q (w 0x56c0b2816b052e 0x12ec24a830502a2 0x148c275876b047a 0x1a1432286870bf6) (w 0x596074828682b7 0x1c2c0b282a30d9d 0x1dac0ad82db05c2 0x12642ee415b89d6))) (q (q (w 0x1dac14b853d0eaa 0x5ae07b87bf09d6 0x5ac0ad85370fa1 0x13ac14b876a82b7) (w 0x796131828882d7 0x56c13188c90519 0x11a20adc16b0eaa 0x56a103c207041a)) (q (w 0x15ec3e6415b87da 0x56e0ad87c9041b 0x125603181ad03d9 0x1dac25dc20d0b89) (w 0x14440ad84eb0b83 0x1446291827882b7 0x137c0f181db08e1 0x1d52291c15b09c6)))) (q (q (q (w 0x171615082970bba 0x71413185ab04f9 0xa8c0ed87550d9e 0x13ac3b582a1052e) (w 0x28c1e945dd82b6 0x14cc131887b0a5e 0x76c271838b09ca 0x76e0ad85dd0f92)) (q (w 0x1f240ad81e3105d 0x117402f43d38bba 0x1ed424d83211252 0xf9c20385230f36) (w 0x6ec07b87bf07a6 0x1d540ad85dd0f92 0xa54367405f83b6 0x1d54275876b00be))) (q (q (w 0x1dac046805f83b6 0x128c0ea41db89d6 0x1d54131897683ab 0x138c1c584e503b6) (w 0x17c29981d10016 0x1f2407b815b03f6 0x101c417400b8bba 0x3de194872880bf)) (q (w 0x1daa0adc4330895 0x6c23541db89d6 0x1f2415181da87a7 0x116a275c6cf041a) (w 0x36c2d043cf879e 0xcdc22840db81ae 0x1341a4445b8f7e 0x114426082870a47)))))) (q (q (q (q (q (w 0x11461c38595038e 0x10cc3e88537084d 0x16ac0bd81d0884f 0x53429c812900fe) (w 0x7f40fd828f050e 0x13ac074838b070e 0x17762c087cc80ff 0x13ac10689030f91)) (q (w 0x17762ee87a88bcb 0x13ac16587dd0701 0x1aba1c0c7cd04c6 0xeec1e8880302e2) (w 0x14542ee820d0f92 0x17a606585b48bcf 0x137c27084d30bcd 0xfc43df45e78016))) (q (q (w 0x11463ef85dd08a2 0x1e6c43e83f108b5 0x8343e483f30bce 0x19ec3ef85dd0866) (w 0x116e29e86850c8a 0x5f429c876b03a2 0xfcc0fd807f051e 0x4a410687c90fa2)) (q (w 0x111427580e9050e 0xe2c1c385dd088e 0x134c4ab407f83fa 0x11440a6879b008e) (w 0x1cf43b5867b02fa 0x1d5414d82970a7a 0x2c26f84e100fe 0xe1c223844507e6)))) (q (q (q (w 0x10cc10687c90716 0x13ac07485dd0fa2 0x1dac22d82a08017 0x1f241f9800b05de) (w 0x2e2ee87d1041a 0x17c44268127014d 0x1f340e2882b0b56 0x179414782870a42)) (q (w 0xe043b582ff0542 0xe2c0fe81fb04c6 0x1f4410687c909d6 0x5ac3aa400b8016) (w 0x2e10687c90016 0x14b4443897f0ddd 0x139441584830a5e 0x8343e483f309c6))) (q (q (w 0x177400584270a6e 0x57c3e6826309d6 0x2c27585ff0e16 0x17842e0876b0bba) (w 0x1fe3b5820d0f92 0x1fa093c0630b45 0x1712005c00b0a06 0x125c2ca87bf0932)) (q (w 0x12ec10687c90016 0x18e4211400b83b6 0xfc1cc407f8b36 0x16841a083e48253) (w 0x8c40e8416b81b6 0x25541eb40498092 0x1a841f041d1864e 0xe9420c861283b7))))) (q (q (q (q (w 0x200c1f085b30cfe 0xb2c1fe41fb87da 0x14e4177828e83fb 0x8363e1876f0e1e) (w 0x25344a7802d01a1 0xe0615280028463 0xe1e2a985410ab1 0x22ec1c5c5850e05)) (q (w 0x24d438743f38596 0x5dc0c5870287fb 0x108e4a687b88317 0xa3429c85370f89) (w 0x1d342b5875a884f 0x16740cd44458eb2 0x11460b787268337 0x4ea22dc00b1215))) (q (q (w 0x88a09dc0cb0592 0xdb2241c3230672 0xb54124850d0a16 0xdb6369841f0d6a) (w 0x12ee3b789710dbd 0x38226fc9710de9 0x1c5c19585bd0002 0x620c83930042)) (q (w 0x1b4a270c9710dad 0x15b436a44e38b06 0x61c09d44e58da6 0x1bcc2b686f48277) (w 0x98c3ee44eb8276 0x61c0c6869c8a07 0x16562c187ac8a17 0x12ec35f459b8ec6)))) (q (q (q (w 0x4ec2c186f28977 0x105c23284bb09c6 0x160c3ac413b883e 0xe0409d85a38e8a) (w 0x4ee48c82a10b36 0x139625d84eb09c9 0x2152275c56d0eb5 0x2c317413b8276)) (q (w 0x17060e784908b57 0x17ac2d584ed0491 0x252c36486d30d6a 0x140c3794249883e) (w 0x23c406a82490b06 0xe0425d841f0702 0xa842cd841f0276 0x2584145413b9232))) (q (q (w 0xa2a124c51d0a82 0x168a0fcc00b03f2 0x4ee42a82a10276 0x2ec20d84210445) (w 0x171626f86d48a07 0xdea2eec94b11b1 0x25343d645e1863a 0x246415087630bcb)) (q (w 0x179e137813b0152 0xdea171c54505c5 0x15741d685eb8a86 0xeb403f45f18abe) (w 0x17ce2ae855f0a86 0x120c18885430ce9 0xc460588321063a 0x179c48c829b0e99)))))))) (q (q (q (q (q (q (q (w 0x2ec0aa837c8bcf 0x17d604c8021117a 0x1af225dc4bb0e89 0x4fc22945f7929a) (w 0x107438b85f1074a 0x16f438b45f992a2 0xb8c2ac80e1075a 0xfc4a880210a8a)) (q (w 0x5cc110808a8bfb 0x16dc2f785cb05ce 0xebc07084530b3e 0x1c5c2fc85f1074a) (w 0x107401f89510042 0x2534351408b8bfa 0x1d62035c5f700d6 0x8940ec41738bba))) (q (q (w 0x1fcc03542218442 0x11f40ec422580ea 0x894346824504c2 0x111c2af82210bb6) (w 0x142c03541d992a2 0x914044406b8bee 0xb9409f81430bb6 0x177c2eb860303b2)) (q (w 0xfc4a880d50042 0x5741d284528113 0x3840b9806b0112 0x16b42e185bd023e) (w 0x107425d85fd0116 0x6400d83d71276 0x2640608015003a 0xa6c09d85f50152)))) (q (q (q (w 0x19141f0803f0542 0x16c440587df0fce 0x1a1406a85d50b92 0x23c4343867d0cf6) (w 0x14ec2f384470a7a 0x1ae1c0802107da 0xbda044c4030225 0x131423a408b8016)) (q (w 0xebc0a340c189da 0x44e097812d0a06 0x1d8c096c5e50e99 0x2a414d82a11232) (w 0x4ee2f083d6825f 0x50e3d7856d0f59 0x4a20b9c56d0b89 0x1f7c1eb83e1003a))) (q (q (w 0x23c433e867b1016 0x4a601083ed0a7a 0x7662b6894d0eb5 0x1ae03582a112a5) (w 0x120a110c56d0eb1 0x1b5a112c31d067a 0x160c3b1424582fe 0x10d438742618b02)) (q (w 0xbde2c287ae85cf 0x1f5c3b785790f59 0x15b42b58762875f 0x11f417b877088fb) (w 0x1d8c4a7874c85ef 0x5cc27544838f5a 0x10cc20f87230976 0xa6c0358381086a))))) (q (q (q (q (w 0x3ac33741738542 0x1dc03d8046898b 0x1c0c3fb82ef029a 0x1ebc337844101d6) (w 0x1d344a6856d018a 0x5cc36387ad0ec6 0xa6c03584290702 0x1b8442a82a11232)) (q (w 0xe0436387a30e9a 0x1f3a023c9190536 0x16043a640778ad2 0x11c131874c80f7) (w 0x2152023c29b1232 0x18f2023c04702e6 0x218c485417381d6 0x1f5c131890d115e))) (q (q (w 0x2c3ac86d30f72 0x2260bf808889d7 0x11a281c0af0a05 0x17fc37d412f825e) (w 0x2534285c6bf0ee2 0x1d6c2b687448b3f 0x1c8c150859f0b63 0x2a409784350866)) (q (w 0xa6c0358381008e 0x4be00a835e808f 0xbaa0ffc00b03fd 0x2c43f42eb8016) (w 0xb0600582c08b3f 0x16a215fc00b057d 0x2c42245a98016 0x175600588728b97)))) (q (q (q (w 0x1d222edc00b1101 0x2c00445dd8016 0x36005800c8013 0x92a007c00b001d) (w 0x2c27d424b8016 0xef600583bc89f7 0xf0201dc00b0075 0x2c18f43c18016)) (q (w 0x178600588a2863f 0x1ca1dcc00b0771 0x2c04140738016 0x20e1c8812e8017) (w 0x1312023c1d3008d 0x2641be412f81ca 0x237c14044c58042 0x17be071863c8bcf))) (q (q (w 0x1fdc36381830d6d 0x61c0c886e68beb 0x180607782868bfb 0x180e36b85ff0de9) (w 0xf020a1c1430ec5 0x2a40ec46238466 0x1c8c2d888550a16 0xa6c1c084350866)) (q (w 0x21520ecc1d300d6 0x1d8c096850b8152 0x4b614d891903b2 0x107c39184e50b61) (w 0x76620b84350866 0x4b40ec85af0285 0x1ac14d804708ca 0x2342272c1d30702)))))) (q (q (q (q (q (w 0x161424183f3005a 0x11dc02445b1929a 0xbbc10683fd029a 0x16c4369870f01d2) (w 0x1a043a640498bea 0x16bc3b140498092 0x76427284410092 0x1ac214829b0702)) (q (w 0x4b4023846503a6 0x12628183dc808f 0x9ec1e082330ba9 0x98c29b8547115e) (w 0x1e7c484808880d7 0x22636987ad11d6 0x1b1c36a856b0da5 0x766072863c825b))) (q (q (w 0x11a007c00f0c79 0x1aea023c1d30542 0x179a1c0c0470702 0x5ac1bd43c1835a) (w 0xf5c4a280ab064e 0xf661f683d907b6 0x1d62272c80b1225 0xa7435f45b1816e)) (q (w 0x1eb4249879e8bcf 0x18be02380028beb 0x18e603784d3120d 0x454321c3371189) (w 0x1966201806f0ebe 0x19a60d784c71065 0x62c37381830dad 0x19ae0df88de8307)))) (q (q (q (w 0x11d22d8c5b10da5 0x13be26381ab09de 0x19d607482fd0771 0x20240bd80650299) (w 0x14dc1fb80e905fa 0x536125830880cb 0x5f4411417b85d6 0x1a6642686de8d03)) (q (w 0x11a2350c17500c9 0xa5c44c446988ba 0x1ae42b2850706c6 0x1abe29d840d0636) (w 0x1ae635b80b70df1 0x1af43a880ab02d5 0x134c1bb40ab87da 0x1a6c362806d07a2))) (q (q (w 0x115436481710c8e 0xc6c342864508a2 0x14f433e880b07ae 0x1e5c487832a88ab) (w 0x215405488d88d37 0x114622886d28d77 0x1abc2938969112d 0xf941a8832b08ca)) (q (w 0x741f683b901aa 0xcae1c783bb0a6e 0x149429882970155 0xdec19584ef0d5e) (w 0x7418d83bb071e 0x1ae417e84510a6e 0x10ac21884350852 0xf5c4a2867b0fbe))))) (q (q (q (q (w 0xfb429e867d1016 0x2ae223838110aa 0x13cc28383630d35 0x209c1f2856506a2) (w 0x6ec0df81c701aa 0xeec18d82890516 0xcae29b8263071e 0xcac17e82a30d6d)) (q (w 0x2ac33486bb08aa 0x10ac21884350852 0x19ec32a87df0152 0xf5c00e831b128a) (w 0xfb429e867d1016 0x14ec206838110aa 0x17fc17340ab888e 0x1bca173c9530156))) (q (q (w 0x1d64447870f0d42 0x1d0405484350852 0x14f433e880b10aa 0x1c3a195c04707da) (w 0xb9c195436380ca 0x1b4a055c9530156 0x2ac3eb42e78546 0xcae25b889a8157)) (q (w 0x26004800d001d 0x1f62006c4030221 0x3e0df863d0582 0x202414480ef01da) (w 0x446131853705fa 0x10ae201806f0ebd 0x2ac3d685750fad 0x131c27684748157)))) (q (q (q (w 0xa8c2b486d48863 0xf92228c0ab12a6 0x5fc2494455867a 0x18e2293c6d70dca) (w 0x15c3a145658806 0x151c29b862280af 0x53c17c81648a8f 0x175402b81bf0a8e)) (q (w 0x2154054827b115e 0x98c2148047086a 0x1de440d81b680af 0x6de3dd83d70c8e) (w 0x194423586590ef1 0x6dc30f86250fbe 0x4940cf87bb08ba 0x1f143d783ed04fa))) (q (q (w 0x142c0dbc263085e 0x18bc415856910ce 0x15e055845100ae 0x91642982450dcd) (w 0xa5c228c2a30d79 0x2ae2b480aa8a17 0x53c07481750b69 0xa5c3ad4575888e)) (q (w 0x254c02b80ab0c47 0x1c3c08886f280af 0x4462a385d48157 0x10d41c085690155) (w 0x1c8a055c057083e 0x2ac079860312e2 0x2ae02b8435083e 0x1b9a1c0c5f50e81))))))) (q (q (q (q (q (q (w 0x134c0f745478a4e 0x13340f645f584b2 0x6bc1954603835e 0x50a195c31b1122) (w 0x50e05586c70546 0x69c0d6812f08b5 0x227c16981108c4b 0x1cd40a186250f5a)) (q (w 0x98c0558429008e 0x22a404589688223 0x50e29b826305a2 0xbec04582c1106d) (w 0x1896397828085a3 0xa24080808b034e 0x40629b826310b2 0x189231cc1c510b1))) (q (q (w 0x18e2312c1a700c6 0x15ac3a0465181d6 0xa8c3b74659808e 0x1abe2b586f28d37) (w 0x4b42b585790d35 0x13cc341838c825b 0x14dc06a82830476 0x100c08a423b8376)) (q (w 0x2ec0d2438d80de 0x202c32783dd08d6 0x1e7c43c89290cae 0x8ec22d8201071a) (w 0x6ec0e387c308ba 0x49402383ed0202 0x13ac0c881890a9a 0x18e431e410181e6)))) (q (q (q (w 0x40406280cd01f6 0x1abc210843b0b9a 0x8432c82630312 0x4b4079856b0e46) (w 0x40602b80ab0222 0xa3c14480e5001d 0x98c06582d107ee 0x189431e400f8a6e)) (q (w 0x216414480e50116 0x1cda0d2c53704c6 0xcec087865d00a6 0x71c3e1823b1252) (w 0xe0419081a50376 0xfb427583f70a9a 0x3e00780f3008e 0x31406686510c79))) (q (q (w 0x15ac0808579001e 0x98c0888659025a 0x15a43ac400f8156 0x12343ba400f801e) (w 0x3ac41d40ab866e 0x30c064866e8203 0x93412881fe8223 0x69626981eb025b)) (q (w 0x15b40f5c2970d7d 0x8ee007829d0da6 0x1bea2e6c29d0d8d 0x1d02312c68102ea) (w 0x19437d436386c6 0x18941b1856d0e5a 0x1dbc27c863c80cb 0x4021b1c7410e1e))))) (q (q (q (q (w 0x1cb437d863705fa 0x30c06483630ada 0x15b436f406580ca 0x11c14b80650de6) (w 0x8ec21a8057083e 0x1d8a032c00f0852 0x1eb4007856d052e 0x65c1ee406580ca)) (q (w 0x18962bc86be8477 0x19460c881890dbd 0x1d8232bc48d0ecd 0xeba32cc81906b6) (w 0x19603284470ad6 0x11521e7c403079d 0xa5c032445581be 0x6bc44f400f801e))) (q (q (w 0x20a40d381f880cb 0xbd40ff465d8502 0x117422f469b85f2 0xcdc24687c48d5f) (w 0x165c06e83e50c76 0xd3c3c783230ef2 0x192a35cc3ed08aa 0x107c27c86f5110e)) (q (w 0x98c16588ad029e 0x1dc43eb875b05ee 0x11c3a18057053a 0x1b54151800f0daa) (w 0x4840a646bb801e 0x3a437a814b059e 0x53c20f893d02fa 0x1dc417b8429086a)))) (q (q (q (w 0x107c26f8622829b 0x1d0c3eb86bb029a 0xbde02b800f008e 0x140c1c684550f41) (w 0x11563c783ed0152 0x1441e382350101 0x180c3dd405186de 0x14419b845f08ba)) (q (w 0x192c01981c50202 0x1e84037838d018a 0xf7418d86b91036 0x19f433d880b0caa) (w 0x10bc3e287af07da 0x11c3a1826310ce 0x115429e80518e22 0x1d0c415886707da))) (q (q (w 0x10fc309818f008e 0x1c4421d85d1081e 0x108417b87af02fe 0x15c35d87d709be) (w 0xfb4315800f0f1e 0xf7435c87a08103 0x19f4028880b079e 0x1ebc023874307da)) (q (w 0x115429e813d0b9e 0x10a41f686130886 0x1ebc3c7840f082e 0x15c26f842105ee) (w 0x1aec3eb882b10ce 0x20400780470e86 0x20617c85d480a3 0x1eec0dd806502ca)))))) (w 0x1c4434187ed090a 0xfb41d583b1087e 0x20ac433842f0f8a 0xbde023874304c6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,144296340892049231935111367390089493798918),(1,1376296),(4,138553096519884),(5,626466878998989520350699823254),(6,68009493705636830541693076),(7,9408406997672487878751),(8,702641815212294172),(15,4685909879624235917343),(16,548888),(18,1044931881915957381),(19,8120721461),(28,9076870068535265902742),(29,626468994619173845951755559062),(30,130857387729065),(33,1044962118485704840),(35,8121024553),(36,6896281736640668729075604004249606),(39,135253286338695),(40,846805695413662170411971633230),(43,4649124500410815209564),(45,75564874335441879278280851),(47,136904768561305),(48,8560081976655388745861),(50,125906699329705),(53,1148557008100040852),(57,1139548705978130582),(59,16979574891),(60,8781442908838572581009),(61,139100301295668),(62,792726454291046533),(63,262472305979671133941301526556),(64,1139515721770246303),(65,6652887869636691537966286678171653),(68,5152356005842044025575412341473304),(69,17114325164),(70,11274821685),(71,7121298993149721706653),(72,614083547715482909155910680592),(73,227055459966998),(77,144294679032498808326202026140991415001134),(85,8449509604651837218868),(86,263407354616386068016471487696054847085822475306909728),(92,1135017066924613713),(96,1139536613296603300),(109,1842008533156159492),(123,3813571725788170236971808441367844780341665798),(128,104464947290247),(134,1878056576125435977),(136,8264848494286016135264),(137,3189150858733768977521452437874959907559718918),(140,972865490711109768),(146,125906229469332),(147,6235720159176139391109),(148,299612925046774252496425779221),(150,12483698857),(151,1008890439305035872),(157,8276064949556524417626995826434114),(161,631407455448569946712972984348),(166,628950010750752421876480057408),(167,139648580722783),(173,12987079838376689074256),(178,104464746012825),(181,1012738319093443747898858815492),(185,1134991228871524484),(189,58337607609941672504590495),(193,869283245211238428),(197,869283249305419806),(203,1842008535035191302),(204,4685909892266673283092),(205,19949416080169151068422148),(206,106114617516182),(208,16913072217),(209,572010485164277780),(210,7416428880081804624008),(219,345756962003184190609745717111112506015836),(222,1324083581899038726),(225,1108012515215138985),(229,13135149190774271000612),(232,107606942200102012205072461),(234,3800484193328966434857),(235,1031427681311695017),(236,1134991228871426180),(237,846849518089057878094408908806),(240,58337681405923517195878537),(242,135252682383526),(245,864774699459452952),(250,1769972931565568044),(251,1144019871287582878),(252,1107991623152009366),(253,8032705816201340562148165765578784),(254,1139514621720789020),(255,12483674284),(257,436899197539844116),(258,614083547715527965501539106936),(259,13134550210374361653293),(260,31435871794171488485277716),(261,4021795574921199894565),(262,9297974247152385785886),(263,130870204740245898366582796),(271,1008926177124515936),(272,140200686026804),(273,262470492037476332790507159556),(274,32039854962522750940889106),(279,135252078354582),(280,9334921795541388165266),(281,135255970693295),(284,12986944725439260139551),(285,123625209237920110642372614),(287,14905446628855839596585),(289,1108013067185963183),(290,725163659088871452),(292,14094442973687169671262),(293,106115355779241),(297,103669226409639227658108981),(303,1540300899669893193),(304,16979329088),(307,31133566534280437654290505),(313,1062977070912282788),(322,1071984270167023791),(323,12752044182),(327,135252682383510),(332,896286151345405972),(336,11275280449),(339,136901949825159),(350,9335097462319832539309),(351,106115557081245),(352,103915996954781),(358,56826646987983072107273790602774519812),(360,9408699764637844086932),(366,1720444882952659003),(369,1720444882952609823),(371,138548666638401),(373,106115691282591),(377,1540300898462081103),(379,5152358491696941298870306544017487),(389,127005338443912),(392,562167573797939605874769175981462533611526),(393,108311694327940),(394,109411205955716),(395,116008275722372),(396,124804368744580),(399,71939646596761015184359593),(402,188022796787734),(405,69822845645164964259340352),(408,112163609419908),(409,127006345150630),(410,125358017388676),(417,1648378493358686254),(418,8523404687681248616600),(420,113263121064070),(421,126457260597382),(422,126457663250566),(429,7969898756287098986646),(433,9297816611267272835102),(434,3579091737046694486045),(438,41542756366464754641788249889726767128),(445,15053020595190753755202),(446,19948382936384840604368900),(447,112709740839044),(448,76168230282957338354188328),(449,113809252466820),(450,572010483688054813),(451,945862663279975253389777682526),(452,120406322233476),(453,1139516819200802846),(454,8301940149613401129108),(458,484579372508127609298420768501293839138852),(459,1589827299820945481),(460,163423802254450953630540414980),(463,130305551278212),(464,887303695062114436),(471,138546921603136),(476,1148522370128224406),(478,1121500772364001430),(480,7121258459653295210629),(486,314470019275912684102266372134),(489,107598235323386771133341701),(492,56831393138683924976347901421247119385),(504,1540287703919870025),(505,76471679349086047502598174),(506,2150158270770895451292580360273924),(507,761196308224704647),(510,1135013220110745630),(511,12986944727638819987481),(514,1121531562716569753),(521,15237560095721850101786),(529,1026926830060470372),(531,801732003204415590),(533,1013420430365892761),(534,12987079838376621965344),(535,127005539770518),(536,1139536612960837796),(546,98964503003188),(548,8301940149613870915734),(552,810731503931105332),(557,140199880654998),(561,15436906723),(564,13134568226422474448932),(566,113263121064073),(573,1013420428419653785),(574,140204711870528),(575,2150187984958800258232302042628102),(577,1008896482927444020),(579,16913473600),(581,1121531562716373145),(582,127008962560169),(585,8301940149613870915732),(586,8560104494653659881605),(605,864726316317114392),(610,1106912743459423043588),(612,136904567234713),(623,9372085499666247958556),(624,9334867739701273673756),(625,12953255960),(626,187474853560408),(628,200118431940684),(629,9297825615170408710168),(631,125907236135081),(632,9335097462319832473764),(636,106114214781063),(637,9335115471767049961629),(641,32039965665502439871258630),(645,98966248038465),(648,135802303979684),(653,229256362475570),(657,113263121064087),(659,557124100550373124896297566236),(662,950352440175247492),(664,140203236540585),(675,418470887030793775535081373724),(678,9408969986663605567636),(688,7748766872050519959116362566647870),(690,1013420430231675033),(698,628948499593495932835484934239),(712,210015244632155),(713,138551418675230),(714,15033966688),(715,1787965337157812228),(716,572010485164589076),(717,15033172032),(718,1823994134176776196),(719,139100905914525),(720,1842008532686258180),(721,12080119860),(722,194069977038868),(723,3547445),(724,139100369043604),(725,1139548706582134934),(726,3350799),(727,1843368),(728,138550545940501),(729,12986944728738331992096),(730,74961665718648338935627924),(731,3252503),(733,262470492037476332793191841836),(734,3350807),(735,3547417),(736,9076843046387410583687),(737,3350811),(738,9372085499664435216408),(739,250092300385911634847986851862),(740,3547423),(741,105015844151461),(742,1008889887535661109),(743,3252519),(745,3350823),(746,139100905971886),(747,14499618272979467206722),(748,1783483730447679532),(749,9372053980518049562772),(750,140199679328406),(751,14942340130748496445506),(752,1040433780048076967),(753,3187015),(754,1008912431550988384),(755,864774699459543093),(756,614085966009929586575100027030),(757,123315119627687931564097602),(758,7969754636151019479173),(759,9297875169613139984516),(760,8276168942867201469388755357417534),(761,519972560299800188599326803698117400576028),(762,905316444975276168),(763,9334921779597931872280),(764,4549872030445510235590201543547244072608718871),(765,3547457),(766,869283249036984348),(767,140199880548505),(768,104464746012807),(770,3285359),(771,103669226351078687398985736),(772,2109610787560398836092709978243080),(773,3481929),(774,3514697),(775,1878070870179274802),(776,1585336894332870685),(778,1026900988382969956),(779,900800198816596040),(780,262470492148165809933201719312),(784,1531277205525733396),(785,1144013269855313985),(786,1148541610238672920),(787,196269000294468),(789,188574365188184),(791,11275280488),(793,3514711),(795,864771401797632064),(796,1148515772856975495),(797,1540287703315718166),(798,138548264091780),(801,188029844250712),(802,3514721),(803,1531279404817907785),(805,1143994578694602878),(807,3416421),(808,1013398437112578076),(809,99517748903973),(810,3383655),(811,8449500604049652498496),(812,475420058105111980443754364992),(813,3481959),(814,58337607587426972902539412),(817,1031427680908943508),(818,1035908187637710950),(820,1031432078955454612),(821,869298644079419559),(822,684627416702812184),(823,1008886589873487968),(825,810732055700734004),(826,1148512474322165913),(827,657604719426961424),(828,463926291855605782),(831,12987052816779059101728),(832,869283249036443676),(836,864775251229179968),(837,1117012568382709880),(838,106389051217824415410806801),(839,3137877),(840,108312164229252),(844,9334917291941223202844),(845,12819202207),(847,972861642218053641),(848,77077212115997095665803412),(851,13208413748962577801223),(852,1116976830361927800),(855,886453928013460645695354896390),(861,5608377718488320245855),(864,4685909892269961642006),(865,1044962122311188646),(876,544987238132531220),(877,8560104494653659848837),(880,1031423832416788613),(881,1044962122311188649),(891,70126110225834137407889544),(894,74357276694911356073320595),(895,711649014467035166),(905,74960817064825511073480744),(906,1139516820744937641),(907,15053020599040051101762),(908,623996135822102931948101140628),(909,7084364959959796064320),(910,13208364209916567371849),(911,13208364209916567396425),(912,1148557008368713906),(914,1044928033289609351),(916,465523892308108917260798054164442099269636),(920,1031423831812808851),(921,6973648475517619445893),(924,8560194582591139020881),(953,1107991623152033961),(954,1035937877538168884),(955,314470321470415540720478142508),(957,519972560299795235629690440237428496515116),(958,70125667436395982534803588),(959,13134550210374361751588),(960,815249400431542405),(961,1044931881915711623),(962,99517144924293),(964,1116972980930379896),(966,140199007354920),(968,188024609292310),(1004,846776247090651269),(1005,108313439240333),(1007,3383639),(1008,7564052382712138514580),(1009,1071984270166614182),(1010,1135006622168555654),(1011,3383679),(1012,1134995623226376222),(1013,8302007698110253547656),(1015,136904298627124),(1016,7969898751339095335045),(1018,4685909894469522079776),(1019,869283249036984350),(1020,12654903335411560087584),(1021,4685909893919766200352),(1022,188572150300692),(1023,423386748182626324),(1024,544987236656513044),(1025,12987052816779059003424),(1026,2941271),(1027,1044931881915850887),(1028,140199679221910),(1029,3416405),(1030,2892117),(1031,8597047484457519939624),(1032,103668968123693699798007840),(1033,3579091739248066871328),(1035,7084351434311667490839),(1039,9334908288592877338778),(1040,8412724170455587283040),(1043,9261116804849248575636),(1044,135802303979668),(1045,99517144965253),(1046,16711680064),(1047,16712007896),(1048,13134635780416750518308),(1050,1121531560635736217),(1052,8412616116501197168692),(1054,1040442026653720711),(1056,7305671843998910709895),(1057,628942455813101224312129699972),(1059,31435797993684394429415444),(1060,8523301094991663906948),(1061,1071984270166769830),(1062,139100368904340),(1063,104465350074518),(1064,725165861937872960),(1066,66527433555988),(1067,1720444883154198590),(1068,140199679279254),(1069,188025011970118),(1070,1044930232648499336),(1071,3579091739248066560022),(1072,3579091737048506433558),(1073,138548733993092),(1074,905329639316308104),(1075,1143998428126150782),(1078,3449175),(1079,3137879),(1084,138553767559237),(1085,12148048020),(1086,1540300898059354182),(1090,103366241001619),(1091,139100368904339),(1093,139100368904325),(1094,16711352344),(1095,1531277205525930013),(1096,1026930679088717888),(1098,1040437078246555688),(1099,140204578291884),(1100,1026930678283411508),(1103,12617949348),(1104,9076816013242425368754),(1109,2039934),(1110,103366241173637),(1111,99517749108884),(1112,864776896871931929),(1114,1531277205526126660),(1115,16711581748),(1118,12987052816779058610205),(1119,102767107283366576170664000),(1121,9187383865151929393300),(1123,76169411045732989051043988),(1125,12654934864457913368612),(1126,1720444884831707167),(1127,1121500772766572697),(1129,12617949317),(1131,86871620378757),(1132,12617949332),(1133,1531279404549349396),(1134,423388948413464596),(1135,106115557138606),(1136,130869466744369514490789896),(1137,102767107283366575902031892),(1138,864795044452089920),(1141,139654889455711),(1142,972865490711134341),(1143,123708011380760),(1144,66527433572374),(1146,614083549154545128489636921413),(1147,4686022482259639263254),(1148,140200686010534),(1150,1040435979675148435),(1151,229254080528404),(1154,124807187701924),(1155,8560302678878136598664),(1156,9372080980673323540584),(1158,1031423832416747653),(1159,13208364209916567396390),(1160,127006345175190),(1162,15101067328),(1163,16644841592),(1165,1035933472311009344),(1166,999895335282401430),(1167,8302034728504513470614),(1169,544992735825428550),(1170,140200686035094),(1172,1612345298226061350),(1175,188022797180950),(1176,123707138244660),(1177,1540287703718494281),(1178,106114013454486),(1180,136901949825174),(1183,3579091739248066560020),(1184,981897982156210240),(1188,13134568226422474448964),(1189,106115557138460),(1190,139101174407316),(1191,139101174407332),(1193,1032256),(1204,1107989973884592297),(1205,14631461015),(1207,846776247694631065),(1208,139100368904345),(1212,1927610466885681214),(1216,1878054376833458205),(1220,3579091737045285183508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb417b862b00a1 0x188c00787d70d76 0x1d0c02b86bb029a 0x3e00787d7008e) (w 0x1dba028c0d911e1 0x249440b40578aee 0x8861108744829b 0x1b4a02bc56900ad)) (q (w 0x15e02b82a30ad2 0x1d9a047c24f011d 0x203c26083290e52 0x2fc262424f8ec2) (w 0x19fc0b4812885ef 0xdc2094c3ed07b6 0x1d84037836f89a6 0xeec18d833706a2))) (q (q (w 0xec60a885b48757 0x1a140548645089e 0xfb429d853d10aa 0x22c1dc43c7888e) (w 0x3541e3862e8773 0x61c04743cf91e2 0x15b437982f10772 0x11c3c688f101aa)) (q (w 0x23c2b4876e811f 0xf1a047c3cf083e 0x23a178c8f101aa 0x4a2047c057001e) (w 0x191433e880b052e 0x4a61f6853d0d0a 0x14dc06582d1051d 0xf1e3a086f30eb2)))) (q (q (q (w 0xf1a1e7c1a7113d 0x1a8a1e3c0d50ad2 0x103e1b8817107a2 0x107c4788047078d) (w 0x15c079808f0252 0x15e0478297001e 0x1e8a047c6250d8d 0x1d121e3c74d024a)) (q (w 0x3c478443b8af2 0x354131814c887f 0x53421d874c829b 0x23e02b843f011e) (w 0x202c092838d117d 0x14f442a867d0152 0x22bc045414d87da 0x10ee1318537051e))) (q (q (w 0x10ec06280cd0c6d 0x35442c8925038a 0x884317826311e2 0xcae195891a8443) (w 0x23e0078221011d 0x36413188090e05 0xb9a110c0d50d8e 0x3c47882210ad6)) (q (w 0x19b2110c08f00ae 0xb9e35a80c7019e 0x23e047822108a1 0x19da110c2630c71) (w 0x1a403186ad0e62 0x100c3f5443f80b2 0x11c2b487408887 0x10ee06a843a88ab))))) (q (q (q (q (w 0xa340e285690c79 0x314066853704c6 0x23c406a84550876 0x1592047c00f011e) (w 0x23c222443b8636 0x1e0431e408f80ae 0x111613180e501d6 0x12222ac1c50c79)) (q (w 0x106c1f68339044a 0x1e9424687a28093 0x1b9c08885b488bf 0x1040f341118bfa) (w 0x21e424687c2890b 0x15e6135842e8adb 0x15e02b847d075d 0x15a1d7c4490f3d))) (q (q (w 0x7fa02bc08f052e 0x78c1b9408f85d2 0x1f5a0f0c30903c2 0x78e02b87710b06) (w 0x15c174c2a30da9 0x98c217447d83c6 0x3c09481b68c07 0x219c05480f303c6)) (q (w 0x11f402387431056 0x24cc3d041b780ae 0x1ebc326838d0fbe 0x6dc1ea841f08d6) (w 0x67c30187c508ba 0x20ac13e87bb10ce 0x1f5c2e28263024a 0x3cc00783ed0152)))) (q (q (q (w 0x11c02b874308fa 0xcdc21587a0836f 0x1f7c3e283e10676 0x1ebc06a861f0c06) (w 0xfb409486d907b6 0x11f407981e3001e 0x15c0db80470e86 0x184e41588668b8b)) (q (w 0x1f5a312c0470e86 0x10aa26fc41f09be 0xfb4315c3e1066e 0x1ebc02387430f42) (w 0x15c007847d09be 0x10ec1ee464d8b8a 0x1e84326862d1016 0x6dc023874307da))) (q (q (w 0x11f42e284df0f5e 0xcec49141b780ae 0x189430187c5036e 0x15c3a1800f07da) (w 0x8e2007c47d008e 0x6de00084cd0e72 0x1304217852b0dc5 0x78c007862288fb)) (q (w 0x17dc369400f80ae 0xe941bd40578d7e 0x114c21685b301b6 0xc3c21980f5016a) (w 0x23c40548057016b 0x21f434286450866 0x3c29e867b0fbe 0x253410640f587da)))))) (q (q (q (q (q (w 0x198c21183290e52 0x1dba0f1c3ed1296 0x15c06c81e30d32 0x67c0e541e381aa) (w 0x253c38a803b08ba 0x1b4c35a86cb0d92 0x72e4a580650c06 0xfb410680f70f71)) (q (w 0x1940e580d90b06 0x193c47880d51296 0x14f433d87df0cfa 0x17431b40f787da) (w 0x93c44580c706e6 0x3dc35f876f0dbe 0x14f433d87df008e 0x185a07bc31b07da))) (q (q (w 0x222c063870109f2 0x1d84372879f01b2 0x10340f180f70d8a 0xcdc187853b088e) (w 0x19ec3ef887d007e 0xf741c9843311e2 0xf6c20f8419082e 0x14f433e880b01ea)) (q (w 0x3de31783ed001e 0xc8c16681cb0d7d 0x23c406a80f704be 0x21f4187864f0866) (w 0xf741c9867b0fbe 0xf6c20f8419082e 0x14f433e880b01ea 0x3de31783ed001e)))) (q (q (q (w 0x5dc49a81e10e95 0xb3c37c822505de 0x1d6436e80d901ae 0x18bc07b87450d7a) (w 0x35429d8447081a 0xcdc187843311e2 0xc6c33d87df10fa 0xf6c20f841907ba)) (q (w 0x14f433e880b01ea 0x1b8a06bc3ed001e 0xcca07ac6650982 0x4840bd40f7838e) (w 0x1c209ac1350243 0x4c418483a304aa 0x1c609082eb026a 0x1c4381858511d5))) (q (q (w 0x1b9c2c286f280e3 0xa040d381ad00e2 0x1b1a038c94b0306 0x1c4059812191de) (w 0x24543b140718152 0x3b41b1407180e2 0x1614387826303f2 0xa0441481a7035a)) (q (w 0x3b43c083628263 0x1c3c0df826307fa 0x179409882cb11be 0x6fc0ff4131808e) (w 0xe2c17589350562 0x8c404f80a100e6 0xb2c0c582630e2a 0x28440f41358fd2))))) (q (q (q (q (w 0xb2c0d6866f0496 0x13e4177826307e6 0x5de38187ad0906 0x4d609881350b1a) (w 0x18bc06b800f0882 0x3bc076863682f7 0x17540df82f9050e 0x23820c1c78511b2)) (q (w 0x5ac2d0863500aa 0xc9c194837b01b6 0x180c3b3845d108e 0x67c0688097013e) (w 0x19444f88ad0eca 0x3c21e843907da 0x1563ae86bf04c6 0x27c068824d00f9))) (q (q (w 0x17540df82f9050e 0x604352805501b7 0x1bec0c1815102f2 0x180202ac00f0882) (w 0x2840a5416b838a 0x1a6c0b58637013e 0x98c44f88ad034e 0x52c16a80da8297)) (q (w 0x1dbc37d818300aa 0x1554038817b0ec6 0x110421480d70c5e 0x24c43a64055801e) (w 0x15606b805500e3 0x4d206dc94d0de5 0x48209ac62f01ae 0x15406b813500a2)))) (q (q (q (w 0x4d615881fe8243 0xa1c31b81bf0142 0x69c34d807302d6 0x60c131889f115a) (w 0x175434d884e82f7 0x5ec0c5c2d30303 0x7ba0bdc8f101aa 0x14437d41cb825a)) (q (w 0x48435f876f02f6 0x35c03880550c5e 0x140c2d0813a80a3 0x10cc220813080ab) (w 0x16141b140d7801e 0x35c06280cd02ee 0x11c028862f0fee 0x35e00784410866))) (q (q (w 0x48602c80e7021d 0x15605d80af00a9 0x1104098c1830df5 0x40209dc76f001e) (w 0x33431b814b0102 0x6bc2184081818a 0x7fa0a5c31b1122 0x20409d41778a96)) (q (w 0x1d8c37d817f0ede 0x10a4028862f01ae 0x1c400784410866 0x36a038c00f0866) (w 0x17940c382f1083e 0x71443240818322 0x44322868d0dca 0x107c34286810d3a))))))) (q (q (q (q (q (q (w 0x6341f682f10a7a 0xbb404740d7830e 0x36e38a8101011f 0x41c06b866f0f5a) (w 0x64404080c5019a 0x20603880510c5e 0x31406680db0021 0x3542f485b50de6)) (q (w 0x111c17888f1083e 0x7640fc40d78a76 0x20a44a6826307ee 0x41e14081ad034e) (w 0x41c165858d0f59 0x144038808101ae 0x36c33741078c5e 0x35e06b87ad01ae))) (q (q (w 0x100c3cf833b0ad9 0x35431e8059022e 0x1f7c1ee83e1066e 0x23c433e867b1016) (w 0x35c2c283ed0a7a 0x41c05480c5019a 0x1c4028862f0102 0x35e20f82f08103)) (q (w 0xf843b080490299 0x37c40587df071a 0x19f433d80d501ba 0x841f6853d11e2) (w 0x36e06b876301e6 0xe3416d85c70ec1 0x494344884f0eca 0x15940a541079056)))) (q (q (q (w 0x41c3b1413b8636 0x117446583e0820f 0x1d943b3819f0676 0x98c092860304fa) (w 0x41c06a838d0ec2 0x1d8c0bf86fb0276 0x23640fe85d501ae 0x1d9a083c15107da)) (q (w 0x10ac3b0833b0c06 0x1d8c09d8801066e 0x32c07d86df01ae 0x18bc3b781070152) (w 0x3ee040807100a2 0x3cc3b180d70975 0x7f406d813081af 0x1c4040876f11b2))) (q (q (w 0xcaa06dc62f00a2 0x19641ee83e1069e 0x19ec06a880b0fbe 0xfb429e88f10cfa) (w 0x35c22380db0152 0x144317808101f6 0x131c0dc405180e2 0x168a038c1e703de)) (q (w 0xc8c1fa405180a2 0x3b4077866e8103 0x1e1446c88af0302 0x185a06bc7ad04c6) (w 0x19b206dc31901ea 0x1a6c0b5884f01da 0x1e1446c88af0baa 0x1baa07ac2630da6))))) (q (q (q (q (w 0x3ee30187c3109a 0x41e3dc884d0dd1 0xa8c098c0f50d6d 0x110431780510277) (w 0x1a9c357414b801e 0x3020a6c6c90d96 0xdec19386c9035e 0x7404085a10d8a)) (q (w 0x6fc0d240c18636 0x8c45682c30baa 0x168404b80d1035a 0x3420bdc6c504c6) (w 0x71c260809f0db6 0x5ec1bd418388fa 0x62c032417b861a 0x344364809f0323))) (q (q (w 0x1b2a0d2c0130652 0x1b140bd81830682 0x5ee19b843d0872 0xc84365848d0d91) (w 0xf9419b817b0c76 0x1adc0d287df07da 0x6440a6417b8882 0x5ec06a83df085e)) (q (w 0x11c35b86d304c6 0x177c2e884410caa 0xc34007843d0872 0x19ec03f812b0546) (w 0x10e442a83930866 0x2a41ee830d087a 0x3c29e867d1016 0x18bc028814b07da)))) (q (q (q (w 0xf1c24987948297 0x242407484e0829b 0xd7c029810f02f7 0xfb429e86850c1a) (w 0xe044b885468307 0x91403f83910306 0x840078555008e 0xdc1ae418381e6)) (q (w 0x19ec3ef833d07ca 0x1c1a0c8c6850c1a 0x394301884f05f2 0xcc19b834101b6) (w 0x1c0c1c6870081b7 0xf9406a884f05f2 0x1e1446c85d501b6 0x140c0c8808901b7))) (q (q (w 0x1f7c2aa83d50306 0x10cc1f6853d0cf6 0x3c21e84390882 0x52c07980210c5e) (w 0xc8433481068323 0x6441eb831b0c5e 0xfb429e867d1016 0x25c429385b4834b)) (q (w 0x9140d2808902f6 0x110421985550a76 0x18bc0a580f3001e 0x5fc48e85a882f7) (w 0x4941e388790e0a 0x8941f280d5034b 0x19ec3ef834f0642 0x10e422084330852)))))) (q (q (q (q (q (w 0x52c07980210c5e 0x19f4405819107ae 0x2bc1f6800f0a7a 0x5fc38241d982f6) (w 0xdec193814d078e 0xfb409280db0b42 0x76404480f30042 0xf5c00e817b015e)) (q (w 0x19f440585550322 0xfb429e867b0fbe 0x10f421c84410866 0x18bc0a580f3001e) (w 0x694074870481b7 0x536190834f024a 0x1bfa0b2c69b02c9 0x1c041c680e501d6))) (q (q (w 0x17540df81650e06 0x98c3c288d9115e 0xf740a6808902f7 0x19f4405855501b6) (w 0x10cc21483ed0a7a 0x52c079800f0882 0x175403240898c5e 0x79c109869a81b7)) (q (w 0x19402c8101038a 0x5363dc863d035e 0x40444f81a70d35 0x31430a81918baa) (w 0x3340a680db019a 0xbe442740db818a 0x79a06dc0e901b6 0x7140a6c5d5045a)))) (q (q (q (w 0x6bc03280590202 0x36c38787050dfe 0xc8406dc0cd018a 0x19f440580a907ba) (w 0xeba0d2c3ed0a7a 0x110a0ecc7ad02fe 0x185c33781e180de 0x40417c819083c7)) (q (w 0x64607481d903c6 0x64438185650e01 0xf7418d81a50323 0x22405480c5019a) (w 0xfb429e867d1016 0x18bc00784410866 0xe343d140898296 0x89c1a1414b8f2a))) (q (q (w 0xde42c885f103c7 0x16f41eb81830c0a 0x38419180bb0b72 0x18bc33e880b06fa) (w 0xcec01f830f0fce 0x97c478809907c2 0xfb429e867b0fbe 0x60e04480f3001e)) (q (w 0xf5c1cc80830be5 0xb842a1808100aa 0x19f44058183119a 0xc3c342860d0fce) (w 0x23c404c83e1007e 0x14f433d87df04be 0x224079800f07da 0x20c421f405580a2))))) (q (q (q (q (w 0x182407083c3119a 0x4540a880150036 0x16d41cc83d50b7a 0x184409487170812) (w 0x14ec04c8055088e 0x19143f3867d0c9e 0xfc18780d50d0a 0x3cc04488f107c2)) (q (w 0x1f7c12f834f0c5e 0xfb4028853d0cf6 0x49430a4015801e 0x5fc087812100c6) (w 0x154092870480ab 0x3cc06a837d012e 0x37402485f280ab 0xf1c02a808385c2))) (q (q (w 0x200a02ac03f061e 0xd4402a84470762 0xf741c983230642 0x202c29d801510aa) (w 0x1a1432287e70cfa 0x14f433d87df07c2 0x22447880d507da 0x56317800f00a2)) (q (w 0xc3c3f380830349 0x19ec3ef83e1007e 0x202c1ee839311e2 0x21541f6853d0cfa) (w 0x36a02ac00f0152 0xc841a880550472 0x202c00a80a907ba 0xf8434286450cfa)))) (q (q (q (w 0x14f433d87df0112 0x5631783ed00a2 0x9142da85810701 0x11c29d837d0176) (w 0xf8401f830f01aa 0xfb429e867b0fbe 0x156478809901e6 0xf4a041c1250295)) (q (w 0x7441bd85a1003a 0x150c2af83ad0106 0x15446682e10a2e 0x1f9c33e864f1016) (w 0xfc18780d50c5e 0x14f433d87df07c2 0x23c404c801507da 0x15600780510112))) (q (q (w 0xc141598663020d 0x51c235808701b7 0xb8408f83c50a2e 0x3842e1861b119a) (w 0xe942db87170bae 0x54400d880303f6 0x10642da839907aa 0x111c3088129083a)) (q (w 0x17ec29d809900aa 0x19f432786870b92 0x1f9c16e86850c8a 0xf8401f830f01aa) (w 0xfb429e867b0fbe 0x3c028808911e2 0x15600a862f01e6 0x4860bd81d90e1d)))))))) (q (q (q (q (q (q (q (w 0xb8406e85a10be1 0x1f9c04183290242 0xf8401f830f01aa 0x20e1c987df07da) (w 0x1ddc05682070609 0x48622e855f09ee 0xb7c2ab81bd121d 0x27422e851b0242)) (q (w 0xe4c32780e10002 0x2b406d40018832 0xb842af812109ee 0x16dc2e7847f0002) (w 0x54440181fb074a 0x111c30884190b6a 0x21541ee83930106 0x17ec023853b00aa))) (q (q (w 0x19f4327880b0d0e 0xb7434286450caa 0xfc18780d50fce 0x14f433d87df07c2) (w 0x14404488f107da 0x5431780f3001e 0x20e2c083ae80ab 0x1e8c33784cd100d)) (q (w 0x10ac355409d8f26 0x27419b8083031e 0xaec182823d048e 0x168423f83290eee) (w 0x17cc2f883ad02a6 0xb8406e85430abe 0x1a1c2fd8191119a 0xc3c06a87e705ba)))) (q (q (q (w 0x19ec3ef83e1007e 0x3c47883ed0a7a 0xdba041c3930636 0x8d42ea85530a1a) (w 0x98c08088410492 0x1b94379801100de 0x105c18d80830c22 0x314066885507ba)) (q (w 0x5402a80a90196 0x19143f3867d1016 0x23c406a862f0d0a 0x1f7c04483e1066e) (w 0x3c028853d0cf6 0x180c365401587da 0x35419d82a300ab 0x19ec3ef83e111e2))) (q (q (w 0x22431783ed0a7a 0x4ea041c01500a2 0x19f440583dd0152 0x74204ec3ed0a7a) (w 0x2b6327880b08ba 0x44c36586c90be6 0x180c04e82a305c2 0x18bc34385c9024a)) (q (w 0xfc18780d50fce 0x5433d87df07c2 0xf7404c80a907ae 0xfb429e867d1016) (w 0x144044800f11e2 0x1ad442686d2813b 0x2a404e8611016a 0x191433e880b07ba))))) (q (q (q (q (w 0x2241f088f10d0a 0x14429e867b0fbe 0x27600a83ed001e 0xcfc22e860f07b1) (w 0x202c09280fb020e 0x2cc33d87df0cfa 0x2a401f80d5098a 0x150c19f80c0816b)) (q (w 0xa8c46686d300aa 0x3c29e867b0fce 0x2d202ac30f07da 0xfc02a801d07aa) (w 0x2643ef83e101aa 0xfb429e867b11e2 0x26400e819b001e 0xc3c3f382dd0c5e))) (q (q (w 0x19ec3ef83e1007e 0x14447883ed0a7a 0x22404e8015001e 0x1b1c2c086d2803b) (w 0x15602880150546 0x1b14131824906d9 0xcdc47880d50fce 0x14f433d87df07c2)) (q (w 0x14ec223840d07da 0x7442a80550546 0x54041809d0636 0x5600780510112) (w 0x54219807b0eb1 0x145c2ae401d801e 0x6c143846b05b6 0x2ac1cc81c70e9e)))) (q (q (q (w 0x193c1a780490eea 0x5439587470fce 0x1f7c1f0803f01aa 0xf7404c83d70cf6) (w 0xfb429e867d1016 0x3cc007801d11e2 0xacc0054049808e 0x21c3a78201041e)) (q (w 0x51c09084e90eee 0x38435182e10abe 0x6c00c8667023e 0x177c2e185bd030a) (w 0x1c5c40186dd0732 0xbcc308841d0832 0x43c3a8874d02a2 0x1d2c037847d071a))) (q (q (w 0x17242fd80f30092 0x1a14322864f0d0e 0xb74023872b0e8e 0xfc19b80d50fce) (w 0x2a433d87df07c2 0x105c47883dd0132 0x14f433e880b07ae 0x743ac83ed001e)) (q (w 0x54228801500a2 0x2ac44c400b80a2 0xe34178874c8033 0x11c39580a907aa) (w 0x200dc8f101aa 0x168406e84d3081e 0x1a1c2fd867d0652 0xfc16e86850c8a)))))) (q (q (q (q (q (w 0x16f42e9806f01e6 0xd3c215874d0e2e 0xcfc32a87e70636 0x35419b847d0ea2) (w 0x6c42a874711e2 0x19ec3ef83e10032 0x11c39583ed0a7a 0x14400a801d0016)) (q (w 0x6dc3a74001801e 0x2154215874d0002 0x11f43a8833f0036 0x1a1432280f300de) (w 0x23c401f833701aa 0xf8400c834f0636 0x14429e867b0fbe 0x54023872b07da))) (q (q (w 0x54228801d0016 0x16143e1400180a2 0x12f4371400b8ece 0x196200ac42f0a56) (w 0xa5c2cd40198b0a 0xda413481ca8037 0x134c0e3847d085e 0x12614b8000803b)) (q (w 0x124028c58d1229 0x10cc00d800080ab 0x29a00dc055001e 0x185c37280c30246) (w 0x4440ff85210892 0x17f4080884f0516 0x2e0e3800a80f7 0x2c19d807b0ec1)))) (q (q (q (w 0x176410081ff04d2 0xb6c1728287109e 0x160c3b0400b888e 0x17c41c8835f075e) (w 0x43c02980630016 0x168417182970ca2 0xfc1c684c50b2e 0x2a405880bd017e)) (q (w 0x1f9c30683dd07c2 0x1a1406a880b0fbe 0x14f4478867d0cf6 0x400783ed0a76) (w 0x2e07980210036 0x1ee19d860707c1 0x20e373829710a1 0x16d41be85a10bf2))) (q (q (w 0x2c405e80bf007e 0x19141ee83e10152 0x35440587df0fce 0x23c433e867b0d0a) (w 0x3c1f6853b0a7a 0x3cc010801b0002 0x16140f5400b8016 0xf74043c0b70da6)) (q (w 0xfb429e867d1016 0x17e2044c00b0002 0x2fc01f837d0b42 0xf741f080b70162) (w 0x202c3ef87e70c8a 0x23c433e867b0d0a 0x3c1f6853d004e 0x1732013c01b0002))))) (q (q (q (q (w 0x400580270112 0x111c00c83ae8017 0x9e2b287608033 0x11f2044c65711c5) (w 0x123433240999092 0x23b408b80590c2a 0x3cc1be8681012e 0x107c11280dd01aa)) (q (w 0x124044845f0832 0xc8c190833b0812 0xf54186853b069e 0x19f440580550016) (w 0x1f7c1f0803f066e 0x23c41f6853d0cf6 0x543cb40498036 0x1d9c2c187c28113))) (q (q (w 0x1e7a044c08908fa 0x172a04bc7610b06 0x404392880705ea 0x5741c486fb013b) (w 0x1a944a080c90186 0xf441e483cb0b6a 0x134c229837102a2 0xc6c3b186df0756)) (q (w 0x18f2055c06f066e 0x160c01686f30186 0xeec22981510b6a 0x134c0f8880706e2) (w 0x2d603f806f04ae 0x2ac05a84190b29 0x14ec044833f012e 0xe4c186831b07da)))) (q (q (q (w 0x223c2cd4089866e 0xa5c06a83ed0112 0x1f7c32283e10092 0x19f433d86851016) (w 0x41f6853d11e2 0x2e02a800b0036 0xa5c2f3829d09c5 0x1392005c0010016)) (q (w 0x504209404987da 0xc4404085f10a32 0x2c41eb831d04be 0xf8401f81970fce) (w 0x1561f683db0fbe 0x1b940c482970031 0xf8401f82f700aa 0x19ec06a87df071a))) (q (q (w 0x6c007853d11e2 0x2f4054829d0042 0x2c1f6804907b6 0x20c2da40198002) (w 0xbc406a80a9017a 0x429d88f110aa 0x66005801b0032 0x5741d2838f0789)) (q (w 0x21c363844f0896 0x65c17b861d00aa 0x19141eb83e1007e 0x19ec342880b0fbe) (w 0x14f447888550cfa 0xa74010801b001e 0x641f680010016 0x2e0c4800c8003))))))) (q (q (q (q (q (q (w 0x602380010005 0x156c3de82db01ed 0x19ec32a87e70e3a 0x136c26c84dd0a7a) (w 0x1cec1f68263001b 0x1da2007c0470002 0x1b343e585850546 0x11043d3870908f6)) (q (w 0x19ec3f385590866 0x136426e83ed0a7a 0x3c3cc80470e76 0x1ef2007c0010ea6) (w 0x13640dd81c70902 0xc84233401989b6 0x1c743de848d0f66 0x1cec26d84d909ae))) (q (q (w 0x1f2a00dc0470002 0x3e000800f00ee 0x35432a80190519 0xfb429e88f10cf6) (w 0x12602380010e76 0x124c3e7800d0f31 0x1bb43d381890ad6 0x10d4350870880ab)) (q (w 0x1b3437680550aea 0x14ec05480b7017a 0x974023873b0f96 0x19f426d84dd0a36) (w 0x41f6800f0a7a 0x190c21340558852 0x1364006871d0036 0x6412e87df0c9e)))) (q (q (q (w 0x136c26e867d0a36 0xfb429e867b0caa 0x3600080470e76 0x1c2429b82fd0511) (w 0x6e21984350f9e 0x1e9c2b2829d0d99 0x1541ee831b0036 0x11c39d86550032)) (q (w 0x136c26e851b04ba 0x14f433e880b0cf6 0x343cc83ed001e 0x14dc3e7400d8002) (w 0x136400685590092 0x146c12e867b0fce 0x13741f6853d0cfa 0x1c62000c00109b6))) (q (q (w 0x1a6c4b4400d84c6 0x14cc13d88af0582 0x3b43c4400f84c6 0x1a6c147401981de) (w 0xb0414081a71052 0x1e140078019123a 0x18ec40289288037 0x1354200853e808f)) (q (w 0x1bc405986d08093 0x1de45b875680ab 0x6e00081790036 0x20637c884d0e1d) (w 0x20400d80d70e99 0x6448f85d48037 0x2a413d87d300aa 0x2cc008408384c6))))) (q (q (q (q (w 0x233c49c80f501da 0x1a6c0d6816b0106 0x2a413188af04fa 0x21e3f787568107) (w 0x20c386857d0e1d 0x35c3814083810e 0x110400d80830e9a 0x10a405480010866)) (q (w 0x6fc16088d88037 0x1f5429b82d10512 0x15c43eb408384c6 0x1d62043c84d0106) (w 0x2263ab875b0ace 0x1eba043c001010e 0x6fc14482fb029e 0x14cc007827b0582))) (q (q (w 0xdc204bc2630106 0x25c04440ab8636 0x22a043c001010e 0x14dc14481e70426) (w 0x98c3c086a8812f 0x1f5403587d28163 0x192a05ac0a90002 0x118c2b8852f014a)) (q (w 0x24e415381c70556 0x494463800d05b2 0x98c457827b0a66 0x2d42be887b035a) (w 0x1c3205ac3010152 0x1eac02a85ff086a 0x2cc36a40bf8faa 0x2a42ed88670dea)))) (q (q (q (w 0x21ec0d6856f0183 0x405a80bf0a66 0x22421483010152 0x4054801b010e) (w 0x21e42687d28037 0x1aa2044c0010152 0x115c08a40b59056 0xc8403d8053021e)) (q (w 0x180c3e0838d0f3a 0x49400087b7016a 0x168417085f0817f 0xfc05687e7098a) (w 0x217c320863f1026 0x1eac0a88611083e 0x180c3e080bf0b6a 0x2cc05d80af016a))) (q (q (w 0x1edc04486f100aa 0x49400d80010f0e 0xffc3d640898152 0x21e441a80490da6) (w 0x1ee428b846b07aa 0xa2416d855d0102 0x213400782c1037e 0x98c13d8533024a)) (q (w 0x2fe054887b033e 0x3ac072857d0c79 0x1ee443c846a81af 0x1b5a06dc5170af6) (w 0x2cc153801101da 0x23342ae813105b6 0x49402480d701b6 0x2fc43d81ad033e)))))) (q (q (q (q (q (w 0x1f7c31f86330d2e 0x3541f1862d0c9e 0x2a429985550bb6 0x18443d640d78602) (w 0x2cc36340db8de6 0x15ec06d40e18dce 0x18fc34b80bf01ae 0x18b43ef86330c9e)) (q (w 0x14cc2ed80d507c6 0x6c18080a90112 0x6e00080770aaa 0x6fc14482fb0fad) (w 0x20c299827b0582 0x2261318001109a 0x1f5402a86a908b5 0x2a413188af0f0a))) (q (q (w 0x14bc0528316817f 0xa240e380d788c6 0x153422d808b054e 0x21ec45781ad0182) (w 0x49404480bf0a66 0xc04054800104c6 0x3060008076817f 0x3200dc01b017e)) (q (w 0x15f420281df0b16 0x18da05fc87b0a66 0x1a6c07682890cd6 0x1ada06dc26301de) (w 0x1f4a07ac6d70166 0x2a43b680f7929a 0x2134164876e81f7 0x18f2088c26304f6)))) (q (q (q (w 0x1a2407580e5129a 0x22bc0fc85da8227 0x6b4089411784c6 0x252c36f411390f6) (w 0x45c08980570166 0x3ec299827b0222 0x1dc2aa80a904c6 0x1aa40df83c080af)) (q (w 0x1db402a892511f2 0x98c05487d50106 0xb240a1877080ef 0x1a2435f40fb8256) (w 0x1dc436f845b0166 0x4863b988de823f 0x22bc0d680fb023e 0x1dc299887b04f6))) (q (q (w 0x1d1203bc0a904c6 0x1dc3ab875b0ae6 0x6e000801b00ae 0xf3a02bc001010d) (w 0x1de17c869b0582 0x23d2043c001122d 0xeec07c83dd06b2 0x18b436085bf1016)) (q (w 0x10402683250c6a 0x3ee0b7843301aa 0x1edc0cf864f08d1 0x19444f84e70c5a) (w 0x36416a803b064a 0x1c340fb87d3082e 0xa1c3e080770346 0x10cc0b780fb0c06))))) (q (q (q (q (w 0x71404387ab081a 0x31c06786d10f12 0xc0400d80570196 0x82202bc5550002) (w 0x98c1c6879d0ca6 0x180c3e081250f6e 0x169207dc001016a 0x60208fc611083e)) (q (w 0x643e9827b115e 0xe52094c78504c6 0x157c098c3b30a2e 0xc140a488cd05c6) (w 0x17ec2e4864f0d2e 0x18cc159819f043a 0x175420d86350c5a 0x2374192827b04fa))) (q (q (w 0x110417080d90fa6 0x1b440b081290e1a 0x98c09287b701f6 0x1bc408f87ab0f0e) (w 0x9dc0a640fb8002 0x211c21d879c8253 0x1edc0cf845d0412 0x1f4c0948065113e)) (q (w 0x1f0402c8101038a 0x33406286030f12 0x408f87ab016a 0x6fc096807c8253) (w 0x6445685d50586 0x1f600087d304c6 0x1a6c2d5884f0269 0x227c06881a70142)))) (q (q (q (w 0x98c03e818b115a 0x437887d30252 0xecc01a822280fb 0xf742af8017023a) (w 0x1a5c07c81450292 0x18cc2df85c91016 0x108420d86350c5a 0xb8406c88dd064a)) (q (w 0x58403e870d0882 0x1bc407d81290da2 0x43c3801b00ae 0xb040d38278806b) (w 0x71414482fb0116 0x20c06380cf0f12 0xd43ea853704c6 0x405a40578002))) (q (q (w 0x20e45783b880fb 0x1e2203ec26300fa 0x33406286a90c72 0x1f6131800100fa) (w 0x14bc035841512d5 0x14dc13184630fa6 0x1f4a035c001024a 0xccc17d80b58baa)) (q (w 0x4131806b038e 0x153446c82630106 0x405a406b8602 0xa240df88ad0107) (w 0x27c06888d705fa 0x9e205ac53704c6 0xee411781a70106 0x15c03e806b016a))))))))) (q (q (q (q (q (q (q (q (w 0x401a87d50a6e 0x218c117403584c6 0x25bc43d82c1035a 0x14cc13180cb12e2) (w 0x157c208813080af 0x5140a488cd05c6 0x17243278697060a 0x18d431686330bf6)) (q (w 0x20446e832502ae 0x1b4c3dc878b11d6 0x8740df828905b6 0x3c0cf82b30582) (w 0x494426887b04f6 0x155402b853304c6 0x8b424280f0801f 0xb040df828900ee))) (q (q (w 0x31c13b853304c6 0x14bc0df817680d7 0xc6431e83170512 0x1c3a03ec0ef0d36) (w 0x21403a40818af6 0xdec03f85ad0d82 0x8a41d9830d0726 0x5241ee855f0822)) (q (w 0x202c34b80f9028a 0x18b431985bf0b92 0x55c46e83250c6a 0x223404080758882) (w 0x3c401982a705b6 0x1ac44f81a700fa 0x35400780c7019e 0x4ac29982630036)))) (q (q (q (w 0x2282007c03500ae 0x33c17f852d0632 0x71408b8077018e 0x3c49c822f051a) (w 0x14cc18082630aaa 0x6fc44b400f806a 0xc6418b82890a5e 0x1de077869b0c96)) (q (w 0x13541b8851303dd 0x82442387a10636 0x1424425407f88ba 0x1f1425f81ef0107) (w 0x10404587bb00fe 0x3c415381c5009e 0x1940cf81a700ee 0x14cc131806b113e))) (q (q (w 0x116a03bc0cf018e 0xb04325889f034e 0x1dc117828d038a 0x3c04480c7019e) (w 0x14cc131801b00ae 0x664337400f806a 0x3ac05f86ff0022 0x21ec0d680e901ca)) (q (w 0x2334437832480af 0x14bc2a080810882 0x98c092853308c6 0xd141b4834880ef) (w 0x14fc0f7884b0afa 0x29403b807f897e 0x1de06a853301e2 0x4741d9830d0445))))) (q (q (q (q (w 0x5241ee855f002e 0x202c34b80f9028a 0x18b431985bf0b92 0xc94210841b0c6a) (w 0x11040ab807511ba 0x8cc03b80330102 0xaa42ea85cb111a 0xb6c141869b118e)) (q (w 0x9ec06a85330602 0x15c43d8263115e 0x5e00d8035001e 0x6fc0e3882701ad) (w 0x5c15382890067 0x49443d827b035a 0x5e01a853304c6 0x47c10f857d0011))) (q (q (w 0x441c4837f0706 0x27c07580cd0013 0xa0c399869a8023 0x47c2c387ac80af) (w 0x6fc2ea80758de6 0x234c46b80570512 0x5c04f801101a2 0xd429982630036)) (q (w 0x3140044011801e 0x16ac2974009819a 0x3440d384630146 0x1754469889f00ca) (w 0x71408b800900ea 0x44301822f051a 0x14cc131801b0aaa 0x14ba004c00f006a)))) (q (q (q (w 0x3ac2a68319062e 0x46131886701ca 0x98c231854f0a5d 0x8cc052807f0a66) (w 0x22c2ea85cb0c96 0x494144800d0552 0x4413188af04f6 0xcc299887b035a)) (q (w 0x98c13d81250a66 0x1e82006c87b035a 0x12fc26a87c50412 0x22c2e587bb03de) (w 0xa9c0e280410552 0x9ec457819f001a 0x36131812510f6 0x33407e80970c95))) (q (q (w 0x4613b809f04c6 0x44068805701e1 0x69c0454011813e 0x44469889f0c96) (w 0x27c29982630512 0x17542b787d68023 0xc040068011037e 0xd400780090036)) (q (w 0xc5c390863c8023 0x44469864b0632 0x24006809f04c6 0x6c1808035001e) (w 0x1407580d08023 0x340088017813e 0x3c01a83010036 0x175446340118012)))))) (q (q (q (q (q (w 0xdac205403384f6 0x15c423a853f03e2 0x36402340758996 0x1f0c3dc870f0f3e) (w 0x158c29740778da6 0x28c3eb807508c6 0x1d62998263018a 0x1da03fc4550519)) (q (w 0x132c26a87d705fa 0x1fc066802303e2 0x7fc109821b00ea 0x180c13b82a90baa) (w 0x8bc14680330376 0x98c18089390a66 0x7fc37e864a8047 0x1940d384630772))) (q (q (w 0xcc01188d3113e 0x24e4117828d038a 0x3c00480110c06 0x98c18080350a66) (w 0xc84432879c8013 0xc94316880b07ba 0x10447c87d50882 0x3dc0638789038a)) (q (w 0x1aa400c86d10e1a 0x1edc3ec826301aa 0x3e00082c900ca 0x23a008c2630cb9) (w 0xa1c2888019834e 0x31c3c481c5051a 0xb243ec800f0022 0x3e13180010eda)))) (q (q (q (w 0x23c153807d01e1 0x69c2998263105a 0x31c065806b113e 0x6431b4011819e) (w 0xa3416081c5113e 0x33c0088939045e 0x3c2998111018e 0x3e00482630036)) (q (w 0x1e2406682310fa5 0x1db407b809f002e 0x23c42740118002 0x1e2200cc2c711be) (w 0x7fc0e282b10142 0x23c28e884f050e 0x22b444f81a703f2 0x1db407b80110032))) (q (q (w 0x238a008c2630002 0x18b43b1880b0092 0x110446e8325083e 0x44c06d86bf0df6) (w 0x3413d88af035a 0x14cc131812510f6 0x2392006c6df01aa 0x234c02b8289037e)) (q (w 0x27c00b80f101a2 0x14cc131800d0e36 0x23c4b4400d8022 0x98c13d88af11be) (w 0x98c09040198a66 0x234c2bf863c8047 0x6404f80170046 0x360088533001a))))) (q (q (q (q (w 0x118c05188a103fd 0x227c0328637034e 0x180c01988e511a6 0xa340e2822f1272) (w 0x5e13180110a66 0x5c01183cf03f1 0x3c0088533001a 0x30400d82630012)) (q (w 0x3623681ee8013 0xedc0ff8251003a 0x1f8c371853f046e 0x9a42958287097e) (w 0xd6a007c533051a 0x21c3d54011880e 0x15f40d040178002 0x14cc29f84d50f26))) (q (q (w 0xfac1f483e7002e 0x27c14340098012 0x7a40f6822d0e26 0x4940e984cd0db6) (w 0x1942ea81bf035e 0x5e3e987b70f3a 0x17d200cc1ab09e1 0x39c3c4401b80da)) (q (w 0x14c1ae403381c6 0x10d40af885e806b 0x9340e081ee8083 0x15e02c87888093) (w 0x11c2035c0ad0c81 0x7fa03ac4ed098e 0xe74198407789e2 0x13041a386f680fb)))) (q (q (q (w 0x75c482807680ff 0x7b40f8822b0baa 0x6bc03784cd00ef 0x18c02c863c8103) (w 0x11cc1cf8470810b 0x226313846a810f 0x107c308880d0c8d 0x1de0d78076812f)) (q (w 0x1c7a050c1bb03d9 0xc9c04440b5900a 0x11c4017839e8113 0x69c0ff40bf88e6) (w 0x30613d828104ca 0x72441e83470105 0x33c063863c8107 0x11c0cf80a081af))) (q (q (w 0x1a5c2b040478cf2 0xf8431886330cb6 0x28619f843d09ea 0xc6206dc22f0ba9) (w 0x1dc03a806300b2 0x1660d78731098e 0x1f0423084b7017d 0x1d203bc79d0676)) (q (w 0xd402340e388c2 0x182c19d87b910f2 0xd63cf863b0c62 0x1e22078c11b0289) (w 0x9441358807004a 0x71c0748165085e 0xedc096800c81ef 0x10bc00a82690fc6))))))) (q (q (q (q (q (q (w 0x43e9400d838e 0x39e07385ee81f3 0xdcc1bb83b50699 0x3e0e3800e81f7) (w 0x3e207ec2950da5 0x143c23a41118b0e 0x19c0d8832f03e2 0xcbc23a4113898e)) (q (w 0xef208dc4cd0362 0x17b431e411d8d36 0xcbc02180fa8243 0x133435480eb0362) (w 0x2c378412980de 0x16ea005c0a9017a 0x5242af83a70452 0xad420e84190d82))) (q (q (w 0xb842e48697056e 0x18cc00f804102be 0x3a41f1870f0c6a 0x4ae219878b01aa) (w 0x18b401b82f711fd 0xc841f8803500f6 0x1e7a01ac7b9069e 0x1c3c0ba80350022)) (q (w 0xd621980f3003e 0xc5201bc0b507e1 0x20d43cf40b5809e 0xadc15a8777006e) (w 0x107420c86f3006a 0x14cc3dc878b083e 0x2f408f40358866 0x2a414c86f68263)))) (q (q (q (w 0x1e7c203806f022a 0x3c3e1803504ce 0x1f5c26884330256 0x1ee408887ad0012) (w 0xd607c856f01f2 0x4d619087fd07e1 0x1b4c09dc2950011 0x5d40934035806a)) (q (w 0x4ae09588aa8283 0xc6c0f8805300f5 0x50e12884ef0356 0xb8c2d982b70eed) (w 0x215c2af815f003e 0xef408e82db0e1e 0x18cc31f86970286 0x1f5c219887d0fbe))) (q (q (w 0xcec3c587ad0996 0x50e264879f0ade 0x4ac0a1800f0f85 0x4443d680350012) (w 0x3bc31e403581f2 0xd407e40ed81da 0xfa43d640358012 0x1b7a01ac111006a)) (q (w 0xd43b740ef8186 0x112a01ac0f90b12 0x3ac30b40f983b6 0xa543b740fd81ca) (w 0xd0419f82228223 0x50e2c087aa8257 0x1ea0a2c001006a 0x10cc19081350d3e))))) (q (q (q (q (w 0x4d425e87c0826b 0x1f520a3c0e90002 0x1e740a3814b8ad2 0x51e22384090002) (w 0x1f0422e825307e1 0x43ce83210012 0x51c3868435097a 0x51e0008145006a)) (q (w 0x3a409a80f70f81 0x354023414d8002 0xc8403d813500a6 0xf0c35840478866) (w 0x57c10286c1030a 0x343b680d501ca 0x1f04029c79d0b06 0x1c341b286f1008e))) (q (q (w 0x43ce8433029a 0x51c0a584470812 0x1b4401a8009028a 0x260437840478002) (w 0xcc49785ed0c5a 0xf0c3fc403381aa 0x1f0404883f102e2 0x131c3b680f70262)) (q (w 0x1eac21980e90b06 0x1ee00086d10b02 0x107434b8777070d 0xfc44098633082e) (w 0x131c02987c10676 0xadc15a87fb09da 0x57c00f82e10566 0x1bc4204879d0f0e)))) (q (q (q (w 0x14e3d5843306ca 0x14c048c5830ed9 0x1604204807b0e1a 0x52c00086d10f3a) (w 0x2402387b70002 0xd2023c001006a 0x2743c4407b8b02 0x5d42da81270186)) (q (w 0x8a43bd409d81d2 0x1a5c0a4855f0752 0xe4431a86330b92 0x10cc360804107c6) (w 0x3de170815f0ff6 0x1e2408088430e49 0x16d409381358186 0x1f8419a4127813a))) (q (q (w 0x144c09683710246 0x1bc39281f10f12 0x1074044412389a6 0xa1c0dd83cd0eee) (w 0x15540cf81b903ee 0x1dda044c45d08ca 0xcdc1e68813083a 0x2240f681230376)) (q (w 0x119403780010f0e 0x11743fd84d30866 0xdec035844e8113 0x22400985a10e2e) (w 0x743e080a10212 0xb840af87fb0866 0x37406f82b50566 0xadc07b80d5024e)))))) (q (q (q (q (q (w 0x1e1c04e870d003e 0x1eac09886f109a6 0x1554232807b0602 0x4e000800904de) (w 0x4c08a80c90269 0x7c15b80f701aa 0x1e1c137809d0e1a 0x4c4378846500de)) (q (w 0x134c00080090f56 0x24403d85550602 0x4a2009c001006a 0xc6c3ff401d8806) (w 0xdd41bb8441066e 0x11240f084590e1a 0x1bc201801d0016 0x44c354400b899a))) (q (q (w 0x2aa035c001003b 0x105c21283d70d16 0xec292801880f7 0x202c03d40898aa6) (w 0x113c3fa83370c82 0x7c1598089082e 0x1bc04e870d02be 0x1bc42768433099a)) (q (w 0x1db403dc7ab0262 0x201a005c7b70016 0x2a050c101060e 0x4c3db806b0b06) (w 0x52c00080350012 0x1b440238001006a 0xd4048813b0002 0x543e0400b8002)))) (q (q (q (w 0x1f7c1f083370676 0x4e19083dd0c3e 0xf7430f87df0c55 0x3da00ac79d0876) (w 0x1c34023c01f056e 0x4c4378878702ea 0x9c400f406b8faa 0x4c437881750e1a)) (q (w 0x35405485b50faa 0x2c2bd80348123 0x2ae04f828c806b 0x1bc207bc68f0abd) (w 0x6d42394109883e 0xa6c0014113865e 0x48e21a8364822b 0x38a093c4ff091d))) (q (q (w 0x190422540e3835e 0xe1420f880b06aa 0x4e2094c433111e 0x57436f885f082e) (w 0x354156876306ca 0x10bc19980270882 0xa401680310df6 0x1a940dc816504d2)) (q (w 0x7bc2fa8251025a 0x12643b381c70086 0x1d14000849708ca 0x1c2013c76100de) (w 0x167c16b824d037e 0x7fc2f0812680e3 0xd9c18541278a6a 0x1784280848e826b))))) (q (q (q (q (w 0x15242a5894103fe 0x20435f413b8a3a 0x9c35f40818e5a 0x4253872d094a) (w 0xd9437d40278eda 0x167c10a86df02ca 0x1bc44a830b0086 0x10cc14e86bf004e)) (q (w 0x254c3b0876704c2 0x129c25284990e5a 0x15ec3b68001092e 0x1db2013c5830e8a) (w 0x160c3a2857b0536 0x1e4401f80f8828b 0x202c3ef864110fa 0x3e621983d70c3e))) (q (q (w 0x93428a8361063d 0x1b7c2cf82c509fa 0x3e420b841f0aa6 0xc6c19685e30276) (w 0x12b400c846f0cbe 0x424b847708c2 0x13b4130857b0eda 0x1d8439689530eca)) (q (w 0x6403940f98b06 0x9b402d40738a4a 0x40437d81ff0626 0x157c16d813f109e) (w 0x21f43c8844f08f2 0x202c3ef87e70c82 0x418d83d70c3e 0x29a02dc6890866)))) (q (q (q (w 0x1bec156836501de 0x71434d81ff0c6e 0x14a4146828b037e 0x16c237851f0a56) (w 0x1a242198001092e 0x16c0d5885c80b7 0x1a240398553082e 0x1db4000849700de)) (q (w 0x254c13087450af6 0x1d9427687610236 0x51407c87670e5a 0xe8202dc583004e) (w 0xf4404a83710432 0x5440b386a504b2 0x107c1c2893f066e 0x16c03886df017a))) (q (q (w 0x46c14e86bf00de 0x1db400084970ec2 0x1d9427687450af6 0x254c1308433004e) (w 0x16e2c181450e5a 0x13ec27e824d0a29 0x6c4198839d0736 0x118400c807508de)) (q (w 0x127c09487670dbe 0x514396805b069e 0x125c13084ed12a6 0x1d142bd876d0002) (w 0x662c180270eca 0xa3406281cf0c6d 0x14e4131868904f6 0xa9435f868901b6)))))))) (q (q (q (w 0x1d9c23081130a72 0x129c25087610eca 0x1db400084970956 0x9e00c857b0b06) (w 0x33406280830c6d 0x1afc037830b0182 0x17403f405b8e5a 0x180c456809f0c6e)) (q (w 0x3cc206826311b2 0x1d9c396849700b6 0x1db400087650932 0xc7c09a851480b7) (w 0x154416984fd049a 0x1d9c02d85d50586 0x424b87650932 0x1cb400c857b0eda))) (q (q (w 0x160c3b08581004e 0x2a4458898880b7 0x227c09282d503fa 0x1d8402d81af0102) (w 0x160c013872d0032 0x16e4a982610866 0x127c3b280e30ecd 0x1db4000805b094a)) (q (w 0x9c39680190af6 0x14e401c40198b06 0xe61498018804f 0x14942a5824303fd) (w 0xb7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,1376296),(4,92915846938676),(5,1116985623434821720),(6,1044962120566120598),(7,136904701190294),(8,9187383865151929393302),(9,5030456050778038632713363883892756),(10,5030594705806053809150898916098068),(11,9150400305009278091336),(12,16979263552),(13,110512261349521),(14,74961850330209211909333112),(15,4685909879624235917343),(16,548888),(17,1107991623890280617),(18,1044931881915957381),(19,1071984270166507670),(25,22655684089167904363208482657389413295311049793589),(26,92915846938712),(27,33249297426095927357849673),(28,139094126927913),(29,626468994619173845951755559062),(30,130857387729065),(32,3579082729848245051414),(33,1044962118485704840),(35,2576128492271788694344622986747926),(36,1044931332159897735),(39,135253286338695),(40,1843264),(41,23112760244435390731727317732995637707316184653855),(42,1116978479696379925),(43,74959636504734939191738488),(44,1139536611954204825),(45,9335183040059004477612),(47,136904768561305),(48,8560081976655388745861),(50,125906699329705),(53,345768094125389603382474618869220177780758),(56,76471531770626009707118724),(57,9335183032362221248662),(58,1139536614974103716),(59,614087477868180381861017485383),(60,8781442908838572581009),(61,23112760244435390752009727337495889901445196554293),(62,121509458256004),(66,1135000025098764425),(67,8560320698774136848516),(68,5132034007548562454077941526798486),(69,17114325164),(70,11274821685),(71,12953575596),(72,2832532237543186697977376836824664797561937941),(73,227055459966998),(75,38387121451964912892387357),(76,1040442026183803012),(77,144294679032498808326202026140991415001134),(78,614088385447988805622715064440),(80,1044941227764686983),(85,1107983376009306259),(86,15385052988466640126029),(88,74960079298654151489257592),(90,1107994921686679684),(92,1135017066924613713),(95,8560320698774136848533),(96,846776247426293908),(107,1135006622436991110),(112,1008892088639291413),(115,1134994527540666500),(118,138549136646276),(120,86443915016481287933517846),(122,711654513232298005),(123,1535797299304448062),(125,70126184012810432111771782),(126,900804048248143944),(128,104464947290247),(131,1026920230775717916),(132,1116978477548707933),(134,1878056576125435977),(136,138551350435865),(137,8560320698774204096645),(138,11275280437),(139,1144049557430255764),(140,972865490711109768),(141,1062975419631083653),(142,1121490876557942934),(143,4685909892268954984468),(144,623987068029811007700732100742),(145,436897545923584029),(146,125906229469332),(147,77077581330138582339649705),(149,262474421489111940856354586628),(150,12483698857),(151,1008890439305035872),(152,4685909892268955181085),(160,6235715655576512020613),(161,139104864895072),(165,139104864944248),(173,12987079838376689074256),(178,94569141362841),(185,1134991228871524484),(206,106114617516182),(209,572010485164277780),(225,1108012515215138985),(234,3800484193328966434857),(241,1648378493358686271),(242,135252682383526),(250,1769972931565568044),(251,1144019871287582878),(255,12483674284),(257,436899197539844116),(261,4021795574921199894565),(272,1148517422124417159),(279,135252078354582),(281,135255970693295),(285,123625209237920110642372614),(287,14905446628855839596585),(289,1108013067185963183),(313,1062977070912282788),(322,1071984270167023791),(323,12752044182),(336,11275280449),(339,136901949825159),(350,9335097462319832539309),(351,106115557081245),(352,103915996954781),(369,1720444882952609823),(371,6678405983748827086872),(372,1143997876692525121),(389,127005338443912),(393,108311694327940),(394,109411205955716),(396,124804368744580),(402,188022796787734),(409,127006345150630),(421,126457260597382),(434,3579091737046694486045),(445,15053020595190753755202),(446,19948382936384840604368900),(454,8301940149613401129108),(459,1589827299820945481),(464,887303695062114436),(476,140199276650646),(504,1540287703919870025),(535,127005539770518),(536,1139536612960837796),(546,9297974257601169514644),(554,1135000026038288516),(557,140199880654998),(574,1040442028130115734),(579,16913473600),(581,1121531562716373145),(582,127008962560169),(585,8301940149613870915732),(586,8560104494653659881605),(612,136904567234713),(629,9297825615170408710168),(645,98966248038465),(657,113263121064087),(664,140203236540585),(700,127004935635091),(713,138551418675230),(716,572010485164589076),(718,1823994134176776196),(719,139100905914525),(723,3547445),(727,1843368),(728,138550545940501),(730,74961665718648338935627924),(736,9076843046387410583687),(740,3547423),(741,105015844151461),(746,139100905971886),(749,9372053980518049562772),(750,140199679328406),(757,123315119627687931564097602),(758,7969754636151019479173),(765,3547457),(767,140199880548505),(769,127005741097110),(776,1585336894332870685),(777,9371761233896007721086),(778,1026900988382969956),(779,900800198816596040),(780,262470492148165809933201719312),(784,1531277205525733396),(793,3514711),(798,138548264091780),(807,3416421),(818,1035908187637710950),(825,810732055700734004),(826,1148512474322165913),(831,12987052816779059101728),(840,108312164229252),(845,12819202207),(864,4685909892269961642006),(865,1044962122311188646),(880,1031423832416788613),(881,1044962122311188649),(891,70126110225834137407889544),(905,74960817064825511073480744),(914,1044928033289609351),(920,1031423831812808851),(955,314470321470415540720478142508),(958,70125667436395982534803588),(959,13134550210374361751588),(961,1044931881915711623),(962,99517144924293),(964,1116972980930379896),(1004,846776247090651269),(1005,108313439240333),(1007,3383639),(1010,1135006622168555654),(1011,3383679),(1016,7969898751339095335045),(1018,4685909894469522079776),(1027,1044931881915850887),(1028,140199679221910),(1029,3416405),(1032,103668968123693699798007840),(1033,3579091739248066871328),(1040,8412724170455587283040),(1045,99517144965253),(1047,16712007896),(1052,8412616116501197168692),(1061,1071984270166769830),(1062,139100368904340),(1069,188025011970118),(1070,1044930232648499336),(1071,3579091739248066560022),(1072,3579091737048506433558),(1078,3449175),(1085,12148048020),(1086,1540300898059354182),(1090,103366241001619),(1091,139100368904339),(1095,1531277205525930013),(1103,12617949348),(1109,2039934),(1111,99517749108884),(1114,1531277205526126660),(1118,12987052816779058610205),(1121,9187383865151929393300),(1127,1121500772766572697),(1132,12617949332),(1133,1531279404549349396),(1147,4686022482259639263254),(1150,1040435979675148435),(1155,8560302678878136598664),(1158,1031423832416747653),(1160,127006345175190),(1183,3579091739248066560020),(1188,13134568226422474448964),(1208,139100368904345),(1212,1927610466885681214)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x15ec3ab80390e7d 0x1fe25882728073 0x1b82015c02b0741 0x14e4121408184c6) (w 0x86010837c8107 0x47a053c15f0d81 0xc3c09540c587d2 0x3625e800c819b)) (q (w 0x80a06dc32103a9 0x31437540e387d2 0xa5400c40ef8f4a 0xf6c18180f681f3) (w 0xb7c4bc40f7927e 0x10cc42d81f50c66 0x1f5419b866109e6 0x14c437184af091e))) (q (q (w 0x74c3e38477038e 0xfbc07c411f892e 0x3e62bd87570da2 0x1e240cf806310b9) (w 0x40412e826b04ea 0xbf433a88090b4e 0x223c15c87d50c52 0x1eac04e86f10262)) (q (w 0x6400584970eae 0x3a401c857b0f8e 0x9a080c58101f2 0x71c23e811f0912) (w 0x9e3ce84970a72 0xf7443e83290199 0x1a4c34a880b10da 0x9c3e087770abe)))) (q (q (q (w 0x11c06a80dd0026 0xb843e3800b0f0e 0x7c15a82b701c6 0x11040af893f083a) (w 0x643ab87ab0faa 0xe42bd81010e1a 0x187c06a8092803f 0x54009c8db0026)) (q (w 0x110401c80f9003e 0x15ec080870d0faa 0x14c00e807a802b 0x543db803901f2) (w 0x64080870d0faa 0x148a00ac57b0eae 0xf4246800d076e 0x15a42c08014801b))) (q (q (w 0x7614f86d0802b 0x1bc200fc0190af6 0x1f5400a8971018a 0x7ba013c0190af6) (w 0x714026803b0a1e 0x1c4c3c481a70dee 0x21343ec8885113e 0x24fc378841705aa)) (q (w 0xd3c00b8465018a 0x2c24b80150866 0x15ec3e380190e7e 0xb5408487f4802f) (w 0x6bc092806500ee 0x10cc3ce80130f6e 0x9c368816f0faa 0x5c00a80190af6))))) (q (q (q (q (w 0x103400f816f0e7e 0x643d580270da2 0x4e2c0857b0faa 0x221406080490f11) (w 0x4a00ac2d50fb2 0xfa40a140138ad2 0x1cfa009c57b0026 0x5e1f48019003a)) (q (w 0xc1200ec3e90071 0x167417082e3047e 0x17ec3f3803f0042 0x192431f87f510be) (w 0x18440b4841f0566 0x1bc413d80bb015e 0x4c054897104c6 0x6421987870f8e))) (q (q (w 0x5c00e80f307d2 0x15ec39f87ab0faa 0x190408687b0803b 0xfa4409844f0676) (w 0x9e2b3801c803f 0x3540204017802e 0x1bc4457841f08b6 0x17fc4b882630e1a)) (q (w 0xe400c80130152 0x5c013801d07d2 0x5c2b387aa802f 0x36447b4017803a) (w 0x5e2d78016803b 0x21f41f183410041 0x11e42af40218866 0x9e31f87f50fce)))) (q (q (q (w 0x7e0b4841f003d 0x1bac374849b0011 0x7e219801f0dda 0xe636580b30dd5) (w 0x1eac05b80910da1 0x11c04e870c8077 0x1e1c2b487d50076 0x5c00584970032)) (q (w 0x2f437887ab0f8e 0x4c3ab80b70da2 0x213402a403d8af6 0xfe2bd80130152) (w 0x175409681bf03dd 0x1bc029c8d90586 0x125c00980a9007e 0x1e743e380170016))) (q (q (w 0x30201ec03d0af6 0xcc2da40558baa 0x10cc023806b0e1a 0x1f1c05487d50076) (w 0xd3c20487ab0f0e 0x642b480b70da2 0x15ec01e80170026 0x221c3ec80568067)) (q (w 0x1bc200ac2d5002a 0x1643db8015012e 0x6400980a9007e 0x1f1c00b800b092e) (w 0xcc3ab803d0f56 0x16042bd814b0af6 0x2f405887568017 0x124c1c681890de2)))))) (q (q (q (q (q (w 0xfac36887ab0f3a 0x15ec00583ef07d2 0x2e00980a9002e 0x2c1f682a10031) (w 0xa5c2b4875a8027 0x5600583ed0032 0x5e3dd84990f89 0xa5c3a784990ea1)) (q (w 0xee41087a48067 0x2c1f682970031 0xa4416d855e807b 0x1244425852b09e6) (w 0x21f41f1833701aa 0x10cc29c87df0fce 0x3a40a08098807f 0x184436e82a30d7a))) (q (q (w 0x20e43a6803f0c7e 0x71c000849707da 0xab41994047852e 0x167c096813904d2) (w 0x8440dc802d0052 0x105c021830b03de 0x22f433f806f0dba 0xa8c0af863f0d7a)) (q (w 0x1d3437c8433007e 0x71c00084971072 0x640098015008e 0x6414b800b07da) (w 0xcc2c0800b07da 0x2c1f680190002 0x1a4404c800c8067 0x6414b82a30d7a)))) (q (q (q (w 0x4c03f81b107da 0xcc276846108de 0xfe0058001092e 0x1662021c06f10b9) (w 0x22420b80f708f2 0x125c06286dd00e2 0x1bc339874d0866 0x13b408d82a30d7a)) (q (w 0xfb400c8033002a 0xfc3a8849f0e96 0x4c01e800b0002 0x18fc3ef8020808f) (w 0x1b7430880bb015e 0x8635e813d02ea 0x9e2198027089d 0x107c2a980710db9))) (q (q (w 0x1be41708027082e 0x2a42da81510042 0x19cc0378073008e 0x125c29d82a30d7a) (w 0x1d341f68019002a 0x1d4424f874b0236 0xf40058001007e 0x1604009803309da)) (q (w 0x15a430982e8802b 0x15a400b40218c06 0x126436540178042 0x5c00040218d92) (w 0x4c00583ed0032 0xb9c4264017802a 0x39418a40278d6a 0x212c02780271056))))) (q (q (q (q (w 0x1a5c151855f09e6 0x10cc06283e30c66 0xfb400c8001092e 0xb6c30180d50016) (w 0x98c29c81c70512 0x20ac09740338026 0x5c01982a30d8e 0x180c00583ed0032)) (q (w 0x9a019c0150026 0x3d41518041083e 0x11418c80e501c2 0x14c34d80830386) (w 0x1e1442688af00aa 0x35414480330152 0x98c3018539038e 0x540098001092e))) (q (q (w 0x9e00583ed0032 0x25c407784990dd1 0x6406282a30042 0x2c000803b07da) (w 0x2cc24c81068067 0x8605480210072 0x1a407e81930b69 0x774010816500de)) (q (w 0x22bc13e8053003e 0xcc0548785109a 0xc0424b853b04c6 0x9bc00983ed0032) (w 0x9c01d8017002a 0x8ba005c00b0002 0x175401780d1013e 0x147c032812505aa)))) (q (q (q (w 0x1640d780750862 0x2e00a80130016 0x4e25284990f2d 0x4c3ca849f0f61) (w 0x2e2c0800a8027 0xccc2958269024d 0x1b8a00ac1c70116 0x15e200bc319062a)) (q (w 0x9640f7401981ca 0x860e78332803f 0x792013c1e30ab1 0x2522019c1c70a72) (w 0x125407e40398642 0x185a01dc603038e 0x1cc40d780810e4a 0xee24b803b0026))) (q (q (w 0x5a01ec2410c31 0x71c0f6872500c6 0x125c00040178032 0x1161fd8620807f) (w 0x18f2011c02300c9 0x3ac11040478016 0xae10b802a80a7 0x1d6202ac25703d1)) (q (w 0x95403040578016 0x186282855280b3 0x18e21b82e10abd 0x1dfc01c80ad0415) (w 0xc7445a40398c9e 0x9e013855c80d7 0x1c60c6825b0129 0x16d2039c5c901e1))))))) (q (q (q (q (q (q (w 0x1a400f407582fa 0x14e41a385c0803f 0x11c410d827880ef 0x12d413184610366) (w 0x1ee23081b3010e 0x73414282370521 0xaa446c407f8a72 0x20c05289108107)) (q (w 0x23f446c40838146 0x20c29782ab055e 0x20e13184610a72 0x1c0e6807b03fd) (w 0x98c05540078106 0x9fa043c539000e 0x2260d984710436 0x21c044823303fd))) (q (q (w 0x14e40418007091e 0x2432003c26308c2 0x20e0da8113017e 0x16c030807d08dd) (w 0x13403f85d509da 0x1dc0e786c3091e 0x118415e82630a72 0x13b4189846e809b)) (q (w 0x98c2308083009a 0x23c010404d800e 0x20c003807b0c7a 0x1b0a010c46104c6) (w 0x118429c81cf009e 0x134003863d04c6 0x1e13184610106 0x17742ed403f807e)))) (q (q (q (w 0x1f4a026c263115e 0x2c00384b3007e 0x7bc13485ca800f 0x5c037842f050e) (w 0x7a02dc1c70982 0xfe4035401f89a2 0x26c0f9803c80c3 0xee01d874a807b)) (q (w 0x1ae3cf849f0f85 0x125430a80eb0c05 0x12340e380191072 0x1de01d84a5092e) (w 0x2040d787250cc9 0x1dc3a880130e62 0x1de24b803b093e 0x1294365803f0d91))) (q (q (w 0xa8c28586c5093e 0x6b40278614807f 0x98c00b85390032 0x129424b88390026) (w 0x6bc39240138076 0x4c006834b0ea2 0x1dc24b803b093e 0x241a006c297007e)) (q (w 0x16c00b877d0062 0x4e201806f092e 0xc63e184990f71 0x2c2d7800d0026) (w 0x1c94023400d8002 0x15c0408731035e 0x16bc14b8497001a 0x2c15186d30002))))) (q (q (q (q (w 0x23c0d38054801b 0x142009c1c70066 0x4942d8400d801a 0x129c3a040338152) (w 0x10e4013403b8f72 0x9e2f5867106f6 0x4e24b80130061 0x5440ac85930611)) (q (w 0x1e42838024807f 0x564359870f01da 0x6fc0ce825702da 0xb84467870e808f) (w 0x343e9404f85b6 0xcc009400d8b0e 0xa9415180030ede 0x1f4c07980010b62))) (q (q (w 0xb2403280128067 0xa7400186f30eb2 0x24fc3b7841f054a 0xfa421980330546) (w 0x1f4c000800d0f5a 0x14dc01180128067 0xa74001876f0eb2 0xcc3eb82a50546)) (q (w 0xafa011c7d30002 0xa94001803f008e 0x1dbc0b686b304b6 0x8c0b186f302de) (w 0xe00687ad0fa6 0x24fc00980a90249 0x107c1b281550eb2 0x8408a87588027)))) (q (q (q (w 0x1f0c006858f092e 0x401d87410942 0x4c38740218fa6 0x1f5c219800107d2) (w 0x342c787ad0fa6 0xac1b840138042 0xd5403881f10f3e 0x1acc0ad80690776)) (q (w 0x24fc40581670c82 0x4c03a80a9008a 0x216c1f1833701aa 0x10cc000849707d2) (w 0x8412b87d30fae 0x107c00186d30b1e 0x4e00687ad0de6 0x1acc07381ad00b1))) (q (q (w 0x5540b385b50e1e 0x22f43ac80a902a2 0x202c31f888f008a 0x1bcc009862d0fbe) (w 0x10cc000849707d2 0x843d687d30fae 0xc369800d0b1e 0x71c0d880308027)) (q (w 0x18f4042802503e2 0x16d424b80a101ca 0x61c01082570002 0xc369858f0026) (w 0x18f2011c00d0fa6 0x32406180850f06 0x1f4c00084970046 0x342c7802104ae)))))) (q (q (q (q (q (w 0x4e00980030da6 0xee2010c0530fc9 0x5cc39288070422 0x3fc1dc40238c7a) (w 0x7c403580fb04a2 0x14016802f002e 0x1624b80850046 0x202437981230e1d)) (q (w 0x14072826b0186 0x1eb41f480210eb2 0x1b4c3e98001001a 0x1aa002c0130006) (w 0x5e24b80170086 0x6ac01180190061 0x5e24b80170352 0x1f0c24c829709d5))) (q (q (w 0x125c3b78017002a 0xc36987d30002 0x1600280130aaa 0x8c12b81b103e1) (w 0x540728031010a 0x1424b80170772 0xc36987d30002 0xa843b740018026)) (q (w 0x1f4c00980010aee 0x162414f876e8003 0x1ee43cf84c90da6 0x43a0849d0946) (w 0x1c04687588007 0xe00187c30f72 0x1614f848b0da5 0x1d0400184a90f3e)))) (q (q (q (w 0x121c0008533092e 0x31437940038002 0x1eb405480cb000f 0x121c0004013801a) (w 0x13d420c8038802b 0xfc401b80db0c5a 0x130c3e187b908ba 0x41f4878b0972)) (q (w 0x1eb421980030e82 0x57c0394003801a 0xf8c38781330c6a 0x3940b981030052) (w 0x13443d80d501d2 0x105c20f86f30196 0x14cc00687ad07d2 0x5e00080150602))) (q (q (w 0x35407480410e1d 0x13c00b8013009a 0x1e7c001853f0816 0x54180853307d2) (w 0x22ac219805704c6 0xe00687ad0002 0x1d0400184cf0009 0xa4c00a80010a66)) (q (w 0x482001c741002a 0x30c00340058232 0x5600687ad0152 0x1b4c00a80e5021d) (w 0x3541dd8860802b 0xb4014810f012a 0x1eb4455843307d2 0x1a412c81f1001a))))) (q (q (q (q (w 0x400184d10da6 0x1a400f801508aa 0x16243b786d30006 0x9a00ac0011156) (w 0xfc419c83530476 0x1f7c3f3806110b6 0x114c320863f1016 0x5e21983e90786)) (q (w 0x2e43e1839708a5 0xfa4008800f0f3e 0xc000800d0f5a 0x2e420385ec801f) (w 0x1c3c20f80a70de6 0x3940b980e910be 0x10cc00a800f01aa 0xfa42c488ab0ede))) (q (q (w 0xc369800d0f5a 0xd54226400f8002 0x202c3ef864110b6 0x5621983e90c3e) (w 0xd4c1ab881110b5 0x10cc1f4801507ae 0x662b78000802b 0xc1f487cb0069)) (q (w 0x5a010c00d0f5a 0x2e438780a701be 0x6140ba876f0d66 0x5420f86f3030e) (w 0xfa43c587cb0f3e 0x8402f800d0f5a 0x134400780190fae 0x3e36980030002)))) (q (q (q (w 0x5743b782550d65 0x12c38781ef02be 0x5443f8800501ce 0x164359400580de) (w 0x5a40b3802d0ede 0x46400286f301a6 0x135420388c30022 0xa002c15100de)) (q (w 0x39c08e4011838e 0x126c3dc81b10356 0x143cf80110f86 0xd4000826f0da6) (w 0x1c3c1f487cb0006 0x343d6800f02be 0x1a400f825903e2 0xc36981710d66))) (q (q (w 0x3c00687ad0002 0x42688001090e 0x162400040058006 0x160028111001f) (w 0x46082810b0099 0xefc2a2803d0609 0x29c170801d0bf6 0x1c3c31a8419083a)) (q (w 0x3b4159832510be 0x1e2c08b88d901aa 0x15bc3eb843307d2 0x1eb43b786d302de) (w 0x1b43598067069e 0x3c29980110816 0x125c417800d00ae 0x400287cb0012)))))))) (q (q (q (q (w 0x31c00340158006 0x17431e80150152 0x20bc008840b00ce 0x1f2c00484970a66) (w 0x15bc3eb800f0ede 0x4002800300ae 0x1bca003c00d0f5a 0x7140d1841f01ae)) (q (w 0x1f5c00687ad051a 0x98c29980030ade 0x2a4000800500ae 0x1f6c0ca81368023) (w 0xdc400d82c1055a 0x71402481f705fe 0x3b405a83bb054e 0x18fc06784530c7a))) (q (q (w 0x105c20f87df0de6 0x35404f885f064a 0x1f5c21983e90022 0x98c29980070ade) (w 0x3c3b7816f00ae 0x34079840b0f5a 0x1f2c0048497105e 0x1e0018001000a)) (q (w 0xb8c18283a70079 0x1a5c05382e100c6 0x1c3c20c841d0bf6 0x3b442f86350c66) (w 0x1e1406a82b3064a 0xd3c003811711b2 0x1e2c079816f0816 0x10cc007876f07d2)))) (q (w 0x343d6856f0fae 0x125c41780570a66 0x400287cb0012 0x111408b40078006) (w 0x14cc00386d30026 0x15bc3eb800f0ede 0x4002800300ae 0x16))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h28 h42 h43 h58 h59 h62 h81 h91 h120 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1076,Z2266,Z3642⟩,⟨(R Z350 u69 69),(R (R Z1340 u92 92) u122 122),(R Z2616 u59 59),Z3861⟩,⟨Z596,Z1606,Z2851,Z3969⟩,⟨Z812,(R u101 Z1892 101),(R u128 (R u120 Z3304 120) 128),Z4090⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1131 21),(R u42 Z2347 42),Z3708⟩,⟨(R u65 Z437 65),(R u28 Z1412 28),Z2656,Z3900⟩,⟨Z647,(R u42 Z1726 42),(R u121 Z2937 121),Z4003⟩,⟨Z898,(R u101 Z1938 101),Z3327,Z4113⟩⟩,⟨⟨(R u65 Z116 65),Z1190,(R u43 Z2401 43),Z3759⟩,⟨Z480,Z1532,Z2683,Z3926⟩,⟨Z736,(R u43 Z1785 43),Z3105,(R Z4032 u62 62)⟩,⟨Z968,Z2022,Z3445,Z4151⟩⟩,⟨⟨Z179,(R Z1256 u27 27),(R u121 Z2516 121),Z3794⟩,⟨(R Z533 u27 27),Z1563,(R u101 (R u85 Z2742 85) 101),Z3947⟩,⟨Z789,Z1845,(R Z3237 u59 59),Z4067⟩,⟨Z1021,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3546,Z1021⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1082 21),(R (R Z2270 u106 106) u107 107),Z3654⟩,⟨Z374,(R (R u91 Z1389 91) u92 92),Z2632,Z3866⟩,⟨Z604,(R Z1653 u92 92),(R u128 (R u120 Z2894 120) 128),Z3975⟩,⟨Z816,(R u101 Z1898 101),(R u128 (R u120 Z3308 120) 128),Z4098⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1145 21),Z2382,Z3715⟩,⟨Z459,(R u85 Z1475 85),Z2663,Z3905⟩,⟨(R Z669 u69 69),(R u42 Z1732 42),(R u121 Z2942 121),Z4015⟩,⟨Z921,(R u37 Z1962 37),Z3341,Z4136⟩⟩,⟨⟨(R u65 Z126 65),(R Z1205 u56 56),Z2437,Z3764⟩,⟨Z496,Z1538,Z2687,Z3932⟩,⟨Z749,(R Z1813 u107 107),(R u121 Z3137 121),Z4037⟩,⟨Z972,(R u120 Z2043 120),Z3467,Z4157⟩⟩,⟨⟨Z184,(R u121 (R u91 Z1274 91) 121),(R Z2563 u58 58),Z3820⟩,⟨(R u91 Z544 91),(R u91 Z1580 91),(R (R Z2774 u56 56) u62 62),Z3953⟩,⟨Z793,Z1853,(R u128 (R u120 Z3292 120) 128),Z4073⟩,⟨(R Z1037 u92 92),(R u43 (R u42 Z2224 42) 43),Z3569,(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1103 85),(R u37 Z2285 37),Z3663⟩,⟨Z402,(R u91 Z1393 91),Z2644,Z3881⟩,⟨Z613,(R u37 (R u1 Z1678 1) 37),(R u128 (R u120 Z2903 120) 128),Z3980⟩,⟨Z822,(R u37 Z1907 37),Z3317,Z4102⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1167 85),(R u43 Z2387 43),Z3721⟩,⟨(R u42 Z469 42),Z1496,(R u120 Z2674 120),Z3915⟩,⟨Z718,(R Z1760 u106 106),(R u121 Z3027 121),Z4021⟩,⟨Z925,(R u37 Z1972 37),Z3399,Z4141⟩⟩,⟨⟨Z139,(R u120 Z1221 120),(R Z2459 u64 64),Z3780⟩,⟨(R Z507 u106 106),Z1543,(R u120 Z2691 120),Z3937⟩,⟨Z777,Z1819,(R u128 Z3199 128),Z4043⟩,⟨(R Z985 u81 81),(R u120 Z2056 120),Z3505,Z4161⟩⟩,⟨⟨(R Z296 u69 69),(R u28 Z1300 28),(R Z2589 u122 122),Z3825⟩,⟨(R Z560 u107 107),(R u91 Z1586 91),Z2797,Z3958⟩,⟨Z797,Z1867,(R u128 Z3296 128),Z4078⟩,⟨(R Z1041 u92 92),(R u43 Z2228 43),Z3613,(R Z1041 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1110 85),(R u42 Z2330 42),Z3689⟩,⟨(R u1 Z408 1),(R u28 Z1408 28),Z2649,Z3886⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1704 65) 101),(R u57 Z2925 57),Z3990⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1914 37),Z3322,Z4108⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1171 85),(R u43 Z2394 43),Z3742⟩,⟨Z476,Z1512,(R u120 Z2678 120),Z3920⟩,⟨Z722,(R u43 Z1770 43),(R u121 (R u91 Z3040 91) 121),Z4027⟩,⟨(R Z934 u81 81),(R u101 Z2000 101),Z3427,(R Z4146 u62 62)⟩⟩,⟨⟨Z175,(R u120 Z1227 120),(R u128 Z2481 128),Z3787⟩,⟨(R u43 Z519 43),Z1550,(R u37 (R u21 Z2716 21) 37),Z3941⟩,⟨Z784,Z1831,(R (R Z3232 u59 59) u64 64),(R Z4048 u62 62)⟩,⟨Z1012,(R u42 (R Z2139 u41 41) 42),Z3521,Z1012⟩⟩,⟨⟨Z334,(R (R Z1336 u92 92) u122 122),Z2600,Z3854⟩,⟨Z587,(R u91 Z1596 91),(R Z2829 u56 56),Z3964⟩,⟨Z807,(R u37 Z1875 37),(R u128 Z3300 128),Z4086⟩,⟨(R u85 Z1062 85),(R u42 Z2234 42),Z3618,(R u85 Z1062 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1077 21),Z2267,Z3644⟩,⟨Z353,(R u91 Z1384 91),(R Z2618 u59 59),Z3862⟩,⟨Z598,(R u28 Z1612 28),Z2858,Z3972⟩,⟨Z813,(R u101 Z1894 101),(R u128 (R u120 Z3305 120) 128),Z4092⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1133 21),(R Z2353 u62 62),Z3710⟩,⟨(R u65 Z441 65),(R u28 Z1413 28),Z2657,Z3901⟩,⟨Z650,(R u42 Z1727 42),(R u121 Z2938 121),Z4006⟩,⟨Z901,(R u101 Z1940 101),Z3328,Z4133⟩⟩,⟨⟨(R u65 Z117 65),Z1193,Z2406,Z3760⟩,⟨Z486,Z1533,(R u120 Z2684 120),Z3927⟩,⟨Z741,Z1788,(R u57 Z3117 57),Z4033⟩,⟨Z969,Z2029,Z3449,(R Z4152 u62 62)⟩⟩,⟨⟨Z181,(R u121 (R u91 Z1265 91) 121),(R Z2537 u81 81),Z3810⟩,⟨Z539,Z1569,(R u101 (R u85 Z2745 85) 101),Z3948⟩,⟨Z790,Z1846,(R u128 Z3241 128),Z4070⟩,⟨Z1022,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3560,Z1022⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1083 21),(R (R Z2271 u106 106) u107 107),Z3656⟩,⟨Z376,(R (R u91 Z1390 91) u92 92),Z2636,Z3868⟩,⟨Z606,Z1659,(R u128 (R u120 Z2896 120) 128),Z3976⟩,⟨Z819,(R u101 Z1901 101),(R u128 Z3309 128),(R Z4099 u62 62)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1156 85),(R u43 Z2383 43),Z3716⟩,⟨(R u42 Z463 42),(R u85 Z1482 85),Z2667,Z3906⟩,⟨Z671,Z1735,(R u121 Z2943 121),Z4017⟩,⟨Z922,(R u37 Z1969 37),Z3385,Z4138⟩⟩,⟨⟨(R u65 Z128 65),Z1213,(R Z2456 u64 64),Z3774⟩,⟨Z497,Z1539,Z2688,Z3933⟩,⟨Z773,(R Z1815 u107 107),(R u121 Z3138 121),Z4038⟩,⟨(R u91 Z979 91),(R u120 Z2049 120),Z3471,(R Z4158 u62 62)⟩⟩,⟨⟨Z185,(R u121 (R u91 Z1277 91) 121),(R Z2565 u58 58),Z3821⟩,⟨(R u91 Z546 91),Z1582,(R (R Z2777 u56 56) u62 62),Z3954⟩,⟨Z794,Z1859,(R u128 Z3293 128),Z4074⟩,⟨Z1038,(R u43 (R u42 Z2225 42) 43),Z3570,Z1038⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1104 85),(R Z2299 u41 41),Z3665⟩,⟨Z404,(R u28 Z1405 28),Z2645,Z3882⟩,⟨(R Z614 u92 92),(R u101 (R u65 Z1692 65) 101),(R u128 (R u120 Z2905 120) 128),Z3981⟩,⟨Z827,(R u37 Z1910 37),Z3318,Z4105⟩⟩,⟨⟨Z88,(R u85 Z1168 85),(R u43 Z2388 43),Z3722⟩,⟨(R u42 Z472 42),Z1500,Z2675,(R Z3916 u62 62)⟩,⟨Z719,(R Z1762 u106 106),(R u121 (R u91 Z3029 91) 121),Z4022⟩,⟨Z927,(R u37 Z1974 37),Z3412,Z4142⟩⟩,⟨⟨Z141,Z1222,(R Z2460 u64 64),Z3782⟩,⟨(R Z510 u106 106),Z1544,(R u120 Z2692 120),(R Z3938 u62 62)⟩,⟨Z780,Z1821,(R Z3209 u122 122),Z4044⟩,⟨Z989,(R (R Z2112 u106 106) u107 107),Z3506,(R Z4165 u62 62)⟩⟩,⟨⟨(R Z298 u69 69),(R u28 Z1302 28),(R Z2591 u122 122),Z3830⟩,⟨Z565,Z1587,Z2806,(R Z3959 u62 62)⟩,⟨Z798,Z1868,(R u128 Z3297 128),Z4079⟩,⟨(R u21 Z1052 21),(R u43 Z2229 43),Z3614,(R u21 Z1052 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1111 85),(R u42 Z2336 42),Z3690⟩,⟨(R u1 Z411 1),(R u28 Z1409 28),Z2650,Z3895⟩,⟨Z618,Z1712,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3993⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1932 101),Z3323,Z4109⟩⟩,⟨⟨(R u1 Z100 1),Z1180,(R u43 Z2395 43),Z3752⟩,⟨(R u42 Z477 42),Z1514,(R u120 Z2679 120),Z3922⟩,⟨Z723,(R u43 Z1773 43),Z3052,Z4028⟩,⟨Z936,Z2011,Z3428,Z4147⟩⟩,⟨⟨Z176,(R u120 Z1228 120),Z2483,Z3789⟩,⟨(R u43 Z521 43),Z1553,(R u37 (R u21 Z2719 21) 37),Z3943⟩,⟨Z785,Z1839,(R (R Z3233 u59 59) u64 64),Z4049⟩,⟨Z1016,(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3524,Z1016⟩⟩,⟨⟨Z344,(R (R Z1337 u92 92) u122 122),Z2601,Z3858⟩,⟨Z592,(R u91 Z1597 91),(R u120 Z2837 120),Z3966⟩,⟨Z808,(R u37 (R Z1888 u5 5) 37),(R u128 (R u120 Z3301 120) 128),Z4087⟩,⟨(R u85 Z1068 85),(R u42 Z2235 42),Z3619,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1080 21),Z2268,Z3645⟩,⟨Z360,(R u91 Z1387 91),(R Z2619 u59 59),Z3863⟩,⟨Z600,(R Z1630 u64 64),(R u128 (R u120 Z2887 120) 128),Z3973⟩,⟨Z814,(R u101 Z1895 101),(R u128 Z3306 128),Z4094⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2365,Z3712⟩,⟨(R u65 Z447 65),(R u28 Z1414 28),Z2661,Z3903⟩,⟨Z656,Z1728,(R u121 Z2939 121),Z4011⟩,⟨Z904,(R u37 Z1959 37),Z3331,Z4134⟩⟩,⟨⟨(R u65 Z118 65),Z1194,(R Z2429 u107 107),Z3762⟩,⟨Z488,Z1536,(R u120 Z2685 120),Z3928⟩,⟨Z747,Z1797,(R u57 Z3118 57),Z4035⟩,⟨(R u91 Z970 91),(R Z2034 u56 56),Z3460,Z4153⟩⟩,⟨⟨Z182,(R u121 Z1268 121),Z2541,Z3811⟩,⟨(R u91 Z541 91),Z1573,(R u101 (R u85 Z2746 85) 101),Z3949⟩,⟨Z791,Z1848,Z3263,Z4071⟩,⟨Z1027,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3563,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1085 21),(R (R Z2272 u106 106) u107 107),Z3658⟩,⟨Z379,(R (R u91 Z1391 91) u92 92),Z2641,Z3875⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),(R u128 (R u120 Z2899 120) 128),Z3978⟩,⟨Z820,(R u101 (R Z1904 u69 69) 101),(R u128 (R u120 Z3310 120) 128),(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1157 85),Z2385,Z3718⟩,⟨Z465,(R u85 Z1487 85),(R Z2670 u56 56),Z3910⟩,⟨Z678,Z1750,(R u121 Z2944 121),Z4019⟩,⟨Z923,(R u37 Z1970 37),Z3390,(R Z4139 u62 62)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1215 120),Z2457,Z3775⟩,⟨Z499,Z1540,Z2689,Z3934⟩,⟨Z775,(R Z1817 u107 107),(R u121 Z3144 121),Z4041⟩,⟨(R u91 Z980 91),(R u120 Z2054 120),Z3495,(R Z4159 u62 62)⟩⟩,⟨⟨Z186,(R u121 Z1280 121),Z2586,Z3822⟩,⟨(R u91 Z550 91),(R u91 Z1584 91),(R u120 Z2790 120),Z3955⟩,⟨Z795,Z1865,(R u128 Z3294 128),Z4076⟩,⟨(R Z1039 u92 92),(R u43 (R u42 Z2226 42) 43),Z3582,(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1107 85),(R u101 Z2313 101),Z3668⟩,⟨Z405,(R u28 Z1406 28),Z2646,Z3883⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1698 65) 101),(R u120 Z2908 120),Z3983⟩,⟨Z828,(R u37 Z1911 37),Z3319,Z4106⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1169 85),(R u43 Z2389 43),Z3724⟩,⟨(R u42 Z474 42),Z1501,Z2676,Z3918⟩,⟨Z720,(R Z1763 u106 106),(R u121 Z3036 121),Z4025⟩,⟨Z929,(R u101 Z1985 101),Z3424,Z4143⟩⟩,⟨⟨Z146,Z1225,(R Z2461 u64 64),Z3784⟩,⟨Z512,Z1545,Z2693,Z3939⟩,⟨Z781,Z1824,Z3211,Z4045⟩,⟨Z992,(R u42 Z2135 42),Z3515,Z4166⟩⟩,⟨⟨(R Z323 u5 5),(R Z1313 u58 58),(R Z2593 u122 122),Z3833⟩,⟨Z566,(R u91 Z1591 91),Z2823,Z3960⟩,⟨Z804,Z1869,(R u128 (R u120 Z3298 120) 128),Z4080⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u43 Z2231 43),Z3615,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1129,(R u42 Z2340 42),Z3696⟩,⟨(R u1 Z420 1),(R u28 Z1410 28),Z2651,Z3896⟩,⟨Z619,(R u42 Z1723 42),(R u121 Z2935 121),Z3999⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1936 101),Z3325,Z4111⟩⟩,⟨⟨(R u1 Z102 1),Z1182,(R u43 Z2399 43),Z3756⟩,⟨(R u42 Z478 42),Z1527,(R u120 Z2680 120),Z3923⟩,⟨Z724,(R u43 Z1774 43),(R (R (R Z3073 u58 58) u59 59) u64 64),Z4029⟩,⟨(R Z957 u27 27),Z2016,Z3430,Z4148⟩⟩,⟨⟨Z177,Z1235,(R u57 Z2490 57),Z3791⟩,⟨(R u43 Z525 43),Z1557,(R u37 (R u21 Z2720 21) 37),Z3944⟩,⟨Z786,Z1842,(R (R Z3234 u59 59) u64 64),Z4065⟩,⟨Z1018,(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3525,Z1018⟩⟩,⟨⟨(R Z348 u69 69),(R (R Z1338 u92 92) u122 122),Z2613,Z3859⟩,⟨Z593,(R u91 Z1598 91),(R u120 Z2839 120),Z3967⟩,⟨Z809,(R u101 Z1889 101),(R u128 Z3302 128),Z4088⟩,⟨(R u85 Z1073 85),(R u42 Z2237 42),Z3620,(R u85 Z1073 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1081 21),Z2269,Z3652⟩,⟨Z363,(R (R u91 Z1388 91) u92 92),Z2630,Z3864⟩,⟨Z602,(R u128 Z1641 128),(R u128 (R u120 Z2890 120) 128),Z3974⟩,⟨Z815,(R u101 Z1896 101),(R u128 (R u120 Z3307 120) 128),Z4097⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1144 21),(R Z2377 u106 106),Z3713⟩,⟨Z455,(R u28 (R Z1415 u27 27) 28),Z2662,Z3904⟩,⟨(R Z668 u69 69),(R u42 Z1729 42),(R u121 Z2941 121),(R Z4013 u62 62)⟩,⟨Z920,(R u37 Z1961 37),Z3339,Z4135⟩⟩,⟨⟨(R u65 Z125 65),Z1196,Z2435,Z3763⟩,⟨Z491,Z1537,(R u120 Z2686 120),Z3931⟩,⟨Z748,Z1801,(R u121 Z3132 121),Z4036⟩,⟨(R u91 Z971 91),Z2042,Z3463,Z4156⟩⟩,⟨⟨Z183,(R u121 Z1271 121),(R Z2562 u58 58),Z3816⟩,⟨Z543,(R Z1574 u27 27),Z2753,Z3952⟩,⟨Z792,Z1851,(R u128 Z3291 128),Z4072⟩,⟨(R Z1036 u92 92),Z2223,Z3564,(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1102,(R u37 Z2278 37),Z3661⟩,⟨Z401,(R (R u91 Z1392 91) u92 92),Z2642,Z3880⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1672 1) 37),(R u128 (R u120 Z2900 120) 128),(R Z3979 u62 62)⟩,⟨Z821,(R u37 Z1906 37),(R u128 Z3313 128),Z4101⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1166 85),Z2386,Z3719⟩,⟨(R u42 Z466 42),(R u85 Z1488 85),(R Z2672 u56 56),Z3913⟩,⟨Z684,Z1754,(R (R u121 Z2945 121) u122 122),Z4020⟩,⟨Z924,(R u37 Z1971 37),Z3395,Z4140⟩⟩,⟨⟨(R u65 Z130 65),Z1219,(R Z2458 u64 64),Z3776⟩,⟨Z502,Z1542,(R u120 Z2690 120),Z3935⟩,⟨Z776,Z1818,(R u128 Z3188 128),Z4042⟩,⟨(R u91 Z982 91),Z2055,Z3501,Z4160⟩⟩,⟨⟨Z187,Z1288,(R Z2588 u122 122),Z3823⟩,⟨(R u91 Z555 91),(R u91 Z1585 91),(R u120 Z2792 120),Z3956⟩,⟨Z796,Z1866,(R u128 (R u120 Z3295 120) 128),(R Z4077 u62 62)⟩,⟨(R Z1040 u92 92),(R u43 (R u42 Z2227 42) 43),Z3611,(R Z1040 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1108 85),Z2329,Z3670⟩,⟨Z406,(R u28 Z1407 28),Z2647,Z3885⟩,⟨(R Z616 u92 92),(R u101 (R u65 Z1703 65) 101),(R u57 Z2923 57),Z3987⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1913 37),Z3321,Z4107⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1170 85),Z2392,Z3733⟩,⟨(R u42 Z475 42),Z1511,Z2677,Z3919⟩,⟨Z721,Z1765,(R u121 (R u91 Z3038 91) 121),Z4026⟩,⟨(R Z932 u81 81),(R u101 Z1996 101),Z3425,Z4145⟩⟩,⟨⟨Z172,(R u120 Z1226 120),(R u128 Z2480 128),Z3786⟩,⟨(R u43 Z516 43),Z1546,(R u37 (R u21 Z2710 21) 37),Z3940⟩,⟨Z783,Z1830,Z3226,Z4047⟩,⟨(R u28 Z997 28),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3519,(R Z4167 u62 62)⟩⟩,⟨⟨Z331,Z1331,Z2594,Z3835⟩,⟨(R u28 Z577 28),(R u91 Z1592 91),Z2824,Z3963⟩,⟨Z806,Z1870,(R u128 (R u120 Z3299 120) 128),Z4085⟩,⟨(R u85 Z1060 85),(R u43 Z2233 43),Z3617,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1130 21),(R u42 Z2342 42),Z3707⟩,⟨(R u65 Z434 65),(R u28 Z1411 28),Z2655,Z3898⟩,⟨(R Z643 u5 5),Z1724,(R u121 Z2936 121),Z4001⟩,⟨Z883,(R u101 Z1937 101),Z3326,(R Z4112 u62 62)⟩⟩,⟨⟨(R u1 Z103 1),Z1187,(R u43 Z2400 43),Z3758⟩,⟨(R u42 Z479 42),Z1529,Z2682,Z3925⟩,⟨Z730,(R u43 Z1782 43),(R (R Z3102 u92 92) u122 122),Z4031⟩,⟨(R u91 Z967 91),Z2020,Z3439,Z4149⟩⟩,⟨⟨Z178,(R u57 Z1242 57),Z2511,Z3793⟩,⟨(R u43 Z530 43),Z1562,(R u101 (R u85 Z2736 85) 101),Z3946⟩,⟨Z787,Z1844,(R (R Z3236 u59 59) u64 64),Z4066⟩,⟨Z1019,(R u43 Z2188 43),Z3534,Z1019⟩⟩,⟨⟨(R Z349 u69 69),(R Z1339 u122 122),(R Z2615 u59 59),Z3860⟩,⟨Z595,Z1603,Z2850,Z3968⟩,⟨Z810,(R u101 Z1890 101),(R u128 Z3303 128),Z4089⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2240,Z3635,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

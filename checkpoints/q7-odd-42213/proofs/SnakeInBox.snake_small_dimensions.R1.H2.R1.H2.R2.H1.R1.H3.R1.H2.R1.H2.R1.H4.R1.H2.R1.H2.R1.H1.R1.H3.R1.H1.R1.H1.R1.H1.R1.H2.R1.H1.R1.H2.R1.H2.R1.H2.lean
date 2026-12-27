import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 16913170556) (lf 123708011454621) (lf 123708011454621)) (lf 106115557138589) (lf 15101206689)) (node (node (lf 10268778629) (lf 3408231) (lf 10268778629) (lf 10268778629)) (lf 10920940892388331929636) (lf 15369543813) (lf 1925347)) (node (node (lf 99516339658901) (lf 117657945423896) (lf 99516339658901) (lf 99516339658901)) (lf 11879702695) (lf 6375989319) (lf 8121131061)) (node (node (lf 1269787) (lf 11275321384) (lf 1269787) (lf 1269787)) (lf 93696104730988573316399126) (lf 1549304248956297302) (lf 3162371))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 55528894308389) (lf 15033417824) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 1062977070778040516)) (node (node (lf 25840603766799) (lf 3359091) (lf 25840603766799) (lf 25840603766799)) (lf 8560118005452542083208) (lf 118211393151111) (lf 1957999)) (node (node (lf 30238247673863) (lf 123155772080156) (lf 30238247673863) (lf 30238247673863)) (lf 11879702697) (lf 53331750395921) (lf 16712130775)) (node (node (lf 85835946946058649289785356) (lf 13087719478) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 101717107974297) (lf 16980336797) (lf 3244301))) (node (node (node (lf 1543577607) (lf 3342667) (lf 1543577607) (lf 1543577607)) (node (lf 1026919682631073957) (lf 1925246) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11806208975238779502624) (lf 9076870067985174806694)) (node (node (lf 44533509398543) (lf 3441021) (lf 44533509398543) (lf 44533509398543)) (lf 128655344124076) (lf 745551) (lf 1071986469257216176)) (node (node (lf 118209782161559) (lf 125354929586206) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 6107619411) (lf 8389615707)) (node (node (lf 86441664369572614550765582) (lf 125357211287616) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 136902151184537) (lf 53332690034719) (lf 3244315))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (lf 127005338443943) (lf 565315) (lf 16712016101)) (node (node (lf 7748434236364146507923) (lf 117657408552976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12684992653) (lf 7315529805) (lf 811059)) (node (node (lf 10330320810210796666888) (lf 16912449571) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716799950764670996) (lf 103367511432038939215151174) (lf 139105000063164)) (node (node (lf 35736342732825) (lf 876611) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 123710025162911) (lf 3522857)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454609) (lf 126458199326806) (lf 123708011454609) (lf 123708011454609)) (lf 139101174472861) (lf 15504023779)) (node (node (lf 11342651529) (lf 3539303) (lf 11342651529) (lf 11342651529)) (lf 97318121824421) (lf 1630279) (lf 68726792429613)) (node (node (lf 117110136316053) (lf 10201423896) (lf 117110136316053) (lf 117110136316053)) (lf 11745419407) (lf 14027448519) (lf 2023543)) (node (node (lf 50031738740763) (lf 13087703092) (lf 50031738740763) (lf 50031738740763)) (lf 100617327796375) (lf 12765696389844703002650) (lf 3252619))) (node (node (node (lf 9463472261) (lf 3260741) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 138553766936676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 1062977070777794724)) (node (node (lf 87420906365063) (lf 3375481) (lf 87420906365063) (lf 87420906365063)) (lf 483373) (lf 14027382921) (lf 13503584176538449985582)) (node (node (lf 47832446984211) (lf 136349911810076) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766697) (lf 14027448465) (lf 16577650871)) (node (node (lf 10478020867438799912972) (lf 125356540198966) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 136902151184567) (lf 16980385997) (lf 3260687))) (node (node (node (lf 2617434119) (lf 3277139) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 106115691323553) (lf 66527500754985)) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288702989) (lf 12175328519692063703106) (lf 974965)) (node (node (lf 100615985488007) (lf 138549069316126) (lf 100615985488007) (lf 100615985488007)) (lf 3959840787) (lf 14430150867) (lf 16980599003)) (node (node (lf 8191075032088930599054) (lf 136352327729216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9150418326558640242840) (lf 53332689936415) (lf 3359007))) (node (node (node (lf 22541129293829) (lf 3408225) (lf 22541129293829) (lf 22541129293829)) (lf 100617059360903) (lf 1614019) (lf 15638241449)) (node (node (lf 29139004465171) (lf 138548129792016) (lf 29139004465171) (lf 29139004465171)) (lf 1433647) (lf 14027432133) (lf 2023651)) (node (node (lf 10330573015638421438472) (lf 105564391079976) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 846777897163571364) (lf 103367511432038939215052822) (lf 69826438225983)) (node (node (lf 35736342700049) (lf 16644595832) (lf 35736342700049) (lf 35736342700049)) (lf 35738221977629) (lf 1008928926708973774) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 138552827412566) (lf 303139) (lf 303139)) (lf 9298010295745849426076) (lf 107598678076773038304280644)) (node (node (lf 42333143965709) (lf 3309933) (lf 42333143965709) (lf 42333143965709)) (lf 101716168319113) (lf 12027736546106338197510) (lf 15906676941)) (node (node (lf 7822122132367603810436) (lf 10201579544) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452239) (lf 16040714439) (lf 8121147447)) (node (node (lf 102815008792731) (lf 125356405981236) (lf 102815008792731) (lf 102815008792731)) (lf 7010591510958326464662) (lf 1794203) (lf 3326211))) (node (node (node (lf 10000375941) (lf 3211591) (lf 10000375941) (lf 10000375941)) (node (lf 99517145063557) (lf 136354877866086) (lf 99517145063557) (lf 99517145063557)) (lf 106115691307167) (lf 108203214782563847118798886)) (node (node (lf 113810124972175) (lf 3473785) (lf 113810124972175) (lf 113810124972175)) (lf 876591) (lf 1044949476048404616) (lf 1076488969238724782)) (node (node (lf 87421443301523) (lf 98966650126366) (lf 87421443301523) (lf 87421443301523)) (lf 11879686289) (lf 15101206733) (lf 16712122600)) (node (node (lf 1302559) (lf 136351656640566) (lf 1302559) (lf 1302559)) (lf 106115288703145) (lf 14295867549) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3539287) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 106115288670369) (lf 15638257893)) (node (node (lf 1543675923) (lf 86871082516496) (lf 1543675923) (lf 1543675923)) (lf 7315234829) (lf 1925325) (lf 1007735)) (node (node (lf 6715326495144419672198) (lf 12214255651) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550856883) (lf 14430134419) (lf 2072701)) (node (node (lf 18144022470681) (lf 1736899) (lf 18144022470681) (lf 18144022470681)) (lf 4228341787) (lf 69825364451359) (lf 3162407))) (node (node (node (lf 92918464454791) (lf 3539297) (lf 92918464454791) (lf 92918464454791)) (lf 1035923583082487942) (lf 1613893) (lf 16712016041)) (node (node (lf 29139004465157) (lf 10200834072) (lf 29139004465157) (lf 29139004465157)) (lf 7449485359) (lf 1679557) (lf 2056403)) (node (node (lf 101715631349911) (lf 117659019165736) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163456660) (lf 1108007568553951382) (lf 8523849793)) (node (node (lf 106113677910169) (lf 1597566) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810909) (lf 1004422578034032798) (lf 3457327)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 15033262176) (lf 1351717) (lf 1351717)) (lf 69823350956087) (lf 107598678076773038304034852)) (node (node (lf 918820095555379332) (lf 3285391) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104984289417) (lf 15503909063) (lf 15906480301)) (node (node (lf 47830433718291) (lf 100066027552796) (lf 47830433718291) (lf 47830433718291)) (lf 26941055115281) (lf 16040714383) (lf 7986798679)) (node (node (lf 981886983818403986) (lf 138550545711156) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076653869361651826838) (lf 16980386011) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 16644923512) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 9076870068535266394278)) (node (node (lf 927828394321764486) (lf 3195259) (lf 927828394321764486) (lf 927828394321764486)) (lf 1925293) (lf 647245) (lf 15906709681)) (node (node (lf 100615985504407) (lf 13087522846) (lf 100615985504407) (lf 100615985504407)) (lf 12953460881) (lf 15101206673) (lf 136905708339384)) (node (node (lf 86440483642843358226989070) (lf 13087801408) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 136901614280873) (lf 1135030266031079580) (lf 3408153))) (node (node (node (lf 11208351879) (lf 3391835) (lf 11208351879) (lf 11208351879)) (lf 88859811084653856798556166) (lf 869299194305052832) (lf 15638257833)) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (lf 15906250925) (lf 1794243) (lf 1007715)) (node (node (lf 7896026205551422750854) (lf 15033172003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363716799950764785700) (lf 1761367) (lf 16980599021)) (node (node (lf 18144022437905) (lf 15033983072) (lf 18144022437905) (lf 18144022437905)) (lf 12685107379) (lf 105785658223678075989245982) (lf 3375401))) (node (node (node (lf 11342520455) (lf 3457381) (lf 11342520455) (lf 11342520455)) (lf 22542605918217) (lf 15369609413) (lf 876643)) (node (node (lf 117108257235091) (lf 105563317338136) (lf 117108257235091) (lf 117108257235091)) (lf 4228243471) (lf 15906480269) (lf 1728691)) (node (node (lf 828750302635278484) (lf 11275165736) (lf 828750302635278484) (lf 828750302635278484)) (lf 11437512784544503578662) (lf 66526963769431) (lf 8389599329)) (node (node (lf 123708011454623) (lf 15436775526) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187741) (lf 6510338081) (lf 3260721))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 1736830) (lf 106113677861009) (lf 106113677861009)) (lf 139101174472885) (lf 123709957996704)) (node (node (lf 11342520453) (lf 3424615) (lf 11342520453) (lf 11342520453)) (lf 10920940888539839889416) (lf 125908377247941) (lf 2056427)) (node (node (lf 117108525703317) (lf 123155503644696) (lf 117108525703317) (lf 117108525703317)) (lf 12819243183) (lf 7449731143) (lf 8389566565)) (node (node (lf 17044376608787) (lf 100067638165556) (lf 17044376608787) (lf 17044376608787)) (lf 101717107957911) (lf 1794139) (lf 3187075))) (node (node (node (lf 2483200005) (lf 3178821) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969221) (lf 126459138850916) (lf 55528088969221) (lf 55528088969221)) (lf 69823216672799) (lf 1062977070778040484)) (node (node (lf 43432789811215) (lf 3391859) (lf 43432789811215) (lf 43432789811215)) (lf 8560118009301034123400) (lf 127008023044231) (lf 69826438291535)) (node (node (lf 47830433718279) (lf 125354795368476) (lf 47830433718279) (lf 47830433718279)) (lf 106114751783057) (lf 1513254010252525584) (lf 16712130743)) (node (node (lf 10477894764999764770828) (lf 14228570166) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 136901614297269) (lf 15101239501) (lf 3162383))) (node (node (node (lf 2617319431) (lf 3178833) (lf 2617319431) (lf 2617319431)) (node (lf 1026915284316102788) (lf 138555109113976) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 106115691421873) (lf 1908841)) (node (node (lf 82209907356971112272592904) (lf 3539325) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1417261) (lf 876623) (lf 130857723101360)) (node (node (lf 100615985488019) (lf 126454441230366) (lf 100615985488019) (lf 100615985488019)) (lf 3557187603) (lf 5839151123) (lf 8523833403)) (node (node (lf 88521357615255) (lf 126456722931776) (lf 88521357615255) (lf 88521357615255)) (lf 136901614182553) (lf 53332690001999) (lf 3391773))) (node (node (node (lf 22541129293831) (lf 3318163) (lf 22541129293831) (lf 22541129293831)) (lf 100616656707719) (lf 581699) (lf 1908965)) (node (node (lf 1220629) (lf 123154966773776) (lf 1220629) (lf 1220629)) (lf 15906349229) (lf 5436448781) (lf 679987)) (node (node (lf 10330573015638421454868) (lf 1032227) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 99517816152213) (lf 103366625961301253300994070) (lf 8523735135)) (node (node (lf 53328528777241) (lf 1925187) (lf 53328528777241) (lf 53328528777241)) (lf 33539064504349) (lf 123710025097375) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 7084274890716363292816) (lf 14362173526) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100905971885) (lf 1053968771944571074)) (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 92919941079177) (lf 56630687948871) (lf 59930162339885)) (node (node (lf 117110136348821) (lf 15771828248) (lf 117110136348821) (lf 117110136348821)) (lf 16040452263) (lf 14966989007) (lf 8523817079)) (node (node (lf 10404369013426366930962) (lf 14228553780) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 105015642742935) (lf 1827035) (lf 3260675))) (node (node (node (lf 10000343173) (lf 3293509) (lf 10000343173) (lf 10000343173)) (node (lf 99517413531813) (lf 15301853284) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 1892455)) (node (node (lf 96216999387271) (lf 3408249) (lf 96216999387271) (lf 96216999387271)) (lf 876589) (lf 15637995657) (lf 16040911055)) (node (node (lf 47832447049751) (lf 138548935098396) (lf 47832447049751) (lf 47832447049751)) (lf 11879686313) (lf 15101206735) (lf 2039929)) (node (node (lf 10805813397) (lf 126456051843126) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 15101173917) (lf 3293455))) (node (node (node (lf 4764917767) (lf 3359063) (lf 4764917767) (lf 4764917767)) (lf 30239724216359) (lf 106115557171377) (lf 66527500738601)) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315267629) (lf 1695949) (lf 958563)) (node (node (lf 118208171532423) (lf 10604232734) (lf 118208171532423) (lf 118208171532423)) (lf 12282405043) (lf 14698586323) (lf 16980598971)) (node (node (lf 8191210140627843104910) (lf 138551351017536) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 9150449853405433495704) (lf 69825498701855) (lf 3490079))) (node (node (node (lf 22541666164741) (lf 3440993) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 1630403) (lf 2040041)) (node (node (lf 15944596496389) (lf 9664708624) (lf 15944596496389) (lf 15944596496389)) (lf 3288719399) (lf 1712333) (lf 2023635)) (node (node (lf 88520954929301) (lf 11274838056) (lf 88520954929301) (lf 88520954929301)) (lf 846777897163571348) (lf 103367511432038389123694614) (lf 115457101795695841518534718)) (node (node (lf 53328528744465) (lf 16912449603) (lf 53328528744465) (lf 53328528744465)) (lf 68723839311925) (lf 1008928926708973726) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3244349) (lf 1597575) (lf 1597575)) (node (lf 319523) (lf 14362329174) (lf 319523) (lf 319523)) (lf 1564735) (lf 107598678076773038304280612)) (node (node (lf 9887797121270329483268) (lf 3342701) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 128105521160357) (lf 14430101703) (lf 15906676909)) (node (node (lf 1237015) (lf 86871887822876) (lf 1237015) (lf 1237015)) (lf 8781505959783715618958) (lf 13893165199) (lf 8523800679)) (node (node (lf 120409073901723) (lf 126455917625396) (lf 120409073901723) (lf 120409073901723)) (lf 9076653869361651925158) (lf 14967070931) (lf 3350935))) (node (node (node (lf 11074117765) (lf 3227975) (lf 11074117765) (lf 11074117765)) (node (lf 125906229469349) (lf 138553901154406) (lf 125906229469349) (lf 125906229469349)) (lf 105015911309471) (lf 108203214755541699262988326)) (node (node (lf 113811198713999) (lf 3506553) (lf 113811198713999) (lf 113811198713999)) (lf 10994736881380318609442) (lf 127556637982856) (lf 16040960233)) (node (node (lf 100615582834835) (lf 100066161770526) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 1712333) (lf 136905708339384)) (node (node (lf 52231030448159) (lf 138550679928886) (lf 52231030448159) (lf 52231030448159)) (lf 106115288703129) (lf 16980287645) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3178841) (lf 11208302727) (lf 11208302727)) (lf 56627600613383) (lf 7121298999747529801888) (lf 128108608659625)) (node (node (lf 1812111379) (lf 9663963152) (lf 1812111379) (lf 1812111379)) (lf 90673421238059478307602444) (lf 1695939) (lf 974947)) (node (node (lf 7895918115861830975622) (lf 12885426211) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282388627) (lf 14295916741) (lf 8389615677)) (node (node (lf 18144022470673) (lf 14362001475) (lf 18144022470673) (lf 18144022470673)) (lf 8254906427) (lf 69825364418639) (lf 3211559))) (node (node (node (lf 9731907719) (lf 3375461) (lf 9731907719) (lf 9731907719)) (lf 1035927981531652230) (lf 55530505150469) (lf 1925227)) (node (node (lf 10182728842672787832836) (lf 92369177608216) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228243495) (lf 15906480325) (lf 2056371)) (node (node (lf 101715094462601) (lf 123156577386536) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 1108003719927611542) (lf 8523817057)) (node (node (lf 123705863954585) (lf 14363033686) (lf 123705863954585) (lf 123705863954585)) (lf 68723570745373) (lf 1843297) (lf 3178801)))) (node (node (node (node (lf 1409359877) (lf 3309887) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 15772418144) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 130307766132933)) (node (node (lf 918828892453707908) (lf 3309935) (lf 918828892453707908) (lf 918828892453707908)) (lf 6789194545579406164104) (lf 14430036103) (lf 139104127590573)) (node (node (lf 17044108140551) (lf 105563585773596) (lf 17044108140551) (lf 17044108140551)) (lf 35737416572945) (lf 8781650092566125265038) (lf 7986798647)) (node (node (lf 1286173) (lf 12080627764) (lf 1286173) (lf 1286173)) (lf 9076653868811560468630) (lf 15101288605) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 3244363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905692565637) (lf 16912449643) (lf 125905692565637) (lf 125905692565637)) (lf 1581121) (lf 8781695141208057757862)) (node (node (lf 927837190414786694) (lf 3219847) (lf 927837190414786694) (lf 927837190414786694)) (lf 1532079) (lf 630851) (lf 15906513073)) (node (node (lf 118208171548823) (lf 14228373534) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 1712273) (lf 16712007864)) (node (node (lf 86441664234464075638292494) (lf 14228652096) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 136901614280857) (lf 1135026967093543068) (lf 3473689))) (node (node (node (lf 11208417415) (lf 3539291) (lf 11208417415) (lf 11208417415)) (lf 88859811120685952352403462) (lf 869299194036617376) (lf 16712016103)) (node (node (lf 12013707411) (lf 9664225296) (lf 12013707411) (lf 12013707411)) (lf 12684992677) (lf 1925339) (lf 1007699)) (node (node (lf 1253401) (lf 15301640227) (lf 1253401) (lf 1253401)) (lf 11363716799950764785684) (lf 48934106488855) (lf 139105067180221)) (node (node (lf 53328528793625) (lf 15302418532) (lf 53328528793625) (lf 53328528793625)) (lf 12819325083) (lf 123710025195735) (lf 3408169))) (node (node (node (lf 92918464454789) (lf 3506533) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663433) (lf 13758931077) (lf 1007723)) (node (node (lf 99516339626131) (lf 10201096216) (lf 99516339626131) (lf 99516339626131)) (lf 7449600047) (lf 1695823) (lf 1126035161941164210)) (node (node (lf 828746454143238280) (lf 15771959336) (lf 828746454143238280) (lf 828746454143238280)) (lf 11437512784544503578646) (lf 53332287348761) (lf 8389599297)) (node (node (lf 106113677893785) (lf 1736811) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 6510288929) (lf 3326257))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 286725) (lf 286725)) (node (lf 123705863905425) (lf 123159664394326) (lf 123705863905425) (lf 123705863905425)) (lf 106115557073053) (lf 1859683)) (node (node (lf 10268844169) (lf 3457383) (lf 10268844169) (lf 10268844169)) (lf 10920940892388331929608) (lf 125908377182341) (lf 1941613)) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (lf 16040468655) (lf 5302181903) (lf 8389566517)) (node (node (lf 32437673631771) (lf 105565196386356) (lf 32437673631771) (lf 32437673631771)) (lf 105015777091735) (lf 6376087635) (lf 3195139))) (node (node (node (lf 4630683653) (lf 3195205) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 15772450916) (lf 55528894341157) (lf 55528894341157)) (lf 96114251527134608856891438) (lf 1044961022799544484)) (node (node (lf 9961593105863934074886) (lf 3539315) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8560118009301034107016) (lf 8486466157489704943750) (lf 69826438291503)) (node (node (lf 47832447000599) (lf 126454307012636) (lf 47832447000599) (lf 47832447000599)) (lf 12953460911) (lf 15101206735) (lf 16577781975)) (node (node (lf 10478020867438799962132) (lf 117659958689846) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 106115288719529) (lf 16980386005) (lf 3211535))) (node (node (node (lf 4764803079) (lf 3211601) (lf 4764803079) (lf 4764803079)) (node (lf 1026919682362613892) (lf 16644030584) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 106115691421857) (lf 66527500755045)) (node (node (lf 6493974569610265067656) (lf 3359103) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3288703013) (lf 745539) (lf 130857454665904)) (node (node (lf 118208171532435) (lf 15771877406) (lf 118208171532435) (lf 118208171532435)) (lf 3959873587) (lf 6107586579) (lf 8255135803)) (node (node (lf 88521357582479) (lf 12885778496) (lf 88521357582479) (lf 88521357582479)) (lf 7084382990303170461848) (lf 69825498701911) (lf 3490077))) (node (node (node (lf 22541666164743) (lf 3342687) (lf 22541666164743) (lf 22541666164743)) (lf 127005875314855) (lf 680003) (lf 15638241449)) (node (node (lf 15944596496403) (lf 15771762704) (lf 15944596496403) (lf 15944596496403)) (lf 15906218125) (lf 7315497029) (lf 111830139851395718072385586)) (node (node (lf 10330573011789929414664) (lf 98967321215016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 103916265447589) (lf 103367511432038939215151126) (lf 8523735103)) (node (node (lf 53328528777233) (lf 1925315) (lf 53328528777233) (lf 53328528777233)) (lf 68723570860085) (lf 122610245099679) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 8264866511433774596240) (lf 15772336214) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 7084401006900703232156) (lf 1876069)) (node (node (lf 15944059559941) (lf 3195245) (lf 15944059559941) (lf 15944059559941)) (lf 128104447402149) (lf 56630687883271) (lf 13429788191944845393964)) (node (node (lf 117110136283269) (lf 136349643374616) (lf 117110136283269) (lf 117110136283269)) (lf 12819226767) (lf 16040730831) (lf 8121147495)) (node (node (lf 10404369013426501148690) (lf 117659824472116) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 135802505322663) (lf 1794259) (lf 3285391))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 95119098552453) (lf 15435915366) (lf 95119098552453) (lf 95119098552453)) (lf 106115691372719) (lf 56631493189671)) (node (node (lf 113809185431687) (lf 3424633) (lf 113809185431687) (lf 113809185431687)) (lf 385059) (lf 127557309087940) (lf 16040911023)) (node (node (lf 47832446984199) (lf 10470015004) (lf 47832446984199) (lf 47832446984199)) (lf 106114751766673) (lf 123709085573265) (lf 13872496543863466164312)) (node (node (lf 10805813389) (lf 12214689846) (lf 10805813389) (lf 10805813389)) (lf 136901614297257) (lf 16980385949) (lf 3326223))) (node (node (node (lf 4765048839) (lf 3473751) (lf 4765048839) (lf 4765048839)) (lf 56628003282983) (lf 106115557171361) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 3539327) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094009381) (lf 1679555) (lf 958547)) (node (node (lf 118209782210711) (lf 11274616867) (lf 118209782210711) (lf 118209782210711)) (lf 12550840499) (lf 14295916691) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 12885934144) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228358203) (lf 69825364451415) (lf 3522847))) (node (node (node (lf 22541666230281) (lf 3490145) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298439) (lf 1728707) (lf 16712016041)) (node (node (lf 29139004497941) (lf 85772107743256) (lf 29139004497941) (lf 29139004497941)) (lf 4228259887) (lf 15906513101) (lf 2023603)) (node (node (lf 101715094462613) (lf 13087604776) (lf 101715094462613) (lf 101715094462613)) (lf 828761849185206420) (lf 1108007568553951430) (lf 8523849849)) (node (node (lf 53330676293657) (lf 16913031292) (lf 53330676293657) (lf 53330676293657)) (lf 33538661785629) (lf 1008928926708908190) (lf 3326251)))) (node (node (node (node (lf 1597587) (lf 3211583) (lf 1597587) (lf 1597587)) (node (lf 417827) (lf 125359358771296) (lf 417827) (lf 417827)) (lf 35738356211759) (lf 107598678058756990325784612)) (node (node (lf 86321394720901) (lf 3211631) (lf 86321394720901) (lf 86321394720901)) (lf 128104447385737) (lf 15503843527) (lf 16980484301)) (node (node (lf 17044108140563) (lf 10469269532) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 16040845519) (lf 8523800663)) (node (node (lf 981871590655615122) (lf 15772057652) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925142) (lf 14967070875) (lf 3416479))) (node (node (node (lf 11074183301) (lf 3342663) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130181) (lf 15436071014) (lf 125905424130181) (lf 125905424130181)) (lf 105015642808479) (lf 108203214782563847118569510)) (node (node (lf 113810124955783) (lf 3539321) (lf 113810124955783) (lf 113810124955783)) (lf 1433773) (lf 127557309087880) (lf 16040960209)) (node (node (lf 118207768879251) (lf 105563719991326) (lf 118207768879251) (lf 118207768879251)) (lf 12953460905) (lf 15101206733) (lf 16712122552)) (node (node (lf 34636696870935) (lf 12214845494) (lf 34636696870935) (lf 34636696870935)) (lf 136902151184565) (lf 16980222109) (lf 3162391))) (node (node (node (lf 13355786375) (lf 3211609) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 869299194305118384) (lf 16712016103)) (node (node (lf 5570207763) (lf 98965710602256) (lf 5570207763) (lf 5570207763)) (lf 11879686309) (lf 1794255) (lf 974931)) (node (node (lf 7896026205551489900690) (lf 1736739) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 1482805) (lf 14295802005) (lf 8389500989)) (node (node (lf 35736342749213) (lf 14362894422) (lf 35736342749213) (lf 35736342749213)) (lf 94905178124558541550665754) (lf 52232641437727) (lf 3227943))) (node (node (node (lf 92919001325703) (lf 3391845) (lf 92919001325703) (lf 92919001325703)) (lf 1384489) (lf 1459208065340948484) (lf 893035)) (node (node (lf 10182836931262867980292) (lf 98966247473176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3154436111) (lf 1941709) (lf 1859795)) (node (node (lf 101715094446217) (lf 125355600674856) (lf 101715094446217) (lf 101715094446217)) (lf 34638307680295) (lf 1108007568553853078) (lf 8523817025)) (node (node (lf 106113677910161) (lf 15034122336) (lf 106113677910161) (lf 106113677910161)) (lf 95509714830349899919687724) (lf 6510338137) (lf 3211569)))) (node (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 55528357437477) (lf 136354475212896) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 130307766132901)) (node (node (lf 1171471) (lf 3342703) (lf 1171471) (lf 1171471)) (lf 8560118009301034123428) (lf 15503777927) (lf 130307497500845)) (node (node (lf 30238650343447) (lf 10469531676) (lf 30238650343447) (lf 30238650343447)) (lf 11215908654132681342992) (lf 1712209) (lf 7986667575)) (node (node (lf 33537051025429) (lf 105565330604086) (lf 33537051025429) (lf 33537051025429)) (lf 106115288719541) (lf 16980336853) (lf 3178761))) (node (node (node (lf 1105927) (lf 3260747) (lf 1105927) (lf 1105927)) (node (lf 125906229436549) (lf 16913358972) (lf 125906229436549) (lf 125906229436549)) (lf 4362592317) (lf 9076843046387410583718)) (node (node (lf 927837191354310790) (lf 3391869) (lf 927837191354310790) (lf 927837191354310790)) (lf 1925295) (lf 745549) (lf 130857723298000)) (node (node (lf 100615582834823) (lf 117658348077086) (lf 100615582834823) (lf 100615582834823)) (lf 1466419) (lf 15101206673) (lf 2056315)) (node (node (lf 86441664369572614550798358) (lf 117660629778496) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115288604825) (lf 1826911) (lf 3490073))) (node (node (node (lf 13355901063) (lf 3211615) (lf 13355901063) (lf 13355901063)) (lf 100617059377319) (lf 869298094524989600) (lf 136904835915945)) (node (node (lf 10403111059) (lf 13087408144) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 13745439023113) (lf 15435874339) (lf 13745439023113) (lf 13745439023113)) (lf 11363716796102272647188) (lf 52232641470535) (lf 16980598973)) (node (node (lf 53328528793617) (lf 15435874371) (lf 53328528793617) (lf 53328528793617)) (lf 9224227824150620029082) (lf 123710025195679) (lf 3457321))) (node (node (node (lf 9731907717) (lf 3539301) (lf 9731907717) (lf 9731907717)) (lf 26940786647049) (lf 15369674949) (lf 1941739)) (node (node (lf 117108525670547) (lf 13087473688) (lf 117108525670547) (lf 117108525670547)) (lf 7449468943) (lf 7449747535) (lf 8389599349)) (node (node (lf 828750302635278472) (lf 136350717116456) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437512780695877238806) (lf 66526426882073) (lf 8389402689)) (node (node (lf 123705863938201) (lf 1925332) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 12986944728738332016672) (lf 3375413))))) (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 123708011454617) (lf 125358687682646) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472877) (lf 6913040483)) (node (node (lf 11342585993) (lf 3506535) (lf 11342585993) (lf 11342585993)) (lf 10920940892388331913224) (lf 8412670172895966150788) (lf 68726792429645)) (node (node (lf 117108257235077) (lf 126454038577176) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 7449862223) (lf 7852564533)) (node (node (lf 50029859676187) (lf 12080144436) (lf 50029859676187) (lf 50029859676187)) (lf 101717107859607) (lf 6376087579) (lf 3227907))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 136354743648356) (lf 55528894275589) (lf 55528894275589)) (lf 96114251527134608856825886) (lf 1062975421309026468)) (node (node (lf 9961593105864873598982) (lf 3252619) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 385069) (lf 13356277897) (lf 13503516619794991923246)) (node (node (lf 30238650327059) (lf 15771861020) (lf 30238650327059) (lf 30238650327059)) (lf 11879702673) (lf 1712335) (lf 16577781943)) (node (node (lf 10478020867438799962124) (lf 123157516910646) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 106115288719513) (lf 15101239453) (lf 3244303))) (node (node (node (lf 4764852231) (lf 3244369) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682631049348) (lf 16912466044) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 106115691389105) (lf 57731273498665)) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094042157) (lf 876635) (lf 129757943038128)) (node (node (lf 118209782145171) (lf 136350046027806) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 12470404365078690807826) (lf 114248139091603012690067514)) (node (node (lf 7010483411371519295630) (lf 15772155968) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9150449853405433594024) (lf 53332690001951) (lf 3522845))) (node (node (node (lf 13745036271621) (lf 3375457) (lf 13745036271621) (lf 13745036271621)) (lf 127004935774343) (lf 811075) (lf 16712016101)) (node (node (lf 29138736029715) (lf 136349106503696) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488437388) (lf 5167947789) (lf 2056439)) (node (node (lf 10330573015638421454856) (lf 100066832859176) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 101716973625493) (lf 103367511405016791359471638) (lf 8523604031)) (node (node (lf 53330676293661) (lf 16643981379) (lf 53330676293661) (lf 53330676293661)) (lf 35738221977645) (lf 122609976598687) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 136353804124246) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9298023808194401632412) (lf 59930162274341)) (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (lf 97318121808009) (lf 12027664488512300269574) (lf 16980484325)) (node (node (lf 6641530511650192507012) (lf 138548666662936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040583343) (lf 14966972615) (lf 8121147479)) (node (node (lf 87421711769747) (lf 123157382692916) (lf 87421711769747) (lf 87421711769747)) (lf 135801968320663) (lf 2056411) (lf 3293443))) (node (node (node (lf 13221568645) (lf 3162439) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 15772467302) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372703) (lf 108203214782563847118798918)) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (lf 483375) (lf 114362498449544) (lf 16040714415)) (node (node (lf 84023517546408279781031942) (lf 92369580261406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12953460909) (lf 14027448465) (lf 136905775456441)) (node (node (lf 12684861589) (lf 15772074038) (lf 12684861589) (lf 12684861589)) (lf 136901614297241) (lf 16980287693) (lf 3457297))) (node (node (node (lf 9597689991) (lf 3490135) (lf 9597689991) (lf 9597689991)) (lf 30239321546759) (lf 106115557105825) (lf 136904835916005)) (node (node (lf 1204243) (lf 85771570872336) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 1794253) (lf 958515)) (node (node (lf 118209782145159) (lf 12080021539) (lf 118209782145159) (lf 118209782145159)) (lf 12148170899) (lf 14698602707) (lf 1135045110511911098)) (node (node (lf 1318945) (lf 1736771) (lf 1318945) (lf 1318945)) (lf 4094124083) (lf 52232909938719) (lf 3178789))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 819750800968704134) (lf 1859779) (lf 1908905)) (node (node (lf 29138736029701) (lf 86871619387416) (lf 29138736029701) (lf 29138736029701)) (lf 3288719375) (lf 14027432077) (lf 2056419)) (node (node (lf 88520954929289) (lf 14228455464) (lf 88520954929289) (lf 88520954929289)) (lf 846776247694688404) (lf 999917328870719638) (lf 8523849825)) (node (node (lf 106113677910173) (lf 1032259) (lf 106113677910173) (lf 106113677910173)) (lf 68723570810925) (lf 1008928926440472734) (lf 3391789)))) (node (node (node (node (lf 106662426886276) (lf 3244351) (lf 106662426886276) (lf 106662426886276)) (node (lf 811043) (lf 126458870415456) (lf 811043) (lf 811043)) (lf 35738356211743) (lf 107598678076771388835266596)) (node (node (lf 95118293082253) (lf 3244399) (lf 95118293082253) (lf 95118293082253)) (lf 101716705222793) (lf 13893165191) (lf 16980484269)) (node (node (lf 30238247673875) (lf 92369446043676) (lf 30238247673875) (lf 30238247673875)) (lf 26941189333009) (lf 14966972559) (lf 8523800631)) (node (node (lf 981886983952629915) (lf 136351522422836) (lf 981886983952629915) (lf 981886983952629915)) (lf 9076626847213796245654) (lf 15101288661) (lf 3514795))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 16643981419) (lf 99517413499013) (lf 99517413499013)) (lf 864796144299262110) (lf 9076870068535266394310)) (node (node (lf 113811198828687) (lf 3187075) (lf 113811198828687) (lf 113811198828687)) (lf 1532077) (lf 127557309071496) (lf 16040730801)) (node (node (lf 87421443301511) (lf 10603749406) (lf 87421443301511) (lf 87421443301511)) (lf 11879653521) (lf 1843409) (lf 136905708339384)) (node (node (lf 52228882882575) (lf 12885450816) (lf 52228882882575) (lf 52228882882575)) (lf 101716973658265) (lf 1008926177527169180) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3359067) (lf 10134610055) (lf 10134610055)) (lf 56628540137479) (lf 869299194305118368) (lf 1908967)) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 1925327) (lf 974899)) (node (node (lf 7896026205551489900678) (lf 14362001443) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11363464594523139899412) (lf 117112082825364) (lf 14020088513050675347516)) (node (node (lf 53328528793629) (lf 15033172035) (lf 53328528793629) (lf 53328528793629)) (lf 12819341499) (lf 69825364418591) (lf 3309863))) (node (node (node (lf 10268778631) (lf 3424613) (lf 10268778631) (lf 10268778631)) (lf 26940786663461) (lf 14295867589) (lf 909419)) (node (node (lf 99516071190675) (lf 100065759117336) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 1679501) (lf 1859763)) (node (node (lf 720660063086346376) (lf 126455112319016) (lf 720660063086346376) (lf 720660063086346376)) (lf 11437260579116744491030) (lf 9076798001593970114710) (lf 8523620417)) (node (node (lf 123705863954577) (lf 15302557796) (lf 123705863954577) (lf 123705863954577)) (lf 106115557187765) (lf 6510338129) (lf 3244337)))) (node (node (node (node (lf 1409392645) (lf 3375425) (lf 1409392645) (lf 1409392645)) (node (lf 29139809902597) (lf 138553498501216) (lf 29139809902597) (lf 29139809902597)) (lf 34638307647519) (lf 128108474179749)) (node (node (lf 17043571204103) (lf 3482023) (lf 17043571204103) (lf 17043571204103)) (lf 8560081976655523119240) (lf 127008023109831) (lf 9298226494919463764140)) (node (node (lf 47830836387863) (lf 14228357148) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 53331750412305) (lf 16712130791)) (node (node (lf 33537319477269) (lf 12214362166) (lf 33537319477269) (lf 33537319477269)) (lf 101717107974313) (lf 14698586269) (lf 3178765))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 810742502202318980) (lf 1032299) (lf 810742502202318980) (lf 810742502202318980)) (lf 4362592305) (lf 9076870068535266164902)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (lf 1925307) (lf 647235) (lf 130857723297968)) (node (node (lf 118207768879239) (lf 123155906297886) (lf 118207768879239) (lf 118207768879239)) (lf 3691421747) (lf 1728595) (lf 8523849851)) (node (node (lf 86441664369572614550798350) (lf 123158187999296) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 136902151184553) (lf 53332690034775) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3244383) (lf 13356032135) (lf 13356032135)) (lf 96218610196615) (lf 1597507) (lf 15638257833)) (node (node (lf 12013723795) (lf 14228258832) (lf 12013723795) (lf 12013723795)) (lf 15906218149) (lf 5436448837) (lf 811091)) (node (node (lf 48929945346057) (lf 16643981347) (lf 48929945346057) (lf 48929945346057)) (lf 93091568025196665124454420) (lf 52232641372183) (lf 16980484285)) (node (node (lf 18143888220177) (lf 15436636262) (lf 18143888220177) (lf 18143888220177)) (lf 1548349) (lf 123710025162959) (lf 3506473))) (node (node (node (lf 92919001325701) (lf 3359079) (lf 92919001325701) (lf 92919001325701)) (lf 10920688686960707141640) (lf 14295801989) (lf 1958123)) (node (node (lf 117110136283283) (lf 14228324376) (lf 117110136283283) (lf 117110136283283)) (lf 91277957943850287122137102) (lf 5436465167) (lf 8121131109)) (node (node (lf 828750302635262088) (lf 138549740404776) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437512784544503480342) (lf 66526963769369) (lf 8120967233)) (node (node (lf 106113677893777) (lf 16644735096) (lf 106113677893777) (lf 106113677893777)) (lf 106115557138605) (lf 15101321377) (lf 3391797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24a233dc67b0e8d 0x1bb41cc47478b66 0xd2c1ca43918722 0x21d645f88748733) (w 0x158e2b486d50ac5 0x59c3db879b1096 0x29261d9836a8ad3 0x201a425c8c71095)) (q (w 0x29363db8a4b918e 0x293e19f816306f6 0xde245ec8bf1179 0x8a415984210496) (w 0x1e0c3c487cf0fce 0x1c5c00487810f0e 0x26c05680c68453 0x212c3db47cf89ba))) (q (q (w 0x177426e4a518aca 0x1b8c2b24a538bc6 0xcfc1bd4a558dae 0x231252cc12b14af) (w 0xa441b548c5918e 0x1bac2ba4a5b86de 0x177c249856f8ade 0x297623f85568aeb)) (q (w 0x3b41ad4a5f821a 0x25a2531c3e914c3 0x2522532c9c90786 0x299e50f89cb03f2) (w 0x29a621584310581 0x18ba535c1f102f9 0x22fc3e14a6d8c0e 0x251c0fc89c88f87)))) (q (q (q (w 0xf045324a6f943a 0x29ce335873a94e3 0x25f253ac8bb1071 0x29965328a71077a) (w 0x29c610381f1127d 0x1b9253bc3bd02fa 0x26fa450c79b1142 0x24d253bc97314ee)) (q (w 0x5f453b820703e6 0x221444f884c94ef 0x29e652587fc909b 0x19c439d4a7b86f2) (w 0x29fe347862094fb 0x15ca436c86f10d9 0xefc4864a818932 0x299653288f311f2))) (q (q (w 0x1ea2541c49b0add 0xee453e478d8f1a 0x2a163228a148f53 0x207a543c5370969) (w 0x1bb41b5481f9496 0x2a2e19482c09513 0x2a3617c82f506f1 0xde2547c33508b9)) (q (w 0xcfc1ae4a91900e 0xd8436783569527 0xd863908a1286af 0x2a564cb810913fd) (w 0x1f1254bc6f30ec1 0x42450147978f2e 0x218c41f47c59336 0x20fe15984c90fd6))))) (q (q (q (q (w 0x1cd254cc7210e69 0xd3c1b54a9b8e46 0xcd422a4a9d81fe 0x2a8624d8016953f) (w 0x1fb2551c22b06e1 0x2a4a3f6c2b30f26 0x22fc4554a7b94f6 0x1c4453d4aa58ffe)) (q (w 0x98c1c84a7b867e 0x1852554c42f154f 0x1c545224aab8dc2 0x404081898a955b) (w 0x12cc27484b4955f 0x2ace16a82c09563 0x5a55ac8bf0ffd 0x21bc40149e993d2))) (q (q (w 0x2ae624d8572956f 0x244255dc25d0721 0x1cec5328abd8eee 0x11ac5504abf921a) (w 0x2b0619a82a49543 0x21fa456c8af1159 0x2b164398ac3918e 0xe5a563c68f0d79)) (q (w 0x71a564c6eb0df2 0xcf41cb40d981b2 0x1fae3f582b29597 0x2b364b983c31439) (w 0x2b3e32f82670545 0x1af2568c5110d61 0x13c426e4ad389e6 0x2b56301850f0b16)))) (q (q (q (w 0x2b5e34b832b0d8d 0x1ffc1bd87951011 0x1c443808a93067e 0x7ec080817e8f2b) (w 0x24e649c80168203 0x5a56cc729072d 0x158a56dc13d0266 0xcd41514add8af2)) (q (w 0x26d2570c66f15bf 0x117256dc9f115b6 0x2302571c1fb0812 0x1c7c39848c1915e) (w 0x2b9e242855695cb 0x2ba647f83bb1315 0x1f6a575c41906f1 0x17a2576c7ff117e))) (q (q (w 0x1e6442845e98b2a 0x1892577c80f0ad6 0x8844828af188fa 0xc5413f4af38432) (w 0x2bd6453878684ff 0xb0257bc0090fce 0x20ea57cc3fd0816 0x2bd6264800915ea)) (q (w 0xdb257dc33f06b1 0x17142b04afd8696 0xcfc1bc45618e2a 0x1e42580c71715ff) (w 0xd3c07047918f26 0x10cc16d82c08f27 0xd2c1cc836d06d6 0x213e437884e8867)))))) (q (q (q (q (q (w 0x8841404b03901a 0x2c1e1a882c0960b 0x115a580c4191601 0xf7c22c4b098852) (w 0x1b1416c86bc9617 0x296638e8a58961b 0x2c3e35e8b0d0d3d 0x1efa588cb0306f9)) (q (w 0x1dbc50147bf8f32 0x1e243c380089627 0x1e263cd8a908f0f 0x1152548c06d11d5) (w 0x1a7a58ac3070602 0x13b635f86c509da 0x59a58bc51d0d89 0x2c1c1ca4b1980da))) (q (q (w 0xd2c1b44b0784d6 0x1f863cc87e09637 0xb02407c799101d 0x1e644024b1d84c2) (w 0x201657b82b28f33 0xde23f3c7e70565 0x20ec2644af78dc2 0x2c7e1fb82c09077)) (q (w 0x1ffe3ff88bf0f71 0xdaa590c8750fb5 0x1c5c5754b2385b6 0x2c9619e836e95d7) (w 0xdfa593c69b0c45 0x246a594c717023a 0x22595c1ed03c6 0x2ca23c0c7830f02)))) (q (q (q (w 0x227c3ee47838846 0x159a594c7bb0fbb 0x49419f8b2d9622 0x7d42294b2f8e3a) (w 0x2cce1a883dc9663 0xdde1bf86d706ed 0xdfe4de83a91349 0xdf259ac11f1265)) (q (w 0x12143124b37867e 0x2cee1d187329673 0xdf259ec0ef02d1 0xd6a3cdc79b100e) (w 0x1b2455bc7bd156e 0x25c42e28980967f 0x15341a986fa9683 0x2d1646387d89687))) (q (q (w 0x1c745964b47900e 0x2d261e18736965b 0x21725a5c5490ae1 0x29d62ec84c914ea) (w 0x5fa05dc3090175 0xffc58f4b4d8112 0x1ce61d78738963f 0xd6a5a7c06d11c5)) (q (w 0x169c4964b5194f2 0x2d562a4855696a7 0x201e40388c710e5 0xd745abc6e10c25) (w 0x2d6e1e0873696b3 0x2d762b386df0c5d 0x116c22b8323163d 0x1d8430e836896bf))))) (q (q (q (q (w 0x1cec39a86e70dda 0x2d8606b81108c3b 0x1d8437982d506d1 0x61c41f42d985b2) (w 0x2c0a94b63830a 0x230443b4153801a 0x23062ef856c90ef 0x2d962a785db0ad9)) (q (w 0x1ca40a385510ae5 0x2da60a389e896cf 0x2dae2018a3d163d 0xfe61fc84050581) (w 0xda2202c8bb1049 0xadc1a688258486 0x17402f839696db 0x2dc601c824296df))) (q (q (w 0x5f25b9c30704e1 0x2dbc5b94b7580a6 0x5042b98397072a 0x1dac36e838096e7) (w 0x22bc44f88cb1016 0xfe25bbc883110a 0x2de622d845d085a 0xc9416083f91611)) (q (w 0x18c2584cb79065e 0x21dc3094b7796ee 0x1c0c344821d0eae 0x21ee437887a90ef) (w 0x24c25bdc6850ec1 0x26264c4899514a6 0x115c22e832f14d1 0x221644f888494a7)))) (q (q (q (w 0x180a5bec52b0c05 0xfcc43b4b7f8bc2 0x14ac2ef860287e7 0x21fe5a2887e90ef) (w 0x20125a2c0a116c5 0x6140c1809f0142 0x27e0e981bd0382 0x284452385d71291)) (q (w 0x21e644f88789703 0x2e0e0be802b02f1 0x116a5c2c6550e75 0x2c7c5348b878602) (w 0xcb45344b8987fe 0xc4a5c5c45708ba 0x29a41918b8d815e 0x2e2c1ff8b1f1712))) (q (q (w 0x10b419782c09713 0x2e3e22b845d0852 0x18ca5c8c26b0725 0x10a41604b938912) (w 0x82419680ca972b 0x2e663478760972f 0x19f45cdc7611479 0x117416a82c10d06)) (q (w 0x28025cecb6b1636 0xc0c5594b9f8eda 0x2e8602a863c9567 0xdac1b8834d1565) (w 0x4242ab4ba388ba 0x2e9e21c8452974b 0x2e925d4c6f706d9 0x14dc3624bab8a92))))))) (q (q (q (q (q (q (w 0x1e440044bad8cc6 0x6a40478b628f23 0x15ba5d7c1d3034a 0x1c9431e4bb18bb6) (w 0x2ed61928b1e9767 0x117422d842d163d 0x2ee605480ca976f 0x103a21bc3d7086d)) (q (w 0x8f41b64bbb8576 0x2efe1858392977b 0xd2c1cc8307072d 0x2f0e30386309783) (w 0x10da5e2c7271721 0xdb21ccc3991782 0x2c0ac44379646 0xc041c84b23801a))) (q (q (w 0x2f263038632978f 0xdac5e084330731 0x11f412143998696 0x2f061b685570867) (w 0x2f2e29b86570969 0x55243dc87b0f79 0x116a0aac1570022 0x220a0abc1f914d2)) (q (w 0xfec1604883915e 0xaec20848af880e 0x2f1c22d4bcd856a 0xbc2ab4bc7885a) (w 0x2f462178390979f 0x2ab23e6c8210f99 0x12745e54aad8e1e 0x2edc5da8b8e9797)))) (q (q (q (w 0xffc197845c976b 0x1bcc33e8760976f 0x100c22b836b1746 0xd2c1a781589747) (w 0xcc16e824297a7 0x2ee02c80ba97ab 0x1ac23a7c6830e9d 0x11ac25246b18cfe)) (q (w 0x182e237860a894b 0x1a7a243c469090d 0x19fc568469f8cfa 0x2f5e390873095a3) (w 0x1a3259dc7231675 0x84c12d468d8cea 0x966109825884b7 0x123a2a3c4650a8d))) (q (q (w 0x118c248448f88c6 0x1aa633b86a88923 0x1a9a23ac46108e9 0x1c0454946a78cee) (w 0x2aa60a48aa89527 0x2b3a080c3b30201 0x1c0453d4acf80f2 0xb6620582d894f7)) (q (w 0x2c1a205c46915a9 0x7d45c54ad58e4e 0x2e260fa8b88960f 0x1f3a5bbc71b16ed) (w 0x84411447cf8026 0x1e3e3c780088453 0x223c2c7850011 0x1f8c15940098f16))))) (q (q (q (q (w 0x1f8e3f282b28f17 0xb4a159c7e90565 0x1fc417f42d38fde 0xf5640883d485ff) (w 0x13223f2c8370991 0x20f426447e99072 0x132642084c88fdf 0x16222a3c8490a8d)) (q (w 0x21642c447f190ae 0x162642d85889023 0x1b9241bc8a30dc9 0x22e433d46e5914a) (w 0x1f2646387c88cf7 0xb4a3f8c8c70fe1 0x22fc1ea42d3917e 0x204645f881087ab))) (q (q (w 0x1eba41bc8bf106d 0x227c17f47af913e 0x1ef643787bc85ff 0x1f1a3e5c86f0f95) (w 0x20843d847c79042 0x1e8e45b87a28f63 0x1f423dac8b70f69 0x22dc41747d1916e)) (q (w 0x1e2e45b878a9043 0x22323f2c8b70fc9 0x22ec3c2482f9176 0x1f8e45d87e28f0b) (w 0x19ea3f4c8bb0fd1 0x229c3ea467b9176 0x209e45388268fab 0x20a2419c8a71065)))) (q (q (q (w 0x22643fc48299132 0x2644c80088ff3 0x1fba159c8990565 0x218c3d547ef9132) (w 0x20ae431882a8f57 0x1eb23c7c8630f1d 0x20743fd47ad903a 0x20764f280168ff7)) (q (w 0x5a269c4d3002d 0x11a400b446d88da 0x117e22f801688d3 0x5a235c46b002d) (w 0x133400b446f88de 0x136626c8016899b 0x5a41cc96d002d 0x274400b483d93b6))) (q (q (w 0x21264dc80169083 0x5a42bc9ed002d 0x275400b485993e2 0x218e4d0801690b7) (w 0x5a437c9df002d 0x276400b488d91fa 0x5e46e80169133 0x137200ac01509b9)) (q (w 0x4c26e400f801e 0x13761d28aa88027 0x2dca44fcad50721 0x2c3e748a38e52) (w 0x22961108b588f9f 0x105c52c881f0881 0x88455583588883 0x229e03b8bca903f)))))) (q (q (q (q (q (w 0x22de1a183411009 0x14dc331847d096d 0x10dc01682429173 0x21d440f48bb86da) (w 0x27a240fc707156a 0x28e40078013002a 0x14dc24084b6917f 0x1c9c31e48c78cc6)) (q (w 0xd34349840e91bb 0x2ea41b8836d0c46 0x2962207c6650466 0x2a941ad48fd8846) (w 0x26861a7836c92db 0x11c42ab49b98466 0x14dc33784b493a3 0x276637f89f693ab))) (q (q (w 0x291a4edc23106d9 0x28a24efc77b0eea 0x26424f2c6fd0dfe 0x7024f6c6ff0e02) (w 0x70405181bd168a 0x11061f4844093e3 0x2aa619f8b5114b1 0x115c191832d1729)) (q (w 0x10b422d4aab88ba 0x2aac457832315ab 0xc0c18680c4968b 0x2dce01a836896b3) (w 0xb045b6cb6d069a 0x117422b82d90606 0x94c4024b8b9746 0x100c5c5424d849a)))) (q (q (q (w 0xd345b6836a9717 0xcb419182c096db 0xa1c03080cc8647 0xcb613a821917aa) (w 0x15ca5cac1170f0d 0x3ac0b44bcb8de2 0x2f6e1288bc297b3 0x2f7610982110501)) (q (w 0x2f7e2a8814501c1 0x63e07d818f069e 0xdea5f0c1210f21 0xe525f1c117068e) (w 0xd2c1ce814d085e 0x10bc4a54be58e52 0xe7458d4be7936a 0x2fae371837a97d3))) (q (q (w 0x11d2004c0090f65 0x1bfc30886130446 0x45c072816297db 0x2fc6128863297df) (w 0x125c2574bf38c0e 0x2fde27888be97eb 0x2fe62f385e5117d 0x16bc394814d0ae2)) (q (w 0x3943c74bfb8a92 0x4c00a884897fb 0x93c1be4bff801e 0x3c00988589803) (w 0x1f40664c039482 0x1cc5dc4095812a 0x30161ce84529773 0x3012603c39d0729))))) (q (q (q (q (w 0x46c0b34c05885e 0x184c4ad4c0980ca 0x2e52605c211042e 0x53c42c4b958242) (w 0x15c401a80ff181b 0xd2c1ce836906d6 0x303e2a489b50e52 0x2a0a608c11d06f5)) (q (w 0x3ac5f04c138296 0x2f860b48bef02ce 0xf3421382b31031 0x305e303825a982b) (w 0x2ae260cc41308b1 0x179c2b74ab98296 0x2545dc89e89837 0x307603081609773))) (q (q (w 0x307e0a2814b13d1 0xc725b4c14f16d1 0x2bd2155c2ab0562 0x38c0b442b18236) (w 0x59c024828295eb 0x30863f087bf00ca 0x1fd2611cbe51291 0x138418e868d105e)) (q (w 0x222c3464c258596 0xb2c2708c278fca 0x1ac1414c298cea 0xc7423a82eb1857) (w 0x224c44887fb1056 0xb2c30784e50d1a 0x1fee33a8c268c1f 0x309e18e878b0fe5)))) (q (q (q (w 0x210a616c0250c31 0x2fb23f2c5230fca 0x211420287e908ce 0x9dc1bc47e98a46) (w 0x203c30886190dc2 0x210e4558875116a 0x30be39284990ad9 0x20b2618c2cb0d19)) (q (w 0x94619c4750f22 0xe741b54c3588c2 0x16cc4964c378696 0x27bc4b18be11873) (w 0x2f8634688931406 0x30c43f4867917d9 0x148c4228405105e 0x2e3621a8b8c9877))) (q (q (w 0x203c0b3827b06f9 0x940b44c3d8f7e 0x88c0358619187f 0x310608b81210f0a) (w 0x302c5f686e1187a 0x1314202882f1862 0x1bfc2918c3b108a 0x22ac43a88b50f7e)) (q (w 0x1fe41554c3b8e22 0xaae2ec8a7510c2 0x20d2621c2191649 0x51c42b4c458f22) (w 0xac453a4c47829e 0xbb417583768563 0x3126176837894eb 0x312e10982110505)))))))) (q (q (q (q (q (q (q (w 0x2d2a004c00901e9 0x185207aca350e4a 0x252a60bc283182e 0x12c3194c4d97ca) (w 0x26d462689cc8097 0xbc41758bc2989f 0x314e43c88b098a3 0x1c34303872d0c26)) (q (w 0x2dac1b84c558dfe 0x9dc62a4c57873a 0x1aa425e8bc31862 0x22a45618c510bb2) (w 0x316638686ff0e5a 0x1e1c11184730c29 0xaae2ec885f0556 0x12ec42fcc311085))) (q (q (w 0x48437082ab08c2 0xbac5f1837706f2 0x20bc3fc831d05da 0x203c2ec885d10c2) (w 0xaae4558875116a 0x20bc61e8c311881 0xc7461387f5068a 0x12f426287f98f7e)) (q (w 0x224c6188bec9883 0x316e1118791105a 0x183e309860f0c29 0xde409086e118b6) (w 0xbb41758be306ee 0x21d445a87e1101e 0x1bfc388872d1156 0x316c2638c4098b7)))) (q (q (q (w 0x22d415584c5097a 0x1c4439688ab10ea 0x224c42f42ab8dfe 0x88c0b48791186a) (w 0x203c5f187bf04fa 0x484370860f116a 0xbb4175837706f2 0x12e425f84c30ff2)) (q (w 0x203c3f088750556 0x1c4439688b51156 0xaae4b186ff189e 0x30fa261c82d08e9) (w 0x12f461944c780d6 0x12e461947f9898e 0x1e4443287f90bb2 0x119c61e8117098e))) (q (q (w 0x21d430986190dc2 0x22d445587bf1842 0xb1462787110e5a 0x258c37f82ab0596) (w 0x59c06887908557 0x1fe613e822302d2 0x186442fc4c708e9 0x20ec26488270ff2)) (q (w 0x315c4da47fb8ff6 0x1e1c3fb831d05d2 0x5a40b380e301a2 0x219610c827d0446) (w 0x308620184011255 0x291c61fc403186d 0x31060b180e3136a 0x1f440358473182d))))) (q (q (q (q (w 0xc743fa87f30f0a 0x3d607a8a028fa3 0x44c08a87d118a2 0x30243fd88651882) (w 0x1efc3f088751586 0x1cb445a88ab1152 0x1f4651f89630dfe 0x216460184a10ad9)) (q (w 0x152407f85af0b3a 0x30fc1b480351406 0xd2c1ce8a470806 0x90a3fdc709136a) (w 0x100c61f8369006a 0x26d41a5839d148e 0x1fec4f787d10586 0x183a3e8c275139a))) (q (q (w 0x21d40b386e104fa 0x22ac3df87e1187a 0x1c4408e872d116a 0xaac2e085c90fa2) (w 0x16f42fc86ff0afe 0xaae3bf87790ee6 0x30a025c0490095 0x1e143c6801f014e)) (q (w 0x3d2307c85d10c2 0x1e1c447889718b2 0x22d43d8860f0b7a 0xc5c37f87110e5a) (w 0x29c3d688928fa3 0x7c30c80c30d1a 0x12f43e88223004a 0xc5c18c860f0bb2)))) (q (q (q (w 0x22ac43a88b50f62 0x183e37f87110e5a 0x12ec4f58be10c21 0x3d23d6c46108ce) (w 0x1eb4307850717b6 0x5a40898121022e 0x1efc43a8ac302ce 0x1cb445a88ab1152)) (q (w 0x258c37f8c4f0e22 0x183e18c806d0b7a 0x7c00480910561 0x5a40db81150186) (w 0x1efc3d88c0902ce 0x27343fd872d116a 0x1bfc1aa8a3f13de 0x183c03685bd12c6))) (q (q (w 0x7e3df88b48013 0x4740dbc72d02ce 0x17042e480090e22 0x17dc155806d0c1e) (w 0x1dfc37f857f0bf2 0x26d2004c7730ef2 0x30e452342ab989a 0x16cc4dd42b19406)) (q (w 0x17260f182b08b83 0x9f43708c250c25 0x203c0b38c3d14ea 0x137c23a45f78f7e) (w 0x1ec62708c308c1f 0x223c416860f0c32 0x30ea3e8c7870f22 0x1f443fdc4bf0976)))))) (q (q (q (q (q (w 0x22ac43a806b04fa 0x218637f87110e5a 0x1dcc432c779148d 0xbb45928378982f) (w 0x88c3c387f7063a 0x2c9610c82c504ee 0x309430c84df1869 0x100c592828305d6)) (q (w 0x1f8440789cd182e 0x21d42fb81170242 0x1dfc3bc87731156 0x22d43df816901c6) (w 0x1bfc2bf87110e5a 0x45c09088610ff6 0x21d43b985c90bee 0x1c4439688b51156))) (q (q (w 0x15fc37f877f0ef2 0xab46128c0a8ff7 0x1de43bf87fb055b 0x1c4439688ab10ea) (w 0x2eca3fdc6ff0afe 0x218651a86570932 0x2042592c6070c21 0x1e1c26487e707a2)) (q (w 0x1fe436c86df0cf2 0x186442186110446 0x30d452387ad17c2 0x5a46258121022e) (w 0xc5c28f852102ce 0x17f43fd806d0632 0x1f8443a886d0b92 0x22d445588b30f7e)))) (q (q (q (w 0x15fc62787110e5a 0x1dcc3bc877f0dfe 0x1f4423386128243 0x5a408a806b04fa) (w 0x1f42233cc0902c6 0x1e1c3fb831d058a 0x88c61645c98dfe 0x137c3f887e48f5b)) (q (w 0x184c30c86d90cf2 0x59c0dd827d09fe 0x172406a80d3022a 0x309423387ad1812) (w 0x13143f445c98dfe 0x172425f89e10976 0x1fe461544bb984a 0x12fe44588930f02))) (q (q (w 0x272c4e38af906dd 0x26d4262c34b18ae 0x57414182190b93 0x12fc3d8846701c6) (w 0xbbc4f781c1022a 0x12ec17482ed05d6 0x21b460485fd055a 0x1efc3f087cd10ea)) (q (w 0x22d445588a91166 0x76c37f857f0e5a 0x119e08a8784855b 0x9f411184bb82ce) (w 0x20bc61884e50c2a 0x21d4165831d0fea 0x21c43df8c0910d2 0x59c23387f48cf3))))) (q (q (q (q (w 0xb1413e8223063a 0x21a443a86790c26 0x119e43887bf1812 0x9f40b480e30b91) (w 0x30c427286150432 0x21a443a88710f7e 0x19e657a84c48b93 0x1724309821904fa)) (q (w 0xbbc0e08115097e 0x119c17482ed05d6 0x21a443a87cd0fc2 0x258c43887bf1812) (w 0x302425d446793de 0x1016202860e8977 0x12fe1ce84031635 0x1fd22e4ca3b138a))) (q (q (w 0xb14111831d080a 0x101661286130c22 0x1e1a36ccc090ff1 0x1f240e081150236) (w 0x224c11186d90f6e 0x1ac3c346d9911e 0x70414181150236 0x1edc3dd87c90fba)) (q (w 0x20ac36c861510be 0x13843d88891111e 0x1eb625f8a468db3 0x26ec3e8c5b31235) (w 0x6a43d687e59396 0x1e84409809307ea 0x46c262878701c6 0x1f0c3e481c1022a)))) (q (q (q (w 0x137c33c87b90f6e 0x184410c827d0446 0xbac17786d90c26 0xba415782a705da) (w 0x17f41aa89ef080a 0xc72202c1db08ce 0x19e425d82e90fea 0x864162827d0446)) (q (w 0x12ee27f80a484fb 0xc7415484250382 0x131640b87a70fee 0x206418e82a90849) (w 0x2943d1878d0fe6 0x34c0de81bb09fe 0x58c03584c50f0e 0x148a262cc0902ce))) (q (q (w 0x6fa26fc4c1097a 0x6a426f818b0976 0xb1c141842502ba 0xc7412d82a90592) (w 0x1f043fb88470fae 0x1e1c3c788170f4e 0xe743f242c9822a 0x5a412480eb072e)) (q (w 0x44c164806b0506 0x30244da834b098a 0x6a427180928593 0x211c1fa84df0316) (w 0x1e1c3d087c11026 0x6fc035815d022a 0xbac17782830382 0xb2415782a705da))))))) (q (q (q (q (q (q (w 0x30244da835504fa 0x1efc3f087cd0f8e 0x119c2fe840510fa 0x258c4da89ef03b6) (w 0xab438486d30e1a 0x27320c5c6ff0afe 0x1e3c3eb427d8f5a 0x185414184c704b6)) (q (w 0x1c344da827d0432 0x27bc39681150da6 0x21d44568c0902ce 0x21a443587bf0fc2) (w 0x273212dc6ff10e2 0xa9e1a58397073a 0x30a436c81b50b11 0x1b5430989ef036b))) (q (q (w 0x22c439686d10da6 0x1f6c3ee87e110ea 0x86415382490506 0x1bfc0b3811304fa) (w 0x109213ec9b50e52 0x6ec1e882b31032 0x208c30741bb8382 0x46c0da87810c22)) (q (w 0x88c2e481bb022a 0x4564da821904ee 0x222c2c481890f15 0x184c33a87b11852) (w 0x1b4436986d5022a 0x1f2445989ef0e5a 0x1edc3de87bf10ea 0x30428f827d0f72)))) (q (q (q (w 0x1bfc2bf825b0bfa 0xc5c18c806d03b6 0x17da060c9630316 0x21b40b385fd00da) (w 0x22ac45987bf10ea 0x1c4408e872d116a 0x2409081db0182 0x15fc3bf87790ee6)) (q (w 0x1a5c53440098dfe 0x30c43f688928183 0x30fc61141158cea 0x181c025411b939a) (w 0x1c345e441218e1a 0x62e1a58c068313 0x90a0dac03908d1 0x1dcc51541bb8d2e))) (q (q (w 0x8e011828284b7 0x3c00a80131079 0x26004825a84ef 0x9f6111806b050d) (w 0x215a153c70d1785 0x1f7414242ad821a 0xa1a159c7bb055f 0x280a164c1691652)) (q (w 0x2ac42b42eb8ee6 0x28f41a6834f0582 0x47405489488157 0x38c07d816310ae) (w 0x33404b80ab06de 0xce404a832d0196 0x24ac47481ff0a76 0x25603680611842))))) (q (q (q (q (w 0x2ffa04bc14d0735 0x1de44e540ab938e 0xce446b40fb8efe 0xc5e61c8a0285df) (w 0xdf218ec33911d5 0x1dfc4e6432d823a 0xc5c04a43f58ee6 0x44c07a40958556)) (q (w 0x1a345f686e106fa 0x208c3888281043a 0x6340d340f59116 0x1a3415482cf05a2) (w 0x1f0407a82790c32 0x2fbc3c087871116 0x1efc407806500d6 0x21d445a87c70fc2))) (q (q (w 0x1bfc388872d1156 0x1304283847517b6 0x22a456185bd0972 0x1efc5f787811046) (w 0x1bfc388872d116a 0x3d2154c06b00ca 0xb440d340f58312 0x9e430c868d059e)) (q (w 0x12f42c3847501ea 0x222c154848f0bb2 0x1e04418885d1046 0x2544f78bef0f0a) (w 0x1f843e388751586 0x22ac454880f0f7e 0xaac388872d116a 0x1ac37f85bd12c6)))) (q (q (q (w 0xce422a40f580ca 0x2f9452388d10806 0x69e4da8be7073a 0x5740d183d10319) (w 0x576370837d06f2 0x874049868d17da 0x1c44036806b0502 0x2182049c4c10972)) (q (w 0x9e40d1c6150c0a 0x13f45ed80930492 0x22ac43a87c7101e 0x222c3cf88a91586) (w 0x208c30787870f82 0x1943df8bef0f02 0x1cb445a87e117ba 0x24e03586ff0e22))) (q (q (w 0x1864308827902b9 0x148c26f84e109c6 0x208c3e0860f0126 0x1e143c08787108a) (w 0x27bc2fe809517de 0x1f1c43a886d17ba 0x22cc40787bf0fc2 0x1c4439688b51156)) (q (w 0x19403680f5034e 0x24e37f857f00d6 0x100c085820d171d 0x46c05f893b128a) (w 0x69c1ce8be5148e 0x1bdc4304095936a 0x944523840306de 0xa1407182190492)))))) (q (q (q (q (q (w 0x1efc3f08169050e 0x254388872d116a 0x17cc0ad83f50126 0x1dcc3bf86ff0afe) (w 0x100c52340938ef2 0x1b0c28a8c02812b 0x16bc2ce8c0f01fe 0x8345238a030a76)) (q (w 0xb5416f8b9d0356 0x2db401a8243056a 0xe7404a8be9186e 0x310c1964095936a) (w 0x9440d140bf8502 0x11c405f824904f2 0x100c50185490aae 0x21d438886ff148e))) (q (q (w 0x155c27885b8817f 0x58c07180be81eb 0x203c3df87e102ce 0x47439688b51156) (w 0x6c41fa80950e22 0x9d42f9815b0126 0x1de43b986ff0afe 0x1de415840098012)) (q (w 0x263b9800903c6 0x96a049c01508d5 0x30436340098012 0x192c12d409588b2) (w 0x9ac31c40098012 0x4c42d40bf8d5a 0x3065068015001e 0x46e1ce842d08a9)))) (q (q (q (w 0xe740aec42f08a9 0x243b98a128347 0x1ca45b485708013 0x3fc21b8bc0834f) (w 0x15ca154ca5f069e 0xaae394849b029e 0x155c2ca849317ed 0x51c07f80e116ce)) (q (w 0xd2c0d382ab13d2 0x2920d3c54914be 0x69c4ff42b18f4a 0x2fe42b741a79362) (w 0x1ddc52242d1983e 0x241e8c9c9062f 0x109638d8bda880b 0xa0a233c87f0509))) (q (q (w 0x181c12886151642 0x10040858c368977 0xce40fa8458897b 0x155c2c88bf68983) (w 0x126c4f480ff01c2 0x2d2c2b786ed0926 0x27fc2a48a5f183e 0x14ec0fa8094898b)) (q (w 0x13144a340958672 0x283c2de8a450b96 0x140c31944c78012 0x1c6c303864717b6) (w 0x107c40244df84a2 0xcb41bb8345068e 0xb2c30944e1823a 0x1384367821d0502))))) (q (q (q (q (w 0x203c3f08875065a 0x155a270c8891102 0x2452244e388ee 0x13fe2a48c2e89fb) (w 0x15543b081bb06dd 0x15b425786e70dda 0x16bc2ce88bf0926 0x297c3b78a430806)) (q (w 0x14ec03082750a92 0x283c4ff806d11ce 0x140e004840509fa 0x191c51884ff13fd) (w 0x59c52687828a0f 0x3114247451f823a 0x6f4111804701a6 0xa0c31981610382))) (q (q (w 0x1f7444287bd0f96 0x2ddc405880d0d46 0x28c430382510f06 0x251c27f8423023a) (w 0x279c4af84c513fe 0x140c2838717141e 0x245078a27034e 0x12d2069c4fd098e)) (q (w 0x26a262c6570932 0x145c36180c70d2e 0x2fe42ce85ed0a2a 0x1dbc52185af0b66) (w 0x283c2f9854914be 0x34c4ff853b0672 0x239c202806109fa 0x1daa281c00900da)))) (q (q (q (w 0x18fc36e85078d42 0x292c462824906f6 0x251c3db84230a3e 0x15cc0898c1f02ce) (w 0x1c9438b854914be 0x14cc45f45238932 0x148c4ff45878a4e 0x1dbc52145238cae)) (q (w 0x2fe44ff85af0b13 0x28c4128851f128e 0x34c0d385030a46 0x13f40048a0f098e) (w 0x7d427b80cc8a07 0x60c3c244f797f2 0x16cc0de88311252 0x18cc52187cb091e))) (q (q (w 0x13843b7880d09be 0x13dc4a384230f06 0x28c4323860704a2 0x239c19c853b098a) (w 0x1ac032806d02be 0x279c51b895f00c2 0x57e50789ff0e2e 0x14436283390115)) (q (w 0x161c2f684c50a2a 0x307c3b78a430b3a 0x1c9432b84990ae6 0x152452f85f302b6) (w 0x614023880489c3 0x704111821d01ca 0xa0c3198161037a 0x1f7444287bd0f96))))))))) (q (q (q (q (q (q (q (q (w 0x2ddc405880d0d4a 0x251c211811d0f06 0x16bc2d98bf91252 0x181c128876f1486) (w 0x57c2708a310c8e 0x69c38b850313fe 0x101426384fd01a6 0x279c51b895f04ea)) (q (w 0x34e0048a0f144e 0x2ee20afcac31725 0x239c0c783390a76 0x7ac49489c9128e) (w 0x73c0f181ed03b6 0x260048a0f01a6 0x1d82069c74b0ec1 0xb0457c818f8d2e))) (q (q (w 0x101600981b4834f 0xdda263c80f1111 0x1f62270c167149a 0x5460144f78f12) (w 0x195439844fd9482 0x94423386328a07 0x119e32386070e36 0x2034291c7bd02c1)) (q (w 0x172612483968b2b 0x2e245af830f163d 0x2a622ecc1f5160e 0xc9416045f7876a) (w 0x126c049460f865e 0x1c6c5f840938926 0x19e607f846a8c73 0x12da368c54914bd)))) (q (q (q (w 0x179c2b6447b88f6 0x121c25946d38926 0xc2c13746d59562 0x12d236cc63d0c6e) (w 0x1a0430547898a76 0x12d401784ac8c17 0x1e7e24384ac8f1b 0xdaa3d0c0ff0aad)) (q (w 0x19ac39847a396e6 0x1eb61ef8b7a8f4f 0x243d8c7210f4d 0x126c0a7856e8f8f) (w 0x1f962a8846c8f93 0x2e423f4c3b50e69 0x15541b74435886a 0x1fce1b087308fe3))) (q (q (w 0x1f1c4de80090eee 0x1cea3e3c0090cd6 0x1f1e00487c7076a 0x1f1a3fac11d1279) (w 0xda2004c0090cd6 0x1bb43b087a30376 0x95c1be41bb8dce 0x1fac3f3878f172a)) (q (w 0x1fde12e83928f8f 0x1fe608e841706ed 0x26a3e3c71b0f8d 0xa606480cb0052) (w 0x12923fdc5e316f9 0x4140bf48138a1e 0x183c56a41058102 0x205e5c783fb115e))))) (q (q (q (q (w 0x1d5a40cc14102f1 0x14c5d048438d0e 0x211e34886c6908b 0xe4242ec1410ae1) (w 0x2b242b9485f84d2 0x1dc23648618282 0x21fe333873690d3 0x187e01c861f0485)) (q (w 0x223e0bc805102fd 0x1892219c47f0865 0x10dc12149e19752 0x1cca526c36d141b) (w 0x18243114ac98e3e 0x2c1e425856495eb 0x15ca58dc30f177d 0x14743614b218a92))) (q (q (w 0x2dce02d82709653 0x187a426c84d0c65 0xcc062461f886e 0x212c5618b5c818b) (w 0xe44180827096bb 0x2e2629b86c696f7 0x180a5a2c2091689 0x4942b34b8f8a6e)) (q (w 0x2e4e1d88a8e9723 0x1bea5ceca4b1151 0xd3c0da4ba18c12 0x58a5d9c37106d6) (w 0x2efe0f18bb981da 0x18da5e0c1ed02c5 0x16944e74bc9892a 0x117a5f0c9eb17b7)))) (q (q (q (w 0x185222fc015001e 0x2e925f2c72d18a6 0xdac5d98bed8df2 0x2fc63b989ee97df) (w 0x2040bf4bf793ae 0x7ec0f8819497ff 0x301e39285729807 0x27ba604c47d0aad)) (q (w 0xb7c11f4c0b8eda 0x302e60589ea981f 0x2a0260fc08902f5 0xec41b84a818e4a) (w 0x2f6c4eb4c238466 0x30a624c84b2984b 0x1d823cfc78d0f3d 0x1db45f04c2b880e))) (q (q (w 0xed43d14be193de 0x14b62968602985b 0x15ca61dc79910f9 0x1c842b84c3d8926) (w 0x22843fe835a9883 0x311619f8c109887 0x2b92626c80f14b1 0x1dc44f5465b8cb6)) (q (w 0x314e1e08a72989f 0x15aa327c64f15c9 0x315e2328463024a 0x29ca62cc4231889) (w 0x1742b84c5b876a 0x12842b74c5d8ada 0x203262fc14b0943 0x16c2b94c618f96)))))) (q (q (q (q (q (w 0xd961b2862298c7 0x25ac2bd8251165d 0xf041df898711f6 0x2cbe2328463076a) (w 0x26da632c47d0c41 0x1cec4f78b2f0eee 0xcfc382835a965f 0x31a624e84b298cf)) (q (w 0x31860de8c6106f5 0xd6a635c5e11825 0x192c3964c6d867e 0x31c6388872c98df) (w 0x117a639c5491501 0x1a3c069445f8026 0x31be3888c6e81a7 0x273a22fc9e308bd))) (q (q (w 0xedc0bf4c758b46 0x128263bc0890212 0x2044634c79827e 0x31ee2a68c08918f) (w 0x31f62ed85df08bd 0x202263fc4950959 0x2bbc47e4c81906e 0x81c3014aef8256)) (q (w 0x7f410083c49907 0xcfc20c837a83fb 0x27bc5778936990b 0x119423185dd15df) (w 0x178c5774c878b7a 0x11942318c8708be 0x117e63e89d30b7a 0x203c1bb841913dd)))) (q (q (q (w 0x9440928c5710a2 0xed44b588fb136e 0x117c4c383b90776 0x1c6c2de8c7d13a6) (w 0x27bc5ed8c4e88bf 0x2bbe1da8465936e 0x1b4196811d0b29 0x247446d893701da)) (q (w 0x7f4128820903f2 0x73c38d896b078a 0x23ec4cf8987067e 0x7f41df846483fb) (w 0x11920fecbe113ce 0x2f844f381fd0782 0x277422f860315de 0x2f844f38c750cb6))) (q (q (w 0x2f844f38a73133e 0xfac1ac41fd8a6e 0x11962a88a8088bf 0x277246dc0891175) (w 0x267c3988b2f0e3e 0x274c33581fd13ae 0xed4399491d8f62 0x267e23e84ac926f)) (q (w 0x274e24985270cc6 0x12ba4eec6af0d7d 0x4fc2b780770a16 0x2b9e0838ae695df) (w 0x24744f381fd17ed 0x24762a7857083fb 0x1882597c6f50c41 0x1bd45edc625181e))))) (q (q (q (q (w 0x2fde29b84b697c3 0x7f44f188171815 0x302e07c8c7a93c7 0x4f4627c07702f9) (w 0x31d6455872c98af 0x278a63ec7290735 0x278e0fe8207074e 0x1cda17bc2f70d51)) (q (w 0x29cc4f34c878cd6 0x1dfc4f34bf197e2 0x2fc41d383af136e 0xebc54d4bf183fa) (w 0x26da645c1fd1913 0x2fc44eb877b13c6 0x30924f1cc8b13ce 0x278e4f189eb17e2))) (q (q (w 0x21825f8c10906d9 0x2186394805300aa 0x1ce2612c4cf0bd9 0x1ca45a547398e46) (w 0x32360848c3e9917 0x5ea647c08902f9 0x21d463a48db91b6 0xe7c1198afc98eb)) (q (w 0x324619a8ace95fb 0x2992649c07d095d 0x121a64ac99d024a 0x325e256878d09e6) (w 0x210264cca5506f9 0x27f4009800f002a 0x15c425187e49937 0x2a2a3f2c7250ade)))) (q (q (q (w 0xc841514a8b863e 0x1c9c1c94c9d84c2 0x144402a84a4993f 0x121a650c4ad096e) (w 0x8fa651c0370aaa 0x188416d8ca58072 0x29f2654c623194f 0x1b241bd4cab875a)) (q (w 0x5444646c98d9e 0x32b6485800f0026 0x1e4e2a680ff0f25 0x4a1edc3db0331) (w 0x1cb2657c5250a62 0x29541bd4cb18e02 0x292c092871d1967 0x7445dc4cb59096))) (q (q (w 0x15c09c80b89773 0x2ee05d83a70722 0x32de01a802b0535 0x72245bc8b706b5) (w 0x1a7431341c987b6 0x1bbc204876087b7 0x1c6c281895c8d3b 0xe8c281c9510e12)) (q (w 0x12243c488d29973 0xa0c319831b00c2 0x202c3ee888517ba 0x258c4ae8aeb0c8e) (w 0x32e433587310e3e 0x85c10882150426 0xe8c4a883b512a6 0x117a3c4c3b9129a))))))) (q (q (q (q (q (q (w 0x117e3828211042a 0x234e0b1801f0e59 0x1fda1d1c3a31535 0x5042b947f7885a) (w 0x32e63b6895e97bb 0x4344ed4cbb8746 0x32ee65d896293b7 0x258a65ec77b12a5)) (q (w 0xe8c4af8cbf8ee6 0x330e2d289549983 0x256465d8cc592c2 0x7c0b44cbb9982) (w 0x33063b68962803f 0x18544ad4cc792c2 0x332e03681689993 0x18c2666ccc112bd))) (q (q (w 0xdf2667c80b110a 0x4941be4cd1973a 0x33563758c0899a7 0x38c4aa8cd78e62) (w 0xdf440687bd02c6 0x854109857b024a 0x23c41da895303da 0x256c4ae871b0776)) (q (w 0x330c4ac873b0f12 0x255a3c4ccbb12a2 0x2c9a3c4c78917ae 0x2b943c44cd98472) (w 0x7c422b47898cd6 0x33762a48c0899b7 0x256266fc6cd0ac9 0x257c65fccc3197e)))) (q (q (q (w 0x151a3c4c7891987 0xeec54c45478fde 0x140e65d85028fdf 0x25643c4877d12c1) (w 0x2bc41b38c0899c3 0x2a1a671c64712b6 0x18cc625848900c2 0x1bac38f895d19c6)) (q (w 0x85c4aa87310dd2 0x22143ee83b9129a 0x23c4092837d1016 0x29cc3d889570776) (w 0x84c65d89510a06 0x334a281c66b042a 0x2fc2543c2150426 0x3382625c7370dda))) (q (q (w 0x316c4a945038a06 0x1e2466345038a06 0x2d32281c50312be 0xaa23c4c2070212) (w 0x77c0b442a98a9a 0xd7c1f889149977 0x84410a80e30206 0xd7e281894f0e0a)) (q (w 0x1854309868708e9 0x1c1410b8211000a 0x2d6a663c503129e 0x192c4ae895f0e3e) (w 0x2d325adc6430c8e 0x2d6c4a68ce1877a 0x3cc3d98829198e 0x254c48a81fb06ba))))) (q (q (q (q (w 0x1410a83eb07e2 0x253c3828211000e 0xd7c0ad88750a06 0x256c1ac8955156a) (w 0x1c1410882151812 0x2ad41af8503129e 0x1c1441b853f12aa 0x85410b8503129e)) (q (w 0x140c22f894e800b 0x192c604895a800f 0x30242388cc881e7 0x1c1410b82110aae) (w 0x25721afc503129e 0x30244ad864715ca 0x3ce32180f312be 0x256222fc3bf0e75))) (q (q (w 0x117c4af87790b4e 0xd7c32180f3129a 0xd7407180ed122a 0x14478800712a6) (w 0x84410a88370a7e 0x140c4a78705042e 0x1643a8ab512aa 0x84410a875306b1)) (q (w 0x14281894f0e0a 0x8b41524005956a 0x3ce1d48ccc800f 0x257c10bc7230f4d) (w 0x3ce07989530ef6 0x84c0798cd312a1 0x3ce0028809042a 0x253c4a98b0112c5)))) (q (q (q (w 0x1440489510a06 0xf0466640058426 0x1607988f1000a 0xebc1d38cbd12bd) (w 0x29cc07988f1000a 0x3314002ccc112be 0x3b42d9891481e7 0x17142b286cd06ba)) (q (w 0x253c108821512c6 0x144b089550a06 0x203455a884f0af6 0x23c454381251012) (w 0x25641d483c112a2 0x258a108c73b01e6 0x254c07989590eee 0x336a079c66b0422))) (q (q (w 0x32fc4b04211877a 0x16079895f000a 0x16002871512c5 0x1600287b112ad) (w 0x1fe1de807f02fd 0x1ac2079c13508c9 0x1afc36382138a1a 0xd7e0028cc2842b)) (q (w 0x1b1a22fc54914b9 0x2582232c6950a6a 0x1465c435f86be 0x81c5c7400586be) (w 0x16002896286bf 0x328a281c9e311f5 0x1524620453589e2 0x62632281888ea7)))))) (q (q (q (q (q (w 0x482153c645054d 0x1c9c21a41218c8a 0x1ece37f8c6e886b 0x312a414c6591939) (w 0x75422048f18776 0x11063228c5483ab 0x2ed247dc71d1721 0x1c645ae4915873a)) (q (w 0x229638388a4929b 0x326225dc6470975 0x13542f7494f8e3a 0x1ba431f45eb8bd6) (w 0x191c21245ef8c76 0x19243258a22884b 0x18fe11584be8c77 0x181c11087070c29))) (q (q (w 0x140758bfc92a3 0x101600a840492a7 0x1c343228c7512a1 0x1c044b68cb092ab) (w 0x344025880492af 0xd741ac82ed079a 0x1e6457f837d0502 0x1c6c19f880f0fc2)) (q (w 0xd62402c00504a2 0x1e644028281058e 0x2016128833f0fc2 0x314417d84f70501) (w 0x1094128871b0c8e 0x12c068878e89ef 0xd7430a837d004a 0x1f6455a88751496)))) (q (q (q (w 0x7f419f87070fb6 0x88438d860706e6 0x12e00282510c8e 0x1e64402801b06b9) (w 0x20161b981fd067e 0x184c00e84e508e9 0xa0c402887d0c2a 0x1c1c3f5882b0096)) (q (w 0x13dc30382510c8e 0x109433b8221067e 0x15143724959800a 0x209c23a45458e8a) (w 0x30ca372c4e51076 0xb2c4ac86e50a8a 0x21f430a861309ca 0xdcc0fe8707100a))) (q (q (w 0xa04212867709be 0x191c3198283008a 0x14303871b04a2 0x19de113835c8a8b) (w 0x1b9612980650505 0x1d1639183ad0e65 0xcc634b83310d8d 0xdf2413c5c51399)) (q (w 0x187c5f8495b84a2 0x1cd437586ed174a 0x253a30fc3bb0212 0xdba4a7ca4b1096) (w 0x1af460482430ebe 0x12d446c85110662 0x58c030806d01c6 0x9444a787b702ce))))) (q (q (q (q (w 0x2ac52f89c30a4e 0x167437586ed0e3e 0x2cac4b487310b5e 0x26fc2bd88270b82) (w 0x2f5c4de81250b4a 0x19ac59d899d11f2 0x1cea2e0c9bb0f52 0x19ac2e088278776)) (q (w 0xd7461d86148b83 0xf3c1bc495d8e0e 0x2bdc31843cf879a 0x28c2176c2f105da) (w 0x25ca178c70f0e32 0x257e4d38a17084a 0x28524b0c12502c9 0x289413b425b84b6))) (q (q (w 0x59c0688c3484ef 0x2162068c00502d2 0x26024b1c13f026a 0x43433c496d8c96) (w 0x4a41a3837c8cf3 0x4d407b817893c7 0x1ecc4a788a881ef 0x2fc2543c57d024a)) (q (w 0x5fa506c109141a 0x1be452f4ae5840e 0x116a57bc3b313b6 0x1db45204b3b866a) (w 0x133426c85b896b7 0x172c2e38a1296bb 0x24f42e2894a9723 0x1c444da493d9722)))) (q (q (q (w 0x1db44a54b918e16 0x2ff63b98a46976b 0x30ce38787111349 0x30cc4d8871d141d) (w 0x30ee12f829a9867 0x3106227828f02fd 0x3104625c0890545 0x13b2620c1090766)) (q (w 0xb0262ac2c10616 0x136c03a8a8b1876 0x1be41a780f516ba 0xffc20183f70802) (w 0xecc084837106da 0x136c62a4a8b95ee 0xfdc5ae854d01ea 0x8ac1198af70806))) (q (q (w 0x16c080828d0512 0x424545828b02f6 0x2eac5e940f58766 0x16c07a836b1766) (w 0xa2c0bf817b03e2 0x3d654583b30212 0x155c234807515c1 0x4241b586f9069e)) (q (w 0xa3607a8af70766 0xa34620829515c1 0x3d61d98a8b01ea 0xa3646881e51225) (w 0xa340eb81dd119d 0x3c00a801683bb 0xe4200bc8e50026 0x2292146c42f074a)))))))) (q (q (q (q (q (q (q (w 0x17c2b7429590ea 0x1542b74a8b80b6 0x12645b24af780a2 0x4ac1bb4b5d8e4a) (w 0x11fc6494b658846 0x20d641a849097a7 0x142e685d3107d 0x27e002809e8b9b)) (q (w 0x2eba2e9c00516c5 0x141264b63800a 0x1e060028780849b 0x1e423c2c0050f09) (w 0x143c34791800a 0x1e3e002878e8f0f 0x27c23f5c0050fd5 0x143f649f1800a))) (q (q (w 0x1f9e00287e68fdb 0x1f8a3c5c0050f15 0x1441f47e3800a 0x2ebe0028c26907f) (w 0x452613c0051869 0x1460a4115800a 0x2e560028b94982b 0x22da3e3c0050f8d)) (q (w 0x2f5c4b84005800a 0x30d638f89aa916f 0x96261dc47f0965 0x17b23ebc78f0fae) (w 0x1e1c44b4c418b16 0xb7c16a86c098ab 0x1bc3c0879c98df 0x1e7638f8a3480df)))) (q (q (q (w 0x5400780131131 0x1e442644c759436 0x15862bc85609927 0x18c264cc1ff08b1) (w 0x18c6561837d0dc2 0x327645a88a9101e 0x15c2651cb9d0e59 0x32e62a88729028e)) (q (w 0x16de3b087490b6d 0x12ba65ec22106b9 0xb414e4cbf89d6 0x77c4894cc18546) (w 0x1c3451a4cc383b2 0x3b448f4cc58e16 0x5041d38394998f 0x322a664c6f90dd6))) (q (q (w 0xecc0824c8b8282 0x334e1cf89da999b 0xcfc38e812506f5 0x338e2238b8499b7) (w 0x25ea672c26f0c81 0x14dc35e4ce7866a 0x1d82674c67d0cfe 0x2392675c67d0d06)) (q (w 0x1de463a48e58672 0x28e426d84d709a2 0x110c6758a3d19c6 0x338c32b8ce899c7) (w 0x4244478bee99c7 0x20ec419849097df 0x20ce37687a28923 0x11242238bef13f9))))) (q (q (q (q (w 0x40c4fe483b8886 0x33ac51e83f1124e 0xde44048ab506b6 0x1c04386833f04a2) (w 0x26ba493c88f01c6 0x339c209892718ae 0x28bc2218449088e 0x249e41d899519c6)) (q (w 0x4cc0bc80f913f9 0x5f406b817e99db 0x1f74142806119df 0x26bc1288aff1016) (w 0xcd44bd864919da 0xc543868927103a 0x28bc22484470826 0x249e41d899519c6))) (q (q (w 0x94457f8b470509 0xc54030829912f6 0x10e214cc71b0c86 0x5f4677881d026e) (w 0xafc15e83730532 0x338c51784490826 0x28e439d883b132a 0x207214cc447124e)) (q (w 0x26ba41dc133027a 0x28e414c8b479536 0x2ffa14cc447124e 0x112414c89fd020e) (w 0x94457f4299888e 0x2ffe3358a38924f 0x33b6128811d06ed 0x2e6a678c06d11c9)))) (q (q (q (w 0x110c33e868316b6 0x1a0433e8c648d07 0x2d6e6748a1a8d03 0x20925cdc7131481) (w 0x249c19e8995185a 0xa143ec8a4b06f2 0x2d1c4bd82b904a2 0x1b43068b9b0826)) (q (w 0xce419a801712f6 0xa646568447062a 0x28bc26884d709b6 0x110c3418a3919c6) (w 0xa643238ce68533 0x1cea14ccce3145e 0xa6451284438cc2 0xa6622386831472))) (q (q (w 0x59a340c68113f9 0x198c340468383b2 0x9445434681944a 0x28961288284904b) (w 0x25ea5a3c7731481 0x16944fe4b9b99e2 0x2d1c50d876d147a 0x1dcc63a4b479482)) (q (w 0xb3c1f287ea985b 0xd64309804b09ee 0x1f6455a88751586 0x1c1c11082810fb6) (w 0x2654128833f147a 0x112c1da89af19d6 0x181c33983150752 0x19ce4bd86810c8e)))))) (q (q (q (q (q (w 0xd6420e82cf12b1 0x2ad4389833f124e 0x184c3ec8ac31496 0x181c11087db10ea) (w 0x2dcc1ca47db8c8e 0x2a640604c658726 0x19cc26884d709b6 0x32b25a3cb471472)) (q (w 0x1da45e14ce399e2 0x292c561894f06ee 0x49403682850fb2 0x339e12887130c8e) (w 0xd2c0c58b730725 0x1db425f8a3c8317 0x33c63b4837696e7 0x33bc66681371039))) (q (q (w 0x251403081f102fa 0x203c3f08b65144a 0x1ecc67388b51216 0x2072512c2510c8e) (w 0x4241548ccd111e 0x286c48589fd040e 0x5c51285790afa 0x135c26883150672)) (q (w 0x2d1c520868109b6 0x25ec4d78a731472 0x207652f8a0c802f 0xaf4419876d16d5) (w 0x20cc1218b729067 0x29cc51c80170316 0x18ac14c82bd0572 0x5e52086810c1a)))) (q (q (q (w 0x15941ae8543184d 0x4e44a285d714aa 0xe440898b9b1216 0xa04143824904a6) (w 0x22a43f087991096 0x1cb422084e5116a 0x191c14c831512aa 0x1c1c5a38a410e26)) (q (w 0x26544bd86810442 0x41c5724833802e 0x9c41c8883b0102 0x242c4fe820718ae) (w 0x20cc2bc857d1436 0x2d1c3158299057a 0x20ce3de8bb88533 0x2a6c51c483b9006))) (q (q (w 0x1f6c14042998532 0xa644d782511217 0x5c4ca87070442 0x25ec3408647062a) (w 0x15f465640179482 0x22c44d7872d074e 0x135c26887dd0fb6 0x1bfc389864709b6)) (q (w 0x26bc1d38ce28533 0xa64140828704a2 0x135c26883150442 0x29044bd864709b6) (w 0x5c3398a39168e 0x339c47242998d02 0xe7465689af0afa 0x28e414c89950766))))) (q (q (q (q (w 0x29045a380170ce6 0x134418a897b0d02 0x5fa00bc4db09ae 0x1e2407a4299820e) (w 0x5e19a80168ce7 0x1a0600b865b145d 0x30b23c4caed050d 0x136c3408a3919d2)) (q (w 0x134652084d109ae 0x158a26bc125129d 0x1e4441a44db824a 0x5c32b8a2e8d03) (w 0x1b8c47d401789a2 0x329431044d186fa 0x4a42b248358c46 0x239602d8b748253))) (q (q (w 0x5ea40cc3a71031 0x1af24a2c13501f2 0xe84506497b8a76 0x1dfc51c49958696) (w 0x4945f588fa935f 0x22a442588b5101e 0x28961a58392941b 0x184a517c55f06ed)) (q (w 0x2d6a166c2cd059e 0x2a6e00b89c70efe 0xee467585ad0819 0x1dc439d8a1b147a) (w 0x271c15f82b90eee 0x5c54d8a391482 0x884383890a857f 0x932206c64704a2)))) (q (q (q (w 0xcea126c3410686 0x19fc15c82bf12f6 0xae600b867d057a 0x5c4e3866b135d) (w 0x1dec51e42bd8572 0x27f400b89c70b4a 0xae45ff82bd1436 0xae63768368802f)) (q (w 0x227215ec05f18c5 0x1afa15fc6a90fda 0x19ac00b867d0cfe 0x1dee08181788677) (w 0xd6244eca7906b1 0x2272485c2210e0e 0x286a44ec2210e0e 0xcec51c8a410ee6))) (q (q (w 0x25ee01a823e8677 0x19fc36185370675 0x136a00bc0170cfa 0xe740c5433b8b8a) (w 0x94c24681888317 0x1f9c127878684a7 0x19f652a835c89b7 0x19fe08c81230f21)) (q (w 0x13424d7c3a508b5 0x134609280450086 0x1f4e12c87e30fa5 0x1b0a4d7c42f135d) (w 0x41c0bd49c78a7a 0x1dee0fd877a93fb 0x19fc3c8848d0acd 0x12fc01a81109437))))))) (q (q (q (q (q (q (w 0xe745e84111987e 0x24fa51cc9b31292 0xd5a51ec1ef0402 0x12b2520c22107d2) (w 0x215a54dc6570a6e 0x198c3634aed80ee 0x10b41604b478d1e 0x2d6e00b83950852)) (q (w 0x1a32011c01b0045 0x8844528357059e 0xcfc10d8228859f 0x1db44e542298442) (w 0x10244ce48a58eea 0xe9c0bc4b739232 0x28844da820716eb 0x18a25cdc911139a))) (q (q (w 0x6fa5e8c68f0cc6 0x11620dfc2f305ea 0xbe405342f58812 0xde41e988a0814f) (w 0x266c61f89b485f3 0x22861d9837087a7 0x25221e9c3d3148d 0x1841424beb8b8e)) (q (w 0x86c1f6835697ff 0x18d6128863498c7 0x1af2656c13d10ad 0x1ba43104ce38a22) (w 0x33a6326862099cf 0x8fa675c01d0505 0x1824674469b8d36 0xb0600b82c099d3)))) (q (q (q (w 0x102a3e7c0170f9d 0x5c534440b802e 0x227e00b889e94d3 0x2c7a276c01709d9) (w 0x5c1fc4b1f802e 0x2c3e00b8b0e87f3 0x294a5bcc01716f1 0x5c48a4a53802e)) (q (w 0x2ace00b8ab2922b 0x22ba0abc01702ad 0x5c57c48af802e 0xe6600b839895f3) (w 0x3a5afc01716bd 0x5c5c5400f802e 0x2aae00b8aaa9717 0x4a191c0170645))) (q (q (w 0x5c00a4013802e 0x25600b8094802b 0x17620d3c017034d 0x5c30745d9802e) (w 0x205e00b88168c1f 0x24a584c0171611 0x5c5a24093802e 0x32be00b8cae968b)) (q (w 0x2c72202c0170809 0xd1417c4017802e 0x2c76098885685f3 0x29c448181f911dd) (w 0x3c00a886299e7 0x33de00a885699eb 0x14c42928caf001e 0x14c429284fc99f3))))) (q (q (q (q (w 0x54009886e8a63 0xcd44d74cfb801e 0xcd45db8156935f 0x2243378bf699fb) (w 0x24840fc891299ff 0x313445a4a3d947a 0x29a419a8452989b 0x3c00a88389a03)) (q (w 0x22bc19a8ad49073 0x181c3094ad5951e 0x2d40e481cc9a07 0x19a44f041c9826e) (w 0x3c0098cf693c3 0x341604489d499ef 0x1852683c1e9119d 0x19bc5c44d098c0e))) (q (q (w 0xcdc33782a29a17 0x2a9e09e8aa69a1b 0xcae190832b0581 0x24ca687c11f1771) (w 0x7444694d1183f2 0x34563878d13823e 0x20424f0c23313c1 0x19bc36247418e82)) (q (w 0x32b44d948118a6e 0xf9c1128358995b 0x20e6009883887cf 0xb0267ac01319e9) (w 0x99464f4d178852 0x344668889a69a33 0xcd43378ca11021 0x347603c8ae09a37)))) (q (q (q (w 0x347e11986691581 0x84422e832914d1 0x345e2168d168423 0xa6c1518665048d) (w 0x3304123829c9a43 0x349630784589a47 0x2a3c5bc831f07f1 0x5240a189e887f3)) (q (w 0x10dc5ad839896f3 0x1fdc58f43998696 0x197456447f78696 0x2b261178b268cbb) (w 0x3402593c0871a19 0x22fa551c4011546 0x213447d4d018b36 0x34360928162909b))) (q (q (w 0x1b0a693c5e3117d 0x19943114d298d5e 0x1d442c4d2b8d1e 0x34be02f82729a5b) (w 0xb02698c8910d19 0xdac1b8834d0456 0x27844dc84689a67 0x34d652586c893c3)) (q (w 0x34021fcc20107f1 0x11e43144d018b56 0x8cc15c46298d22 0x34e60c081bc9a6f) (w 0x129258ec1371639 0x34ee25984b70a12 0x216269ec6e90c49 0x58a09bc1370262)))))) (q (q (q (q (q (w 0x35061ab8d3f8ffe 0x9ca5b7cb6f08d5 0x350e15282a10602 0x35160a1814910ad) (w 0x33fa6a3c2f31829 0x33fe29b8d050816 0xfe2682c5330d8d 0xf0c53e43f9874a)) (q (w 0x1c6438e89aa9a93 0x12342458c929a97 0x353e05880ca9a9b 0x35462cc85a9117d) (w 0x8442038a691675 0x104c585421183e2 0x1a5c68b84549617 0x7f259dc3a5066a))) (q (q (w 0x11942434d539956 0x12b414882971a56 0x119629b89d50f1a 0x8a2695cac30a89) (w 0x2c442b2421f843e 0x21cc3f08d2a8453 0x181c110861310fa 0x292c17c4b11867e)) (q (w 0x2c660f58b1885f3 0xb3e55a8875059d 0xc8a665c1eb1995 0x7d4555845b07f6) (w 0x100c0dd4d2b885e 0x2c546324d55876a 0xea44c14b158726 0x199c3984d57876a)))) (q (q (q (w 0x356e35585ee9ab3 0x59210fc21f06b9 0x1a5c5344d5d8ffe 0x32926afc76108aa) (w 0x188431184070806 0x1b9c482868f1732 0x7e44974d618dd2 0x35962e089849ac7)) (q (w 0x183c6b3c6ab0d89 0x1d243a588bf0b0e 0x188c23c8ca51856 0x1944304868f0c42) (w 0x188434d86249857 0x329603b89e88d37 0x1896240823d0c49 0x1b1a31ec05b0c79))) (q (q (w 0x183c23c84050a4e 0x35a631186210e92 0x35ae4b9864b1429 0x35a2625c2651895) (w 0x1a3c5cc80d30dde 0x25b64b68a2a9ad3 0x192c35f868f1455 0x183c45789810d5a)) (q (w 0x28aa6b6c3fb0c86 0x190c4c08d690c96 0x345c099889e9adf 0x191c6b48a269ae3) (w 0x86453d4d738c86 0x4e45e34d758492 0x2445b14bc783e2 0x1d2c59940918352))))) (q (q (q (q (w 0x77c16441918322 0x1b465d4b6380da 0x35a63318d689aef 0x1b3c3658ccf06f9) (w 0x333e31f8d168d97 0x28525a3c537168d 0x47c6884d799ad2 0x35a45154d11824a)) (q (w 0x30660e78c189af7 0x348a6bec3a508a9 0xd5a691c3a504ba 0x34c3074d7f8ffe) (w 0x356e24a8d5a9b03 0xb026b3c5271acd 0x1aac27e4d838d5a 0x361e34b82c09b0b))) (q (q (w 0x2f22652c0811949 0xc0435f4bc98d56 0x340e3238d029b13 0x1abc35e4d8b90f2) (w 0x36261858d889b1b 0x1b9c3748ca91731 0x2482654c6610d1e 0x9242f74d8f83c2)) (q (w 0x1d2c05f82c09b23 0xcfc2a24d938dde 0x365611089b5146a 0xb2257ac64d15e9) (w 0x1592164c06d03d2 0x1940b34b039606 0x36663f08bfe9b2f 0xd626cdccb50f6d)))) (q (q (q (w 0xd2c669421b8436 0x2a9e1d58aa699a7 0x356a314c6630c51 0x191c4a84d5b8cae) (w 0x278e38e89e292a3 0x31c2339c3b30ce5 0x1c5c6424c718e02 0x31b63808c6c990b)) (q (w 0x2f2205fc727017d 0xb2c08a4bc98cae 0x255637f8954822b 0x258233bc7070ced) (w 0x1c6c49349618afa 0x1a062318680924f 0xcea31ac71b0c69 0x1c1c1f3433b8af6))) (q (q (w 0x1fde1d887f687cf 0x2a3a68fc3b11a3d 0x8045844a8f874a 0x8461de82109613) (w 0x283256ac3a515a9 0x118c2484a0d8e3a 0x72600881c88923 0x2a8a67ec3b119f9)) (q (w 0x118c6a64aa38762 0x1b2e38d86ca88c7 0x1342176c25505d9 0x3b468a44d18e3a) (w 0x2c463238b109a2b 0x1512114c71d0451 0x1c6450d45458442 0x74e0e989f09437)))))))))) (q (q (q (q (q (w 0x1f6a4f8c3a71ae1 0x13540e447db8e0e 0x33f60fc8cfc8393 0xbb2551c1ef1545) (w 0x15f468a42ed8e36 0x35363858cb09a2b 0x1192588c7071621 0xd945cc44658cde)) (q (w 0x7cc3fd43658d1e 0x209e33588269ae3 0x367629386af0d89 0x28aa6c5cd8b1001) (w 0x29e44934d9f8cce 0x2b0c3ee85449b43 0x1c8c1d487349b47 0xdf42ad86349b4b))) (q (q (w 0x18d612888091102 0x22041bb855b0c65 0x349a6d3c7191012 0x198c53f4d278bba) (w 0x36ae03b84b49b53 0xf726d6c4c70c65 0x1e6c3db41938326 0x359c180826e8f37)) (q (w 0x205a6d7c6571ab6 0x229c6d74db1874e 0x5fc29a84ae914f 0x36d6246856a9b67) (w 0x79e0f381ed11d9 0x2cb20f6c6af0581 0x49438e884d0dc2 0x36de3508424909b)))) (q (q (q (w 0x2d921fec3fd16d9 0x1c742eb812b1606 0x36e61d98b8a9607 0x19144bb4dbb840e) (w 0x285a31dc63b12ea 0x28d26dec9730c92 0x13f26dfc9810c92 0x370637387491792)) (q (w 0x2bd63048ca715e9 0x329e51586451469 0x2162542ca85142d 0x191448341498292) (w 0x3c2374dc3920a 0x24326e2c013002a 0x29440b14dc78e62 0x4662a1811914a3))) (q (q (w 0x27fa14acab50529 0x34ac49f4dc98cb6 0x372e0ef81d111c6 0xce445786ad0d89) (w 0xce417a4dcd812a 0x2ad4425867c85eb 0x373233ec7b90f6e 0x23ac29d8dcd8cae)) (q (w 0x37366e688de9b9f 0xbd646f82f5123d 0x326a6e8c64b0529 0x2bc26e9c5990b52) (w 0x32a6eac6090ca2 0x2c40e68dd78a16 0x2d3e5a781688163 0x23426ecc0450d01))))) (q (q (w 0x376e08f892f00da 0xa7466082df048d 0x16742d788be9bbb 0xc0e18182c09bbf) (w 0x155c01781b50535 0x2de437c8335196e 0x10bc14683930286 0x99439383a509ba)) (w 0x51b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,419247152002633912475140212974032112369668),(3,70124486732196270763475077),(4,8412530502476195242009),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,1040433780048076967),(15,13909241365938074451976),(17,10920940888539839766533),(20,515044718053547161499015979150),(37,1002839641639843438053548269609),(55,19948751844240868136501252),(63,7121204408760111628421),(72,386578382675321619935310031556661039235089),(73,981902929958592644),(74,9335097442526072922257),(75,74356870862035935812698271),(79,389300641935207681905832873525591345864708),(83,9961593115210722435078),(85,981897982156210240),(88,512564606734553706001419346056),(93,62266801009150399167463567),(95,1044962122311065775),(96,981902380337037398),(98,53198824209243672341971077),(104,693273021172060340957357342726),(105,139103590383803),(108,57429880105953286979477646),(121,127008022667411),(122,8265100717857529208985),(123,7932928713543084351635),(125,138551350992993),(128,869294244422164616),(130,828761847977156741),(136,626461740068109465145184551058),(138,4575283464424686755886),(140,292182262275129476396125159443),(141,7121289989799294664879),(144,13208413748962577801223),(148,846786653651262990050518294547),(155,716156463525953662),(164,6752224486341374673022),(169,963857191877664901),(170,963870386419859607),(171,8301904129064263057567),(174,7121289990349184696479),(175,124828933210833736237334566),(196,13208413748962578186278),(197,609136019684333933426464112808),(199,139104999669933),(200,76471568700152851494854813),(201,75565944255605904046964895),(209,7121289989799294664863),(211,1139548157161939118),(218,108312969494662),(219,2454463750953809558968432324689928),(221,76473671809121789301661864),(223,86441664302022468498087962),(228,67103020661321796974485639),(233,389300641935232441916208542080267184160785),(234,26296534901074886576562205),(238,711654512695975969),(243,702645111263600673),(246,131405532577964),(254,1491011),(264,1139516819939516569),(265,131407076270254),(266,1062977070844739758),(267,2039991),(269,93091568025196665124528169),(271,231997675199934759797019889317968914386248728664227846),(276,232759326963785807757710770198),(294,2150190453584401461496005454520324),(297,108203325431501441642864647),(300,10847144907794660253702),(301,125359358943332),(315,1026940575633997924),(318,89464348029139843910148101),(319,10921269651312637935624),(326,614088082810813631929813033080),(330,126034501659974902867107860),(332,7859141725702904152197),(339,13208413752811003355174),(340,959367887847751827),(341,118211594346631),(342,76170185763930494244798588),(343,15680200863405396246536),(344,14462598659849064669190),(345,10367538570177045381128),(348,1112492474403037348),(350,1108003719927357575),(351,38085258972469627871150124),(352,12483674284),(356,2109588495873503591855074194915345),(358,107598678058756990325727277),(359,8458666062551884109352313714712596),(360,74961333834901890245099640),(361,126034501461787381667758092),(364,1139511872942645421),(373,14228070497),(374,108210298305266000844955695),(375,869294795519344656),(376,136354877857879),(378,76472380379411740574842896),(379,1648386740299874343),(380,1022574140041488761575365337126),(383,128452426897000134244352014),(385,105015844151468),(395,136347495702593),(398,106114751381520),(401,106115355779217),(405,12483698857),(406,93696104699460626340372505),(408,1139538263033618577),(413,103367843486942513972305945),(427,1387141674136010772),(431,123709957873817),(432,136905774579798),(434,76473782507623172875428021),(443,1396149973036613654),(447,9187442420738211446838),(456,855785096552431766),(460,9076626847213997441172),(465,16711606453),(487,11437512783995016241190),(488,136352327729249),(489,7121109814474292248628),(490,126035017979635242799349786),(493,8449626711987856973988),(499,11363649248705133297709),(505,309521885896220999687650746397),(506,12885893217),(508,1013416031312748701),(510,9335079424828760301736),(514,981897982156251301),(517,1013424278723928224),(518,38387195256937462955900969),(519,623990997887383082222459519124),(530,13208364209366676987945),(537,959375034069352613),(538,8523224525002509770911),(539,828761849185280148),(544,4464598511229095051300),(545,16711983288),(559,118211795386501),(561,262474421489161483201370275844),(562,76472897032373089697472681),(563,31133566412661804285370376),(564,108311694327940),(565,109411205955716),(566,116008275722372),(567,124804368744580),(570,178125984538628),(573,1044949476517675141),(579,1026937276964839556),(583,1468220762757849094),(584,32040297760945562395926534),(592,999917328668999815),(594,1035945575865442438),(605,287233222680611878381157646344),(606,959372835784401053),(607,1139516820879220900),(608,869299194304913553),(609,224305472905220),(610,127008023117960),(611,2941239),(612,15053020595190753755202),(614,112709740839044),(616,846844681869239042170750574599),(617,113809252466820),(619,124825059259460919339827225),(620,120406322233476),(621,17613609726801645310645872814238875652),(622,869295344739147911),(623,13208332683068297371689),(624,217896187293743957622208512008),(625,117112082899092),(630,9298230997419579277484),(635,886396201694677381888801579044),(638,119860593524862),(639,127008492937429),(641,548888),(643,115461233888888550155075646),(655,314463368375831114154378469384),(657,15827450544176243048456),(662,1013431975841890449),(664,123709689569406),(666,15302434965),(674,7261835529744121302002566739337220),(675,262470492332655769768214151186),(688,103367843595034403728408646),(689,12617996333166656798742),(692,232759326963731751916120752136),(695,122060220711062),(698,123709488226454),(707,136354073288824),(708,1135043454063018081),(714,11474018942780788867080),(731,76473265962750964663812252),(736,1139547607808778304),(740,9076626847213796114471),(742,2576128491667288936085707345477676),(745,2150128559605231334346751075393563),(748,869295895300268177),(756,1008928926440472731),(757,123160269340830),(759,1071984270166769830),(763,136903627645109),(773,15436906723),(775,12953534641),(782,9335174023510947725493),(783,9187528004530670469273),(786,1044961022799421573),(788,15369609380),(792,8377402724799867251619418779992086),(794,69122249377527100802631781130030170153),(796,108202698242201285109932073),(797,1035953269896061033),(798,74357498236005667501695111),(799,9334921796642577686697),(807,16711999717),(813,2040039),(814,136904701313193),(825,959372835650085017),(827,11363649242107861958661),(828,959376134184804486),(829,14499708363666732302394),(830,5699644329128237377096019750338580),(831,15089828501747556081668),(832,3763487110841554223108),(833,84628054139606348930883592),(838,1639378441399271468),(845,626467786025566774630070681732),(846,1139540463332106397),(847,1135037413527748780),(851,1648378493358686254),(852,1648386740299874350),(856,131407076245678),(868,1396180210076278806),(869,35365138975855109248172054),(872,118211795656837),(873,1108003719927685279),(874,8560316187477793636484),(876,609136625549358428175966994566),(882,89464348038143194538647559),(924,136904768413849),(928,15385147559110341443610),(930,136904768413865),(931,1139547059461750812),(935,138555311210682),(937,1121518367436087446),(957,7859182271293958594710),(960,1751936540138848260),(961,11437553313091718209561),(962,1769950938648330244),(963,1787965337157812228),(964,11400556238304780255240),(965,1751958533056086060),(966,127557309087877),(967,1823994134176776196),(968,1842008532686258180),(969,959366236768223379),(970,36572293687334791498874900),(971,3514653),(972,3547445),(973,10367601624420723245078),(974,136905774579814),(975,8560316187478465282246),(976,959382182505652371),(977,846777897163571333),(979,2040054),(980,16711590057),(981,3318031),(982,139104999022653),(983,3481873),(984,2040023),(985,13872496534515737878569),(986,3186967),(990,3514649),(991,3547417),(993,3416349),(994,84122639777844),(995,3456759802610970293228846808983953707041439748),(996,122060220588167),(997,3514655),(998,3547423),(999,4422080338314117699579800034803847),(1000,1139527816598519836),(1001,262474118076930293647676858374),(1002,3252519),(1003,252559716987521837668862312452),(1005,89767428043307229095829545),(1006,3481897),(1008,3547433),(1009,1769972931565568044),(1010,1040453574142902404),(1011,1783483730447679532),(1012,136905708019893),(1013,1819512527466643500),(1014,1842030525603495980),(1015,136903627546777),(1016,7859200287893102149796),(1017,136904767946838),(1018,7895918079571503816727),(1019,9076667382909313130665),(1020,11437274089914821238809),(1021,123708950970527),(1023,2531609),(1026,4828598639107266825844091419660092787478790153),(1027,2924855),(1031,3547447),(1032,130856984641705),(1033,1035950524204638342),(1035,1139516820946346144),(1036,7932969247039242313876),(1038,564565040962489157164750667929),(1039,126034354072493372836585513),(1040,3187015),(1042,299612623073582792313586130969),(1043,16711590041),(1044,1040432680737775752),(1045,3318085),(1047,3219821),(1049,129660541019333776495550486),(1050,71335183677961894102401192),(1051,126035018231867610875183154),(1052,981897982156013608),(1053,93392766430894901254365206),(1054,1026900988382969956),(1055,262470492037476332793191841836),(1056,116558031536260),(1057,114852565098911131977228348),(1058,9076843046387410083975),(1059,1044961021591658672),(1060,864771401797632064),(1061,3383639),(1062,2109625641027444646751466701504537),(1063,3514711),(1067,1134987379439861884),(1068,80273342496894),(1069,963850593599782998),(1070,9076798001593969991833),(1071,7010591510958125006983),(1072,7932928714642126086279),(1073,819735405523927094),(1074,138546921807969),(1076,950343643813716100),(1078,3514721),(1079,1035908187637710950),(1082,3416421),(1083,123709488226464),(1084,3481957),(1085,2924825),(1087,136905708314808),(1089,3449191),(1090,3481959),(1094,684627416702812184),(1095,828750302635262087),(1100,1008886589873487968),(1102,11474329710398611537961),(1103,8523251547150365327510),(1104,7121289988698641997972),(1105,569517405582540486678446145689),(1106,138551351042169),(1107,8523409185781639872665),(1110,3449209),(1111,139101174472878),(1115,1121523861839069224),(1116,125909182619784),(1117,68915560935102388437680265),(1118,3416445),(1119,1117012568181407864),(1120,9076811512392852299974),(1122,3383679),(1123,125909182128261),(1129,2454463750953809558968432324689940),(1133,68915560935102387431063700),(1134,8560329705973257527462),(1138,828754151395762311),(1144,9187523500931043066009),(1149,103366404595866019574505497),(1150,11437553330685045284895),(1157,11363649245956354228265),(1162,106115154485408),(1166,1108007568822427798),(1171,11437445230550093045801),(1179,1121531562716307637),(1180,711649014467035166),(1182,117658348167263),(1186,7933059319581075726472),(1190,1022571721747150195846537592854),(1191,124825059259460919339827222),(1192,13134545706772720951337),(1193,14942159953224739758086),(1194,36573806527533662142373929),(1195,299617156656059775173943246868),(1196,886396201694690895436865437737),(1197,93696104915636158038614038),(1198,257522057164172478927826354196),(1199,886434589627921210525738639456),(1200,84629271876933285769805832),(1201,968358042658701438),(1206,1026913082473914473),(1213,810742502202318997),(1220,8302039248048467902494),(1226,68916630855267512113897604),(1231,1044961021927227590),(1232,828761848245551251),(1239,869295344739156127),(1244,8449437547607555735699),(1251,1071986468787191953),(1256,117112082432069),(1257,125908511531215),(1258,123708347064456),(1260,125358553636981),(1261,7859141737249454235781),(1262,1062977069301235887),(1263,16912425025),(1264,69217792390001096586739844),(1265,1396163716931960851),(1266,138553766912117),(1268,1116972980930379896),(1270,125356406153333),(1272,8523265057398753271955),(1278,7859141721854412128389),(1286,113944505517487427246546969),(1293,67963718123630520544414784668303507460),(1298,9076653869361651949734),(1303,93695256293359970259755046),(1308,623980117149097099099533393950),(1310,869283245211238428),(1312,93091014645392451370721300),(1316,7121289988699581522068),(1317,3383607),(1318,68915560935102388437680260),(1319,2393542229418190921537392270819348),(1320,2393557092557860895820887300947988),(1321,869298094524858527),(1322,12617996333166656643094),(1323,11437512784544503603222),(1324,11437373172956055117855),(1325,6936791021115222950025),(1326,117112082432133),(1327,117112082702469),(1328,93091568025196665124397081),(1329,93091568047714663261249561),(1330,833231906056503320),(1331,9297884160865784561694),(1332,106115691282591),(1333,7121271962204766388360),(1334,108203214782563847118823494),(1335,9150310206077084893214),(1336,869283249036984350),(1337,2039992),(1338,1396146124343336982),(1339,455608181404255965171851526174),(1340,2548021),(1341,36572293687334791633207316),(1342,16711614633),(1343,1139538264443338948),(1344,127008023134358),(1345,122060220317831),(1346,8486529217774857560160),(1347,299612018352387025176547868697),(1348,1112492474403037332),(1349,122060220457095),(1350,11437512780695877312527),(1351,869298094457823392),(1352,648587618325569545),(1353,11363739315200122454036),(1354,1116976830227611700),(1355,139104060145843),(1356,16711868600),(1357,127008694124740),(1358,959370087072440467),(1359,869299194305118377),(1360,118210855846020),(1361,7121258456903845126292),(1362,3088693),(1363,855784545856987271),(1364,287228385538451353318900097044),(1365,7121289990349184565393),(1366,16643973207),(1367,86321931657268),(1368,127557107761288),(1369,105015844151461),(1370,3416373),(1371,10367592619970448998420),(1372,1108003719927292039),(1373,7010591510958125162646),(1374,83569393803288),(1375,8559973863321799819288),(1376,8560158546095726952584),(1377,3383655),(1378,2941285),(1379,1139541563179573456),(1380,9335097462319832473769),(1381,9076626847212990808115),(1382,8264974595073636040744),(1383,1040432680804884615),(1384,131407076188334),(1385,1071984268623323333),(1386,1139516820879122592),(1387,1139538263033618601),(1388,7932928714643804045462),(1389,689133764974985270),(1390,103367622126017478889357334),(1391,8560158546095726968968),(1392,869295894495019144),(1393,9334921797191997825177),(1394,8301904129062719357064),(1395,1031441426750316677),(1396,1121512867863363608),(1397,11437553318590417354790),(1398,9297848144166145523836),(1399,7933032305682778628231),(1400,1044961022799683748),(1401,574472490396222225785003745304),(1402,71335183686970743228629160),(1403,122060220211335),(1404,139100905971886),(1405,11363716799950899028004),(1406,1031424932129874068),(1407,11437512784544503603238),(1408,11437553318590417379366),(1409,38386641791579700427276319),(1410,89464348029142593159110694),(1411,124825944730198607066185750),(1412,1013416031379972253),(1413,869291495843684413),(1414,130857454665901),(1415,9298230997419579539660),(1416,32644797613767974375989252),(1417,14228103265),(1418,4990042273254063605149242020479144),(1419,130857454403665),(1420,84628386437713650757320721),(1421,9076874545743393079471),(1422,9297875169613139968124),(1423,106115557138606),(1424,1108003720128938134),(1425,963870386419851397),(1426,107598678076773038438522948),(1427,101166412513425),(1428,130857722839121),(1429,864776896871931929),(1430,217903744076384856869003640854),(1431,1062977070777917636),(1432,58337681405931764137058449),(1433,9224227824150620070042),(1434,6715326459403781218327),(1435,11437512780696078565398),(1436,8560320698775009263749),(1437,9335119960524209971369),(1438,84628054238689389224984581),(1439,10367606130769331109908),(1440,963862685744357416),(1441,9224480046622218576019),(1442,9335065917328413089937),(1443,139103590686896),(1444,1121531562716111001),(1445,1108007568553975958),(1446,828755250907390100),(1447,5679629329684939246396497035730964),(1448,11474397264393022095380),(1449,123709353345052),(1450,118211795779732),(1451,107598678076773038303895588),(1452,7047444454062500708488),(1453,74356059178275094828253334),(1454,127008694296791),(1455,7121298997548305088657),(1456,7822122132367738052740),(1457,2109588490735310581554021841141777),(1458,11437553330685045162015),(1459,118210789040275),(1460,9150553435095270719608),(1461,869298644079460476),(1462,8412562077158187901096),(1463,74356280539203979342659716),(1464,1026929028479910053),(1465,9334903781686459678748),(1466,7121267459154894831764),(1467,21103725755664602793293956060455157782),(1469,569509848836932696514374058118),(1470,123709957988512),(1471,1013428127618302111),(1472,1135024764445753439),(1473,828750302635278469),(1474,16711999672),(1475,7121298997547902492832),(1476,129757943177392),(1477,76472970675218802156044448),(1478,71937838568131166416920721),(1479,15101313184),(1480,12214804599),(1481,869298094323605664),(1482,14647012062339038109700),(1483,68009752068147399820951688),(1484,139105000005820),(1485,45340179039300745980985368),(1486,3088695),(1487,138552693219449),(1488,9224480049372071608498),(1489,9334921797192333394068),(1490,959382182505652377),(1491,3914970575181383528456464190668958),(1492,1022418282630906004),(1493,968391031027835033),(1494,130857253478576),(1495,32038895664264827462058000),(1496,1013430327111630998),(1497,7268863942938726662278),(1498,86869808193566),(1499,869295895300382880),(1500,84628054238688839737745430),(1501,9298023808193663434908),(1502,8449437547608159715461),(1503,84628386437720248095547414),(1504,84628386437726844896854036),(1505,108203214782563847118823462),(1506,8523251547150365376687),(1507,7121271975400382390425),(1508,135255434215631),(1509,1130538760830238870),(1510,1135011022027219100),(1511,959382179284066437),(1512,139103590449316),(1513,959381083127947397),(1514,125355601207437),(1515,16712007895),(1516,84628054144112147782762501),(1517,70126147164355531113824388),(1518,9076766473646994022553),(1519,7932901679850289528979),(1520,70126147096801536703266948),(1521,11437512784544503373843),(1522,2454463750953809617551515592458276),(1523,869299739899117598),(1524,869298094457921700),(1525,9297870650066969813079),(1526,959374484917608601),(1527,7859159753297432412313),(1528,7859141737249454194841),(1529,886400735277397602011667947561),(1530,936862535100989575),(1531,127558449922184),(1532,9150589481488032718968),(1533,76473708644076885393006712),(1534,138546787590241),(1535,10921089541962830520358),(1536,93696104699460626541625351),(1537,8043649699386536173714),(1538,58337607596435821894566047),(1539,1040449725517054102),(1540,125908377288852),(1541,125908376821907),(1542,7932924193449842868350),(1543,1067452079008948356),(1544,93696104730988573316341785),(1545,122060220391559),(1546,311992928795602618697247981598),(1547,16912425057),(1548,869298093987192865),(1549,968387732626989206),(1550,10330793692020162609172),(1551,828755250437603476),(1552,869298644079050780),(1553,8449478083853298245780),(1554,1008928925903593630),(1555,342311506240749574),(1556,1044962121572974728),(1557,626472621802645718591222382712),(1558,8265123243004034801785),(1559,127008492937426),(1560,1639378441399271473),(1561,136353804632183),(1562,1121532109115932726),(1563,869298094457921684),(1564,139102516133916),(1565,1044952224826982533),(1566,1108003719927685270),(1567,1139516820879220884),(1568,123160269275294),(1569,2474746160557239841457292339200020),(1570,93696104730988573517668377),(1571,9298127387684947132540),(1572,93696104699460627078701094),(1573,70126220762173494508462233),(1574,13909236878833135034399),(1575,828750302635278471),(1576,108203214755541699464142895),(1577,16711688345),(1578,1652857348336697348),(1579,828762947488784519),(1580,93696437024583479422345241),(1581,16711688373),(1582,1108007568553951367),(1583,999917328669073543),(1584,2393557084698662332589892580884502),(1585,11363433064927097757716),(1586,609136019573626447386241253544),(1587,11363757332347545362452),(1588,1044962120297414791),(1589,123709487833223),(1590,11363739317949035880468),(1591,1071984268623061157),(1592,13872496536165005320245),(1593,127008023158934),(1594,1008926177124515936),(1595,959366237774938265),(1596,999917328669024391),(1597,125908376780947),(1598,7932955736241568268438),(1599,1044962121103302852),(1600,93998484012079937745469490),(1601,1013431975909269657),(1602,11437553318590417379350),(1603,16712122552),(1604,16711606425),(1605,999917329071923353),(1606,9335011874132817518745),(1607,828755250907390102),(1608,1040437629144080519),(1609,262470492037476332790507159556),(1610,475424894619898524779206213655),(1611,8744801651410431770822),(1612,7121298999746992775313),(1613,119860996194508),(1614,933442456991607486040481513494),(1615,8523251547150365376678),(1616,8818588628804915822788),(1617,11474419814281224454232),(1618,1116976830026424440),(1619,1035953267077488745),(1620,9335174033409303806120),(1621,16711606441),(1622,76167972019532010070442038),(1623,123709689569415),(1624,13872496543862660726837),(1625,6937351642940008283642415571984406),(1626,124825059259460919809728537),(1628,122060220588179),(1629,84628054130599149541924872),(1630,93091568209844249846685716),(1631,112713231007880),(1632,8560118009301034123397),(1633,711654505246302225),(1634,15436030071),(1635,954848886466486293),(1636,7933050317332106633369),(1637,84628386437713650757304337),(1638,869294244623491205),(1639,9334921801040758481065),(1640,13909376486572957155350),(1641,959367338091946117),(1642,135805055705236),(1643,1121523865933750420),(1644,9335097462319832539309),(1645,11437373172956055117849),(1646,125908511531156),(1647,103367511535625029246705686),(1648,869287647553724564),(1649,1062977069368598727),(1650,4990062091780815668180820811907206),(1651,1112518865903722692),(1652,129757876101316),(1653,89464347885020807342358533),(1654,93695551328666361425813529),(1655,828750302635253896),(1656,93696436993080272397582358),(1657,869283245211238424),(1658,981897982156128310),(1659,1135026966690889852),(1660,1135030815786934396),(1661,1035947774888738918),(1662,1013416031178530975),(1663,123706400833689),(1664,1117016416471720056),(1665,107598678076772488547999780),(1666,129757943013552),(1667,5756032705080064180249),(1668,107598678058758090038738980),(1669,129757473013929),(1670,84628054391824421409202196),(1671,84628054391823321830498329),(1672,58337386136381010359820311),(1673,20106967047813607907317098882370052116),(1674,299616552193145460409961259033),(1675,106115691372716),(1676,8523251547150365376681),(1677,69521536626559029465325737),(1678,869295894495019143),(1679,1031430429688012936),(1680,455616342612931225477283119236),(1681,4706083587042524787242653369860265),(1682,869299194305134752),(1683,9150598493085333971064),(1684,1062963875161702575),(1685,9334921797192467603601),(1686,6235688627930359955582),(1687,1035937327917416615),(1688,1819522426494091308),(1689,6936804533563708219540),(1690,1860050971695439894),(1691,9113723000093628866729),(1692,86443915016481287933517846),(1693,8560325195776425787526),(1694,1112516666678870180),(1695,11400484171913575448596),(1696,217895582757038166813528211476),(1697,574473698252265855907775185030),(1698,9297983259302731743356),(1699,311992928795602618697113722910),(1700,16711491737),(1701,126456051982423),(1702,13872523567109692391477),(1703,62871780364728738858016904),(1704,1139547060267761784),(1705,16711491651),(1706,76473745681688467896443048),(1707,1121502422502916148),(1708,16712122597),(1709,15503843494),(1710,11400484168065083408392),(1711,76473782331960244600963231),(1712,626472319607922159748987519000),(1713,8301904120267162320926),(1714,1139547607807819828),(1715,127558852665520),(1716,139103590424764),(1717,8412724196295184293984),(1718,626467482465779649082689527913),(1719,76471679380606844566184041),(1720,123708950962329),(1721,626472620400508481267366158377),(1722,50478740939424735659728916),(1723,84628054184644544429195281),(1724,9335061413729053474912),(1725,1139516821214314596),(1726,7121298999747462693033),(1727,1265544484197007380),(1728,1139536612759666865),(1729,131407143190700),(1730,1076487319165960318),(1731,139104127238318),(1732,129757942767783),(1733,93393799696300595745202212),(1734,1062977069368598703),(1735,8264843959344669401113),(1736,1071984270166769703),(1737,76473819464163364680687788),(1738,7261835568130504767088946007318532),(1739,84628054184646193696653319),(1740,15975497418159247663142),(1741,84930507212178157044424729),(1742,127557241798831),(1743,136904835055716),(1744,11400551742402673942569),(1745,8621046651157975999391358970568708),(1746,16711688375),(1747,8437739917780722073242583626604582),(1748,139103590695108),(1749,1044949476048052359),(1750,93998336375069806460190758),(1751,1040445325591249030),(1752,1139516820879048857),(1753,68916446455382418159509640),(1754,846786653983331404975054176263),(1755,13208945173718607781929),(1756,76472970675217152016122009),(1757,76472970819338938034225305),(1758,8486511172590022500448),(1759,1035920281728655465),(1760,9335183031812264394878),(1761,8486529178192438960152),(1762,124809201172684),(1763,1108013061883494424),(1764,15503884408),(1765,5132004285198932490058302759346201),(1766,76473081441264832278159376),(1767,9335092938924499124240),(1768,126034981293335217824931860),(1769,139103322144974),(1770,127008962683044),(1771,67405252188283597323616392),(1772,3763487110841554247684),(1773,50780714243507894331039753),(1774,586853704731351957705168593062),(1775,1139547059462455416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de619a8b3b0d8d 0x32de2d285ad123d 0x37861f183ed0fd5 0x161ab82250009) (w 0x1f5a6f1c01d0c29 0x253c2b284210a86 0x7f438e884b196a 0x27d26f2c12506e6)) (q (w 0x1c1c65e4de78b66 0x1b342a1821e997b 0x7f42e2841d0aca 0x1c741be824f06e6) (w 0x212c66d8a45067e 0x1ee43db8ab51496 0x87e2bd8a37024a 0x120c009801508d1))) (q (q (w 0x195c362424f890a 0x48e0918d96890b 0x253c6f2804d0675 0x365e2e281251096) (w 0x15942b385c31bb1 0x2cd60928b348b87 0x2bfa094c5430251 0x22626ecc4210496)) (q (w 0x4a6f2c0f9020e 0x3002274c4e90a1a 0x884309412d825a 0x1a143478a150a1b) (w 0x196419a8c4a9803 0x345c44f4c4b874e 0x3a4078878e913f 0x27ec65b8de99bc2)))) (q (q (q (w 0x37b619f890a9bd7 0x9b43c689f113d1 0x1aac6ad8495161a 0x37be2ce8ddf0b0e) (w 0x20240ce8ab51979 0x4ac19f8a5918c2 0x37ce6b38dde9be3 0x37c46fac97d066a)) (q (w 0x289c6f789b10846 0x24a438a83df1ad2 0x27240f8894703f6 0x227452c4df7921a) (w 0xd5413a8c2b144e 0x272244ec9b1067e 0x108c44e4df59bea 0x37dc6f789471362))) (q (q (w 0x37d44e4890d03e2 0x12546d58dae913b 0x16746ef85871bdf 0x9d444e8db11bef) (w 0x24344e486571bea 0x15e42bd87770cb6 0x291244ec5f50bf6 0x227632d889d0af2)) (q (w 0x256218bc579062d 0xc1c4574ac5958a 0x377a6fcc45b08ba 0x16c1398dfb9b3a) (w 0xadc123427382f6 0x97c6b484550872 0x41c04889e907be 0x28c13980e301f2))))) (q (q (q (q (w 0x1f0c3e581c10142 0x4ac1c08809101a 0xd544d8833f0846 0x251c15282f1146e) (w 0x2b8c49482490422 0xa8c6fc820311ce 0x24619a80890cde 0x2de43b087490b0d)) (q (w 0x24412e88af1676 0x19bc19a80890546 0x24342818a6512fa 0x1d946d340919392) (w 0x181c4858ab50c6a 0x286128833f0c8e 0xfec3078dfb115d 0x32f2051c6631ad2))) (q (q (w 0x1e646ec812d1bd2 0xf8c4ac8889101e 0x28416385b31252 0x28dc4d8833f081a) (w 0x22bc222885e84e7 0x1d7c2278d288703 0x1a5c68b4635915e 0xe423e1c4550d8e)) (q (w 0x300c008813304e2 0x11243a5835107ba 0xe9c6d883250c1e 0x13942ad81d290bf) (w 0x2544681862f1677 0x232c3e688751106 0x1a843b588cd1192 0x1a5c3b086c30e7a)))) (q (q (q (w 0x11542098d170586 0x377c2c3863510be 0x24a447389470b3a 0xe9c0fd820303e2) (w 0x181c11082731b62 0x28c51387070c8e 0x2724522809104ea 0x140c2fa85fb062e)) (q (w 0x28c451b857b121a 0x7ee44e82f10af2 0x1f746d3843f1609 0x181c1288801156a) (w 0x1ddc6a4898084e7 0x2732178ca65157e 0x340a18bc9110782 0x1d84440868510ea))) (q (q (w 0xfb41f183df12b2 0x246c38382210142 0x16cc4e1899d1382 0xf8c56245038782) (w 0x16cc34288ed1a06 0x28416383df0ec2 0x358447b8707081a 0x140c48388f915e6)) (q (w 0x1c2437486e7062e 0x28613a87310e46 0x9cc49683e91215 0x28ac2d9833f0c8e) (w 0x2843bb8a35136a 0x1c8c17882751952 0x15ec539866b0e62 0x7ec44e83550af2)))))) (q (q (q (q (q (w 0x297c15a82428143 0xff437986f9034e 0xecc6b4837106d6 0x20720fdc0f50806) (w 0x3022139c6eb0dda 0x1a3c23e8663165e 0x2a540fd83d0858f 0x15ec2f9890d132e)) (q (w 0x2612178c0a10af2 0x266a1fec3c10776 0x29cc1fe85038eee 0x187c39d45f5904e) (w 0xed455e88f88bf7 0xbc42fa88f514e6 0x19da050c57b0142 0xd0c61342f181e2))) (q (q (w 0x22b4638461f86ae 0x2076128894e8c5f 0xcfc128879b02c5 0xfb46a3479b824a) (w 0x292c6368cdb06fa 0x58c3dc87b7156a 0x3b43878125067e 0x32f40788544904f)) (q (w 0x202c55a87dd110a 0x1d1a44ec33f1012 0x1d1e65a87b71a1e 0x32c23ffc7ff18d9) (w 0xcfc324825119a2 0x2af629386c2915b 0x2afe3af8b290bf9 0x2245704ac590da)))) (q (q (q (w 0x28c5134af3877a 0x249c597c89d1653 0xcd41de845499a3 0x289c44e89289a8f) (w 0x25f449380a30b66 0x75c0484df98846 0xcd41de8ae31252 0x1d1c4868df904ea)) (q (w 0x10ec05089470846 0x2465188a450b8a 0x2ad44258cdf06b5 0x3b40b187b90f6e) (w 0x1d1e19f812503c6 0x94419f8b2f06f9 0x142c0e64ae392fa 0x1d7c35780b70d86))) (q (q (w 0x2b8c0898b2f9bbe 0x1d1c48681f10422 0x22bc4948a690c1e 0xf7c204840707f6) (w 0x2b8e52285c5155a 0x23429080a70185 0x1f1c41f87ab00ce 0x95c24585411bc2)) (q (w 0x1ebc2b185650842 0x292c4258cb5129e 0x4640b187b70f76 0x1d1c07683ed07c6) (w 0x7bc0fa892911ce 0x171451b89e7039e 0x23609281b1067e 0x32d449487b7177d))))) (q (q (q (q (w 0x23422c84130b66 0x84419a890d024a 0x23452940a78b8a 0xdcc1aa890d0792) (w 0x36042068a26811b 0x104c66840c3862a 0x16cc49480c308b2 0x29c4be808d03e2)) (q (w 0x2ab4050809115c6 0xd6a046ca31148a 0x212c2b28a550d9a 0x2463dc87b7156a) (w 0x243408f80ed1772 0x30e2938634814f 0x29c6d886359bbe 0x17141ef84091252))) (q (q (w 0x19bc56b47ab928e 0x11546ef8d170a4e 0x2ca23d7c335074a 0x2ad44258a55197a) (w 0x3b45dc87b90f6e 0x2b5e486811f12fa 0x2542571c59d10bd 0x21d40e9809f08e6)) (q (w 0x1dac46688c90f9a 0x161c51386c30d42 0x25f451b89e70146 0x28c12244738b8a) (w 0x9c4005809905ce 0x1cf42398113072e 0x16742d786e70de6 0x345c16186970ec2)))) (q (q (q (w 0x2b8c22a8413085a 0x36c41d3820311ce 0x1ebc2d9892915ae 0x2ab41aa89470f56) (w 0x11ce5188a450b8a 0x2cbc1c3c3870625 0x18d405b86af102e 0x183c457842f1bbe)) (q (w 0x2440b1463587f6 0x1eae0f88db08123 0x2d8c1a08c510229 0x289c1108295197a) (w 0x17f429080a31ae6 0x1efc55a8ac310e2 0x1d4466587b90f6e 0x24a40f180ed12fa))) (q (q (w 0x1ebc26088e70b66 0x10bc3d5890d0c6a 0x28c404689b108e6 0x29142e28aad0142) (w 0x2964562880c811b 0x1902051c5c50846 0x80c37b80bb0a26 0x36c41d38c9f0626)) (q (w 0x26c43938d1704d6 0x251c0eb80a70146 0xf7c52285c5155a 0x183c2048929080e) (w 0x28e45786ad07f6 0xa3448687471361 0x1ef466540a78422 0xd5c5c6880311ce))))))) (q (q (q (q (q (q (w 0x289c4d8822104d6 0x2434615874701da 0x29c4be86ad06aa 0x142c0cc81ca8683) (w 0x2cbc05b86c30262 0x4c62ce8ddf0ebe 0x666347864d15e9 0x29a41a081f10261)) (q (w 0x24a430786ad0146 0x102420383fb115e 0x29142e28aad07be 0x9d432c8df48147) (w 0x88433e41318876 0x3b45138d0f0e0e 0xd544868c2b023e 0x3c463141cb92fa))) (q (q (w 0x1a9c44a87850fc6 0x11c36d876b05fa 0x7042b185650a0a 0x2ad43e5884f119a) (w 0x20344078183030a 0x4ac52c8c611012 0x2f221a0c33f0846 0x1a5c3b08ddf0dde)) (q (w 0x26c439384551a2e 0x171431581d70682 0xf72239c9e7146e 0x1d2c1a8859d1806) (w 0xcbc307844913e2 0x26c46d883a708e6 0x4c44be81cb0682 0x251c2d9892903ae)))) (q (q (q (w 0x171451b89e7155a 0x4c6051862b148a 0x253c00084210fa5 0x58c3db8d97196a) (w 0x3b40f183ed07c6 0x18ac2e28a37014e 0xa344d8812504ea 0x58a000c211121a)) (q (w 0x359a053c125043e 0xe6c6ef824904fe 0xcf452a86570226 0x2ad442587dd197a) (w 0x332c3dc87b70f76 0x10bc26088e700da 0x88405389b10e4e 0x30ac07681e3144e))) (q (q (w 0x16cc4948355121a 0x72467240a792fa 0x1b9c377850b0a12 0x10c434b87610d86) (w 0x1eac0f8845914d2 0x1ae46fb41cb8d56 0x72c307874b0ec2 0x405387ab1bbe)) (q (w 0x28c09885b31252 0x28452285c5011a 0x3b40484001955a 0x190c317408d823e) (w 0x1abc55f86bf10d6 0x16742d7875f09fa 0xe4a051c559127a 0x6d42ab86eb0df2))))) (q (q (q (q (w 0x4cc0b7816b0536 0x345c12e8aa71576 0xef405189b515aa 0x24b40eb808d1222) (w 0xf7c2048407115e 0xcd44a58559127a 0x29e3228d7a8147 0x2de2098cc4d18e1)) (q (w 0x16bc27e866f0a4e 0x104c09889b50b3a 0x1c0468a89111a8e 0x28c61c80a71296) (w 0x4c6095881c8147 0x16bc55f86af09f9 0x183c0eb816b8b3a 0x10241fd88af125a))) (q (q (w 0x36fc39688b310da 0x252c51a80a30e02 0xa9a10fc559127a 0x74c35081130b92) (w 0x147429086c31af6 0x1d8437386f30bfa 0x104c68b82c30d2e 0x2b8c101845511d6)) (q (w 0x34544888db1074e 0x27bc51f870103ae 0x28d44a58559127a 0x26d410f8c391b7e) (w 0x1f34561886d0262 0x1cb445a88a91166 0x28d405189811b7e 0x156449e87010142)))) (q (q (q (w 0x3772051c7731296 0x5c1de86bf0d1e 0x21b40b541d38cb2 0x74c6b6872d1166) (w 0x1ab40eb808d1222 0xfec457892d0c1e 0x2841ef8409080e 0x156449e870106aa)) (q (w 0x23605187731296 0x16bc2fe8d85162d 0x1efc438816b8b3a 0x5aa0e9c1d71a1e) (w 0x26d452c880d10da 0x24446a384131896 0x196419a81d703a6 0x195c0b541d39872))) (q (q (w 0x356a10fc0a10ee6 0x96c13fcb050492 0x13f410f83151b02 0x1dcc2f9859d0b5e) (w 0x87c0eb892c843f 0x22cc3f0886d0b66 0x26046b7872d116a 0x252c051808d03a6)) (q (w 0x1c040508559127a 0x190c660408d8ee6 0x44c0a188d310b2 0xe9426e825d1576) (w 0x3b40f18827136a 0x101c457892d14d2 0x28fc380843b0812 0x2f9c6be40a38362)))))) (q (q (q (q (q (w 0x24b40f18827136a 0xcd448880a30b66 0x6c451f843b0422 0x74e3578abc8147) (w 0x16742d7875f09fa 0x1dcc45783fb0c1e 0x2f9c26088ea8423 0x10ec07688271996)) (q (w 0x2c12146c1b1147e 0x104c6bd8459062a 0x1eac4da8251124e 0x78c146447383e2) (w 0x1efc3f084731222 0x36fc39688b5101e 0x11ce4c08701146a 0x794488831d0395))) (q (q (w 0x16bc10f84fd03c6 0x22cc3f0886d0b3a 0x11cc6b7872d116a 0x28405189810e02) (w 0x23410885b3125a 0x360451541cb8ee6 0x104c2af84590312 0xcfc128892706fa)) (q (w 0x24440f887ab136a 0x203c3df8ac3051a 0x36fc39688b51152 0x7964c08701146a) (w 0x7c43d581c91b5d 0x16742d7891109fa 0x1cb445a87bf051a 0x16f42fc81e51ade)))) (q (q (q (w 0x8442d9892d0396 0x1dcc04680a31302 0x2ab405080010e02 0x2361fa83d08003) (w 0x20cc40640018002 0x1e6a051c12b19b6 0xd020e4c0ed03c6 0x7320e5c5c503ae)) (q (w 0x2bc05881c70bd2 0x1ecc09888a8815f 0xcd41d884548163 0x2c60588d7a8263) (w 0x38c37f8c231455 0x1edc45481630e5a 0x4c44888413196a 0x29c058898101ea))) (q (q (w 0x29e09584030e1e 0x16742d78d5b09f9 0x1ecc454894f0492 0x32d4433816a8163) (w 0x196409889110826 0x100c2f980f5066a 0x1afc66c8d8282d7 0x18243268d8101a6)) (q (w 0x26040588a2b0d1e 0x4ac0538a3502d6 0x24b40eb84030be6 0x234a053c99b0b66) (w 0x8e412d896d0dfe 0x47c22a8d17199e 0x38c10689110672 0xe7425f8915191a))))) (q (q (q (q (w 0x75c05389b507a6 0x252c2d98403125a 0x15643a8899b127a 0x1c3c00080a10be6) (w 0x212c65940a78ee6 0x1cb445a88a9101e 0x5ae20980b18e1e 0x71e37f864b0161)) (q (w 0x1cb2053c0a70119 0x7ea0e6c6cb193a 0x2c620f2c99b0f8a 0x1efc0f28911024a) (w 0x260447587b3116a 0x100c2f981310982 0x8ac1b442119336 0x794488421f8762))) (q (q (w 0x62451785f3104a 0x22d4454880f1586 0x87c4c082510f66 0x10ac21881a70de6) (w 0x100c108841314d2 0x1fc431341e59336 0x100c0f28d7a8423 0x1bcc10f41e59336)) (q (w 0xec40988d5f14d2 0x36e2146c403066a 0x2c646e7431d83e2 0x1efc18e8911024a) (w 0x260430687b3116a 0x16742d78d84863b 0x1a3c3268d810d7e 0x79451a831d1456)))) (q (q (q (w 0x7964cd828d0806 0xb6616c8d810485 0xe7425f81a3021a 0xa340f289b507a6) (w 0x2843a8899b0806 0x23405387730002 0x79608481fa814f 0x1a8c15841fb8be6)) (q (w 0x1dac3c281c10d4a 0x19403687cb119a 0x203c36d854300d6 0x33b4581851f101a) (w 0xac608f842304a2 0x14bc0568073018d 0x115468b82dd1bbe 0x43410689e90672))) (q (q (w 0x30fc25f891501fe 0x279c15889b1073a 0x25f420189470b66 0x195c6f940c7921a) (w 0x1edc58c88e70672 0x47c2e38423196a 0x14bc35586c285bb 0x115468b8ddf0d2e)) (q (w 0xe7448a820d0672 0x31c51882dd1362 0x17cc4be81fb121a 0x24a44a381d70b8e) (w 0x1f3a063c4030b66 0x8c428d89e900aa 0xad4187830d069e 0x132c699836b06e2)))))))) (q (q (q (q (q (q (q (w 0xadc21c41d789aa 0x1c43e781fb856a 0x75c07f810d13d2 0x377c26584d50a5e) (w 0x2e4c098820d199e 0x31c07a83350762 0x2342f58a450806 0x2842f98559155a)) (q (w 0x405389970b66 0xecc0848ba2818f 0xce46a741d783e2 0x59c473806103ea) (w 0x253c3db85871632 0xb7626a812504a2 0xd2c0d187a305b1 0x100c146839d097e))) (q (q (w 0x12246c8894e85b3 0x1d842b487b70d72 0x239c3a5806d1632 0x149c24283390c1e) (w 0x49416e8a310d56 0x24340f182d91362 0x377c2e2897d03ae 0x234522828d0806)) (q (w 0x265c2d98929018e 0x60508001014e 0x1cc2053c7fd1215 0x1d1c47940c78cda) (w 0x1d1c47741d7922e 0x1d1c48342dd9226 0x1b5c59f431d924a 0x29a048c09102c6)))) (q (q (q (w 0x9440928923129e 0x29e19f81d70e8e 0x249451681cb12ed 0x72e384879d1286) (w 0x2d921a0c89d124d 0x24444768905113a 0x75c16e80a704a2 0x24f41ef8409063a)) (q (w 0x108c05140a78ab2 0x24bc48b8a650147 0x8c65e42dd9302 0x340c43e87e10f32) (w 0x1c1c32382211622 0x248a18ec251067e 0xb7418e8d610392 0x1c2421d872b0e5e))) (q (q (w 0x1c8c0fe871f0396 0x1d842d9868514e6 0x1c7c38486e7014e 0x2dcc0768090814f) (w 0x21ec5dc41cb87be 0x16cc34289191a06 0x1c1c11081cb0ec2 0x26ac4b3811f03b6)) (q (w 0x29c49988f71352 0x10ec37387230e3e 0x29e3d38559127a 0x198416ecca90e61) (w 0x29e62980a707a3 0x19dc17987c71b2d 0x2ad4525894f196a 0x4640b187b90f6e))))) (q (q (q (q (w 0x78c1f683e3024a 0x25d447981d701da 0x26045a08979122e 0x7f419f871d0ab2) (w 0x1a43c341d786e6 0xb2c20e87e7175e 0xa0c4f1812d1bb2 0x191c44e831d15fe)) (q (w 0x1c7412887db081a 0x8841b981fd067e 0x195438f8dc680d3 0x23b44828069120e) (w 0x10ec39589091222 0xa0c035854487a7 0x1f6c1108647110a 0xdf449689231016))) (q (q (w 0xcfc38e82510392 0x34fc65e43f5824a 0x2494215c0ed03c6 0x4941fa865b1446) (w 0x16cc19f81d707a6 0xf4e10b896683af 0x2ba1facda511ed 0x29cc03088d7089a)) (q (w 0x200c3de81691996 0xd5c534860f0226 0x101c1fd88af0396 0x10ec2f9855907be) (w 0x78c07689b50b8a 0x130466588d6815f 0x1a5c14a8a690f72 0x3b405787610d0a)))) (q (q (q (w 0x88437387231232 0x2be1e987a70c8e 0xfd405782171351 0x1c8c61a40af83ae) (w 0x75c05787a70397 0xf4462980a70b66 0x2be2fa8000814f 0xac40ebc65b1325)) (q (w 0x29ca158c715130e 0x76c15883d39aae 0x266c2e280010142 0x22bc18880288563) (w 0xcc404a86c50812 0x16bc0fa83390a76 0x1edc3358b1911aa 0x75c0928251129e))) (q (q (w 0x23d4158893107a6 0x25944cd85c5015e 0x25600080a1014e 0x29e4c0877712d1) (w 0xcfc18e87ad1215 0x28ac3bb89c0815f 0x270c3bb8a3483af 0x26743bb89b48563)) (q (w 0x249c21e890a87a7 0xfd619f880f0f32 0x20bc0258c311609 0x139435488951136) (w 0x254421284df09ee 0x27341fa887d1112 0x191c1108251067e 0x1a43e8404b863a)))))) (q (q (q (q (q (w 0xc7433a804b0eee 0x464483d30ea2 0x12c1e881d68097 0x29c000865b0562) (w 0xf14539404b812a 0x12c04a800106e6 0xf4c10b80008097 0x5a2025c0950096)) (q (w 0x140c4c243d19afe 0x12e04a804b07eb 0x2f0204ac3bf14f9 0xcfc1f480ed156e) (w 0x273448881251872 0x1c1c6a48cab07a6 0x4025809503ae 0x10843e3443d8142))) (q (q (w 0x2ad45258cb50cee 0xfb41f187b90f6e 0x3b43a381630232 0xcfc38e891b1656) (w 0x16cc09289c50b8a 0x75c21e877711f2 0x28404a83d31aa6 0x40258d491956)) (q (w 0x11f467387a68233 0x19b408c81d78d1e 0xac208cc0010096 0x12c04a81190cb6) (w 0x12c04a83f50002 0x1b7c6d6404b8002 0x17ea08ccb2d06fa 0xf4e48882b18776)))) (q (q (q (w 0x13843dd843f055d 0x1b8c08c42af82ce 0x12d42448119909a 0x18403688eb0a76) (w 0x19ac1da89cd055e 0x944092871d14e6 0x191c0eb8a2a855f 0x405082af0c86)) (q (w 0x12c2d9892d03c6 0x75e2d784fc8143 0x4050865b1469 0x28410b89b48143) (w 0x12c1e989810002 0x131c21240a18002 0x1cd430e8d54855f 0x17041e9c403076a))) (q (q (w 0x12c00080a10eee 0x602580010f52 0x12e00085a51441 0x112c3af81d3115d) (w 0x149c32b8dee8143 0xe9c4d38069142e 0xfd64b98a190876 0x1efc2608d7711c5)) (q (w 0x1cb449f88b5085e 0x240c2be8d1501da 0x31d405083f50792 0x16cc2ce85af1242) (w 0x25cc50a8d6b0e02 0x1c54000898f143a 0x23f2050c5a50096 0x24fc1fac35914f2))))) (q (q (q (q (w 0x116c4d38a69067e 0x183c20383df102e 0xcfc1fa443d87f6 0x884061843c87eb) (w 0x269c47e893e8187 0x37c221ec81714a6 0x175c55a8cbd033e 0x104c404833f07ea)) (q (w 0x115c21e89a7127e 0x88438a881714a6 0x108c6f883f4833f 0x175c1108715134e) (w 0x10f63938bc887eb 0x2c5436184130a0d 0x1cf43a58bc90c1e 0x1d8437386ef0de6))) (q (q (w 0x181421e8a16887f 0x8843428c011a06 0x2314293843f087b 0x1c5445588a910ea) (w 0x29c41fa85d71ad6 0x28744f6819f039e 0x10fe4c78973142a 0x1f8418a827f10bd)) (q (w 0x10f468b887d08aa 0x29b213fc9730d2e 0x220c68189511676 0x232446587cd10ea) (w 0x1a84161876b119a 0x2c5436184131a2e 0x1d2c5e4860f142e 0x1b9c37786f30e7a)))) (q (q (q (w 0x1cb4293827f0ec2 0x175c47183f5087e 0x275c38a8a710406 0x73c1108d6b1432) (w 0x285450e89ed033e 0x2d3a101c98f12e6 0x22d46888d2b0f7e 0x345439688d3127e)) (q (w 0x80c481857d01da 0x31d4061819f039e 0x16cc2ce85af1242 0x25cc50a8d6b13da) (w 0x1c54000898f143a 0x12e2d280a10096 0x16742d781d318e9 0x1a3c1fd88af0c1e))) (q (q (w 0x1b0a050c60d1af2 0x183c69440c38a2a 0x14ac0cfc3fb115e 0x12c2d280a083a7) (w 0x1dd4510404b8002 0x2874101c9bf0143 0x12e2d2804b0002 0x285c4af87631049)) (q (w 0x2f2413fc9a712e6 0xe743d1824287eb 0xfee201834b097e 0x24fc4718a690981) (w 0x1f3a21ec1d103be 0x238c2938daf0672 0x10f40b3806100da 0xfec4d3827f024a))))))) (q (q (q (q (q (q (w 0x100c2d9892112e6 0x2b0c45a87bf18ea 0x240c2be872d1152 0x1bfc3ba89bf03ca) (w 0x1c3c0008d6b142a 0x38c08f816284ff 0x30fc1ce8dcb127e 0x1b9c37783f505b2)) (q (w 0x9fc15a82b7034e 0x22d445487bf1586 0x794481857d0e5a 0x24842ce85af18ea) (w 0x1bfc6b5870f0b66 0x28843ba89bf142a 0x7960008a1d0096 0x35e213fc1091491))) (q (q (w 0x794101860d0806 0x12e0258001143a 0x4ac2eb84230161 0xfd62be8d1283cb) (w 0xfee2eb81d114a1 0x3672025c5a50095 0x167463a83350cde 0x359c542443d8b5e)) (q (w 0x149c3e1443f8c86 0x1b12239c3350cde 0x149c6b384b515a2 0x31d421e866f0112) (w 0x10f619a85af0b3a 0x269c153876519b5 0x924130825d142e 0x1abc21880b70626)))) (q (q (q (w 0x234a05bca21066a 0x203c0928cdb1832 0x1c3c2be8cb1116a 0x269c1d2815c890b) (w 0x2b0c05b88af090a 0x22d4454893f101e 0x15f40768cb11a2a 0x1c3c4c7843d1206)) (q (w 0x16cc4908a150dfe 0x16bc2ce8c75087e 0x269a05bc001066a 0x24fc667857d03ca) (w 0xa3451081311206 0x10fc05b840301ea 0xcd42ce85af18ea 0x287450a86ff0096))) (q (q (w 0x149c25a40b78002 0x287405b820282bb 0x16bc63a40b78002 0x2774160428d8b3a) (w 0x1bbc3a58ac90656 0x22ba195c6650d1e 0x2e64101833513ba 0x1a3c332828d0656)) (q (w 0x12c0008a1d016e 0x2de0768c6c8097 0x324a048c11f0121 0x12a0c3c1870306) (w 0x49408c404b8b4a 0x100c1d88d368233 0x10f612881188657 0x336a21fc0d7021d))))) (q (q (q (q (w 0x1c6421e448596a2 0x2bc53c8b00887b 0xf0437389bf1442 0x263c1288a730f4e) (w 0x32241588973134e 0x16cc49044dd9a92 0x9441be889d09c3 0x263c38c8125067e)) (q (w 0x196c50b897307a6 0xf4e04a8da5134e 0x1b1425a831517fd 0x1a84244828d0a4e) (w 0x1f744428bc30c66 0x288420c83771016 0x49412886070cd6 0x240c1e989bf12e6))) (q (q (w 0x196c50b871909ba 0x13de000804b142a 0x12c27b8217134d 0x298c49044f78002) (w 0x32144048ab50b66 0x140e0928707067e 0x1ea44d3898f1442 0xf4c4df84f71956)) (q (w 0x285c50a84dd1206 0xf4e000804b0cb6 0x199c39886e914fd 0xf4e02583d308fa) (w 0x240c4c78503137d 0x25cc56687a9077e 0x1cec510872b0c8e 0x190c3988723134e)))) (q (q (q (w 0x285423e8a7e89bb 0x1cc450b86e909ba 0x41e986430cb6 0x1ac436140018096) (w 0x62d280008097 0x2a4c1ac812d1bd5 0x273c1108dd9067e 0x81c6d843598e1e)) (q (w 0x27fc68a8cb687a7 0xd5a26ec00111fe 0x11641ef8409198e 0x137449d81f9085e) (w 0x25bc1108287062a 0x1cb445a87990fc2 0x447f89ff0e1e 0x24ec1fa8cb689bb))) (q (q (w 0xb6661f82d901c6 0x1e64407835912dd 0xd66387872d116a 0x374a27bc6ab1ba5) (w 0x199419a86c70a56 0xbac4fa45038d1e 0x326a289c0010a0b 0x1b1c2da85a10a4e)) (q (w 0x1a418a8685123e 0x25bc4fd840d063a 0x24da28ec0010876 0x196c4fc455f9aaa) (w 0x36944d1851d0ad3 0x280c335855f1316 0x44fb851313fe 0x35a420182dc8a27)))))) (q (q (q (q (q (w 0x141400089ff0cce 0x280a16ec0010a26 0xb74289c9bb0eee 0x27fa16ec00113ea) (w 0x25400089f505d6 0x44fa851305ba 0x374c45389f885bb 0x23fc2d6891f00d2)) (q (w 0xb744fd83590afa 0x27641b98a030876 0x44b789f70c96 0x20943b1842480d3) (w 0x125405a851a86b3 0xd644fc84f71b5e 0x22a45618dd30bc6 0x15f40f2872d1276))) (q (q (w 0x1a44c58dbb11fe 0x14dc4b789d90c96 0x280c38a89f705ba 0x262a034c3730002) (w 0x19ac2af89f90a3a 0x27dc03489ff1b92 0x9f2034c0011406 0xf7c22c8a1b062a)) (q (w 0x10bc37183431126 0x32f4167835703f2 0x247c68a80ed1276 0x254422084e50b5a) (w 0x15f432589cf0ea2 0x21d416e8da513fe 0x2d6000896f0442 0x24ec68b8d0f05e9)))) (q (q (q (w 0x237c6e682090662 0x27e432b84dd00da 0x1efc4558537016a 0x212c45a87990fc2) (w 0x23fc2be872d1152 0x280c38a89d907a6 0x268c6d289ff0c96 0x25bc4fb82dd00d2)) (q (w 0xb644c540b58002 0x23fc4ec864b016a 0x268c6d283d313fe 0x27dc501871500d2) (w 0x1a616e800112de 0x35a45a38325115d 0x280a034c2dd00d2 0x1a44dd80b58eea))) (q (q (w 0x368405742cf8002 0x122464b86bc815f 0x221421286330d42 0x2ba409283771016) (w 0x29cc39886e7015e 0x280c20c866b0a6e 0x27e4323860704a2 0x1c7416789ff1b92)) (q (w 0x1a44dd82dd12de 0x27fa16cc00113ee 0xb644d182cf042e 0xd9465442cf8002) (w 0x356422186e70dd2 0xb3c05a89ff0cce 0x1a600080691376 0x1faa167c20719fd))))) (q (q (q (q (w 0x336c12a878f083a 0xe9442089a3019e 0x12cc6ee80790106 0x11c41248489091a) (w 0x2b0c30882a714da 0x894113880f10ea 0x110445a88ab1152 0x27ec4e783551962)) (q (w 0x19bc19a89d90e1e 0x181c47f857d0d0a 0x268a153c9f70c8a 0x33f43e1893b03ca) (w 0xa9c4c583b10806 0x14dc4ec89f70c8a 0x2044350866f1712 0xb3c47f857d066a))) (q (q (w 0x1a450187751376 0x374a153c00105ba 0x19bc15389f91ace 0x280c3ba89bb066a) (w 0xa9e03482dd0002 0x202455a8a63196d 0xcfc20c870719b6 0x280c4d1898b1376)) (q (w 0x23fc3a287a9077e 0x27fc6a4867114fa 0xb7400089f7054e 0x1ba423242a780d2) (w 0x37246ac844315a2 0x1af419080b513fe 0x140c3478b471376 0x1a415386690a6e)))) (q (q (q (w 0x340a000c00105ba 0x195c6b340698d0a 0xb6623b8c74854f 0x2f1a16ec1e31a19) (w 0x2fb413f42f5874e 0xd661368c9e84ff 0x207a1b2c3b317dd 0x1376110890b0c3e)) (q (w 0x2f6227bc06b0cfd 0x41c42c450380d6 0x14760858aa28a27 0x157e334847d0961) (w 0x168659e82271bc5 0x4c62018ccf0261 0x5222dac66915e1 0x3c23641498286))) (q (q (w 0x17266b189688b83 0x12b22f4c1251909 0x24422f5c4b700aa 0x15f468645f58f8a) (w 0x17ee07688d28bf3 0x5f430ec0f91a59 0x14cc007461f9706 0x7440b346278a4e)) (q (w 0x2cca31ac11f0c5f 0xccc59846418852 0xe7c3938a248667 0x504540465584ca) (w 0x19f600a846a8ccb 0x2ef233fc08113f9 0x15242b646a3821a 0x1ae639487a68d4f))))))))) (q (q (q (q (q (q (q (q (w 0x27ea00fc01f0e59 0x1dcc51d8a190b4a 0x28fc35c8a370eda 0x115235cc9ad1416) (w 0xea439d42898512 0x11541ee860e8d97 0x136e12584da8e6b 0x28a21eac18507a9)) (q (w 0x1cf650f8a011172 0x183a3a2c71718b1 0x2edc529815707ee 0x1d961838b868e8f) (w 0x27ca3cdc11d11a5 0xe9455d47ab8002 0x1b40ef801e8f5f 0x1c5408f83fa8f77))) (q (q (w 0x1f0e3808d1487f7 0x1f1656a839d1715 0x74e5cc868f03a5 0x8e468b8d8108a9) (w 0x1f461ce84bf0806 0x17fc4f98cb90221 0x1f443e285ad0b4a 0x2a0413847c58002)) (q (w 0x51c5ad8397056a 0xd4c00887290aa2 0x1f4e2d289f28fa3 0x247a3e8c0010fa2) (w 0x1ef40b080ed1612 0x124c2b647f18fbe 0x9346ad89f8903b 0x1ee455a8cbd1ba6)))) (q (q (q (w 0x2c2448f80ed02c2 0x273c3f882870632 0x8845a288df00da 0x1fc414182490c96) (w 0x24ec42081d90032 0x1b4089814d029e 0x192c1108b4511be 0x642ba8dd28033)) (q (w 0x27dc4c58a9913fe 0x1ae44f988ff12de 0x1f443e283730002 0x37443dc40198b4a) (w 0x1d84036868502c2 0x82422686f111be 0x180c089856d039e 0x177c29285750926))) (q (q (w 0x1ca465b8dd301da 0x25bc4fb898b13fe 0xea42d289f311fe 0x6600087c50032) (w 0x124c2b686f103a5 0x27cc3948dd30bbe 0x662d280190002 0x166427884731935)) (q (w 0x20c26941d3874a 0x149424984af0f92 0x74c6e985df1972 0x9360308ae083a7) (w 0xd6c40187bd02c2 0x2aec1c98113067a 0xf7c22288af04ba 0x262c38080ed03a6))))) (q (q (q (q (w 0x73c1fc891f0e52 0xe9454c89ff15aa 0x4440a38b5a83a7 0xfe40e9834b0c7e) (w 0x16944f988ff0e52 0x660008019074a 0xe942228abb115d 0x74e28886c28223)) (q (w 0x2072143c70b1425 0x2ee446844738bbe 0x1efc4698cc3119e 0x1a0a31fc72d116a) (w 0xf4c00c468380da 0x1f163948bdc87a7 0x2bfa3e4c5a51935 0x88425d47d1973a))) (q (q (w 0x207665183768fe3 0x1f22296c5df0a59 0x81c43b85990b52 0x134c2cc87c8904f) (w 0x12d433184868f93 0x169457b84af105f 0x1f2465780130bbe 0x2f2a3e4c5990126)) (q (w 0x16a43e448338dce 0x213600a800f0f93 0x165242fc00b02a1 0x24ec65b874501da) (w 0x16562d2898b1346 0x17b2433c0010b11 0x21ae2b785730b26 0x21c60a7814708d1)))) (q (q (q (w 0x58a05bc3f1016d 0x462441c1670036 0x46638e8257091a 0x32a449c57f13fd) (w 0x16342dc48958412 0xfbc10d489b8aae 0x8f45d48b388437 0x10c0228632914f)) (q (w 0x15b2090c12102ce 0x183a464c6ed0df2 0x7e44d748cb86a2 0x121619f848491a3) (w 0x23561d88b1f1a65 0xa0246bc66117b5 0x1f8410e8d030596 0x23b64558875116a))) (q (q (w 0x19da47ec6490e59 0x1c1c55a887516ae 0x368c4004227844e 0x2dfa33bc33f0ffa) (w 0x2acc22e490983f2 0x177c62e445788ae 0x24be2ed8c5c9227 0x24de1cf82630535)) (q (w 0x11ba4afc1070aad 0x15c462e813515ce 0x1e124bac6f50dd2 0x3024587498781ce) (w 0x1bac39183c50cf2 0x1d4421d87310e76 0x13f424b85110cd6 0x26b62cb85a30a62)))))) (q (q (q (q (q (w 0x26be4da833f12b9 0x273e52287a91335 0x27663be8001148d 0x10146c2852718dd) (w 0x12dc29d88ea93bb 0x27ee030806d13e3 0xad416a82df0429 0x1cbc2ab843313fb)) (q (w 0xd9c3d386eb0e3e 0x321a397ca031336 0x29cc5224a0b9512 0x1cbe52289cf0e5e) (w 0x12b43c6847d0489 0x165c298866b135a 0x26b61aa85a5148e 0x252c4e7c1f90ff5))) (q (q (w 0xcfc38d8251065a 0x196c52589b5146a 0x27341ab87fd1b4a 0x291c07689ad07e2) (w 0x169c2d284fd125a 0x260410c85a30b2e 0xd843d349ad9222 0x1c6c128837d024a)) (q (w 0x196c4da8a35067e 0x335a50dc9811b4a 0x3bc6ca8a2b1b3e 0x1f74442835d01c6) (w 0x2024405833f156a 0x369432d8a1b136a 0x24444c082190e0a 0x7262bd81c89437)))) (q (q (q (w 0x22741964a258e36 0x2f5c3698d9f1296 0x289450983610a92 0x28d419f871b04a2) (w 0x196c49684fd136a 0x16cc2ce85af1b4a 0x26044e68a1b148e 0x1b4e4d68a211222)) (q (w 0xd843ce81c91369 0x24b43d387090e46 0x26b451089111302 0x16cc3be8a468393) (w 0x26b451086d30392 0x11f45f041c9948a 0x1b4e33089fc86c3 0xb544fe8d850d7d))) (q (q (w 0xea443f479d85be 0x1a44310487f8e46 0xd8460449ad8cc2 0x91432786d286c3) (w 0x2472327c355047e 0x1bac3d346d38bca 0x193c01c81070aae 0x5e20e4ca450392)) (q (w 0x4de09b817d0c3a 0x4dc083802d02fd 0xb6c5d3413783e6 0x29120bfc2b5056e) (w 0x91a30ec1c91a92 0xe4604864f93fa 0x286e37583550aae 0x193e1aa847d0c9d))))) (q (q (q (q (w 0x13ac087859f09f9 0x12cc25b8011092e 0x286c01a864f1a76 0x1c7c53e82930522) (w 0xa4e06383550e42 0xa4a327c0390c9d 0x72652281c90c3a 0x2162149c57b05b9)) (q (w 0x13f216ec1450296 0x724397461d8bca 0x14ec5bc41c99406 0xfc422e8a47041a) (w 0x19bc19a819b07be 0xd44160471f874a 0x2b844fe825d16b6 0x5a4089806118e6))) (q (q (w 0xd5c40187bd1772 0x8641d287290e3e 0x19bc4a580ed02b6 0x2a4c08e883a8e5f) (w 0x24f4048483b81da 0x56c38f872f1426 0x26d42f9894b01da 0x252c10c857f1076)) (q (w 0x1c7e3948b5a8123 0x2ee468781131426 0xe4c13286b08e5f 0x152439484731022) (w 0xf64397857d1426 0x345c22a8bcd0822 0x641d2819b06aa 0x342a0cdc33502b6)))) (q (q (q (w 0x252c19a819b05be 0xfc41ab88030f7a 0x28840ad8019148e 0x6610c80ed0122) (w 0x14dc5fb84c50c9d 0x284c0b080610cde 0x20ec401857d0f7a 0x644da8a93023a)) (q (w 0x8644a580911442 0x1440a8401981da 0x12bc16e80d70e52 0x13f4298857508e6) (w 0x15242d185970126 0x274c2ce81d68123 0x15d20cdc779148e 0x2442cb84fd12c6))) (q (q (w 0x66c51040918b46 0x337423e80350122 0x15ba0cdca030392 0x30320ebc5110a2a) (w 0x18f436c43d9828e 0xe401a85568823 0x24327c2450c7b 0x1b664c085490ab2)) (q (w 0x1b64488863d12c5 0xd45aa46d98a92 0x1c9424f88c08e5f 0x24f62cb800e9183) (w 0x2d7427e4a1b8b46 0x1b6451088c10b46 0x155404846d98a92 0x23ac10480cc8123))))))) (q (q (q (q (q (q (w 0x12ec1e5806100da 0x11cc29884711512 0x165c27e80910aae 0x26d416a82db0b46) (w 0xf6412282431222 0x1524395821912c6 0x26045ea8a2b0dfe 0x152431e86d9146a)) (q (w 0x14c601c8b548123 0x24488463d806a 0x288431e8963048a 0x2464c085590122) (w 0x1840bd83b30119 0x26d45408a350976 0x24445d5899508e2 0x9141aa80090bea))) (q (q (w 0x15242ac872b0432 0x2444c08a2b0dfe 0x18f450181c90336 0x177c250463d9406) (w 0x165c07f84fd10b2 0x1cbc12285570b46 0x168c20244a18a92 0x1b6654185df0bb6)) (q (w 0xe412280ff10b2 0x24431e8a210942 0x1cbe501819b0392 0x138c2cb85750809) (w 0x2884250872f132b 0x15240e480910c7a 0x2652048c19b1406 0x351c48844a18a92)))) (q (q (q (w 0xb6c2bf8439011a 0x91c63882b5056e 0x10e64da872b1336 0x1cb231ec3b7183d) (w 0x10e431e89110afe 0x15cc2b787290bce 0x331451586ff0926 0x216221cca81194e)) (q (w 0x15c424d86ed01c2 0x18f62c585910ade 0x21d44558439080a 0x28d465386070c2a) (w 0x152410c8a8108ee 0xe42388a2b0dfe 0x288221cc4a11442 0x165c2ce84a190ca))) (q (q (w 0x265634f8d0a8e5f 0x19bc4ea879d051e 0x1cb42bf8a210b4a 0x181c30a88751156) (w 0x1bfc10c8a35194e 0xa2c2f7479d9456 0x197c2858515096a 0x24c202879d09fe)) (q (w 0x2e4448884770e5e 0x11c421c887112c6 0x181c5f2428b8072 0x329c37f8a35198a) (w 0x11dc2ed8092880b 0x257221cc57f1442 0x24442fa83ab1596 0x122431982490872))))) (q (q (q (q (w 0x152439485730ae2 0x24414580e30072 0x21cc5618cc51406 0x86451a86070c2a) (w 0x66c51586ff08e2 0x1b6451043ab8392 0x17d407f857f10b2 0x24414580391336)) (q (w 0x1b6650181c90336 0x28d41d58607135d 0x38c2388a2b0432 0x7240cd80910516) (w 0x24421d5c6d91406 0x128c21c885901f2 0x152439287e50ae6 0x10e465383aa8873))) (q (q (w 0x10162028a2a8757 0x280c0cd83ab0515 0xeae0e480910072 0x8641d58c730809) (w 0x280c0e4819b08e2 0x10e6303895c8757 0x1f5419682590c8a 0x1ff416187e71496)) (q (w 0xcfc123841b083e 0x8641aa87951526 0x15fc4ea8a2084b3 0x38c51586ff11a6) (w 0x1adc2f746d98516 0x190c65382a3096a 0xd9c49681d10db2 0x14412c899b0216)))) (q (q (q (w 0x216401e805d00b6 0x26d45c889111296 0x21c44b182dd01ae 0xa2c07183ab0226) (w 0x280c51f84710072 0x9d40cd8a2b0392 0x162c27e42598122 0x12b4145c5270a66)) (q (w 0x190c653849909fe 0x44c071863c8757 0x15fc0f581b7003e 0x14cc5c884fd1442) (w 0x12b45b385270a6e 0x2b44637463d8a92 0x1e8412346b7856a 0x18f424c84a90d6e))) (q (q (w 0x1e448888eb10b2 0x1840168089010e 0xeac51586ff0a92 0x167443243ab8cde) (w 0x124c2998a2109fa 0xeac25984b717ee 0x66c04882590cde 0x13f2048ca030392)) (q (w 0x21dc2d1819b8b2e 0xeae30f8b7484b3 0x187e54e826310b1 0x18f61a587f70726) (w 0xe3c0e8824d036d 0x195431e894b194e 0x8ac1188d170292 0x291c37e870f0466)))))) (q (q (q (q (q (w 0xe74089857d0002 0x309a126c4bd125a 0x24521c7c8d301ca 0x94c343838f039e) (w 0x86451a84051a06 0x260425e892d0226 0x2b0c4558875049a 0x1bf4387872d1152)) (q (w 0x15f45018001148e 0x28ac0e480911426 0x52458f87a2871f 0x10d61ce834b086a) (w 0x54c1fa80e31499 0x1c3c1c784351296 0x56c0008a470dfa 0x12f4496839d0696))) (q (q (w 0x7240488a13049a 0x1de4510438f9406 0x16c66a8392886b 0xfd40718c7b10b2) (w 0x8f468b81491296 0x1bf4387838f0472 0xe741a58001148e 0x24450984bd125a)) (q (w 0x21621c7ca030392 0x2fc1ac8b1f153a 0x8e411e86091a2e 0xe3c321896d1b7e) (w 0x284c1a5839d049a 0x93650181c90122 0xd6642c80d718f5 0x2b821c7c60911b9)))) (q (q (q (w 0x1741c78dbf074a 0xe3e321805b00a2 0x13f41a8874d0325 0x2fc5e486910582) (w 0x345c304872719d2 0x8d411d81531b7e 0x56c1c783590072 0x2e2451041938c86)) (q (w 0x99419a8ddd0ef2 0x64c4b68ca7074a 0x284c0008a470c86 0x37e06f88588327) (w 0x8ee07683f106ad 0x8ec49685a70869 0x64c65888b50f32 0x4523870f0432))) (q (q (w 0x64e4cd8a130afa 0x288446888b90481 0xb40a98a470ef2 0xb6c509815b0002) (w 0x724048824d0326 0x73c00c43599406 0xfe422d8019925a 0x1de45108335071f)) (q (w 0xd640a4823f074a 0x266c0c982db1a2e 0x284c0008a47049a 0x5260e48a030122) (w 0xe9419a88d1071d 0x8fc01688b88327 0xb6c68b81930482 0x211404541939336))))) (q (q (q (q (w 0x22e43938609005a 0x190c6df84c112da 0x343c658894b17ce 0x200c55a87bd1156) (w 0x291c38782190476 0xdcc2be815b0002 0x2a3a120c99b16a6 0x90446883f90032)) (q (w 0x291c3bc8a210326 0x66509899b0002 0x8e444f4193922a 0x9061ce8dbf12da) (w 0x252c03681f511d5 0x15f438783f5003e 0x82421a424d839e 0x924141806d11d6))) (q (q (w 0x38c61b84450722 0x1cb445a87e1049a 0x8644c081930482 0x452386fd0e1e) (w 0x24b41ce8a130afa 0x187a0c9c019097a 0x345c55d8391163e 0xe740c9822b0462)) (q (w 0x72450181490032 0xec414440198122 0xec454e88591a3a 0x24b20a4c2311406) (w 0xdac071810b07ea 0x22d4407837b067a 0x291c37e870f0e5a 0x64e092857d0002)))) (q (q (q (w 0x252c0c98c91194d 0x21640a4841314d2 0x24450981c9153a 0x8cc5018019136a) (w 0x5261d882310456 0x210a0c9c64309d9 0x1e441bd84c90dba 0x39440788bd008a)) (q (w 0x28342ea85cf01d6 0xfd40db88b51156 0x7440c9872d0162 0x104c534830f1296) (w 0x1bf438789ef147e 0x28ac092857d148e 0x1394613404587be 0x28d420284410327))) (q (q (w 0x39403084d11052 0x49410c88d3036e 0x212c45a880f1456 0x1bf4387872d1152) (w 0x284c2be8001148e 0x116a120c1c90122 0x1141d88241039e 0x2c7c18f8401125a)) (q (w 0x26d4119822b0292 0x24450980010032 0x15343d040458392 0x17bc42c84a70483) (w 0x2b3c00b88290d5a 0xc7c0228643194e 0xec40a48b1f07ee 0x280c119822b0462)))))))) (q (q (q (q (w 0x286c51040178392 0x45238d670ef2 0x342c5104045866a 0x11412382df0ef2) (w 0x45238ca7066a 0x20ec4a540458c86 0x169c148892d02ae 0xcd43bc8a211172)) (q (w 0x15f40008a470432 0x1164cd8045045e 0x1340db81b30ac5 0x30543e387d709a2) (w 0x39c07783ef07ca 0xdf45498afb05e6 0x203c3cc884b19b6 0x11465888b51152))) (q (q (w 0x9d400b899b067e 0x1c3c10c89ef147e 0x280c0008a470dfa 0x284c092843b0afa) (w 0x72400c89b50122 0x3bc1f284da802f 0x2a4c57d821b01ce 0x1bf4407879906fa)) (q (w 0xb46074045867e 0x288423e88b919d2 0x22d4658877912da 0x266c4568a35008a) (w 0x1c3c10c89ef147e 0x4942be8001148e 0x12540cd40459302 0x11f43108a9b0d22)))) (q (q (q (w 0x36fc4b68a210c12 0x1c3c39687790c86 0x39e0008a470dfa 0x252c27e85dd0c05) (w 0x59c31a8495039e 0x14dc49689fb1536 0x291c3bc8a210b4e 0x12c20a4c57d0002)) (q (w 0x5220abc49d00e6 0x11f431081498d22 0x190c6df896d0c12 0x22d43df8981024a) (w 0x9020cdc57d01ce 0x315435441b388fa 0xa0c0e68a7500d6 0x94424589e30502))) (q (q (w 0x4942be870f087a 0x55e29d8156849b 0x93451a814919d1 0x11f40d98859007a) (w 0x8644f7823d0cc6 0x28820a4ca13024a 0x55c4758b191536 0x12420abc49d0cae)) (q (w 0x6ce2b285670a02 0x277436f86870b06 0x11c423b86150c32 0x2c01e824302ae) (w 0x28ac4c08219147e 0xabc6570c56 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(2,419247152002720570091537204958547650068484),(3,70124486732196270763475077),(4,8412530502476195242009),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,869287647889047577),(12,869295344470442009),(15,2454463750953809558968432324673544),(17,10920940888539839766533),(20,515044718053547161499015979150),(34,4320598954772920954078557039419417),(37,8707899145068238733486),(52,107603142224867123278454820),(55,19948751844240868136501252),(63,7121204408760111628421),(70,16644571233),(72,14429757566),(73,981902929958592644),(74,16711688361),(75,74356870862035935812698271),(79,389300641935207681905832873525591345864708),(80,123153423269953),(81,314463369556499307610327195673),(83,105564391350312),(85,981897982156210240),(87,626473221542612510257459929129),(88,2454458795566506023752210066104342),(90,14228070465),(91,93091900341310668878880793),(93,62266801009150399167463567),(95,1044962122311065775),(96,981902380337037398),(97,1062972121566273712),(98,53198824209243672341971077),(99,16712122537),(104,693273021172060340957357342726),(105,139103590383803),(108,57429880105953286979477646),(111,806227355420885118),(115,113646886113424557443055703),(121,127008022667411),(122,8265100717857529208985),(123,7932928713543084351635),(125,138551350992993),(128,869294244422164616),(130,828761847977156741),(136,76471679385118693416771734),(138,4575283464424686755886),(140,31435871735624142365597703),(141,7121289989799294664879),(144,3992214526894900011516717763042365766096855047),(145,84628054391816724827807751),(148,103367511432038939214929939),(150,93696104843578564000686087),(152,1139516820879220905),(155,557137399767478620890680467582),(164,231996580779867594884831932941911167895233260469690393),(169,963857191877664901),(170,963870386419859607),(171,1199858331389978517754524663029229815625713070857098162566833920745494),(174,127557241979016),(175,124828933210833736237334566),(181,3874239850849662227978777560277014),(191,477900472467266630536622506142),(195,2150128559605231266784510059003908),(196,13208413748962578186278),(197,609136019684333933426464112808),(199,139104999669933),(200,76471568700152851494854813),(201,490930293943975942),(204,9335092958717722132648),(205,527413236269120311392282796057),(207,9335115465172194959549),(209,7121289989799294664863),(211,1139548157161939118),(217,465525886210969630486191036779668076412934),(218,108312969494662),(219,2454463750953809558968432324689928),(221,76473671809121789301661864),(223,86441664302022468498087962),(227,2454421654342791547861161648398358),(228,11073994872),(229,136905774383158),(230,2454463749140420897131271312162838),(233,1062963875161890992),(234,26296534901074886576562205),(235,131406069620886),(238,711654512695975969),(242,314473344264642980203125465119),(243,702645111263600673),(246,131405532577964),(253,105015575683230),(254,1491011),(257,123158188204128),(264,584376917884760118676226982052),(265,131407076270254),(266,1062977070844739758),(267,2039991),(269,93091900318791571029205033),(271,7121289988699581685929),(275,126034501659974902866935813),(276,232759326963785807757710770198),(285,11363757328497979400217),(288,117111143178387),(294,28319894905098046183636214082739114674313970786310),(295,1031444175731146949),(297,108203325431501441642864647),(300,1013428127953846398),(301,125359358943332),(313,74659582035868850941395097),(315,1026940575633997924),(318,89464348029139843910148101),(319,7859195787042723635353),(323,117655865319510),(325,14966988926),(326,1139533865322922080),(329,84628386433217747979804692),(330,126034501659974902867107860),(332,7859141725702904152197),(339,15503843504),(340,959367887847751827),(341,118211594346631),(342,76170185763930494244798588),(343,11474370266437979136041),(344,1121513417351692441),(345,10367538570177045381128),(348,1112492474403037348),(350,1108003719927357575),(351,38085258972469627871150124),(352,12483674284),(355,139103590588564),(356,2109588495873503591855074194915345),(358,107598678058756990325727277),(359,123708011520153),(360,74961333834901890245099640),(361,126034501461787381667758092),(364,8265123246852460290144),(366,968361341193584766),(373,14228070497),(374,108210298305266000844955695),(375,869294795519344656),(376,11363649242107862032389),(378,869295345141801113),(379,1648386740299874343),(380,1022574140041488761575365337126),(383,128452426897000134244352014),(385,105015844151468),(395,1121498020497063960),(398,3984960646211910934569),(401,106115355779217),(405,9335165016312028504233),(406,93696104699460626340372505),(408,1139538263033618577),(409,58337681405931763667296401),(413,103367843486942513972305945),(416,31133566376633007601950749),(427,1387141674136010772),(431,123709957873817),(432,70126147105799939059515524),(434,7859182273494592520345),(443,1396149973036613654),(447,9187442420738211446838),(448,626455997522896847766402809991),(451,589316889502392268510893105294),(456,855785096552431766),(460,9076626847213997441172),(465,16711606453),(469,4320631146050309928887103542968446),(487,11437512783995016241190),(488,217895582757038166813528195080),(489,139103321989303),(490,1032478867289171909012273487901),(492,968374535333118078),(493,8449626711987856973988),(499,11363649248705133297709),(505,309521885896220999687650746397),(506,2454463750953809554464283209965588),(509,314463369556620892705504043028),(510,1121498022309003316),(517,1013424278723928224),(518,38387195256937462955900969),(519,623990997887383082222459519124),(520,609136625549358428175966994583),(530,13208364209366676987945),(533,2048763556934763688188181169250326),(537,959375034069352613),(538,123153759051897),(539,828761849185280148),(540,257522661737762750684671016980),(542,257522661258232982507327135769),(543,6641530511650326749316),(544,4464598511229095051300),(545,16711983288),(555,7121289991448763343008),(559,118211795386501),(561,262474421489161483201370275844),(562,76472897032373089697472681),(563,31133566412661804285370376),(564,108311694327940),(565,109411205955716),(566,116008275722372),(567,124804368744580),(569,1108009217821393103),(570,178125984538628),(573,1044949476517675141),(578,287228385538451353318900047892),(579,1026937276964839556),(583,1468220762757849094),(592,138553498517625),(594,1035945575865442438),(605,287233222680611878381157646344),(606,959372835784401053),(607,1139516820879220900),(608,869299194304913553),(609,224305472905220),(610,127008023117960),(611,2941239),(614,112709740839044),(617,113809252466820),(619,124825059259460919339827225),(620,120406322233476),(621,2150098843603716459575852614696964),(622,8458527407222744255625150104674310),(623,13208332683068297371689),(624,1139533865322020892),(625,117112082899092),(628,1076480171736342663),(635,123615875086324775648419849),(638,119860593524862),(639,127008492937429),(641,84628054184646193965113349),(642,15034122361),(643,115461233888888550155075646),(646,881448370804924729788666912809),(649,7859002108066671935614),(654,7859182269645496508573),(655,314463368375831114154378469384),(657,15827450544176243048456),(662,1013428127551193233),(664,968391028947189893),(666,15302434965),(674,7261835529744121302002566739337220),(675,262470492332655769768214151186),(687,8449568166842102784136),(688,103367843595034403728408646),(689,12617996333166656798742),(692,16711843942),(695,122060220711062),(698,123709488226454),(707,136354073288824),(708,1135043454063018081),(714,42041399359523367897932466827806556168),(720,484608615828285880108155105958748060065797),(730,1031448573777354916),(731,76473265962750964663812252),(736,8043730788922128744582),(737,465525886129827612066691675434680695463940),(740,8301791526421677801502),(742,2576128491667288936085707345477676),(745,2150128559605231334346751075393563),(748,869295895300268177),(756,93696436884977388666396697),(757,127557309071495),(759,1071984270166769830),(762,81922072412184),(763,136903627645109),(764,84629271876933286239608852),(765,20106967047813607907163977044795269142),(773,15436906723),(775,12953534641),(782,8228216244057733849214),(786,1044961022799421573),(787,14631444613),(788,15369609380),(791,84628054139608548155506696),(792,8377402724799867251619418779992086),(794,84628054391811227068342280),(796,108202698242201285109932073),(797,1035953269896061033),(799,1761971230809436281661962411121765044579385364),(800,9224241334949502181530),(807,8412674679792987340965),(813,2040039),(814,136904701313193),(818,1040449725516931225),(825,959372835650085017),(827,93393320049403090404974596),(828,959376134184804486),(829,14499708363666732302394),(830,8043708269824144621700),(831,959367885968556165),(832,3763487110841554223108),(833,84628054184645643940839441),(838,1639378441399271468),(845,626467786025566774630070681732),(846,1139540463332106397),(847,1135037413527748780),(849,8449568153646822473861),(851,1108007568553976006),(856,131407076245678),(860,7181353014),(868,1396180210076278806),(869,136904768495799),(872,118211795656837),(873,1108005919286091926),(874,8560316187477793636484),(882,89464348038143194538647559),(911,64986884076261718724280470),(922,75564985024914070948954266),(924,136904768413849),(926,1134981881210372192),(928,15385147559110341443610),(930,11437553313092724842521),(931,8301904129064598503583),(935,138555311210682),(937,1121518367436087446),(946,869295894897680544),(957,7859182271293958594710),(960,1751936540138848260),(961,11437553313091718209561),(962,1769950938648330244),(963,1787965337157812228),(964,11400556238304780255240),(965,1751958533056086060),(966,127557309087877),(967,1823994134176776196),(968,1842008532686258180),(969,959366236768223379),(971,3514653),(972,3547445),(973,20106967047813607907172984244184227860),(975,8560316187478465282246),(977,846777897163571333),(979,2040054),(980,16711590057),(981,16980295892),(982,139104999022653),(983,7121298996998146695318),(984,2040023),(985,13872496534515737878569),(986,3186967),(989,20106967047813607907109932199730905105),(990,3514649),(991,3547417),(993,36573843357952170841579545),(994,968389381894627481),(995,3456759802610970293228846808983953707041439748),(996,1139534415212462212),(997,3514655),(998,3547423),(999,4422080338314117699579800034803847),(1000,13909376490421583519782),(1001,139103322161238),(1003,252559716987521837668862312452),(1005,89767428043307229095829545),(1006,3481897),(1008,3547433),(1009,1769972931565568044),(1010,1040453574142902404),(1011,1783483730447679532),(1012,136905708019893),(1013,1819512527466643500),(1014,1842030525603495980),(1015,136903627546777),(1016,287233222680611878381962993672),(1017,136904767946838),(1018,7895918079571503816727),(1020,11437274089914821238809),(1021,123708950970527),(1023,10367615137968720093204),(1026,4828598639107266825844091419660092787478790153),(1027,2924855),(1031,3547447),(1032,130856984641705),(1033,1035950524204638342),(1035,1139516820946346144),(1036,7932969247039242313876),(1038,2454463750953809558984927012503574),(1039,126034354072493372836585513),(1040,3187015),(1042,299612623073582792313586130969),(1043,1139534415212847257),(1044,1040432680737775752),(1045,3318085),(1047,64080743203953198289191044),(1049,138003139313814),(1050,71335183677961894102401192),(1051,126035018231867610875183154),(1052,981897982156013608),(1053,299608087904474107049022824473),(1054,1026900988382969956),(1055,262470492037476332793191841836),(1056,116558031536260),(1059,1044961021591658672),(1060,864771401797632064),(1061,3383639),(1062,9335065931074389000396),(1063,3514711),(1067,1134987379439861884),(1068,80273342496894),(1069,963850593599782998),(1070,9076798001593969991833),(1071,6715326495144419672197),(1072,7932928714642126086279),(1073,819735405523927094),(1075,1116962534630105175),(1076,950343643813716100),(1077,74357203016031898994720918),(1078,3514721),(1079,1035908187637710950),(1082,3416421),(1083,123709488226464),(1084,3481957),(1085,2924825),(1087,136904567169207),(1089,10330573015638421454853),(1090,3481959),(1094,684627416702812184),(1095,828750302635262087),(1097,1117009262330716185),(1098,68009752068149049088393352),(1100,1008886589873487968),(1101,76170591736445543856177300),(1102,93997782959210404992327709),(1103,8523265057949247438998),(1104,7121289988698641997972),(1105,569517405582540486678446145689),(1106,138551351042169),(1107,70126147105802138955186309),(1111,139101174472878),(1115,1121523861839069224),(1116,125909182619784),(1117,68915560935102388437680265),(1118,3416445),(1119,1117012568181407864),(1120,1040455223410835663),(1122,3383679),(1123,125909182128261),(1124,122060220711091),(1125,106115154469041),(1129,2454463750953809558968432324689940),(1130,869294245563146388),(1131,75264081897717705106325636),(1133,68915560935102387431063700),(1134,8560329705973257527462),(1138,828754151395762311),(1142,933441852307332245141569478694),(1144,9187523500931043066009),(1149,103366404595866019574505497),(1150,113643491687329514750935081),(1156,1013428127618572447),(1157,11363649245956354228265),(1161,9076811512392852299911),(1162,106115154485408),(1166,1108007568822427798),(1171,11437445230550093045801),(1175,9076811514592211124359),(1179,55315034761450421757214855),(1180,711649014467035166),(1182,1013427027972817029),(1186,7933059319581075726472),(1190,1022571721747150195846537592854),(1191,124825059259460919339827222),(1192,13134545706772720951337),(1193,14942159953224739758086),(1194,36573806527533662142373929),(1195,299617156656059775173943246868),(1196,886396201694690895436865437737),(1197,93696104915636158038614038),(1198,257522057164172478927826354196),(1199,959382182505422981),(1200,84629271876933285769805832),(1201,968358042658701438),(1206,1026913082473914473),(1210,8449631224934608576665),(1213,810742502202318997),(1219,118779396986059571631013892),(1220,8302039248048467902494),(1226,76170739364441327718989993),(1231,1044961021927227590),(1232,828761848245551251),(1238,1121522216464916676),(1244,8449437547607555735699),(1251,1071986468787191953),(1255,123708951240863),(1256,117112082432069),(1257,125908511531215),(1258,123708347064456),(1260,69275742822465),(1261,7859141737249454235781),(1262,574474001738198451162887528574),(1263,16912425025),(1264,69217792390001096586739844),(1265,1396163716931960851),(1266,138553766912117),(1268,1116972980930379896),(1270,125356406153333),(1272,1044942874817314832),(1278,127558785278117),(1285,1121499673657778324),(1286,113944505517487427246546969),(1293,123709354000517),(1308,623980117149097099099533393950),(1310,869283245211238428),(1312,93091014645392451370721300),(1317,3383607),(1318,68915560935102388437680260),(1319,2393542229418190921537392270819348),(1323,11437512784544503603222),(1324,11437373172956055117855),(1325,6936791021115222950025),(1326,117112082432133),(1327,117112082702469),(1328,93091568025196665124397081),(1330,833231906056503320),(1331,9297884160865784561694),(1332,106115691282591),(1333,7121271962204766388360),(1334,108203214782563847118823494),(1335,9150310206077084893214),(1336,869283249036984350),(1337,2039992),(1339,455608181404255965171851526174),(1340,2548021),(1341,36572293687334791633207316),(1342,16711614633),(1344,127008023134358),(1346,8486529217774857560160),(1347,299612018352387025176547868697),(1348,1112492474403037332),(1349,122060220457095),(1350,11437512780695877312527),(1352,648587618325569545),(1353,11363739315200122454036),(1354,1116976830227611700),(1355,139104060145843),(1356,16711868600),(1357,127008694124740),(1358,959370087072440467),(1359,869299194305118377),(1360,118210855846020),(1362,3088693),(1364,287228385538451353318900097044),(1365,7121289990349184565393),(1366,16643973207),(1367,86321931657268),(1368,127557107761288),(1370,3416373),(1371,10367592619970448998420),(1372,1108003719927292039),(1376,8560158546095726952584),(1377,3383655),(1379,1139541563179573456),(1383,1040432680804884615),(1384,131407076188334),(1385,1071984268623323333),(1386,1139516820879122592),(1388,7932928714643804045462),(1389,689133764974985270),(1390,103367622126017478889357334),(1391,8560158546095726968968),(1394,8301904129062719357064),(1396,1121512867863363608),(1397,11437553318590417354790),(1398,9297848144166145523836),(1399,7933032305682778628231),(1400,1044961022799683748),(1401,106114214838425),(1403,122060220211335),(1404,139100905971886),(1405,11363716799950899028004),(1406,1031424932129874068),(1407,11437512784544503603238),(1408,11437553318590417379366),(1410,89464348029142593159110694),(1411,124825944730198607066185750),(1413,869291495843684413),(1414,130857454665901),(1415,9298230997419579539660),(1417,14228103265),(1418,4990042273254063605149242020479144),(1420,84628386437713650757320721),(1421,9076874545743393079471),(1422,9297875169613139968124),(1423,106115557138606),(1424,1108003720128938134),(1425,963870386419851397),(1426,107598678076773038438522948),(1427,101166412513425),(1434,819741999438700567),(1435,11437512780696078565398),(1441,9224480046622218576019),(1443,139103590686896),(1444,1121531562716111001),(1445,1108007568553975958),(1446,828755250907390100),(1449,123709353345052),(1450,118211795779732),(1452,7047444454062500708488),(1453,74356059178275094828253334),(1454,127008694296791),(1455,7121298997548305088657),(1456,7822122132367738052740),(1458,11437553330685045162015),(1459,118210789040275),(1460,9150553435095270719608),(1461,869298644079460476),(1462,8412562077158187901096),(1463,74356280539203979342659716),(1464,1026929028479910053),(1466,7121267459154894831764),(1467,21103725755664602793293956060455157782),(1468,76473118316730334515224745),(1469,569509848836932696514374058118),(1470,123709957988512),(1471,1013428127618302111),(1472,1135024764445753439),(1473,828750302635278469),(1474,16711999672),(1476,129757943177392),(1479,15101313184),(1480,12214804599),(1482,14647012062339038109700),(1483,68009752068147399820951688),(1484,139105000005820),(1485,45340179039300745980985368),(1487,138552693219449),(1488,9224480049372071608498),(1490,959382182505652377),(1493,968391031027835033),(1494,130857253478576),(1495,32038895664264827462058000),(1496,1013430327111630998),(1497,7268863942938726662278),(1498,86869808193566),(1501,9298023808193663434908),(1506,8523251547150365376687),(1508,135255434215631),(1511,959382179284066437),(1512,139103590449316),(1513,959381083127947397),(1515,16712007895),(1519,7932901679850289528979),(1520,70126147096801536703266948),(1521,11437512784544503373843),(1524,869298094457921700),(1525,9297870650066969813079),(1528,7859141737249454194841),(1529,886400735277397602011667947561),(1530,936862535100989575),(1531,127558449922184),(1532,9150589481488032718968),(1533,76473708644076885393006712),(1534,138546787590241),(1537,8043649699386536173714),(1538,58337607596435821894566047),(1539,1040449725517054102),(1540,125908377288852),(1541,125908376821907),(1544,93696104730988573316341785),(1545,122060220391559),(1547,16912425057),(1549,968387732626989206),(1550,10330793692020162609172),(1551,828755250437603476),(1552,869298644079050780),(1554,1008928925903593630),(1555,342311506240749574),(1556,1044962121572974728),(1558,8265123243004034801785),(1559,127008492937426),(1561,136353804632183),(1563,869298094457921684),(1564,139102516133916),(1565,1044952224826982533),(1566,1108003719927685270),(1567,1139516820879220884),(1568,123160269275294),(1569,2474746160557239841457292339200020),(1570,93696104730988573517668377),(1571,9298127387684947132540),(1572,93696104699460627078701094),(1575,828750302635278471),(1577,16711688345),(1579,828762947488784519),(1581,16711688373),(1582,1108007568553951367),(1583,999917328669073543),(1584,2393557084698662332589892580884502),(1585,11363433064927097757716),(1586,609136019573626447386241253544),(1587,11363757332347545362452),(1588,1044962120297414791),(1589,123709487833223),(1590,11363739317949035880468),(1591,1071984268623061157),(1592,13872496536165005320245),(1593,127008023158934),(1594,1008926177124515936),(1595,959366237774938265),(1596,999917328669024391),(1597,125908376780947),(1598,7932955736241568268438),(1599,1044962121103302852),(1600,93998484012079937745469490),(1601,1013431975909269657),(1603,16712122552),(1604,16711606425),(1605,999917329071923353),(1606,9335011874132817518745),(1607,828755250907390102),(1610,475424894619898524779206213655),(1611,8744801651410431770822),(1612,7121298999746992775313),(1613,119860996194508),(1616,8818588628804915822788),(1618,1116976830026424440),(1619,1035953267077488745),(1620,9335174033409303806120),(1621,16711606441),(1622,76167972019532010070442038),(1629,84628054130599149541924872),(1630,11363649242107862130708),(1631,112713231007880),(1632,8560118009301034123397),(1633,711654505246302225),(1634,15436030071),(1635,954848886466486293),(1636,7933050317332106633369),(1637,84628386437713650757304337),(1638,869294244623491205),(1641,959367338091946117),(1646,125908511531156),(1648,869287647553724564),(1649,1062977069368598727),(1652,129757876101316),(1653,89464347885020807342358533),(1654,93695551328666361425813529),(1655,828750302635253896),(1656,93696436993080272397582358),(1657,869283245211238424),(1658,981897982156128310),(1659,1135026966690889852),(1660,1135030815786934396),(1661,1035947774888738918),(1662,1013416031178530975),(1664,1117016416471720056),(1665,107598678076772488547999780),(1666,129757943013552),(1667,5756032705080064180249),(1668,107598678058758090038738980),(1669,129757473013929),(1671,84628054391823321830498329),(1675,106115691372716),(1676,8523251547150365376681),(1677,69521536626559029465325737),(1679,1031430429688012936),(1680,455616342612931225477283119236),(1681,4706083587042524787242653369860265),(1682,869299194305134752),(1683,9150598493085333971064),(1684,1062963875161702575),(1687,1035937327917416615),(1688,1819522426494091308),(1690,1860050971695439894),(1692,86443915016481287933517846),(1693,8560325195776425787526),(1694,1112516666678870180),(1696,217895582757038166813528211476),(1697,574473698252265855907775185030),(1698,9297983259302731743356),(1700,16711491737),(1701,126456051982423),(1702,13872523567109692391477),(1704,1139547060267761784),(1707,1121502422502916148),(1708,16712122597),(1709,15503843494),(1710,11400484168065083408392),(1714,1139547607807819828),(1716,139103590424764),(1720,123708950962329),(1722,50478740939424735659728916),(1724,9335061413729053474912),(1728,1139536612759666865),(1730,1076487319165960318),(1731,139104127238318),(1732,129757942767783),(1733,93393799696300595745202212),(1734,1062977069368598703),(1735,8264843959344669401113),(1737,76473819464163364680687788),(1740,15975497418159247663142),(1741,84930507212178157044424729),(1742,127557241798831),(1746,16711688375),(1747,8437739917780722073242583626604582),(1748,139103590695108),(1749,1044949476048052359),(1752,1139516820879048857),(1753,68916446455382418159509640),(1754,846786653983331404975054176263),(1755,13208945173718607781929),(1758,8486511172590022500448),(1759,1035920281728655465),(1760,9335183031812264394878),(1761,8486529178192438960152),(1762,124809201172684),(1770,127008962683044),(1771,67405252188283597323616392),(1772,93696437024583479422476329),(1773,50780714243507894331039753),(1774,586853704731351957705168593062),(1775,1139547059462455416),(1776,14905446626656480772125),(1778,8265100695865148883040),(1779,139103254585440),(1780,262463237855265752723526688774),(1782,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a1c2c1812d0365 0x18644ee86e10dbe 0x11c421984770c2a 0x4b632b862b0432) (w 0x6ce11b824110b1 0x27c458c8bf71441 0x4b40d98243005a 0x1c3c51f865702ae)) (q (w 0x4940008a470dfa 0x66c0a48a2b10ea 0x1f8445588a91096 0x39c45a880f0f7e) (w 0x260450980450afa 0x28d4129824c825b 0x27bc0a48a2b025a 0x1efc40789810432))) (q (q (w 0x22a456188b50fc2 0x66c2be804501ce 0x644da80171426 0x5e0e480911406) (w 0x1e0200cc54d0aad 0x11d4411878b0692 0x39e4ef89cc808b 0x2445098001002e)) (q (w 0x1dc42c40178392 0x4b660588c71172 0x244509800113bd 0xd403f41498392) (w 0x26d456d83aa80ff 0x81c6704157877a 0xcd41de8d208337 0x6ce103807f045e)))) (q (q (q (w 0x91a0bfc2d502fd 0x1d447281090366 0x5fc0cd80f910b2 0x4dc03f815706e6) (w 0x27341de8a03040e 0x10d400b89110292 0x2445098001148e 0x4250407f8392)) (q (w 0x4de0e480911426 0xb442c8c0b0485 0xd94572888f05b6 0x1fc4cd85f50766) (w 0x273409b82071406 0x55e00b89110292 0xd540bfc12d0489 0xe9c3fd8b228337))) (q (q (w 0xb450d817715ca 0x5fa0cdc2070336 0x55c1aa819b006a 0x5244e6807f026e) (w 0x280c04880171222 0x15545fa84fc802f 0x168c03b85370b2e 0x1fe50180f910b2)) (q (w 0x944048c89d06f9 0x4de0898adb067e 0xcfc128812b0121 0x195c51a81371736) (w 0x35c428a894b161e 0x14dc5c7859709fa 0x17cc0968a2b0b46 0x4387898102b6))))) (q (q (q (q (w 0x169c49682070876 0x37a048c07f1406 0xecc5f88179111e 0x81c03f80911336) (w 0x40738a03002e 0x280c2d289de80ff 0x273410382588123 0x280c03f8a130122)) (q (w 0x246110843880ff 0xa7206fc5db1239 0x4de1d8812d866a 0x21640a4c47f12bd) (w 0xaac33288a306a6 0x251428941578a92 0x5040ab8089183e 0x18720abc5490556))) (q (q (w 0x36ac558820f0a4e 0x307c24d8a8b0206 0x19bc4b18859191e 0x350a0bfc089128a) (w 0x5fc005847f1852 0xa841528335066e 0x5fe0ab866f0112 0x28aa0cdc28b095d)) (q (w 0x66c238847d0122 0x17d424d833f0ade 0x25140bd885901c6 0x2a0451a8157136a) (w 0x2444501854912c6 0x8844e884ba8337 0x302c4cd89ed1456 0x1dc42c80f90552)))) (q (q (q (w 0x28d46df819b00c2 0x26040a489631502 0x15240ab89b502fe 0x15fc2bc89111426) (w 0x280c00b8a73148a 0x1cc452241578be6 0x25d4488857f02ff 0x18a44e984fd0b16)) (q (w 0x5c3318af10dd2 0x15e40bf419b9406 0x2bc4374819b1426 0x5fe00b8a030cc6) (w 0x15ec52289d9062d 0xf1a0cdc1570af2 0x284c0ab843b0f62 0x6ce1b983550336))) (q (q (w 0x2a044b181731875 0x5ce2a484990cae 0x21f44398ac31009 0x2d5423889510976) (w 0x6cc18b8a4512da 0x88413a8707147e 0x5cc51a860702b6 0x55c501819b1426)) (q (w 0x33aa0d9c17f1456 0x24440086770fba 0x6cc32380e3197a 0x55c0b98a3504a2) (w 0x8840cd8a131406 0x5ce19f817f1456 0xdcc0b987b10791 0xd540cd8a1302ae)))))) (q (q (q (q (q (w 0x1ec4522417384ea 0x6ce0cd8a130afe 0x24441d383af0119 0x55c0b989b50366) (w 0xef41e1808c82e7 0x6ce0b9898102ae 0x24442bf8bd71489 0x5cc4c0866f0366)) (q (w 0x24420b9c19b1426 0xee41db8a450afe 0xecc1dd808c8367 0x6cc4c080091222) (w 0x5fc0cd81731336 0x105c52c415782ae 0x5fe34c8d0482e7 0x16e20cdc1350ae5))) (q (q (w 0x267a0d9c4cb09aa 0x124c00741c98cce 0x1dc41fe40938126 0x2f618880bc845f) (w 0x15d211bc7711309 0x262a126c87702e2 0x8bc53942538b4a 0x266c4c585a51332)) (q (w 0x9660008998845f 0x3202144c4a5197d 0xa2e1a389e30a86 0x15ca12cc2591319) (w 0x2d2c2f282f38126 0xc460a685490b5e 0x43a12cc7b104b1 0xabc67643498016)))) (q (q (q (w 0x355c3918732855f 0x2c344bd43599306 0x262c3508af11812 0x1e0c40788cd0ed6) (w 0x26b21b2c4230bae 0x7e45c7898908f2 0x1cfc29b83651262 0xd6411788f504b2)) (q (w 0x1c4c6ac86eb0dd2 0x2594335835904a2 0x2543d8898d1326 0x26240fc8b8e845f) (w 0x22244078b651262 0x168c58786a1084a 0x8bc4c885371316 0x2544b2835904a2))) (q (q (w 0x1d443d8898d0cd6 0x91a117c99304b2 0xc9435842478652 0xd1426d43298d7a) (w 0xd96465845486b3 0x265c4cd876f04b1 0xca619486c6871f 0xe3c4c7865b045d)) (q (w 0x211a117c99b132e 0x22bc6c0438f8a66 0x1a4467443ab864a 0xf263b9899a878f) (w 0x217205ec5190179 0x1c8435343e58e52 0xfde3498ce887df 0x21a21fcc8af1ad1))))) (q (q (q (q (w 0x132c61243fd8102 0x94e129898e880b 0x265a21ac3391931 0x94c3a882590792) (w 0xa8c12382a084a7 0x161406a8546848f 0xa862518c0681ab 0x1ca41a98147072d)) (q (w 0x1e424b855e8793 0x122e19c89c68873 0x26643b6822f046d 0x41c5e7422f84a6) (w 0x94e3928570846f 0x243a1a4c0110691 0x261a248c97f0786 0x4ec53544a381de))) (q (q (w 0xf5c16b83028977 0xc0e191889485af 0x11d2143caad050d 0x19e46044323803a) (w 0x35640e486eb092e 0x215c0c0879287af 0x55404e80ad0372 0x12245e983ef0a36)) (q (w 0x1f2c21286330d42 0x474405880d110a 0x25244e584170ff2 0x17fc0e781f70412) (w 0x168c2cb8cf70c02 0x26cc38d82510c0e 0x28cc4bf86470746 0x1ea4158890f0cb6)))) (q (q (q (w 0xddc20c8a46813b 0x292c1f78a11024a 0xa1423387d90912 0x1b432382510636) (w 0x272a056c90f11d2 0xac404e80ad18b6 0xe8c3d489b312fe 0x27632d8a330bfe)) (q (w 0x1c6c44e833f0659 0x25fc48789b304a2 0x299c04a82071b4a 0x2902056c5f31396) (w 0x884076806d0f12 0x75450841558636 0x29cc4d98949049a 0x5544878c891ae2))) (q (q (w 0x196c51986470636 0x3b420c848482ab 0x2f5c2488a471422 0x32ac3388a7d1366) (w 0x61a0c0c3e912fe 0x6a40d2802109ce 0x21e43cb86e512a2 0x290440088030fba)) (q (w 0x7dc487894901da 0x8840aa88e9040a 0x2b41f481810c8e 0x27451989990e0e) (w 0x73c4f58a3b0cb6 0x33dc27d85a71256 0xf6a010c5a30b2e 0x93c310409d8472))))))) (q (q (q (q (q (q (w 0x155c2cf8348815b 0x41c26941558a96 0x11f41fb410781f2 0x11a432b84b28303) (w 0x824296418788d6 0x6a60768cba834b 0x1c340c482f714d9 0x165c2d188be8373)) (q (w 0x164184826e83ab 0x18dc2f7851b0e4e 0x936395828680b3 0x2762127c5a50519) (w 0x10b43d742878eee 0x87e1ff821e851b 0x229a094c71d0251 0x153c49742f7821a))) (q (q (w 0xe3e331838e865b 0x25a0cdc5510335 0x1c3447e40978e52 0x86e382821a8747) (w 0x364a1edc33f0a89 0xad469143ef8dce 0x105e3778dc087ef 0xa2a233c64711d9)) (q (w 0x191c048428b8e3a 0xb2618d82c88123 0x7321fac70f07e9 0x1c042fd41cd8e36) (w 0x11623080448923 0x1372230c7070b41 0x191409044c9956a 0x250c32289408243)))) (q (q (q (w 0x28cc3228a2889a3 0x345c1d28d1889bb 0xf1e23c83c689cf 0x25fa276c58b06bd) (w 0x2c3a280ca290c96 0x14ac28d451395a6 0x14b615a8bba8a33 0x11ac23687c510c5)) (q (w 0x26044a88a2a8a8b 0x36944d44547946a 0xb14309455f824a 0xe7468b8392858b) (w 0x15c662482808727 0x160e38283f114c1 0x161609a813f1131 0x19dc00e801b12b9))) (q (q (w 0x9443ed8afb0506 0x6e1108607067e 0x31f200ec66117ad 0xec419945a1829e) (w 0x1fe03f89108667 0x25222e7c00112fd 0x17a43a28a110bc2 0x1a7c15a86b08bab)) (q (w 0xa5c5878d0b0a2a 0x14dc32d89d50392 0x144a2fac66d0b46 0x2fdc45c86db0a0e) (w 0x122440980550ad6 0x213c2de85370bea 0x156440788cd101a 0x106453e866d0cb6))))) (q (q (q (q (w 0x15ae38b81251402 0xf844ac8b851465 0x110c51483e71216 0x290c2b5897f078a) (w 0xcfc1b9843b114a 0x202c4428809156a 0xf8648789990baa 0x25fa1f3c5231005)) (q (w 0xa442da452394fa 0x2e3c0108a290e7a 0x1cc43748a4707c2 0xefc4e583c31402) (w 0x26cc3d88a110772 0x19b42f98523075a 0x168c67b402192fe 0xf862cb8a00877f))) (q (q (w 0x168c500452399f2 0x180c2ee85e319ee 0x30222b5c1f30a46 0x2804514873d02ea) (w 0xf6c323802282eb 0x1e9c3758175197a 0x221432d8a3304a2 0x20244058ab50fba)) (q (w 0x842f98a1114b2 0x15ac4a48a470846 0x26641d789b3067e 0x5d63d88a730776) (w 0x183421286a1161d 0x16d62cb8cf68ad7 0x22142b58a2907ae 0x9442d183771016)))) (q (q (q (w 0x14dc5238a330832 0x243c092865b0cd6 0xdcc21d8a73078a 0xf5e010827502ea) (w 0xf5e1eb87b11421 0x15ae25684f10f3d 0xf6a1ebc3d71401 0x3bc1ed45d5910a)) (q (w 0x1f744048ab5197a 0x9622eec80b110a 0x17741be45fb8fd2 0x28a42fd833f0c03) (w 0x272c0ba890f1ab2 0x84128871b07ae 0x9641da87468bf7 0xdf44a48a67067e))) (q (q (w 0x17cc1eb89cb16ca 0x284401082510e36 0x235a12cca470f62 0x1cf4604847d0056) (w 0xcfc2ee8a291402 0x96453983b51332 0x17cc2fd86e90dd6 0x5d4487802104ea)) (q (w 0x2422010c3d71396 0x252439080df19f2 0x44c092811d1422 0x272c0ba890f0042) (w 0x196c519402187ae 0x102c5fb40218042 0x8410b89b282eb 0x96652f8a008043)))))) (q (q (q (q (q (w 0xed64f28cdd1401 0x215c4cc86630c49 0x33dc495849701da 0x30242cb85a70dea) (w 0x280407185a318f6 0x1bd43318af087af 0x90442b8a5f047a 0x22e4500423d88fa)) (q (w 0x295c3b38a468bf7 0x212c11e85631332 0x1544b087b71496 0x1c641eb85fb00c2) (w 0x290c500857d024a 0x8f62448a110042 0x25342b18769148d 0x22a4506884b07af))) (q (q (w 0x8f44f284dd0e5a 0x49438c862b0912 0x28440108a430afa 0x4941eb8a0c847b) (w 0x137439688a91096 0x1c644f2857d0c56 0x1faa1ebc0211486 0x15741bb82f905f6)) (q (w 0x20941288425043a 0x2754238897f0c2a 0x6dc4a98061095e 0x169c0e7892b11a6) (w 0x4944f58a3b0c06 0x46451486071402 0x22ac43a88b5101e 0x137439688a91586)))) (q (q (q (w 0x1c644f2857d0c56 0x148c1eb80211486 0x144c28a8cf685f3 0x25fc33784ad08ee) (w 0xf8417c85bd104a 0x290c5008a290a46 0x198c25642f98042 0xbe423e859719f2)) (q (w 0x8f65088a01047a 0x8a417cc5c5148d 0x3ea114c6cd0d9e 0x25fc1198669026e) (w 0x2664114824904a2 0x287c09bc70113ca 0xec4119812c87af 0x59c0f588e8825b))) (q (q (w 0x2a4a0f5c061010e 0x24ac28e89990946 0x27ac3c2888303c6 0x10ec4a48427102a) (w 0x19ec316883687c3 0x109c2a188150ace 0x49438c837507c2 0xdd621d82550af6)) (q (w 0x1c044f282331331 0x49417c80b08947 0x16fc2e3837485f3 0x118c29085fc86eb) (w 0x76c0db888300de 0x159456e83e10a82 0x27ac51d83750252 0x25fc08c81251402))))) (q (q (q (q (w 0x22ac45a879904aa 0x22cc43688a91096 0xdd63b987110e5a 0x342209bc125026d) (w 0x181c30981938326 0x18414d82331452 0x78c14980e5036e 0x26641d8851d1256)) (q (w 0x21d419a894915f6 0x22ac20d83cd0f32 0x4dc3968375116a 0x49450087110492) (w 0xf821bac97f0232 0x278c2e285c7068a 0x203c3cc84d706fa 0xbec39688b51152))) (q (q (w 0x1c441ba81cd0452 0x25fc08c81251402 0x1c44114881c86eb 0x4dc17c4229824a) (w 0x20c003413786ea 0x8d611a82a4800f 0x32b217cc08115d9 0xcdc36043758266)) (q (w 0x2c74358820f0a76 0x236c5a6869f0366 0x1bb4115823109c6 0x2d24478852d0dd6) (w 0x3d4336840f1416 0x28041db865d0042 0xcde3668b06841f 0x290c1e6c9df1395)))) (q (q (q (w 0x224572420f841e 0x280410783b701ea 0x1dc6058856841f 0x5ec50088bb0d46) (w 0xd3c11b8aec876f 0x28040bd83b70df2 0xac45214237841e 0x14040f28a46876f)) (q (w 0x26cc23e81e593ca 0xedc2bc8c3704fe 0x280410781f11292 0x32b213fc207143e) (w 0x15e452f8c0903ca 0x280410782a9143e 0x17432b84a483cb 0x132c27584af096e))) (q (q (w 0x1be41b684331136 0x156413f83ff03ca 0x7c44a483b702de 0x81c500820f046e) (w 0x8de1ba89b283cb 0xaa4082888f10ad 0x83c50081e5020b 0x2bec6f48a9283cb)) (q (w 0xd4604420f8e02 0x127467b88570a96 0xbe425b84b30a4e 0xf1c23e8dd51816) (w 0xdd65fe8a1e84ff 0x152c5d043e18a6e 0xb0467b83510e9a 0x182439380bf1792)))))))) (q (q (q (q (q (q (q (w 0x33da0c0c3c70302 0x2ff450f859718fe 0x280423e83c707c2 0x192451985010c86) (w 0x604208435192fe 0x1c9424c860918e6 0x60450043e19402 0x253c3ec82828303)) (q (w 0x92425885bd00c2 0x356c29386ab00b2 0x103e3b98a1e80b3 0x49402c8cf70b2e) (w 0xf1c10c890f0afa 0x28046ea847d04fe 0x6044d983e11422 0x18241a8897f148e))) (q (q (w 0x33dc2cb837480b3 0x16424a8a01078e 0x6065b58be880b3 0x9fe09f813510ad) (w 0x272c01089df1485 0x4121e3ca1f0766 0xf861e381058212 0x291c1f082071149)) (q (w 0xf8650f80211486 0x8452182070799 0x287c1e383e1169a 0x31dc08243c78212) (w 0x272c3bf8a42820b 0x4141e6c3b30776 0xaa417c4105878e 0xf34084817b183e)))) (q (q (q (w 0x3ec1db42f9878e 0x11fc13f43b7878e 0x4040f28a111756 0x5bc0b88109076e) (w 0x3ea080c10505f2 0xf1c2f9810101ea 0x5bc53e8a4282df 0x41417c81710202)) (q (w 0x4fc62741019402 0x5be1a58ad8820b 0xa3442b8051126d 0x276241809c82e3) (w 0x7962518af11401 0x2b7a13fc6631b65 0x13dc0b4428d84ca 0x13e434f42f982c6))) (q (q (w 0x20b419142e585ca 0x48c61380d105f2 0x48e58d8c6481a3 0x11ea17cc511161d) (w 0xb457843b78106 0xf921e3c6f517c2 0x20c11a43cd9992 0x8be117899a846b)) (q (w 0x203c4548cf109ad 0x5da1f0c125116a 0x13bc04d41778276 0xb5c1868b590196) (w 0x183a04dcb1f07fe 0xcd420183ab16da 0x203c3f085708197 0x67c3b0424b8496))))) (q (q (q (q (w 0xc3658f822e85af 0x28421f2c7d118e1 0x1dcc3b68a050fa6 0x1db450944119426) (w 0x14dc68d44639422 0xc6404782d288f7 0x21d434482cd043a 0x16642d480c085a7)) (q (w 0x120e201822e8633 0x128e00087791401 0x334c0c080ff02e1 0x4b20b8c33515fa) (w 0x97c42b44b18cd2 0xdb44ed8b6b01fe 0x9241be833d06d2 0x1cb445a880f0962))) (q (q (w 0x243c092857d0e1e 0x8cc1d880010202 0x215c07f89b889df 0xbdc09682a500a6) (w 0x8cc19a84ef0c86 0xab217bc3b10002 0xec458f88d5153a 0x19e4253801889df)) (q (w 0x1ab404185ef10ae 0x2b3c277882904c2 0xec432184dd066a 0x6dc0ef88e88033) (w 0x197c56f8061010e 0x86419a829a89ef 0x22d43df813703d6 0x8f400c8a1f0e5a)))) (q (q (q (w 0x9d42ac812505ee 0x404487857d0e1e 0x265209bc3b10002 0x4b422d820d0b46) (w 0x2c9c25e866f066a 0x345c1c88d450202 0x334c1d8834b043e 0x451981371366)) (q (w 0x4dc25889e4826f 0x5c44d941378002 0x5c6000823305ee 0x8240fa8beb143d) (w 0x4b6329812c83d7 0x2e042e28cfd143d 0xbde0008559148e 0x12c64f280190e59))) (q (q (w 0x13ba096c12d026d 0x135a133c26704c2 0x1c3c25888a905ee 0x4080890f0afa) (w 0xd2c10f84e689f3 0xccc17b816a843f 0xfd40ef894911d2 0x38c085892b11a6)) (q (w 0x15f43878b1f11aa 0x99c096801913ca 0x243c10f89b3024a 0x30820b5c0010202) (w 0x220c0e7845309ee 0x4a4209804d0fae 0x1c3c058856309ae 0xec413a857d13d6)))))) (q (q (q (q (q (w 0x40448781250c56 0xba418f82f71096 0x22d445487bf02d6 0x6410f89b30962) (w 0x1c3c133812d13ca 0x4080890f0afa 0x7341f08a46809b 0x15f438780190962)) (q (w 0x243c09282491466 0x13409b80010202 0x278407f846e8033 0x5c433481e5046a) (w 0x418f825f0032 0x6602681370762 0x13bc27c80531a3d 0x4dc12480010032))) (q (q (w 0x98c2774019809a 0x4dc00c89b304ba 0x1cf200cc001009a 0x1c3c31986df0ac2) (w 0x12ba026cac31096 0x103c058c59719f2 0x60411c8433025b 0x215c029805f148e)) (q (w 0x2c7c54e834b0f46 0x332c474405f873a 0x30143df81f514ce 0xfd416a88b51292) (w 0x17c4f282430746 0x24ac21d826d1466 0x15f44bf8351097a 0x38c0c08101121e)))) (q (q (q (w 0xd2c3d18857186e 0x17e1ce8b1f153a 0x26cc4a48d451471 0xfec36683f4826f) (w 0x291c02f813702d7 0x2c7c61b87a301c6 0x12f4495834b073a 0x243c2be83511366)) (q (w 0x15f40b5405f8202 0x77c2ec88e882d7 0x4dc35189e511a6 0x12f4495816b1292) (w 0x404487857d0e1e 0x26cc1a5839d148e 0x21d4372819282e3 0x1cb445a88ab0fc2))) (q (q (w 0x1c3c51489e50882 0x1dcc39e41818afa 0x1c3c0db819380c2 0x18d20f2c60d0afa) (w 0x159442887bf0326 0x175c0e881e50d9a 0x60430686a3026e 0x38c072836d0432)) (q (w 0xe44523811302e2 0x12f4495834b073a 0x243c2be870f1366 0x2eb450f41378202) (w 0x1cf20b8c9e50ee6 0x5c4523419380c2 0x3160fa80c482e3 0x183402684890259))))) (q (q (q (q (w 0x1842198a470302 0x22d445487e10506 0xdb410c81710e5a 0x12f449580e301ca) (w 0x404487857d0e1e 0x4dc180830b0492 0xe741a58bc51466 0xd4415a89b3085a)) (q (w 0x1d92026c05f12fe 0x1f7c3de8169039e 0x215a096c2490506 0x6061ce81718552) (w 0x1b40c080c511d1 0x25fc10c812d00c2 0xd441ce8101121e 0x316180830904d2))) (q (q (w 0xdb2096c0ff0559 0xd2c134812d018a 0x5ac52340c5873a 0x4dc02680c51292) (w 0x17c2168bc51466 0x243c4bf83510afa 0x24ac1a5839d0202 0x290a026c9b3097a)) (q (w 0x1364d9804d1b4a 0x311c096853106d9 0x17e508834b029e 0xe5c1cc82bd0259) (w 0x28442a4872900be 0x26cc1ce834b009a 0x1edc69a88d2809b 0x494388829303c6)))) (q (q (q (w 0x22cc364872c80bf 0x1c443db87bd1496 0x14e45cb8a68818b 0x18447489490152) (w 0x17e44b081df03a2 0x15f402f8a1f018a 0x252202fc413024a 0x78c0e88a1f18d6)) (q (w 0x31ac50f413782c6 0x2c7c1b482390012 0x404487843114d2 0x3140b1416b9422) (w 0x5ac4a4811d03a2 0x404487805f0826 0x168c5d88cf682d7 0x15fc50f849b0aea))) (q (q (w 0x24ac02f8a1102d6 0x243c071810b025a 0x11f4526416b8202 0x6062a4825916aa) (w 0x1845ac80330135 0x314341816711d2 0x11145b584010826 0x243c61081d1023a)) (q (w 0x60450840338202 0x29a44a480330afa 0x25fc1b5836d086e 0xd440268101121e) (w 0x26e21980b08067 0xda422288770b69 0x287c2d181fb0136 0x14402e83730afe))))))) (q (q (q (q (q (q (w 0x24ac02f8a110296 0x40448780e30216 0xd44019816b025a 0x4da02ec97f009a) (w 0x284402e809b818a 0x5ac495805f0226 0xcc071810b025a 0x404487897f009a)) (q (w 0x22019c41306a2 0x1b4c50f8013013a 0x30f44a48a690bc2 0x317404d8113023a) (w 0x104c080890f01c6 0x17845a5405d8ab2 0xdc411c8009143e 0x243c2188a69163e))) (q (q (w 0x1cb204ec5590202 0x304452588a9076a 0x52c04e41378e22 0x243c02e81371292) (w 0x2202ec4130202 0x169c0858a1f19ba 0x243c2ac805d1256 0x8e41b8405d8202)) (q (w 0x2e042188a69163e 0x42c02f892a813b 0x27942b2809d01c6 0x213c454872d0d9a) (w 0x4941bd880d1496 0x404487805d1422 0x4a02ec4130e22 0x284419689130b46)))) (q (q (q (w 0x1742bf857d143e 0x215a02ec101121e 0xd3c02e805f84b2 0x1bb419e86f70df2) (w 0x1341a8897f0066 0x1be41a7805e8067 0x13ac67c85b880bb 0x212c47d8489095e)) (q (w 0x28442be87b31152 0x243c29f85490b1a 0x184c27280d080bf 0x17c2ab409d8c2a) (w 0x1a8c01680391452 0xdb41b584010202 0xdf202ec12d00ba 0x9441148427068a))) (q (q (w 0x15942e185c50b8e 0x17e03581250e22 0x17a02cc65100b1 0x212c26b881b0aba) (w 0x1cb202fc953101e 0x292c458837d0d9e 0x1c4414187d90fba 0x13402e817081a3)) (q (w 0x244c009405d92fe 0x6043768597026f 0x15f450885490b46 0x404487857f143e) (w 0x4de196813682d7 0x1b4474820916bd 0x20343de816102e3 0x4dc3928a3319da))))) (q (q (q (q (w 0x744211816b01c6 0x25242d18a47023a 0x169c63585491256 0x15fc2be8a1f1422) (w 0x404487897f009a 0x29320b5c05d0066 0x26c03080e31172 0x4740e884230a3e)) (q (w 0x4044878c6b1292 0x169c495800b06a2 0x28cc12886ed148e 0x5ac026897f0e4a) (w 0x108c04d418180ba 0x138c4a480e3023a 0x60462e81370bc2 0x243c2d3892b148e))) (q (q (w 0x1741a8804d0202 0x26e1ba854902d6 0x22d445480e500bd 0x1cb40db88d305f6) (w 0x10f41eb8229039a 0x49438889eb04a2 0x27202fca1f03c6 0x27636f837d04f2)) (q (w 0x212c52685c3067a 0x39440787bf10ea 0x22ac454806b01c6 0x1ecc0db88d3116a) (w 0x28cc02c8a2913ca 0x27ac50f81e300be 0x494388835112fe 0x243a0c0c101121e)))) (q (q (q (w 0xc0a0b8c10102e2 0x2a429c8073069a 0x38c4a488e9149a 0x59c4b0863503be) (w 0x1ecc45a87bf02e2 0x8f451980591452 0x243c092803312fe 0x26c50881810202)) (q (w 0x174005803d02d6 0x114a01ec43b009a 0x164519405d8c1e 0x6dc12889e50153) (w 0x7fc474806d01a2 0xd3410c805d039e 0x24ac085836b06e2 0x2844092803d1842))) (q (q (w 0x25fc019816b0136 0x1c441a88101121e 0x12e423a4033809a 0x1e443408615105a) (w 0x4a42b182790dbe 0x1c4454388250aca 0xf60358065024a 0x17649585a706e9)) (q (w 0x59c0db83370f6d 0x71c0c9409b8afa 0x15f42eb87730136 0x291c211811d0e22) (w 0x168c43b8cf68137 0x230467b40d18b2e 0x4a62a485970b46 0x4a450f80590011)))))) (q (q (q (q (q (w 0x25fc080890f0ab2 0x4a404d8a108253 0x404487894903a2 0x25fc026835100ba) (w 0x46411e805e8137 0xdd202fca110afa 0x26c519805f01a2 0x174080890f0876)) (q (w 0x26e4bf804d06a2 0x1fec068c597077d 0x272094c09b0233 0x21d442585c30dc6) (w 0x1ac072880f0f7e 0x234c45a88ab1152 0x28a44f287b3036e 0x4a450f81e300b2))) (q (q (w 0x17c092857d1466 0x25fc4f5843b1422 0x1c441a88101121e 0x2e3a02cc05d009a) (w 0x26c02c83750bc2 0x287c2ba80d080b3 0x40448785590012 0x23a40f5803c80d7)) (q (w 0x22a403688751096 0x15f43d981b71156 0x73c38889eb024a 0x33b201ec9e51452) (w 0x13fc5198a470846 0x27a04ec80f0bfe 0x1f2c68182c30446 0x1b0c40686850d3e)))) (q (q (q (w 0x108c3c187630a6e 0x94421286a1148e 0x279451489eb1476 0x23045ae8cf681a3) (w 0x21f444480d11466 0x82447485a3013a 0x1ac50f8a670226 0xf450880090a92)) (q (w 0xf6080890f0876 0x24c2ff8af70161 0x165c23e85a3025a 0x114401e837519ba) (w 0xd4402e80590066 0x2a2035c97f009a 0x114401e806b00be 0xd44019805d00b2))) (q (q (w 0x243c4bf804d0876 0x316c521403d8202 0x4fc150403d807a 0x1761a3835880b3) (w 0x17e1a583a117e1 0x1ae20180cb08b9 0x2eba04ecc5b045d 0x94430040a980da)) (q (w 0x1dbc0008a008163 0x28aa068ca0313e6 0x944578837d0bba 0x260400b833f024a) (w 0x3964da8a13146a 0x4a63b780011451 0x302446b802b0965 0x28ca096c66b08fa))))) (q (q (q (q (w 0x5ae49285b30ede 0x4b4094842b0bba 0x2034427833b0912 0x1bac374865b06aa) (w 0x4a6092833f0f4e 0x49419f842b02d5 0x2bc401a88d6825b 0x5ae335847d1812)) (q (w 0xcfc094c12912b5 0x196c4d48a230abe 0x1ba4375816b0e12 0x4a20b8c3550f4e) (w 0x1e9c384833f024a 0x1dbc00089b28253 0x1ba438480e50252 0x344335865b0f4e))) (q (q (w 0x27404a8a730752 0x4a409681ca8253 0x1ba438480e502e2 0xea4068865b0f4e) (w 0x274335809514e6 0x4b63b785ce8253 0x196c38480e50252 0x1ba43358a730752)) (q (w 0x27404a80d10f4e 0xc54585801a8253 0x103432385dd15fe 0x2824383833f04a2) (w 0x4a4503897106fe 0x1bac38480e502d6 0x34432d87a70dd2 0x25433583550876)))) (q (q (q (w 0x4a604e8a730752 0xb2c6ec83cf0151 0x177400d82830cea 0x191c18e840d0fb6) (w 0x94419f87130442 0x1b1c18782128153 0x249a0c0c4470d7e 0x4a20c9c33f0bba)) (q (w 0x1c1c05441298f62 0x1cc43908a08838f 0x2a40ab41cb8cb6 0x22dc0e5843b0e0e) (w 0x27da0e5c57b0cd6 0x281a0f2c9f3003a 0x2f5c37486eb02d6 0x79633581e50f4e))) (q (q (w 0x7940e58bd706fd 0x15ec335809514e6 0x2741aa843b0252 0xf7c0c084588253) (w 0x103400d8685062a 0x241c18b8647063a 0x254479843b0cb6 0x19ac36588f714e6)) (q (w 0x5ac47f41818e0e 0x24146ac86e90dd6 0x4a404a809d06aa 0x314c094818118a6) (w 0x5ac4824129813a 0x1e9c0c086e90dd6 0x13d4194418186aa 0x2540c088fe83cb))))))))) (q (q (q (q (q (q (q (q (w 0x204c02a8bf68303 0x3920f5c5370816 0x1e9c5eb86e90e12 0x280c33580950cb6) (w 0x314c04e818106e6 0x29cc1d489b483eb 0x79467a41f583ea 0x14dc33588770cb6)) (q (w 0x268a0f2cb8f0b16 0x72458741ff8b46 0x1840ec89a30b2a 0x2cd436284b505de) (w 0x1fec28a850f1266 0x7941bf81ff19ea 0x14dc5c78a730b16 0x7d41aa843b134e))) (q (q (w 0x314c0c08da50cd6 0x33ea0f2c09d0252 0x145441c82770152 0x12b40e487050a26) (w 0x196c2d281eb0042 0x2e3c29b858b0cd6 0x76469c83dc8393 0x237c37386ed0f96)) (q (w 0x112c3078d59101a 0x108c3a284470672 0x145449d86c5161e 0x29cc3358c9b0ff6) (w 0x2e3c29b858b0b7a 0x32a43cf41ff824a 0x7fc32d873103d6 0x19ac1aa843b0392)))) (q (q (q (w 0x7fe5c78537012a 0x3b40ef83e70b05 0x18419c88df123e 0x13d40108bf70d8e) (w 0x16a42d185ab09e2 0xcfc335812503fe 0x196c19441ff8a6e 0x14dc33584cb09ea)) (q (w 0x87e0ec81608427 0x7fc10981c913e5 0x19ac5eb80950876 0x1bac0b589f48393) (w 0x177450a8d590dd2 0xcfc1aa825106fa 0x285a0ffc12512e6 0x1ec450281ff0cb6))) (q (q (w 0x7940e481ff8e2e 0x2740948181012a 0x10aa094c1f518a6 0x72c5048925024a) (w 0x1ec419f81ff063a 0x604000837e8303 0x5c20c0c7b10876 0x285450381718af6)) (q (w 0x1c240728a730302 0x36943d8865b0c16 0x6063d385b30cd6 0x6044b9812d116d) (w 0x3943b086850b4a 0x113430586e70e12 0x1eac539865b0f4e 0x4b66d287b10cd6))))) (q (q (q (q (w 0x32a46b4844d190d 0x27ca096c355025a 0x108c24241818e42 0x24ec07683f10393) (w 0x280c10081f9123e 0x72e38289f51346 0x5ac50081811626 0xd543d386e90dd6)) (q (w 0x3440e5418190fe 0x4b40c040d18252 0x3444f941818252 0x346094812d1402) (w 0x24643428d8b0475 0x72e11082011712 0x19ac36587b101a1 0x7960ff89a681a3))) (q (q (w 0x245c48c80a91249 0x1dbc0f241f59246 0x7d60fa820103ff 0x39421d870507e2) (w 0x196c30587a70e12 0x19ac53983a917ae 0x28cc0e389b28427 0x7920e3c97f1452)) (q (w 0x1d144a1876f03f2 0x2a448587fd1496 0x8a619f87050876 0x20244918ab50b05) (w 0x9440f2837d0402 0x281c2af8a2302e2 0x1c24072833f0452 0x2f5c32d860b0f4e)))) (q (q (q (w 0x84c3358a730752 0x26ac0e581fe82e3 0x39422881711352 0x196c30587a70e12) (w 0x19ac53983a917ae 0x10ec0fa41718e0a 0x182c3d3870901ca 0x19ac5eb87050cb6)) (q (w 0x7920e5ca730752 0x108c3de85c90526 0x3b42c184851006 0x259c4b8833f0396) (w 0x71c382821302e2 0xea4305870901ca 0x29cc32d87a717ae 0x10ec096818101a2))) (q (q (w 0x34604a866b0252 0xc7432387550035 0x1bac0b5890501cb 0x196c3d389070dd2) (w 0x23cc1aa870511fe 0x29cc1d488f71222 0x4a662980d1012a 0x3440948001121d)) (q (w 0x2f5c480412998a6 0x314c068866b0252 0x1c6c058409d813a 0xbb417f40b1867e) (w 0x108454686a504aa 0x4a624b84ac81a3 0x8ba096cbb316a9 0x1c34f416b873a)))))) (q (q (q (q (q (w 0x19bc5c48235076e 0x14dc1e983a5066a 0x5c61b28b14800f 0x243c0c0c76d1221) (w 0x72e27a869e838f 0x79632b84990f19 0x7d62ef86a70b75 0x7fe24985df0a35)) (q (w 0x3a109cb9f1405 0x8042cd88770b56 0x8d62d182128453 0x8d400785970425) (w 0x22040c4423587a6 0x28d44c08a2b052a 0x3b414a42398c76 0x244449689811456))) (q (q (w 0x135424981f4847b 0x1ca411482350996 0x331c11741f587a6 0x25bc03688de8453) (w 0x966197817e846b 0x84a133c76d002d 0x9de2d1826d87a6 0x2dea13cc4951535)) (q (w 0x2522149c44908a2 0x47c11e82958eda 0x15f4396863f1156 0x8bc23181c713ca) (w 0xb7c01d80e3021a 0x12ac34282e50d3e 0x1b143618bad0c86 0x7e410481530526)))) (q (q (q (w 0x204c288835f0c06 0x169c126800b0a6e 0x24f413c800707a6 0x1db45cd400788fe) (w 0x330c467403b921e 0x9e608f863502ce 0x1efc13c82951295 0x1842be872d116a)) (q (w 0xdcc21d81530076 0x1044015824d0be6 0x2044e783d313ca 0x2f4c25786430cc6) (w 0x11fc49e80070f1a 0x180a003c5370b4e 0x1c136403b8b16 0x8ba003c1f504ee))) (q (q (w 0x1db427e41539a1e 0x9361e981f599ee 0x9e62be86351769 0x8ba14ac76d1259) (w 0x9e414a42a1922a 0x15f439688b50f7e 0x54c49542798e1e 0x1efc13c809b1292)) (q (w 0x1844f2872d116a 0x12bc23d86430cc6 0x14dc1e98a9b095a 0x54e2be870f0b4e) (w 0x28cc5148955045d 0x151a04dc09b12fe 0x21d404d82a10eda 0x19bc32b872d1156))))) (q (q (q (q (w 0x11f428989e50c86 0x1454287815308e2 0x14dc1e986030ff6 0x7a04dc57d0e1e) (w 0x22d43df81631bb6 0x54e387857d0e5a 0x9e61ce834b1499 0x233c08f8683122d)) (q (w 0x9e411780ed147a 0x22d43df815301c6 0x190c33786630e5a 0xab60e7857d0e1e) (w 0xaf602980510721 0x9e42698d171172 0xe741a582a9086e 0x2c3c355863a84f3))) (q (q (w 0x3b40a983610587 0x14dc1e98279045e 0x12b424b808a84f3 0x54c161847d1172) (w 0xf4c14a827901c6 0xab40e7815b0a6e 0x169c0fc82090dfa 0xe2c07041538be6)) (q (w 0x37740cb845506a6 0x235415b82e309a6 0x12d429a869f00f2 0x3284288847d0aa6) (w 0x20446858d9d054e 0xab40a983a5066a 0x14dc1e985f30dfa 0x8240fc824d0b4e)))) (q (q (q (w 0x1f0c23e84dc81c3 0x2044153822f1942 0x14dc19a866f0032 0x8ba0a9c5a71256) (w 0x54c02683510f86 0x26c0708a671256 0xf4c2f983730876 0x136136824d0b4e)) (q (w 0xf4c103876d121d 0x315c0838b748137 0x1db44878237074e 0xf4c1b9807f0136) (w 0x1fc16781c680ff 0x9b41e9824d009a 0x1c208826d0b2e 0x2d9c06f8092809b))) (q (q (w 0x4a03fc729028e 0x1ca40a7832d0aea 0x3863b688588137 0x26c1e9807f10ae) (w 0x12a003c007009a 0x345c216860f0d32 0x28d2025c4cb0852 0xce444a404d8eda)) (q (w 0x1e13b80068137 0x1b1a083c1a7045d 0x54e326868f0756 0xca0cbc3a5153d) (w 0x665088a010032 0x287a019c101121d 0x1c3b981a78eda 0x8dc00384a0846f))))))) (q (q (q (q (q (q (w 0x5fc32b804a846f 0x134c358404b8a66 0xcc4257865700e6 0x8345b7853b0d86) (w 0x12c2db8c8d153a 0x14d40dd82430d2e 0x115408d81a30356 0x1ac06587a31ad2)) (q (w 0x4c420184bf187e 0x8bc1ce834b046e 0xc42ab411b800e 0xf24208403188fe) (w 0x1042098c27109a6 0x2d2c208417f829e 0x1ac428a813102fe 0xc404c853b0d86))) (q (q (w 0x10b432b864f05ce 0x10a43078d170096 0x832018c6f10dce 0x14ec2f680c11916) (w 0x205c01886c70a4e 0x12c21683f9085e 0x1d843a484290c1e 0x345c34b85b30002)) (q (w 0xe1417984108063 0x183c02580010062 0x1d2437886e70852 0xc668b86970ec2) (w 0x2662f685270185 0x1042060c0930aed 0xe1406081318002 0xa9c56884ae8183)))) (q (q (q (w 0xe4313800f0d86 0x6b41738245005a 0x16dc04c80c1102e 0x1b9c37887490062) (w 0x10b41fc842f0ec2 0x1a5c214860f0096 0x46c1aa80071a2e 0x237434e820c8063)) (q (w 0xa3413280890952 0x2b545bc82150a76 0x1a5c01883a50cde 0x10a40038d170c1e) (w 0x10b4457842d085e 0x12e01584d28063 0x1d2c3ac860f0d85 0xe0c2b686fb0a2a))) (q (q (w 0x93c2938c3d0926 0x3064fa87290a92 0x182c39481710ee6 0x1c01881971ad2) (w 0xb344158d3082ff 0x48423084c908ea 0x1efc43a8ac309ca 0x22d445588a90882)) (q (w 0x1cb44aa82210c0e 0x28ac4888a3503b6 0x5fc4a581571302 0x1c39481710182) (w 0x331408d87510e02 0xc40cb863b0c16 0x4502417f9ad2 0x5fe0bf81308347))))) (q (q (q (q (w 0xc077812f02c9 0x1ed441584750646 0xb34346888b1122 0x1b9468184e50992) (w 0x181c43a822112a2 0x3be39483108007 0x1f844b7800313ed 0x1cb445a88ab0f7e)) (q (w 0x33143a887010afe 0x3492001c1b10c76 0x27e2097c1ef0322 0x30407788ff0006) (w 0x4c42ac872902e2 0x46c003837302fe 0x35a401881970c16 0x4409982928007))) (q (q (w 0x1b9c32085911806 0x36c422a81710c1e 0xc40cb8003074e 0x30606e81948007) (w 0x164463985b301de 0x37632081310a0a 0x37606e818f0581 0x2f2412c8c2d082d)) (q (w 0x374377874907de 0x1c00186570e4e 0x15c29d80b88007 0xc4c362839b038a) (w 0x1ab413582a70dee 0x2e632b8727017e 0x285450b86070a19 0x21d411e877312e6)))) (q (q (q (w 0x3314380872d1156 0xe1c61e40bf8c76 0x152412780b30d5e 0x1ca405f857f13ea) (w 0x240c3b989108167 0x1c09880b3017f 0x46c1d383250062 0xd7427280448167)) (q (w 0x3b4090850318c6 0x2b0c303822112aa 0x28d449687bf0f32 0x22d445489811456) (w 0x1c042bf872d0ee6 0x11635c863b198a 0x11406ec24f13e9 0x1a1436186af017e))) (q (q (w 0x14ec21a80010166 0xba408d800706e6 0x2e422a83a7039e 0x1160188197064a) (w 0x2ce10685b30a09 0x27d42bf8235003d 0x4bc07788ff0452 0x1c02281310166)) (q (w 0x73c08d870106aa 0x18ec6628455074e 0xc9415d8d250172 0x35a401881970006) (w 0x13943728c268007 0xd0c0768613124a 0x242c40f83570dc2 0x22d43cc87e10442)))))) (q (q (q (q (q (w 0x12022c8ab10ea 0x78c076812108c2 0x25ac4bb89170c0e 0x21d4561804512f2) (w 0x22ac45487bf0f32 0x1c042bf872d116a 0x31d4293819e800b 0x21e468186850b3a)) (q (w 0xd5c4fa88010b5e 0x285c490822101da 0x18ec12d800512e6 0x10241ef8701198a) (w 0x4c2002c8af05d2 0x1ab413585ef0932 0x22bc00280458cae 0x96c0c48a16800b))) (q (q (w 0x8e43fe8ac30ee6 0x2040bd80e306b6 0xcf41a9809309b2 0x1c0434a875b0df6) (w 0x15cc244860b07be 0x262059c7290282 0x92405980998b16 0x33240a083910702)) (q (w 0xbd46d88131079a 0x11419280bf074e 0x2641e64045915e 0x281a04cc32505ea) (w 0x26409840b38002 0x140228685017e 0xc4578031000e 0x8a46a040058236)))) (q (q (q (w 0x7746de404586aa 0x8a438080450c7e 0x15fc4fa404586aa 0x167410c80bf008a) (w 0x11bc240800f17a2 0x4c404b85a1028e 0x48c1cd83a70226 0x331437486f70a76)) (q (w 0x20d46c486c70d7e 0x1a3c0cc838f1b3a 0xd5400380050cc6 0x101c1ef80310236) (w 0xc45783250812 0x50c26c8c9a800b 0xe3c106843f058e 0x2bcc5938cc100f2))) (q (q (w 0x97456f8d9d07ee 0xe943378ad50222 0x10244578325000a 0x46c1aa80070006) (w 0x1664488fe8007 0x280a018c021143d 0x25e4dd80458ee2 0x8ba04cc42d1789)) (q (w 0x14dc0ba40098012 0x25e04b80208173 0xdba05fc2e30d3d 0x319a077c34f01fe) (w 0x13a425a411187d6 0xdda090c4b30bde 0xdcc0fe837b00ba 0x48e096822e80bb))))) (q (q (q (q (w 0x23e2096c13b1835 0x2cc514412f813a 0x50e02985ee8167 0x4820b2c1250fe9) (w 0x170202dc05100b6 0x1dbc4df41218026 0x35742c141718ee2 0xee4117417581da)) (q (w 0x11942ff81ea82ff 0x2f5c39886e90b4a 0x63e539866d0cb6 0x2e2204bc09d012e) (w 0x64618282b50d3e 0x14dc3cf8b0f15a2 0x144c14b8bf6832b 0x1ac20cbc5370d8a))) (q (q (w 0x1e445c81970322 0x17d4409850f0b46 0x29cc0c7809717ae 0x23e204bc66d0cb6) (w 0x1dc4010418f9a92 0x352447f81918b4a 0x24420c7c095031e 0x2fda0c7c18f1a92)) (q (w 0xbe427e41978ce2 0x14dc4ea85970b4a 0x280c23b847d0ce2 0x3fc4d04197832e) (w 0x1d4c50940ff8772 0xc20ccc113024a 0x2ad463381ad8b4a 0x3b40cc81610f72)))) (q (q (q (w 0x8bc2d3892d07d2 0x7a4501801701fe 0x21c03c88eb10b2 0x17cc0cb80610106) (w 0x2544e6818f012e 0x3fc65589b481ff 0x1dc4000803081ff 0x65e04a89bb0be6)) (q (w 0x65c4f98721018d 0x78468340c781fe 0x1a1467189d4832f 0x230c0b0875700c2) (w 0x160c40187990f7a 0x2ac19f83f101da 0x26f44ce891b192a 0x165c11787050ee2))) (q (q (w 0x1ea42d181cf0b4e 0x1cfc5c78a7d0a6e 0x63c04a82750e56 0x31c5eb8cab01fe) (w 0x31c0d680970ce2 0x100411740958be6 0x2ae297819e812f 0x31e390854908e5)) (q (w 0x8ba07fc2b1045d 0x1c443cd418f8f46 0x16943b6897e8333 0x2744be898112de) (w 0x776249812c8377 0x7866228a79016d 0x8ba0f4c49315dd 0x2314283410b8216)))))))) (q (q (q (q (q (q (w 0x26020f5c7b70d86 0x25c4000897f0ee2 0x7be3d8809d12d2 0x7bc4be87751301) (w 0x7bc0dd896883df 0x25cc3b989808377 0x27405341ef8376 0x6ec4b981ef12fa)) (q (w 0x6ee1a7822e814f 0x31ca10ac3b3045d 0x8ac1174229827e 0x8d61dd822e8457) (w 0x8ba11bc369045d 0xffc117423986d6 0x426084822e847b 0x8ba122c36f045d))) (q (q (w 0xd54087424d86e2 0x436086822e821f 0x8ba12cc367045d 0x8c4117426b8762) (w 0x9b652d822e8463 0x8ba13bc39f045d 0xd8c11742798696 0xa4e1a6822e851b)) (q (w 0xf12119c233045d 0xd5411f429786aa 0xab65d2822e847f 0x8ba158cbab045d) (w 0x22ec11742bb95f2 0xb0e5f4822e8583 0x8ba166cc37045d 0x297c11742a98552)))) (q (q (q (w 0xb563f7822e859f 0x8ba172c35517c1 0x23c411742e78da2 0x3d607a822e85db) (w 0x8ba07bc0f7045d 0x19cc11742ef8cf2 0xbde666822e85eb 0x8ba0c5c18b045d)) (q (w 0x2a2411742b98572 0xbfe1aa869a85f3 0x8ba181c3551951 0xcac11743098c4a) (w 0x846108822e861f 0x8ba139c273045d 0x235411743118e8e 0xc5e1aa88d68627))) (q (q (w 0x8ba18fc355087d 0x17dc11743299142 0xcb6526822e8657 0x8ba120c241045d) (w 0xd541234333953a 0x5561aa8154848f 0x8ba19bc3550691 0x5bc117433b8726)) (q (w 0x406080822e82df 0x8ba1a1c355078d 0xcc117405f80be 0x1ae035822e8067) (w 0x8ba00cc019045d 0x32c11740ef81de 0xd1e1aa83608197 0x27fa01ec03d045d))))) (q (q (q (q (w 0x9fc25a422f8ad2 0x27fa13fc2070a6e 0xd2e52183498b4a 0x1d5c10c83df0489) (w 0x1854403837a869b 0x1ba1a7c221067e 0x7041f6803f013e 0xfe178835b02c2)) (q (w 0x290a037c20705ed 0xd5652282f78ee2 0xd5e4d9876d1369 0x4dc0a880df05e5) (w 0xd3c4ea88f2826f 0x244438086070846 0x370c48288f711de 0x2da179c62b121a))) (q (q (w 0x2754496806107ce 0x180c0e781ef0eda 0x3b414a41ef8162 0x27520c0c18103de) (w 0x20344bf87bd183a 0x1d140e880b101da 0x2524523890f1256 0x108c0f041818302)) (q (w 0x250449189051452 0x26ca0c0c1811456 0x6041ab41e18eda 0x1d1453c85828303) (w 0x29144a38a43067e 0x60448689b11252 0x7be24786388303 0x25f4321882100ca)))) (q (q (q (w 0x16044ea84b510a6 0x17cc0b0816300c2 0x20343de880b110a 0x1dac17e85d2869f) (w 0x1a1c06a8c610382 0x356211873f0d12 0x21d4381834d0c2d 0x35441b42fd917a)) (q (w 0x25f206ac7030e7e 0x20fc21282e90626 0x239c04f85d10ec6 0xd143b889c9034a) (w 0x23341a780eb01aa 0x203440788850f96 0x149427d85591016 0x181c51b85750226))) (q (q (w 0x1a1c344842303a2 0x20fc2e8874081ab 0x1b8c1a282550ba6 0x1a1c06a837b0f06) (w 0x13ec0fe82fd0d12 0x155c23881811192 0x152408984730e12 0x28dc04985250bbe)) (q (w 0x169c4948135121a 0x35c66e8a270c0e 0x108c2d28a430e7e 0x29142ba8145128e) (w 0x165c00a80c71362 0x215206ac5a300fe 0x5842c080eb0f0a 0x25f44ea806102ce)))))) (q (q (w 0x1ee43c18ced04ae 0x15642f980d51012 0x44c0fe8093019e 0x24342d3892903a2) (w 0x5144a38423026a 0x31c4d88a450aea 0x168c03f8597002a 0x35619a8d0a819f)) (q (w 0x2fc06a820b0c05 0x23244ea808704da 0x51423987090302 0x14942ef85490226) (w 0x33742d38093018e 0x542ba813501ae 0x16942d1807f0b2e 0x1d7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072663),(1,139101174423673),(2,136903426236440),(3,123708011634809),(4,8412152194057900466201),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,1351806),(12,76170222711481077169332276),(13,2576153253188748146221171624812585),(14,16711983319),(15,2454463750953809558968432324673544),(16,138555177050236),(17,10920940888539839766533),(20,515044718053547161499015979150),(24,138555176222816),(25,138546787024920),(29,123709756670112),(30,9298118385984391315508),(31,8503915432530470034240835445575998605901210401311329686275106099351945234),(34,14228103233),(37,932327046280978566),(38,126452226793574),(44,1040449725516685447),(45,8560329701575210754183),(46,6287839163020111044943508718927876),(47,959367336950964276),(52,107603142224867123278454820),(53,1139516820946157620),(55,1013416029299187764),(63,1013428127350055059),(70,16644571233),(72,31133566403653505653219348),(73,119861197504711),(74,16711950505),(75,106115556941876),(76,8523265057949247488175),(77,8301971688004395319432),(78,2040001),(79,389300641935207681905832873525591345864708),(80,123153423269953),(81,314463369556499307610327195673),(83,1376296),(84,2576153252886442737705284366835737),(85,9335115464621499588753),(86,71335183677961896652873934),(87,626473221542612510257459929129),(88,31133566345106709893292054),(89,125358687879268),(90,14228070465),(91,93091900341310668878880793),(92,1044958821964054664),(93,62266801009150399167463567),(94,131402243891334),(95,1135037413527748797),(96,981871590655615127),(97,1062972121566273712),(98,84931503408416281153953814),(99,1121520016703529167),(101,1139516820946296884),(103,8302003224197037228135),(104,70622499146272975151635090492348579887),(105,139103590383803),(106,129757473153193),(108,57429880105953286979477646),(110,139103254986848),(111,1108009218089869462),(112,657599221734547577),(114,314474553190458098377350881321),(115,138551351033977),(117,8302003224198513844327),(119,959370085729984564),(121,127008022667411),(122,8265100717856723771444),(123,7932928701997742448692),(125,138551350992993),(127,1121513416479154228),(128,138548733771828),(130,968375085693083783),(131,1139548157161881652),(132,117108257234996),(133,117108525670452),(134,117107988668468),(135,5756068780064155664437),(136,11363757335096324431892),(138,4575283464424686755886),(140,9298172440174499455100),(141,106115153993780),(144,981900731069595794),(145,64987621964039613358063668),(148,1044949476652384391),(150,968387732626989209),(151,136899398729752),(152,16980295801),(155,4990029900503500701046394720551058),(161,8781695141206178209927),(164,117112082473093),(169,1139537714687377601),(170,8080633278767754698805),(171,8456511577),(174,127557241979016),(175,124828933210833736237334566),(178,963857185367072791),(181,106115288719412),(183,7932928714642998607924),(184,123158188253309),(185,11437373174605322559519),(186,309511608144956658305802092552),(187,7932820615056929751176),(191,136901614182452),(192,1544941101653625165959662684010285098181815123085846028310),(195,1040411787399315588),(196,13208413748962578186278),(197,609136019684333933425994301492),(199,846777896961876020),(200,1121520016568606785),(201,31133566376633007601950745),(202,76170886960925112960450764),(203,702640711069343769),(204,2454458795566284514174299197874196),(205,1108003719121936531),(207,9335115465172194959549),(209,139103255052384),(210,1013428127551463569),(211,1135030259923492960),(212,84628054238687739957616648),(214,1121520016568582240),(217,138553499181212),(218,108312969494662),(219,2454463750953809558968432324689928),(220,7424248318090267605799171332358214),(221,12013690932),(223,86441664302022468498087962),(227,138548666638360),(228,2576153248049226785699225850290196),(229,138554371768492),(230,299614738804488115303301300246),(233,1062963875161890992),(234,1117016416941883512),(235,131406069620886),(238,118211392823449),(240,1135007170179309622),(242,127008023117957),(243,702645111263600673),(244,968387732492722311),(245,5699941469195298534517823649857598),(246,131405532577964),(247,59489565134428437384166937531401969670),(250,1135026966690889849),(253,105015575683230),(254,1491011),(255,8781663607213365256334),(257,123158188204128),(263,51177732271744540592822693277680771078),(264,584376917884760118676025540660),(265,16913170553),(266,106115288473652),(267,2039991),(269,11363757328498919055401),(271,84625951183758698876117000),(275,126034501659974902866935813),(276,1040449725718012039),(277,95119098552372),(279,14228062310),(280,92919806599220),(281,125905424130100),(282,136901614051380),(283,846777896962129972),(284,846777896961998900),(285,11363757328497979400217),(286,106115557072948),(287,774711505958502453),(288,117111142899764),(290,846774597487591476),(291,4706083587042561631185704712175669),(293,1072091741169988442425332670500),(294,846777896022474804),(295,139102516789344),(297,1040453574143393942),(300,101715899752500),(301,125359358943332),(307,11073986681),(309,106115288604724),(313,74659582035868850068856884),(315,101717107875892),(316,12282388532),(318,89464348029139843910148101),(319,8301926652010738950280),(323,6510272577),(324,69521130762158961568317574),(325,36876517584271886373928979),(326,98417364869172),(329,12550823988),(330,85770296565788),(331,7084382990302365024309),(332,7859141725702904152197),(336,106115154313268),(339,15503843504),(340,959367886975164468),(341,118211594346631),(342,959382182505422900),(343,272377942209160293484603891737),(344,968391031027605556),(345,10367538570177045381128),(348,1112492474402897972),(349,139100905914420),(350,855785096552194183),(351,38085258972469627871150124),(352,68915560921586090655162420),(353,869298094457782324),(354,881448370804924729788666880045),(355,139103590588564),(356,257518126937652015980712460305),(358,869298094457651252),(359,117112082309172),(360,74961333834901890245099640),(361,69288544868722721246115820953237954577),(362,136903627317300),(363,9335178530960208158913),(364,8265123246852460290144),(366,968361341193584766),(370,70126147096801535897665589),(371,118211795263540),(373,14228070497),(374,9187523500929902125108),(375,959376132037197876),(376,11363649242107862032389),(377,185596460809164063020853875712773105105493209842384918),(378,959372834844647476),(379,1135043454063018049),(380,1112492474402766900),(383,626467786025566774629265080373),(385,9335174033409303707701),(388,1044961022799028276),(390,106115557081140),(391,9335165016312028405812),(392,8301904129063189209140),(395,75264081897717704300724277),(396,1139534415145844822),(398,3984960646211910934569),(399,5756068781163868618805),(401,178125984538633),(404,7121289979352054923316),(405,136903627644980),(406,68915560921586090655121460),(408,1139538263033618577),(409,959370087072161844),(411,702645114753835061),(413,74356059173768746019110964),(416,31133566376633007601950749),(417,574473397090852727758504665141),(419,70126147105793340647440437),(420,139104865755256),(421,136354542354552),(424,1134999473396588649),(426,138555109081153),(427,138550679904310),(431,123709957873817),(443,1396149973036613654),(456,855785096552431766),(469,139103590424753),(484,968375087236694163),(486,8191322748762549837977),(488,217895582757038166813528195080),(489,139103321989303),(490,1032478867289171909012273487901),(492,968374535333118078),(493,886454532439467932373360123908),(498,299617156656059776273589116966),(499,11400231966485950660616),(505,309521885896220999687650746397),(510,116008745582729),(514,123160269267102),(520,14362288214),(530,13208364209366676987945),(533,2048763556934763688188181169250326),(537,959375034069352613),(540,8449568166842706763911),(545,16711983288),(555,7121289991448763343008),(559,118211795386501),(563,113945538607230190308630566),(564,108311694327940),(565,109411205955716),(566,116008275722372),(567,124804368744580),(569,1108009217821393103),(573,8486515701483451195561),(577,139101174472756),(578,287228385538451353318900047892),(579,1026937276964839556),(581,1071986468787331217),(583,1468220762757849094),(584,2454463747326441646688199405412374),(593,116556353511511),(594,1035945575865442438),(605,7932969247588931018888),(608,869299194304913553),(609,224305472905220),(610,127008023117960),(611,2941239),(614,112709740839044),(616,8486529181490973843486),(617,113809252466820),(620,120406322233476),(621,2150098843603716459575852614696964),(623,13208332683068297371689),(624,1139533865322020892),(630,123709756547225),(638,119860593524862),(639,127008492937429),(649,9298230997419579539653),(652,8781663611061588770958),(666,15302434965),(674,7932789082711437377590),(693,1044960472104304838),(695,122060220711062),(698,123709488226454),(705,11363757328498918924313),(706,8265109703064537825376),(707,136354073288824),(708,1135043454063018081),(742,2576128491667288936085707345477676),(746,1052338497703708889209842769924),(756,93696436884977388666396697),(757,127557309071495),(773,15436906723),(775,12953534641),(787,14631444613),(791,84628054139608548155506696),(792,8377402724799867251619418779992086),(794,84628054391811227068342280),(796,108202698242201285109932073),(797,1035953269896061033),(813,2040039),(830,8043708269824144621700),(831,959367885968556165),(847,1135037413527748780),(851,1108007568553976006),(856,131407076245678),(873,1108005919286091926),(874,8560316187477793636484),(911,64986884076261718724280470),(922,75564985024914070948954266),(924,136904768413849),(926,1134981881210372192),(930,11437553313092724842521),(935,138555311210682),(957,7859182271293958594710),(961,11437553313091718209561),(962,1769950938648330244),(963,1787965337157812228),(966,127557309087877),(967,1823994134176776196),(968,1842008532686258180),(971,3514653),(972,3547445),(975,8560316187478465282246),(979,2040054),(981,16980295892),(982,139104999022653),(984,2040023),(985,13872496534515737878569),(989,20106967047813607907109932199730905105),(990,3514649),(991,3547417),(995,3456759802610970293228846808983953707041439748),(996,1139534415212462212),(997,3514655),(998,3547423),(999,4422080338314117699579800034803847),(1005,89767428043307229095829545),(1006,3481897),(1008,3547433),(1009,1769972931565568044),(1010,1040453574142902404),(1011,1783483730447679532),(1013,1819512527466643500),(1014,1842030525603495980),(1016,287233222680611878381962993672),(1017,136904767946838),(1021,123708950970527),(1023,10367615137968720093204),(1031,3547447),(1032,130856984641705),(1033,1035950524204638342),(1035,1139516820946346144),(1036,7932969247039242313876),(1043,1139534415212847257),(1047,64080743203953198289191044),(1049,138003139313814),(1053,299608087904474107049022824473),(1054,1026900988382969956),(1056,116558031536260),(1060,864771401797632064),(1062,9335065931074389000396),(1063,3514711),(1067,1134987379439861884),(1068,80273342496894),(1069,963850593599782998),(1071,6715326495144419672197),(1072,7932928714642126086279),(1073,819735405523927094),(1075,1116962534630105175),(1077,74357203016031898994720918),(1079,1035908187637710950),(1082,3416421),(1083,123709488226464),(1085,2924825),(1089,10330573015638421454853),(1090,3481959),(1094,684627416702812184),(1095,828750302635262087),(1097,1117009262330716185),(1100,1008886589873487968),(1101,76170591736445543856177300),(1102,93997782959210404992327709),(1103,8523265057949247438998),(1106,138551351042169),(1111,139101174472878),(1116,125909182619784),(1119,1117012568181407864),(1120,1040455223410835663),(1124,122060220711091),(1156,1013428127618572447),(1166,1108007568822427798),(1171,11437445230550093045801),(1180,711649014467035166),(1186,7933059319581075726472),(1192,13134545706772720951337),(1193,14942159953224739758086),(1195,299617156656059775173943246868),(1257,125908511531215),(1258,123708347064456),(1265,1396163716931960851),(1266,138553766912117),(1268,1116972980930379896),(1278,127558785278117),(1317,3383607),(1319,2393542229418190921537392270819348),(1323,11437512784544503603222),(1324,11437373172956055117855),(1326,117112082432133),(1330,833231906056503320),(1331,9297884160865784561694),(1332,106115691282591),(1334,108203214782563847118823494),(1335,9150310206077084893214),(1336,869283249036984350),(1337,2039992),(1339,455608181404255965171851526174),(1340,2548021),(1341,36572293687334791633207316),(1342,16711614633),(1344,127008023134358),(1346,8486529217774857560160),(1352,648587618325569545),(1353,11363739315200122454036),(1354,1116976830227611700),(1355,139104060145843),(1356,16711868600),(1360,118210855846020),(1362,3088693),(1364,287228385538451353318900097044),(1365,7121289990349184565393),(1366,16643973207),(1367,86321931657268),(1368,127557107761288),(1370,3416373),(1371,10367592619970448998420),(1372,1108003719927292039),(1376,8560158546095726952584),(1377,3383655),(1379,1139541563179573456),(1384,131407076188334),(1396,1121512867863363608),(1397,11437553318590417354790),(1400,1044961022799683748),(1401,106114214838425),(1403,122060220211335),(1405,11363716799950899028004),(1407,11437512784544503603238),(1408,11437553318590417379366),(1410,89464348029142593159110694),(1415,9298230997419579539660),(1424,1108003720128938134),(1426,107598678076773038438522948),(1434,819741999438700567),(1435,11437512780696078565398),(1441,9224480046622218576019),(1443,139103590686896),(1446,828755250907390100),(1449,123709353345052),(1450,118211795779732),(1453,74356059178275094828253334),(1456,7822122132367738052740),(1460,9150553435095270719608),(1464,1026929028479910053),(1466,7121267459154894831764),(1467,21103725755664602793293956060455157782),(1470,123709957988512),(1471,1013428127618302111),(1473,828750302635278469),(1476,129757943177392),(1479,15101313184),(1480,12214804599),(1482,14647012062339038109700),(1484,139105000005820),(1495,32038895664264827462058000),(1508,135255434215631),(1512,139103590449316),(1513,959381083127947397),(1515,16712007895),(1519,7932901679850289528979),(1521,11437512784544503373843),(1529,886400735277397602011667947561),(1530,936862535100989575),(1531,127558449922184),(1532,9150589481488032718968),(1533,76473708644076885393006712),(1534,138546787590241),(1540,125908377288852),(1541,125908376821907),(1545,122060220391559),(1547,16912425057),(1559,127008492937426),(1561,136353804632183),(1564,139102516133916),(1566,1108003719927685270),(1568,123160269275294),(1569,2474746160557239841457292339200020),(1577,16711688345),(1583,999917328669073543),(1584,2393557084698662332589892580884502),(1587,11363757332347545362452),(1588,1044962120297414791),(1589,123709487833223),(1590,11363739317949035880468),(1591,1071984268623061157),(1592,13872496536165005320245),(1593,127008023158934),(1594,1008926177124515936),(1596,999917328669024391),(1601,1013431975909269657),(1604,16711606425),(1610,475424894619898524779206213655),(1611,8744801651410431770822),(1613,119860996194508),(1616,8818588628804915822788),(1618,1116976830026424440),(1619,1035953267077488745),(1630,11363649242107862130708),(1634,15436030071),(1635,954848886466486293),(1646,125908511531156),(1654,93695551328666361425813529),(1655,828750302635253896),(1657,869283245211238424),(1659,1135026966690889852),(1664,1117016416471720056),(1665,107598678076772488547999780),(1668,107598678058758090038738980),(1675,106115691372716),(1683,9150598493085333971064),(1684,1062963875161702575),(1687,1035937327917416615),(1693,8560325195776425787526),(1694,1112516666678870180),(1700,16711491737),(1701,126456051982423),(1702,13872523567109692391477),(1704,1139547060267761784),(1708,16712122597),(1709,15503843494),(1714,1139547607807819828),(1716,139103590424764),(1722,50478740939424735659728916),(1724,9335061413729053474912),(1730,1076487319165960318),(1731,139104127238318),(1732,129757942767783),(1734,1062977069368598703),(1735,8264843959344669401113),(1740,15975497418159247663142),(1741,84930507212178157044424729),(1742,127557241798831),(1747,8437739917780722073242583626604582),(1748,139103590695108),(1754,846786653983331404975054176263),(1755,13208945173718607781929),(1758,8486511172590022500448),(1762,124809201172684),(1770,127008962683044),(1771,67405252188283597323616392),(1775,1139547059462455416),(1776,14905446626656480772125),(1778,8265100695865148883040),(1779,139103254585440),(1782,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180c226826701dd 0x3ac15483cb007a 0x4d423987090302 0x177c2a48113028a) (w 0x1fc04980c70a4a 0x35c66e80cf0b4e 0x168c2cb80150aea 0x354196407f8b4a)) (q (w 0x28ca067c603089a 0x13451840d58ee2 0x169403f804d9466 0x165c00a88c1018e) (w 0x12a03fc5490b46 0x12e2aa84af15ee 0x132063c76d1451 0x152446087b10b4a))) (q (q (w 0x2c401e88a4809b 0x784063876d12fe 0x91406783ca818f 0x5c4c080b1065a) (w 0x33e29b89b51456 0x251c4be8423055d 0x33c06389b1144e 0xbcc3b68032818f)) (q (w 0x1acc063890d1222 0x275425a81ff08e2 0x14402b804b095e 0x1fc2d281510016) (w 0x44c4e987b10a6e 0x1bb424985df0aea 0x152423987290e12 0x2974269404d809a)))) (q (q (q (w 0x12e24985490096 0x14dc03f804d18d6 0x15c025404d8bbe 0x1fc02686a10a32) (w 0x124c2ef85750a6e 0x13463c804a809b 0x12e29b807f0bbe 0x1ec402581f503a9)) (q (w 0x12e2d285970b46 0x1362cc85a90125 0x2c0202bc23514e5 0x16b448f8a03113a) (w 0xf044dd896f04a2 0x1fe4ff8d4914e6 0x27da063c3031ab1 0x27fc6a480c700fe))) (q (q (w 0xb1202bc9ff00ae 0x6ec09b407f8596 0x287a067c6ed0df2 0x58a075c9bf1af2) (w 0x13542dd4135956e 0x21dc6a841378996 0x1a44331862082a3 0x1ddc509416788f2)) (q (w 0xd416f823e8303 0x1bac69e86210aae 0x12da01ac7310dd2 0x26f20f0c6630c4e) (w 0x3fc4f941f5813a 0x9566a48a0e81ff 0x283a133c7771379 0x941ed426d9912))))) (q (q (q (q (w 0x9619f8cbd12a2 0x221401280c7140d 0x202c55a88750fba 0x9445098b011012) (w 0x196c504826d134a 0x31e12a8971141e 0x31c50887711425 0x31c12a80fe818f)) (q (w 0x31e50781f5141e 0x24042bf85371409 0x104404e8a0e81ff 0x9b60fc831084ab) (w 0x12da157c1031811 0x11f460583fd0cc6 0x13ac2938120858b 0xb161628c0b0a96))) (q (q (w 0x31a2165c52917e9 0x1dbc52242e98ca2 0x287417eca4305e7 0x12b403b846a8607) (w 0x22418b4311896e 0x11ac4f4846f0966 0x52423e82ad1816 0xd2189c663058a)) (q (w 0x198c16282ad1a92 0xbcc50e431788fa 0x167418b830285e7 0x14dc27583130026) (w 0x52433183110a4e 0xc4e23e8c0b058a 0x1cf418bc76d1441 0x1dc009859d182e)))) (q (q (q (w 0x149c29b84eb0c1a 0x302c0a486630622 0xc4e23e82c50626 0x12cc2dc808905fd) (w 0xc4c23584d908de 0x198c18884eb0a6e 0xb1415682af0292 0x2b2156c47d1816)) (q (w 0x2b62dc8dc50d1e 0xf42157c773002d 0x240c1f881df0afa 0x281450f892111c6) (w 0x29f41818219055e 0x198c1568af10522 0xb1629d853700c2 0x288217fc7a705f9))) (q (q (w 0x287c04e89bf0ee2 0xbfe29b82ff143a 0x305c188c317143d 0xb1437482ff0627) (w 0xac045831f0ade 0x162c2ce8c0901c6 0x14ec29380ad0a96 0x12cc25684eb0a6e)) (q (w 0xb1633182ad08fa 0x6cc25282af1ba9 0x17cc16285590002 0x16bc2ce80ac855f) (w 0x2ff417fc9d30cc6 0xabc20885f30ef2 0xc7e2d281a2855f 0x1b12188c2af0622)))))) (q (q (q (q (q (w 0x8fc00a828f0a22 0x302401682df021e 0x1ba43758d3d0c42 0x14dc33182ad08fa) (w 0xcb645c85a30b2e 0x824604802b0115 0x204c23d86030686 0x14dc33182ad08fa)) (q (w 0xb433e434d9172 0xd3e3048dd51792 0xd34073c8a501cd 0xabc18f832d069e) (w 0xc4445c85970b46 0xd0c6044311858a 0xc7e23e80830056 0xbfc50f804b062d))) (q (q (w 0xabe15783110096 0x12c3318bd70605 0xcb63b780168623 0xabc02582ff0621) (w 0x8fc147881085ff 0xc7c0d9851118de 0x11f469d84a50952 0x8fe17f82c50cc6)) (q (w 0x12540ea832d1439 0xabc1628a43047e 0xbfc1578a0f0002 0x27243b88a44847f) (w 0x129452181b3069a 0x11f411f8dd517a2 0x8fe17f82af058a 0x198c23e80950069)))) (q (q (q (w 0xd456381b2806b 0x34ec25284a90a22 0xb1417f823f0cb6 0x16e201ac66308fa) (w 0x1bd403c81671172 0x55460482c7068e 0x11f401a800b066e 0x10e201ac663055a)) (q (w 0x484172846d0a4e 0x556331847d0a9a 0x4a600985270251 0x29cc22e80fb13d1) (w 0x14ec35d808b0522 0x12cc2568af10c42 0x6ac235846f1132 0x55460480fd035e))) (q (q (w 0x4a42d985a7055a 0x198c01a85b10b3e 0xc7c0f040fb88fa 0x11f401a859f01f6) (w 0xc2426940358cc6 0x167c37a81210252 0x198c08585b11812 0x3ee23e80350482)) (q (w 0x134c25685370159 0x904331846b099a 0x2b607d847d006a 0x3f609485330bd5) (w 0x42e18486f5059d 0x42c23e80fd0159 0x243a056c663006a 0x3fa090c9030ef2))))) (q (q (q (q (w 0xc4c18140ff8afa 0x4a6056859d0b2e 0x55659a81651349 0x198c37487310251) (w 0x59643380168253 0x6ae24d8af70965 0x59650e8165141d 0x23a41a882c912fd)) (q (w 0x1de401e80331396 0xba201ec2190af2 0x1eea0a1c49d0286 0x238c4b98dbd0dfa) (w 0x10420d7ca1f1242 0x48407f81af007a 0x1c240d581650286 0x96435a86fb14e6))) (q (q (w 0x2bc43108233051a 0x163c2f5853b0252 0x136460480e30b16 0x2b42cb854b0b3a) (w 0xd412080fb0216 0xd633182ad08fa 0x69a01ec1a30625 0x219c52240ad8346)) (q (w 0x62c134833a81f7 0x363415d40ff84f2 0x4860008a0e8217 0x582039c0730595) (w 0x4a609282510566 0x295a0a1c0350c75 0x2a4a024caff0092 0x280a0b2cc71154a)))) (q (q (q (w 0x2741a4418b8096 0x1eaa0c5c18b0262 0x17fc2b641a78b4a 0x6ae3b086e70de2) (w 0x69c025882711fd 0x6be2cc884c834f 0x44257866f0115 0x325c0d287c9090e)) (q (w 0x12c0d785250926 0x36006885e83c3 0x1edc52587451275 0x331c25a806102c2) (w 0x12d2119c30f0cd2 0x8cc04584af0c36 0x784008855108e6 0x73c100800d0f92))) (q (q (w 0x21dc0d289090226 0x6bc24985250aea 0x56c0c583730d2a 0x6aa006c04b034e) (w 0x124c2928877033e 0x16a40d7400d801a 0x27fa006c00d0023 0x412a408b813a)) (q (w 0xef4053400d801a 0x6962ed88be8317 0x293a0d3c7910985 0x1c5c0ed811d0846) (w 0x6be0158b548357 0x8ba0edc3bd1581 0x7864fb86470c96 0x198431186ef0ec1))))))) (q (q (q (q (q (q (w 0x110c4fb422f8d1e 0x10ec1b98193052e 0x14ac085423384ea 0x1a3c11786610632) (w 0x1d7c0858318845f 0xc546cc84b6847f 0x18cc36285351112 0x8fc2448511048a)) (q (w 0x1cc437683190ad6 0x784303866b0a6e 0x1c6c119822f13ee 0x31c480865b1412) (w 0x2dc45fb41e18e56 0x19ac5a385370662 0xc5418d806111c2 0x86413a82810506))) (q (q (w 0x15ac0af87d8845f 0x19ac38d81e1045e 0x181c128800d137a 0x196c5048a070c8e) (w 0x7b20afc5a50a6e 0x42c4fe8ac701a6 0xc6411981e10a56 0x10640af868f0b4a)) (q (w 0x19ac39580c71202 0x2824128800d137a 0x34e33587f30cb6 0x2560698095014d) (w 0x2544d287230e61 0x60450240958cd6 0x2c8204ac1f5012a 0x12c23485850936)))) (q (q (q (w 0xab413982a9059e 0x1524158821505ea 0x120c2dc40d384aa 0x2bdc590858b05f2) (w 0x5ec3bd820700aa 0x42410a813f111e 0x12ba02ac2b109e2 0xa94053410b8c4e)) (q (w 0x60606989f482bf 0x3844f4406f80de 0x81c41380f70202 0x8e2070c2150656) (w 0x3844fa40f78906 0x1be037825501a6 0x412069c82f03d1 0x1bc0c08215040e))) (q (q (w 0x3863bc806f84aa 0x85408480550245 0x95424182eb00ab 0x386070810100de) (w 0x27fa082c4c70c71 0x1dbc080848300aa 0x384522825500de 0x1be01a89fe80ab)) (q (w 0x15612a82d500a9 0x5c3b7876d1439 0x408040e18652 0x38604e805501c2) (w 0x81c22b82930471 0x38610a832901c2 0xaa4091c1370be1 0x1542ac821502b2))))) (q (q (q (q (w 0x13b41af80970906 0x3840bc821504da 0x8541038b4d111e 0x5e612881cc82b3) (w 0x120c0808779062d 0x27d20c0c0e102b2 0x60417941cd806a 0x56407084830202)) (q (w 0x144ff4101813a 0x402002c10102b6 0xa22002c0050236 0x226c16080ff0366) (w 0x156415682730866 0x3d404b848300aa 0x26411e8d1700be 0x8540708005061a))) (q (q (w 0xa82002c10104f2 0x404002805f840e 0xd7c2768122800b 0x2abc2ac821504da) (w 0x15402f89a3001a 0x27d202fc0050212 0x1546298a950946 0x1602f80050212)) (q (w 0x26d202fc075014d 0x2a8459040758556 0x26634986c2812f 0x25142a2813f012d) (w 0x167429a80fc812f 0x1dcc4d340e18cde 0x1d404b87291362 0x151409f817d040e)))) (q (q (q (w 0x4a03ac94518a6 0x29a04bc5af0b3a 0xc4c21180af01c2 0x285c6798a21142a) (w 0x14156820702b6 0x2a84419877301eb 0x4fc0be817b128a 0xab4070817a81fb)) (q (w 0x59207fc13f01c3 0x3fc053822102ae 0xab407180fd1456 0x2a8441980f5000a) (w 0x4fc0be817b128a 0x4fc0be82070626 0x76c2118d7481eb 0x50c2688ca7048e))) (q (q (w 0x12ec00280f50c86 0x4fc156817b01c6 0x1dbc0708a4281eb 0x29140be8207143a) (w 0x29a070cc53027e 0x291421180e10682 0x24a45188947144e 0x1643bd82ad01ea)) (q (w 0x12ec6298005027e 0x454582405980ea 0x200420d841f0fba 0x32f453d875109ca) (w 0x38c08185b90122 0x884322833f16aa 0x19bc0538251063a 0x11ac26684d90966)))))) (q (q (q (q (q (w 0x24e40c3886f08d2 0x12c4a28059107a 0x1d625d8005055a 0x33cc048c4231441) (w 0x183a070c15b040e 0x3d636387610e96 0x2b0c0e68a6d1429 0x1c2c0768c6d0ffa)) (q (w 0x285207ec9a71442 0x29c00d80ff839a 0x269c3808a2115e6 0x120c1ef80fd1206) (w 0xc2c35084091242 0x122445786ad142e 0x3f40e68a8481fb 0x32f207ec8af0d5a))) (q (q (w 0x11c407686150dc2 0x15242d985571242 0x31d2080c7070442 0x164c1fe8bc91562) (w 0x7ba081c6570dea 0x249a08ac60709be 0x2844df80550122 0x408e89031012)) (q (w 0x154048837680ab 0x31d202ac80904a2 0x3fa048c5e70bca 0x167404941238dfe) (w 0x70c06041438b5e 0x1a5c5ad8d170e6a 0x2822060c8170eb2 0xdcc38d8c330cb6)))) (q (q (q (w 0x79c6c7890282b3 0x15240a1856c82f7 0x61e59089f48303 0x218a0d9c77110b1) (w 0x216a0e1c3d3001a 0x2405341cd8002 0x70c3b9889883b7 0x22fa0e1c85910ae)) (q (w 0x136426981c3013a 0x5b42b941c3899a 0x27a20b6ca990e42 0x2d540b681e18efe) (w 0x11ac23485a51132 0x70c424885708da 0x215a0b6c857039a 0x16cc08741cd8002))) (q (q (w 0x198433681db0aae 0x5b444681e117ae 0x21242d2889908da 0x216c42b84690386) (w 0x133426c8c9b039a 0x19bc053416d89a6 0x56638e8158839b 0x219a0edc0010129)) (q (w 0x179c62f41e18ee6 0x2462f0809083cf 0x26a0f4c71114ad 0x14940ff409b8a7a) (w 0x7be3888b3683db 0x1220ffc2790675 0x1c441f240498e22 0x6e632281b8842b))))) (q (q (q (q (w 0xb4a00dc6470035 0x1c4c068422f8e06 0x8ce3b6816c81a3 0x29a11fc3c3014d) (w 0x8b405342478cda 0x8ae11580a6845b 0x29a12ac335014d 0xeb405342598cb2)) (q (w 0x9ce1d280a684d3 0x29a135c26b014d 0x21c05342818642 0x22604480a6810f) (w 0x29a03dc07b014d 0x1e4053407180e2 0x8c611880a680f3 0x29a13bc277014d))) (q (q (w 0x97c053425d84ba 0x98613080a684bf 0x29a132c265014d 0xa4405340838106) (w 0x98e13180a68513 0x29a0bfc17f014d 0xa6c053428d853a 0xa4615180a6851f)) (q (w 0x9ba053c29f014d 0x9d4138426f84ea 0x90e13a824284e3 0xa5a14dc2750795) (w 0x954148427584ea 0x270415689ba852f 0x2240e684b2853b 0xa8e3bc816c853f)))) (q (q (q (w 0x1cea152c42303d1 0x8fe11f82a9848e 0x27a20dcc48f0371 0x2262151c7b10546) (w 0xa8e42082a30096 0x5b404e81b31091 0x5b642c823313d2 0x33da0d9c26b0031)) (q (w 0x168c01d86030a2e 0x1b447482090136 0x462119c53700c2 0x8cc31a894914ce) (w 0x24ac3d988b50f7e 0x280401a85a71452 0xc4521857d0876 0x640b589b3143e))) (q (q (w 0x290c0d980331422 0xf2415140198062 0xa5a016c02d0512 0x2744e2411984e6) (w 0x1a416b4233946e 0x289c63988331462 0x1440e14069806a 0x2d5425780d70056)) (q (w 0x290c034895108e2 0x9ac22a402b8442 0x241c62989c280d3 0x177c0d240d78cb6) (w 0x33402780c8834b 0x33607c8b74809f 0x33bc0be813d02d9 0x33609980cc81f3)))))))) (q (q (q (q (q (q (q (w 0x4ce07c82bd02d9 0x16209ec22d051d 0xa944d3405f80be 0x15b20bec1130282) (w 0x149c313854f1882 0x126439281b103ca 0x2a0408187e48387 0x126407981c30b0a)) (q (w 0x149c06941038e4a 0x15cc435889907fa 0x34e2c2819b1642 0x1dd44df818b00b1) (w 0x287c057829f090e 0x40c50b8a150eda 0x108c37585851066 0x10140698729134e))) (q (q (w 0x27d203bc0770362 0xc4df40d3855a 0xc4a0e1c3130eea 0x32f407189f50202) (w 0x202443a8ab50c96 0x8b62d983128203 0x7640b080ed1242 0x18404388e313ea)) (q (w 0x1ef408081cd096a 0x240c49f8745101a 0x7664d3833f0226 0x1e3450b80b10399) (w 0x5140a5816d03ca 0x44c0e189a703b2 0x27d20a5c903142a 0x10640c941c388ee)))) (q (q (q (w 0x70c3cf41938152 0x70e0a58b21095a 0x24463a854f185d 0x24fc0e185330a4e) (w 0x1c9419f81010e8a 0x240c0c98a170cae 0x285c24c8a150dfe 0x240c50a86ff0326)) (q (w 0x192c13e81a68203 0xb9c12088988327 0x70e2938c74834f 0x26fa032c0650509) (w 0x156c31c41d9813a 0x1c645258ac306fa 0x34c50a424184a2 0x37b412087fc850b))) (q (q (w 0x9063238607067e 0x14624d80511641 0x14d403981e70419 0x5b42d982f9012e) (w 0x1ce17384830666 0x135404bc5270f9d 0x2ae4620820d03f6 0x5b4039818100a2)) (q (w 0x32c2d7833308aa 0x15242d9848300d6 0x732039c03505ce 0x32e36386c31b6e) (w 0x28140ad80730625 0x27d44df811b0afa 0x22620c0c1d9143a 0x516609856f028a))))) (q (q (q (q (w 0x1f8c3c2807f04f9 0x6140c181151062 0x18e40e081bd008e 0x1a943ee88850f96) (w 0x2ddc405880d10ea 0x4740e8878300aa 0x16f4048893f0846 0x181c5028a1913ae)) (q (w 0x12ba023c2510dfe 0x2c9423881a715ee 0x93c34288750a4e 0x1b9c49f876100aa) (w 0x11c0a1856d028a 0x16cc24185af1242 0x1bfc0c0826b0626 0xd44d38a15150a))) (q (q (w 0x18ac4df8a210236 0x15f450282e70a92 0x11e4fa81d9143a 0x6ec5ef859105b1) (w 0x22640d3849305de 0x1561738c13028a 0xa9c02d830104dd 0x310413584d51ab6)) (q (w 0x13fc24c815b00e6 0x26fc639811b0cae 0x28744fa857d140a 0xc4c0238a170cb6) (w 0x15f450284ff0122 0x285c32d8a1d13ea 0x16c0d34073808e 0x195c03984cf08ee)))) (q (q (q (w 0x15f45028c730932 0x11c50b865b143a 0x244620404793ea 0x52c299852700b7) (w 0x2884639849909fe 0x28744fa803502b6 0x1ce02389bf013a 0x27450e80030625)) (q (w 0x4562d7831280ff 0x44c592887b02c1 0x75c34280ed03be 0x16cc36286c71242) (w 0x21c4718317143e 0x12b425a847100c2 0x1c1c63a80930a4e 0x40412a81cd142a))) (q (q (w 0x269c08a815b1442 0x285c01a8a8500fe 0x26fc04e8a1d00e6 0xc4a023c9f5008e) (w 0x27450e80470b3a 0x2872023c9f5137e 0x11c502857d013a 0x22453b4047937e)) (q (w 0x1a6436140738316 0x24c358832f0a66 0xf3448e842d1a2e 0x124c24c81410e52) (w 0x124c0f88c4080ff 0x26fc023890300fe 0x4066f289f480ff 0x240c24d807f1032)))))) (q (q (q (q (q (w 0x1ca40c389bf008e 0x1fe02389030282 0xe9c005886100b1 0x5f449f40598a92) (w 0x15240c5805e8237 0x454048405f8016 0x28841568077127e 0x26fc6298a1d000a)) (q (w 0x4fc24d856f0016 0x2e4fa80471206 0x1e3409d86d30c4d 0x1c9432b893f02da) (w 0x240c08180f30932 0x5da03bc00b008e 0x27d2081c93f14e2 0x240c04084b308fe))) (q (q (w 0x1d436a4081808e 0x287c057818b0112 0x108c0698a150eda 0x1403f89a71442) (w 0x285c4df8c53143a 0x16142a8883300ee 0x240c00580811132 0x11c43f840af808e)) (q (w 0x59c2568061142a 0x1cc04885331562 0x66c37480af127e 0x2042c288990ade) (w 0x1403f89a70e02 0x11c4818c53143a 0x1dc50b800b137e 0x202c01185d48103)))) (q (q (q (w 0x40c211892714f6 0x1f6c14180610202 0x198c1288a150442 0x269c5108643039a) (w 0x314c50e800500fe 0x2c4df80471206 0x249a011c077142e 0x131c0c440af820a)) (q (w 0x954148824906f2 0x191430380af0316 0x1c2c07f8005067e 0x287403f89a71442) (w 0x26fc023890318a6 0x2042448077142e 0x36a450a40d38046 0x2bc30286070626))) (q (q (w 0x34c04484a70c92 0x2874002807f134e 0x26fc023890318a6 0x2042448077142e) (w 0x3f435f40af8046 0xc4c6b4868f0756 0x287403f80230102 0x26fc023890318a6)) (q (w 0xa0c03081028047 0x285411087db0202 0x1cc32482510046 0x2bc211893f0276) (w 0x269c0058077142e 0x28740028a2100fe 0x26fc023890318a6 0x240c6298a1d007a))))) (q (q (q (q (w 0x572005c9bf008e 0x3e2011cc750126 0x76c50f403d8532 0x1ec40058a210ee2) (w 0x11c3ba8a1c808f 0x6ba005c00b1442 0xc1c138402f805e 0xd4c0a383c9072a)) (q (w 0x1ce0008a1e808f 0x1f7444280250509 0x20244058ab510ea 0xcfc62989bf15d6) (w 0xebc4d38251046a 0x196c50b823f14e6 0x156405640259442 0xa42012c025143a))) (q (q (w 0x288203bc26504b2 0x41894025804a 0x206347831280ff 0xa9c4fa805b09fd) (w 0x1fc2088081150a 0x95432186c709e6 0xc4a02dc0a1137e 0x192c50b8a1502a6)) (q (w 0x1fe05089bf0c92 0x1a3c54284990959 0x1b1c02d83130346 0x2844df807f04aa) (w 0x374189405b8c86 0x3aa02dc05b0a4e 0x35a203fc7510dfe 0x1a2c0c940818906)))) (q (q (q (w 0x17413d86150c26 0x3dc122826b0432 0x220c0db80e30086 0x16cc49081d10332) (w 0x3142418a1913ae 0x2f8c45588750fc2 0x203c1bd86e1067a 0x1c44005872d116a)) (q (w 0x20450a89f5023a 0x1cb445a880f0f06 0x10ec005842300fe 0x285a021c4830e22) (w 0x1d2c32b860f0196 0x10ec075876101ea 0x70a02ec4830ea2 0x1d8402e87490a66))) (q (q (w 0x1544fa405d8906 0x2b0c02e86950122 0x2c091872d1152 0x10c49f87110346) (w 0x15628481d28087 0x1d2c2b68c750c1e 0x1d8437386f10e92 0x1fe2d7809100bb)) (q (w 0x1840e6859d0045 0x32f426088e30352 0x1a5c34a8a1514d2 0x31b41ef807f0d1e) (w 0x27d42d9892101da 0x1efc3cc8745127e 0x353419f88b5101e 0x16c0058a210086))))))) (q (q (q (q (q (q (w 0x30c2bb40238346 0x269a021c0550a5e 0x46a011c0230006 0x93c02e8c3d0122) (w 0x1a3c00281a30b5e 0x27d45cc86f10dce 0x2eba02ec8b5101e 0x136c582828300c6)) (q (w 0xfb41f1820f01d2 0x37b41108cbd0496 0xcfc3cc82f10fc2 0x15242de825280c7) (w 0x3444fa81bf142e 0x59457d820f033a 0xcfc3808a1913ae 0x2b0c3cc87cd1162))) (q (q (w 0x22d4407817d1152 0xf5203fc00b18e2 0x3446f087e70e86 0x8941468259142e) (w 0x1e1c3c7807f0432 0x1240f48249024e 0x73c67980e1042a 0x18c12a818b08ba)) (q (w 0x28546f3892105e2 0x203c3cc8ac300ba 0x22d445588a91162 0xc4d3833f18e2) (w 0x2c50c89d70e16 0x140d1843b00b6 0x12651080231206 0x15416b850b0d4d)))) (q (q (q (w 0x27d43af875d049e 0x17645783250346 0x142c49f817d0add 0x93c02a819f025a) (w 0x22d440789f50ebe 0x17439489a718e2 0x12445783251442 0x68c0118903000a)) (q (w 0x7fa011c05b0016 0x12611e830d04ba 0x8e10180230625 0x1e40e682630231) (w 0x2240a4807480ab 0x26d450185490316 0x18c45a405b8006 0x28aa02ec64b0f66))) (q (q (w 0x24b402e8063806a 0x28fc4f78a030b66 0x273400289b51722 0xc4c098805b02ae) (w 0x8c3b9877f139a 0x1dcc3bf89cd0006 0x30e202dc3130046 0x17412d407583c6)) (q (w 0xc01a89b51722 0x27bc0ab822d125a 0x27341898a03147e 0xe01187730efe) (w 0x1a3c37786f30421 0xc24180091732 0xc4c000877f139a 0x280c00b805b1222))))) (q (q (q (q (w 0xa3a001c0230ee6 0x5b4083825f00a2 0x8dc08686f30526 0x9ac07782b9049a) (w 0x26d2028c2550906 0x29c139864318e2 0x7bc4da4079851e 0x22cc03c82490712)) (q (w 0x58c3db87bd1496 0x43c0178c3d0226 0x24b4076854901b6 0x227a03cc6ed1222) (w 0x1fe5c88cc504e6 0x26d44a58ca70331 0x30f41ec82dd1792 0x1bb437b807908be))) (q (q (w 0x1c0412a854902ae 0x13f4488892d01da 0x2e4413980c080f3 0xa9c65340818e12) (w 0x225c41881b88123 0x26d408b8b950f0a 0x27bc3928729146a 0x1b1428585768143)) (q (w 0x182c12c8d85093e 0x89c56180a10df6 0x10408988ab1152 0x24400f84910e5a) (w 0x13f427d80790102 0x96c34286950b3a 0x40ab8b990ec2 0x1c0412a80750a92)))) (q (q (q (w 0x24442d9892d01da 0x280c001805100b6 0x27341898131002e 0x7e01187730efe) (w 0x44c4da82730e3d 0x255c248833d067e 0x44c09a404181da 0x1e638086d700fe)) (q (w 0x3624130868f194d 0x1ffc0b4407f8c86 0x29c1398061136a 0x104321807f051a) (w 0xf7c457840700f2 0x16cc49680ed003e 0x14412a807502ae 0x4c400b8a030006))) (q (q (w 0x24443bf89cd0626 0x7e011877300b6 0x149c6ce8d870d8d 0xc12a85af09fa) (w 0x280c00f874b0e92 0x1dcc189877f139a 0xe00181cd0046 0x26ec00683d31345)) (q (w 0x12c00180b5003f 0x600180010822 0x3c0b6402381ce 0x84a007c0150026) (w 0x108c49340138002 0x291c51989b31292 0x10600081c6802b 0x168c2958597001d)))))) (q (q (q (q (q (w 0x41ab40519906 0x1d61a282be80b7 0x1e62cb85e3001d 0x292c053824903dd) (w 0x2dc0ba87fd00c2 0x1454007407f867e 0x4c2d18b8f0076 0x8c0e682550d8a)) (q (w 0x28a2040c0030a6e 0x24ac00a8a33113a 0xfc4120805c802b 0xa5451f8a2b146a) (w 0x2c3c32b80150eda 0xec03c800f0a2a 0x2e3c2d380350822 0x204009804b0b46))) (q (q (w 0x1c0fe8b9100b6 0x10ec00080030a6e 0x28c49540158046 0x1fa02eca471292) (w 0x24b40aa81cd04aa 0x15f402e876d002e 0x1c02d804b0822 0x8040fc82070082)) (q (w 0x40118003002a 0x28ac41d82210026 0x1743b6894b125a 0x12c01a84110afa) (w 0x104003805b0026 0x5410081f9040e 0x5601180010006 0xcca02ec80f19d9)))) (q (q (q (w 0xc2c041816d061a 0x5c146815f00a6 0x14dc0e682550d8a 0x413581b30eda) (w 0x4c02580150046 0xbec03a40538006 0x137c233837706fa 0x2794387825102f2)) (q (w 0x203c3258125147e 0x1ecc4548ac3116a 0x17cc00c876d1456 0x4003805b006a) (w 0x5400280410afa 0x4c02584110046 0x17c203ac0530006 0xec58780790a2a))) (q (q (w 0x6da03fc5a30c06 0x1fc0e782091522 0x192c03a8a350cae 0x1db402d8a2b024a) (w 0x64003857d13ca 0x14c0208537006a 0x4c02584110e1e 0x40118015000a)) (q (w 0x5ba000c0030be6 0xe13b8263029e 0x9fa003c0251409 0x2240c582070172) (w 0x1c4814013839a 0x565c18132800f 0x3a00cc33f0435 0x47431740238b3a))))) (q (q (q (q (w 0x126427584ac804b 0x974457404188ee 0x1c84123873080a7 0x1d602589f680b7) (w 0xc2040c18d0341 0x12c4ff40918ee2 0x290c3b78a1c8143 0x2b628b8dd68147)) (q (w 0x2be00683d31361 0x2fe205acc891339 0x10627f82590082 0x50c2c3878d05a1) (w 0x16bc0e680b78b3a 0x24a407681ab128e 0x30617e8a4513fe 0xfa05bc5af016d))) (q (q (w 0x2ad43de87cb0306 0x108c404880d18c2 0x3b40f187450b96 0x291408e8707067e) (w 0x279c51b80b7128e 0xfe01a8a27039a 0x1c6c060889305fa 0x14c22a40b79252)) (q (w 0x53421780538722 0x9cc02940c184e6 0x1a5c0218dde80a7 0x1ca412a80531a2e) (w 0x1d7c05540438a92 0xe2c09e40539bbe 0x1ec02984551a2e 0x9cc12a804316d2)))) (q (q (q (w 0x954060820d13fe 0x26c417e8273102e 0x243450e8a31016e 0x10c02089fe8087) (w 0x834038802c8083 0x99403b8817051a 0xb612c825504e6 0x1c5c0d5803f1125)) (q (w 0x1044a3802d1362 0x243449480ed143a 0x29142c48043148a 0x16cc4ff402d943a) (w 0xb6181802d007f 0xb6016808d1439 0x44c5fc81430add 0xcfc0d5842b128e))) (q (q (w 0x16bc01a8a2701da 0x13fc0548a308083 0x1c1c5fd8bf91362 0x10e2d78035144e) (w 0x26c43948c3d1bbd 0x15244868113023a 0x30f45e98b6880a7 0x1ca42ce8ddf0126)) (q (w 0x131451880b11362 0x18403688e70a76 0xbc085407782c2 0x24c61e8b6908fe) (w 0x26c4394859d1bbe 0x15242d78a450082 0x24a40168a1d121a 0xbe50e82fd13fe))))))))) (q (q (q (q (q (q (q (w 0xac5b481e51461 0x1ca42498527187a 0x292c3a289b11bbe 0x15243dc87b710ea) (w 0x1d4401a8a270e0e 0x251c0298077148a 0xb42d78a450086 0x152449480ed03c6)) (q (w 0xbc4498035144e 0xbf44e4890d143a 0x10ec046402b943a 0xae50e802b005b) (w 0x28744ff85b305f9 0xf9c633402b8056 0x3a017c3f101da 0x87a020c57501be))) (q (q (w 0x474017404380da 0x32405e848a80a7 0x345c17082e3009e 0x824555845b085e) (w 0x284015404f8a7a 0x57c0da8bf68057 0x1de0e6816d0106 0x5b203dc04d0ad5)) (q (w 0x152402f89450292 0x2994015808913fe 0x17e4e4802b02b6 0x377c21181dd128d) (w 0xd4513889d124e 0x27fc4d889290056 0x20e02f8a31148a 0x1c1400d806f144d)))) (q (q (q (w 0x26c40418a4307e2 0x291402f8a311252 0x19fc02389e880df 0xe9c394814100b2) (w 0x2724015806f13fe 0xb650e802d00be 0x8a42a4814913d1 0xac01689ff01e6)) (q (w 0xfc521402b8142 0x2874522876f0056 0x32244d1402b8142 0xae3d8802a805b) (w 0x1fa023cc531375 0x283a02cc537006a 0x75202fc02b01f6 0x287453789ff0ff6))) (q (q (w 0x27fa037c1b100be 0x34bc25a407f8b4e 0x26c40298061014e 0x1d3c5a1405383a2) (w 0x1dc1c686b109aa 0x9cc02a8455051a 0xad415b82df00a6 0x182c23b869f017e)) (q (w 0x290c03789471942 0x169c4948035015e 0x9543628b8913fe 0x272402f8a1d0a6e) (w 0x14e486802b039a 0x95402982a703a9 0x272402f8a1d13fe 0x1de28b81d480a7))))) (q (q (q (q (w 0x239c04d8209171e 0x1ef40b0804300c2 0x14c110823b1006 0x289c49480ed03a2) (w 0x290c4ff80350b4e 0x47c02f8a1d015e 0x283c4e4806f128e 0x482029c90d0056)) (q (w 0x14c1aa806f8056 0x334652803c80a7 0x4c029403d874e 0x4e4e4805f143a) (w 0x287400985a506a9 0xa2009c9ff00be 0xce429e809900ee 0x1dac51388e70d42))) (q (q (w 0x23346f68019013e 0x203c0788ab50f96 0x29645548809101a 0x349c4a3812b0846) (w 0x1c1439f83f10b7a 0x2bc2d18a4300a2 0x283c51b89e7040e 0x17c50e80130056)) (q (w 0xbda009c92900a6 0x287400989c90b4a 0xce4027401980be 0x36400a4029874e) (w 0xe9c2178b750176 0x4c4ff40158272 0x283c55687711392 0x17c50e83491486)))) (q (q (q (w 0x2722027ca450056 0x178c00a80518ee2 0x290c02789b1171e 0x287402981f30692) (w 0x272200aca4500be 0xd7c027c34905ee 0xf400989b080ef 0x81c27685f1026e)) (q (w 0x1bc52187711392 0x2874029801500ee 0x283c5568a4500be 0x17c50e807f0056) (w 0x26c400c89fe8027 0xac5078aad148a 0x290c0148050802b 0x4c00a8a450692))) (q (q (w 0x56029805f143a 0x2e3c19c80ad1a01 0x290c04287711392 0x287400982050692) (w 0x291400a805300be 0x273462989108027 0x243c62989ca802b 0xa602388fe8033)) (q (w 0x284201ec0c71201 0xb447f4047812a 0x4c01581f4805b 0x4c3b8804680a3) (w 0xac509802b00a2 0x2740ed89ca808f 0x5c2028c0130056 0x14e0288013013a)))))) (q (q (q (q (q (w 0x4c029809d1399 0x17e04e801280a7 0x202037c5a71235 0x1e1c3e387c1011e) (w 0x3b40ef802f00ce 0x1e5c3fe8a4b07e2 0xbe19f85831006 0x21c0fb80b90969)) (q (w 0xdf412b802f11b2 0x10842a085431496 0x310c3fe8935083a 0xfc42c181c9090a) (w 0x27144db870501da 0x14dc19f873f0e32 0xd44e0860700de 0x1c8c4e68c95133a))) (q (q (w 0x26ec4e187310e76 0x196c028805300be 0xbe0098247008e 0x56c0b185b302f5) (w 0x14407684e080a3 0x1ddc4fa80910016 0x4c2f4880d0f7a 0x2e0238125005e)) (q (w 0x11c01782871441 0xac0ed400b8016 0x2c4d980518026 0x14c3be802e80a7) (w 0x82005c00b134e 0x4c015805383b6 0x3b45a9405f8016 0x29c1408ad080cf)))) (q (q (q (w 0x169c0cb406f896a 0x1bc030808702c2 0x292c3de837d0492 0x19c08887fd1006) (w 0x2bc429b85a3161e 0x1cc43748771002e 0x196c6a5802f048e 0x49419f800b0026)) (q (w 0x5e02f8751008e 0x5c017804500bd 0x1460288090802f 0x4c4da802f0be6) (w 0x1cca005c00b002e 0x91c005872304d2 0xd44e0400b8026 0x267409280b11376))) (q (q (w 0x4c32d809d1386 0x3a00bc00b008e 0x168c2cb807916fa 0x11e13a8a72805f) (w 0x56c00580170876 0x274023400b8026 0x85c00540178026 0x7c4fa400b8026)) (q (w 0x244439c89b4803f 0x2c11f88f8808f 0xf41438013013a 0x9d202fc02b0016) (w 0x19ac3d3873b0e46 0x6a030c013013a 0x1c1c18e86e70f5a 0x6414e866b0e62))))) (q (q (q (q (w 0x4c04e80d7002a 0xac01e82870016 0x66005805f00c2 0x17c03082870169) (w 0xf40098019013a 0x5200cc02b0016 0x17e009800b0ede 0x4c32d80d51469)) (q (w 0xf4143805e80c3 0x23e202fc00b0056 0x62033c09d016a 0x7cc017401980be) (w 0x1be53c817280bf 0x8fc47c80511221 0x146009809d0016 0xac00581ad000d))) (q (q (w 0x39414e40778026 0x4c04e80d7002a 0x2c1b980170e0a 0x18e3b88062802b) (w 0x6c6f6806f1295 0x5403083eb00c6 0x1d44382801700be 0x1c01e805100ee)) (q (w 0xdcc015800b0032 0xc43b88046802b 0x54033866b0b4a 0xac0058019000e) (w 0x11401840158026 0xa447f802d00ae 0x64003801513f2 0xac00580130cb6)))) (q (q (q (w 0x12b42f584a4800f 0x1e00080068017 0x102009c5af0045 0x1ac200ac14d0e52) (w 0x1c16a4017860a 0x175c6cd80248033 0x292c318401b8846 0x9600089fe8047)) (q (w 0xd44dd402b806a 0x240400289bc805b 0x1c11b4041800e 0x11e0038238808b) (w 0x8f2028c00702d5 0x1c1224057800e 0x186003824c80bf 0x9e2031c0070219))) (q (q (w 0x1c1494067800e 0x1de003848280df 0xc3203cc00715d1 0x1c150407f800e) (w 0x20e00382ba8103 0xb32042c0070585 0x1c1674087800e 0x2600380088113)) (q (w 0xbb2047c007031d 0x1c6b24091800e 0x26e00382f88133 0xcca053c0070655) (w 0x1c01940a9800e 0x1ae003806a8067 0x422055c0070469 0x1c13640ad800e))))))) (q (q (q (q (q (q (w 0x2d600380ce8163 0x1205bc00702fd 0x1c1354005800e 0x2ee00382308173) (w 0x1a205ec0070455 0x1c0014069800e 0x1e00380488007 0x27fa00ec01d0055)) (q (w 0x1dc401a8a0103b6 0x280a00ec01d0002 0x2c200ec01d006a 0x4045402b8172) (w 0x7600e802d006a 0x23e2016c0311485 0x2872018c90d014e 0x12604680358002))) (q (q (w 0x22e054808f02d9 0x23603b825500d1 0x22a030c0bb00c1 0x19c3948003000e) (w 0x18c03040038172 0x112003c0a902da 0x29a405e8697152e 0x11603b80b9011a)) (q (w 0xfa030c0010145 0x25a01fc0610002 0x1c400985af0b3a 0x1dc001800703f6) (w 0x11404682550172 0x114035820d13fe 0x18450780b9000a 0x24000803f0092)))) (q (q (q (w 0x140008a1d121a 0x16c001c01d0092 0x16c502401384ce 0xc04e80130006) (w 0xfe3b880328027 0x2402022c7b10005 0xc39580c70012 0x740228013140a)) (q (w 0xaa2009c1e10007 0x2644e54045816e 0x1cda024c0130eee 0x90a02dc0ab0136) (w 0x16c37582db0112 0x2b405587370122 0x1dbc024405b803a 0x16e335805a8093))) (q (q (w 0x4e024809d0025 0xa024c01d0165 0xe0b8801300e6 0xc04e80130069) (w 0xc00e80748007 0x14dc0e6807a8027 0x281a01ac01d0b4a 0x122009c01d0026)) (q (w 0x1dc4009c0130ab2 0x4e3b680128093 0x289c024809d1381 0x34a2009c01d0026) (w 0x20c008875f0a56 0x169400c89fe8093 0xce3b880330006 0x12604183270091))))) (q (q (q (q (w 0xf401987b11219 0x7ec03440338002 0x644e4403d80ae 0x1040008031000a) (w 0x16a400a40198066 0x17cc01a802c802b 0x23c5b0856e8063 0x69405a8093008e)) (q (w 0x16b42cc804b0b52 0x1242f9802d0f62 0xa6c0a885ad0416 0xb400683730f62) (w 0xc40d880030be6 0x7b2019c00302b6 0x23c0e280830d5e 0x13416885751192))) (q (q (w 0x2dfc2f085a90022 0x1ec429b829b128e 0x17cc016800d06e6 0x640ad80310066) (w 0x2722006c0030002 0x15d400840318132 0xe401b805e8023 0x14dc2d48093095e)) (q (w 0x2da403e80490b32 0x5442d6820b0022 0x19c2f9802d0f62 0xb43d889b1002a) (w 0xc0ad843b0be6 0xc405380ae8023 0xb400c800d0022 0x3600185f30002)))) (q (q (q (w 0xb40068095141d 0x3600080030be6 0x1ec400080a10005 0x343b881f48023) (w 0x360088001141e 0x27240018349007d 0x16000890d000a 0x46001834905ed)) (q (w 0x405c80159392 0xb61a580028033 0x1b1a008c0010021 0xc29b81cd0396) (w 0xdcc01e8033803a 0xac12a802d0ea2 0x15c003402b8006 0x26c412a80550066))) (q (q (w 0x444e489ff0056 0x400c802d0ea2 0xa0c1918d08800f 0x1fac416878f0446) (w 0x14405840198fda 0x254c02180a48057 0x6143f187eb0f4a 0x2fcc0de81c1091a)) (q (w 0x1a9444287bd0f96 0xfcc5bb880b101a 0x13ec303825119da 0x190c32b800f1462) (w 0x4c02c85a30076 0x279c51b87150ab2 0x2bc521873f024a 0x26c4211800d0bae)))))) (q (q (q (q (q (w 0x27242d3892903a2 0x1400080070022 0x27a007c0030a6e 0x1f2c5928d03004e) (w 0x369c4068875045e 0x28c4303825119da 0x1b0c32186570d0a 0x4944f38a370d8a)) (q (w 0x38c09440278e06 0x195c03780471462 0x183c22784510c86 0x290c0138b0f062a) (w 0x9e00e806d03a2 0x1dac518805d1199 0x75401386a10d56 0x1438a80130b46))) (q (q (w 0x175c0578a430e7e 0x24a44d88423001a 0x239c29b80070b4e 0xc4a3800f0412) (w 0x6c00080111392 0x3c10488e700da 0x251c4d88005001a 0x444e485a71252)) (q (w 0x27fc0008003000e 0x7e4017400f8002 0x400889c9001e 0x3e00089ff0006) (w 0x1fc22780bf1a51 0x7ac0214011803a 0x90c071832f05be 0x440428087011e)))) (q (q (q (w 0x175c38a85a303aa 0x290c39f8051023e 0x20410488e7015e 0x1c033801513fe) (w 0x14dc0008947001e 0x74001800d000a 0x11541978242800b 0x7540088085011e)) (q (w 0x14dc00284130b46 0x27fc04080af00a2 0x3c0038067002a 0x1600e80010006) (w 0xc002802b009d 0x114002c00f0002 0xc0c88004800f 0x4603c8a72801f))) (q (q (w 0x4ba00ac00f000a 0xa4003800500b6 0x14a00ac005002a 0x14001800d0ab2) (w 0x144c00b8b888037 0x654265800b09e6 0x19ac00d87510017 0x196c00685590a6e)) (q (w 0x740078003000a 0x17346da8018801f 0x1a1c210841d0dc6 0x2c941bb837d043a) (w 0x21cc407884f1a12 0x11c444488870fb2 0x1a8465084250046 0x2c3c39f87030516))))) (q (q (q (q (w 0x181c3238251024a 0x270c4ce85a30042 0x19ac04e82330062 0x1c542ac80130a6e) (w 0x1c395865b001a 0x14007801503fa 0x2a003c01d0006 0xc32d85370cd6)) (q (w 0x3c003801f003a 0x342ac80030be6 0xe0028217000a 0xc002c0011489) (w 0x440124007808a 0x244402d80048017 0x1600580070006 0x291404e82871399))) (q (q (w 0x1c00280090002 0x62004c01d0006 0xd1420a831500ca 0x278c1be83770d8e) (w 0x203c10e86850d0e 0x1f644398d090c22 0x109401184711112 0x2c3c38186a11942)) (q (w 0x9442d285a30042 0x28d44e686470c0e 0x291432d809d0cd6 0x26d40ac81250002) (w 0x28ac4f78a3f000a 0x28840258a130a6e 0xc00e80070012 0x410b8a44800b)))) (w 0xc5018003000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h28 h36 h42 h56 h64 h81 h100 h108 h110 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z819,(R Z4122 u42 42),Z819,Z819⟩,Z1538,(R u110 Z2476 110)⟩,⟨⟨(R u100 Z182 100),Z3786,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1011 u28 28),(R u100 Z1754 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z497,Z3930,Z497,Z497⟩,(R u85 Z1156 85),(R u37 Z1969 37),(R u57 Z2950 57)⟩,⟨⟨Z618,(R Z4033 u127 127),Z618,Z618⟩,Z1367,(R (R Z2244 u36 36) u42 42),Z3317⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z898,(R Z4140 u127 127),Z898,Z898⟩,Z1571,(R Z2588 u122 122)⟩,⟨⟨Z308,Z3833,Z308,Z308⟩,Z1039,Z1809,Z2806⟩,⟨⟨Z520,Z3952,Z520,Z520⟩,(R u120 Z1215 120),Z2026,(R u121 Z3028 121)⟩,⟨⟨Z692,Z4052,Z692,Z692⟩,Z1423,(R u110 Z2365 110),Z3375⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3670,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z931 u81 81),(R Z4161 u127 127),(R Z931 u81 81),(R Z931 u81 81)⟩,(R Z1627 u28 28),Z2646⟩,⟨⟨Z363,Z3876,Z363,Z363⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1879 37),(R u120 Z2908 120)⟩,⟨⟨Z548,Z3973,Z548,Z548⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨⟨Z749,Z4071,Z749,Z749⟩,Z1439,Z2386,Z3445⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,Z969,(R u37 (R u1 Z1666 1) 37),(R u120 Z2684 120)⟩,⟨⟨Z455,Z3908,Z455,Z455⟩,(R u85 Z1110 85),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨(R Z586 u28 28),Z4013,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1314 u28 28),Z2191,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z789,Z4091,Z789,Z789⟩,Z1501,Z2415,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3574,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z823,Z4126,Z823,Z823⟩,Z1542,(R u121 Z2516 121)⟩,⟨⟨(R u100 Z187 100),Z3792,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1016,Z1765,Z2771⟩,⟨⟨Z501,Z3934,Z501,Z501⟩,(R u85 Z1167 85),(R u101 Z1985 101),Z2999⟩,⟨⟨Z634,Z4037,Z634,Z634⟩,Z1381,(R Z2299 u46 46),Z3322⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3637,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,Z4146,Z906,Z906⟩,Z1580,(R Z2593 u122 122)⟩,⟨⟨Z331,Z3858,Z331,Z331⟩,(R u21 Z1046 21),(R u100 Z1851 100),(R Z2830 u56 56)⟩,⟨⟨Z528,Z3958,Z528,Z528⟩,Z1219,(R u100 Z2044 100),(R u121 Z3041 121)⟩,⟨⟨(R Z697 u46 46),Z4057,(R Z697 u46 46),(R Z697 u46 46)⟩,Z1427,(R u110 Z2369 110),Z3386⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3703,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,Z1640,Z2656⟩,⟨⟨Z403,Z3882,Z403,Z403⟩,(R u21 Z1079 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2914 57)⟩,⟨⟨Z555,Z3979,Z555,Z555⟩,(R u57 Z1254 57),(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨⟨Z772,Z4076,Z772,Z772⟩,Z1444,Z2391,Z3460⟩⟩,⟨⟨⟨Z153,Z3759,Z153,Z153⟩,Z979,(R u101 (R u65 Z1692 65) 101),(R u100 Z2689 100)⟩,⟨⟨Z465,Z3916,Z465,Z465⟩,Z1129,(R u101 Z1932 101),(R u121 Z2936 121)⟩,⟨⟨(R Z591 u28 28),Z4019,(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1336 u122 122),Z2195,Z3231⟩,⟨⟨Z794,Z4098,Z794,Z794⟩,Z1512,(R Z2429 u127 127),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4131,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1551,Z2562⟩,⟨⟨Z262,Z3816,Z262,Z262⟩,Z1029,(R Z1788 u36 36),(R u120 Z2791 120)⟩,⟨⟨Z507,(R Z3939 u127 127),Z507,Z507⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u57 Z3003 57)⟩,⟨⟨Z647,Z4042,Z647,Z647⟩,Z1388,(R u110 (R u101 Z2311 101) 110),Z3327⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z923,Z4151,Z923,Z923⟩,Z1587,Z2616⟩,⟨⟨Z335,Z3862,Z335,Z335⟩,(R u21 Z1052 21),(R u100 Z1867 100),(R Z2858 u127 127)⟩,⟨⟨Z539,Z3964,Z539,Z539⟩,(R u120 Z1224 120),(R u100 Z2048 100),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z724,Z4062,Z724,Z724⟩,Z1431,(R u110 Z2373 110),Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R u65 Z116 65),(R u65 Z116 65)⟩,Z945,Z1649,(R u100 Z2676 100)⟩,⟨⟨(R u1 Z408 1),Z3897,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1086 21),(R u101 Z1892 101),(R u57 Z2919 57)⟩,⟨⟨Z559,Z3985,Z559,Z559⟩,(R u121 Z1274 121),(R u121 Z2106 121),Z3158⟩,⟨⟨Z778,(R Z4082 u42 42),Z778,Z778⟩,(R u21 Z1461 21),Z2398,Z3498⟩⟩,⟨⟨⟨Z173,Z3764,Z173,Z173⟩,(R Z985 u81 81),Z1712,(R u100 Z2693 100)⟩,⟨⟨Z476,Z3920,Z476,Z476⟩,(R u21 Z1133 21),(R u110 (R u101 Z1936 101) 110),(R u121 Z2940 121)⟩,⟨⟨Z597,Z4024,Z597,Z597⟩,(R Z1340 u122 122),(R Z2219 u108 108),(R u64 Z3268 64)⟩,⟨⟨Z809,(R Z4102 u127 127),Z809,Z809⟩,Z1519,(R Z2434 u127 127),Z3540⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨Z883,Z4135,Z883,Z883⟩,Z1560,Z2567⟩,⟨⟨(R Z295 u69 69),Z3823,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1034,(R u100 Z1799 100),(R u120 Z2795 120)⟩,⟨⟨Z516,Z3945,Z516,Z516⟩,Z1194,(R u101 Z2000 101),(R u57 Z3013 57)⟩,⟨⟨(R Z669 u69 69),Z4048,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1392,(R u110 Z2358 110),Z3339⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z4157,Z927,Z927⟩,(R Z1605 u127 127),Z2642⟩,⟨⟨(R Z348 u69 69),Z3867,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1064 85),(R u37 Z1873 37),(R u120 Z2898 120)⟩,⟨⟨Z544,Z3968,Z544,Z544⟩,(R u120 Z1228 120),(R u100 Z2055 100),(R (R Z3103 u108 108) u128 128)⟩,⟨⟨Z745,Z4066,Z745,Z745⟩,Z1435,(R u110 Z2379 110),Z3433⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R u65 Z126 65),(R u65 Z126 65)⟩,Z959,(R Z1656 u128 128),(R u120 Z2680 120)⟩,⟨⟨(R u65 Z437 65),Z3903,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1106 85),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨Z564,Z3999,Z564,Z564⟩,(R Z1310 u28 28),Z2170,(R u110 Z3192 110)⟩,⟨⟨Z782,Z4086,Z782,Z782⟩,(R u85 Z1478 85),Z2408,Z3508⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3780,(R u100 Z177 100),(R u100 Z177 100)⟩,Z992,(R u100 Z1750 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z489,Z3925,Z489,Z489⟩,(R u21 Z1143 21),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R Z614 u108 108),Z4028,(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1363 u28 28),Z2229,(R u64 Z3276 64)⟩,⟨⟨Z813,(R Z4117 u42 42),Z813,Z813⟩,Z1529,(R u64 Z2445 64),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z820,(R (R Z4123 u42 42) u127 127),Z820,Z820⟩,Z1539,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R u100 Z183 100),Z3787,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1013 u28 28),Z1755,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z498,Z3931,Z498,Z498⟩,(R u85 Z1157 85),(R u37 Z1970 37),(R u57 Z2951 57)⟩,⟨⟨Z619,Z4034,Z619,Z619⟩,Z1370,Z2276,Z3318⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,Z4141,Z899,Z899⟩,Z1572,(R Z2589 u122 122)⟩,⟨⟨Z309,Z3835,Z309,Z309⟩,Z1040,Z1811,Z2823⟩,⟨⟨Z521,Z3953,Z521,Z521⟩,Z1216,(R (R Z2034 u36 36) u56 56),(R u121 Z3029 121)⟩,⟨⟨(R Z693 u46 46),(R Z4054 u42 42),(R Z693 u46 46),(R Z693 u46 46)⟩,Z1424,(R u110 Z2366 110),Z3382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3689,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z932 u81 81),Z4165,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1634,Z2647⟩,⟨⟨Z375,Z3879,Z375,Z375⟩,Z1076,(R u37 Z1880 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z550,Z3974,Z550,Z550⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨⟨Z751,Z4072,Z751,Z751⟩,Z1440,Z2387,Z3452⟩⟩,⟨⟨⟨Z147,Z3756,Z147,Z147⟩,Z970,(R u37 (R u1 Z1672 1) 37),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z459,Z3909,Z459,Z459⟩,(R u85 Z1111 85),(R u37 Z1909 37),(R u57 Z2928 57)⟩,⟨⟨(R Z588 u28 28),(R Z4015 u127 127),(R Z588 u28 28),(R Z588 u28 28)⟩,Z1322,Z2192,(R u64 Z3219 64)⟩,⟨⟨Z790,Z4092,Z790,Z790⟩,Z1506,Z2417,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z824,Z4127,Z824,Z824⟩,Z1544,(R Z2537 u81 81)⟩,⟨⟨Z188,Z3810,Z188,Z188⟩,Z1018,Z1782,Z2772⟩,⟨⟨Z504,Z3935,Z504,Z504⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u57 Z3000 57)⟩,⟨⟨(R Z643 u5 5),(R Z4039 u42 42),(R Z643 u5 5),(R Z643 u5 5)⟩,Z1384,(R u110 (R u101 Z2304 101) 110),Z3323⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z920,(R Z4147 u127 127),Z920,Z920⟩,Z1582,Z2594⟩,⟨⟨Z332,Z3859,Z332,Z332⟩,(R u21 Z1048 21),(R u100 Z1854 100),(R u120 Z2838 120)⟩,⟨⟨Z531,Z3959,Z531,Z531⟩,(R u120 Z1221 120),(R u120 Z2045 120),Z3052⟩,⟨⟨(R u110 Z710 110),Z4058,(R u110 Z710 110),(R u110 Z710 110)⟩,Z1428,(R u110 Z2370 110),Z3388⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3716,(R u1 Z103 1),(R u1 Z103 1)⟩,Z941,Z1643,Z2662⟩,⟨⟨Z404,Z3883,Z404,Z404⟩,(R u21 Z1080 21),(R u101 Z1889 101),(R u57 Z2916 57)⟩,⟨⟨Z556,(R Z3980 u127 127),Z556,Z556⟩,(R u121 Z1265 121),(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨⟨Z774,Z4077,Z774,Z774⟩,Z1445,Z2392,Z3465⟩⟩,⟨⟨⟨Z155,Z3760,Z155,Z155⟩,Z980,(R u101 (R u65 Z1698 65) 101),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z470,(R Z3917 u127 127),Z470,Z470⟩,(R u21 Z1130 21),(R u110 (R u101 Z1933 101) 110),(R u121 Z2937 121)⟩,⟨⟨Z592,Z4020,Z592,Z592⟩,(R Z1337 u122 122),Z2196,Z3237⟩,⟨⟨Z795,Z4099,Z795,Z795⟩,Z1513,(R Z2431 u127 127),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3601,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4132 u127 127),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1553,Z2563⟩,⟨⟨(R Z270 u5 5),Z3817,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1030,(R u100 Z1796 100),(R u120 Z2792 120)⟩,⟨⟨Z512,Z3940,Z512,Z512⟩,Z1180,(R u101 Z1997 101),(R u57 Z3010 57)⟩,⟨⟨Z660,Z4043,Z660,Z660⟩,Z1389,(R u101 Z2313 101),Z3328⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z924,Z4152,Z924,Z924⟩,Z1591,Z2618⟩,⟨⟨Z336,Z3863,Z336,Z336⟩,(R u21 (R Z1059 u5 5) 21),(R (R u100 Z1868 100) u108 108),(R u120 Z2886 120)⟩,⟨⟨Z541,Z3965,Z541,Z541⟩,Z1225,(R u120 (R u100 Z2049 100) 120),(R (R Z3100 u122 122) u128 128)⟩,⟨⟨Z734,Z4063,Z734,Z734⟩,Z1432,(R u110 Z2374 110),Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R u65 Z117 65),(R u65 Z117 65)⟩,Z946,Z1653,Z2677⟩,⟨⟨(R u1 Z411 1),Z3898,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1102,(R u101 Z1894 101),(R u57 Z2920 57)⟩,⟨⟨Z560,Z3987,Z560,Z560⟩,(R u121 Z1277 121),(R u110 Z2148 110),(R u64 Z3162 64)⟩,⟨⟨Z779,Z4083,Z779,Z779⟩,(R u21 Z1462 21),Z2399,Z3500⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3775,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z988 u81 81),Z1731,Z2700⟩,⟨⟨(R Z481 u42 42),Z3922,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1140 21),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z599,Z4025,Z599,Z599⟩,Z1341,(R Z2220 u108 108),(R u64 Z3270 64)⟩,⟨⟨Z810,(R Z4114 u42 42),Z810,Z810⟩,Z1520,Z2435,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3611,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,Z4136,Z894,Z894⟩,Z1565,Z2579⟩,⟨⟨(R Z298 u69 69),Z3824,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1036,(R u100 Z1800 100),Z2797⟩,⟨⟨Z517,Z3946,Z517,Z517⟩,Z1199,Z2009,(R u57 Z3014 57)⟩,⟨⟨Z671,(R Z4049 u127 127),Z671,Z671⟩,Z1393,(R u110 Z2359 110),Z3341⟩⟩,⟨⟨⟨Z87,Z3665,Z87,Z87⟩,⟨Z928,Z4158,Z928,Z928⟩,Z1606,Z2643⟩,⟨⟨(R Z349 u69 69),Z3868,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1066 85),(R u37 Z1874 37),(R u120 Z2901 120)⟩,⟨⟨Z545,(R Z3970 u42 42),Z545,Z545⟩,Z1229,(R u120 (R u100 Z2056 100) 120),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z746,(R Z4068 u42 42),Z746,Z746⟩,Z1436,(R u110 Z2380 110),Z3436⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,(R u65 Z128 65),(R u65 Z128 65)⟩,Z962,(R Z1657 u128 128),(R u100 Z2681 100)⟩,⟨⟨(R u65 Z440 65),Z3904,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1107 85),(R u101 Z1901 101),(R u57 Z2924 57)⟩,⟨⟨Z565,Z4001,Z565,Z565⟩,(R Z1311 u28 28),Z2179,Z3193⟩,⟨⟨Z784,Z4088,Z784,Z784⟩,(R u85 Z1487 85),Z2409,Z3509⟩⟩,⟨⟨⟨Z179,Z3782,Z179,Z179⟩,Z995,(R u100 Z1751 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z491,Z3926,Z491,Z491⟩,(R u21 Z1144 21),Z1958,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z615 u108 108),Z4029,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1364 u28 28),Z2230,(R u64 Z3277 64)⟩,⟨⟨Z815,(R Z4118 u42 42),Z815,Z815⟩,Z1530,(R u64 Z2454 64),Z3551⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z821,Z4124,Z821,Z821⟩,Z1540,Z2488⟩,⟨⟨(R u100 Z185 100),Z3789,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1014 u28 28),Z1758,Z2753⟩,⟨⟨Z499,Z3932,Z499,Z499⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u57 Z2953 57)⟩,⟨⟨Z621,Z4035,Z621,Z621⟩,Z1373,(R u37 Z2287 37),Z3319⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z901,Z4143,Z901,Z901⟩,Z1575,(R Z2591 u122 122)⟩,⟨⟨(R Z323 u5 5),Z3841,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1041,Z1817,Z2824⟩,⟨⟨Z522,Z3954,Z522,Z522⟩,(R u120 Z1217 120),(R u100 Z2042 100),(R u121 Z3039 121)⟩,⟨⟨(R Z694 u46 46),Z4055,(R Z694 u46 46),(R Z694 u46 46)⟩,Z1425,(R u110 Z2367 110),Z3384⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3690,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z933 u81 81),(R Z4166 u127 127),(R Z933 u81 81),(R Z933 u81 81)⟩,Z1635,Z2649⟩,⟨⟨Z400,Z3880,Z400,Z400⟩,(R u21 Z1077 21),(R u37 Z1882 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z551,Z3976,Z551,Z551⟩,(R u57 Z1248 57),(R u57 Z2083 57),(R u57 Z3124 57)⟩,⟨⟨Z755,Z4073,Z755,Z755⟩,Z1441,Z2388,Z3456⟩⟩,⟨⟨⟨Z149,Z3757,Z149,Z149⟩,Z971,(R u37 (R u1 Z1677 1) 37),(R u120 Z2686 120)⟩,⟨⟨Z460,Z3913,Z460,Z460⟩,(R u85 Z1112 85),(R u37 Z1911 37),(R u57 Z2929 57)⟩,⟨⟨(R Z589 u28 28),Z4017,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1325,Z2193,(R u64 Z3220 64)⟩,⟨⟨Z792,Z4094,Z792,Z792⟩,Z1507,Z2421,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z825,Z4128,Z825,Z825⟩,Z1547,Z2541⟩,⟨⟨Z258,Z3811,Z258,Z258⟩,Z1019,Z1785,(R Z2777 u56 56)⟩,⟨⟨Z505,Z3937,Z505,Z505⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R u57 Z3001 57)⟩,⟨⟨(R Z644 u5 5),Z4040,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1385,(R u110 (R u101 Z2307 101) 110),Z3324⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z921,Z4148,Z921,Z921⟩,Z1584,Z2610⟩,⟨⟨Z333,Z3860,Z333,Z333⟩,(R u21 Z1049 21),(R (R u100 Z1865 100) u108 108),(R u120 Z2839 120)⟩,⟨⟨Z532,(R Z3960 u127 127),Z532,Z532⟩,Z1222,Z2046,(R Z3076 u28 28)⟩,⟨⟨(R u110 Z712 110),Z4059,(R u110 Z712 110),(R u110 Z712 110)⟩,Z1429,(R u110 Z2371 110),Z3390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,(R u1 Z104 1),(R u1 Z104 1)⟩,Z943,Z1644,(R u120 Z2674 120)⟩,⟨⟨Z405,Z3886,Z405,Z405⟩,(R u21 Z1081 21),(R u101 Z1890 101),(R u57 Z2917 57)⟩,⟨⟨Z557,Z3981,Z557,Z557⟩,(R u121 Z1268 121),(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨⟨Z775,(R Z4078 u127 127),Z775,Z775⟩,(R u21 Z1449 21),Z2394,Z3467⟩⟩,⟨⟨⟨Z158,Z3762,Z158,Z158⟩,Z982,(R u101 (R u65 Z1703 65) 101),(R u120 Z2691 120)⟩,⟨⟨Z471,Z3918,Z471,Z471⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨⟨Z594,Z4021,Z594,Z594⟩,(R Z1338 u122 122),(R Z2217 u108 108),(R u64 Z3265 64)⟩,⟨⟨Z796,Z4100,Z796,Z796⟩,Z1517,(R Z2432 u127 127),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3608,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4133,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1558,Z2565⟩,⟨⟨Z284,Z3820,Z284,Z284⟩,Z1031,(R u100 Z1797 100),(R u120 Z2793 120)⟩,⟨⟨Z513,Z3941,Z513,Z513⟩,Z1182,(R u101 Z1998 101),(R u57 Z3011 57)⟩,⟨⟨(R Z666 u69 69),Z4045,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1390,(R u101 Z2317 101),Z3331⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z925,(R Z4153 u127 127),Z925,Z925⟩,Z1596,Z2619⟩,⟨⟨Z344,Z3864,Z344,Z344⟩,(R u85 Z1060 85),(R (R u100 Z1869 100) u108 108),(R u120 Z2888 120)⟩,⟨⟨Z542,Z3966,Z542,Z542⟩,(R u120 Z1226 120),(R u120 Z2051 120),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z736,(R Z4064 u127 127),Z736,Z736⟩,Z1433,(R u110 Z2375 110),Z3422⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R u65 Z118 65),(R u65 Z118 65)⟩,Z954,(R Z1654 u128 128),(R u120 Z2678 120)⟩,⟨⟨(R u1 Z415 1),Z3901,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1103 85),(R u101 Z1895 101),(R u57 Z2921 57)⟩,⟨⟨Z561,(R Z3995 u42 42),Z561,Z561⟩,Z1288,(R u110 Z2161 110),(R u64 Z3173 64)⟩,⟨⟨Z780,Z4084,Z780,Z780⟩,Z1470,Z2400,Z3501⟩⟩,⟨⟨⟨Z175,Z3776,Z175,Z175⟩,Z989,(R (R Z1734 u36 36) u42 42),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z484 u42 42),Z3923,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1141 21),(R u110 (R u101 Z1939 101) 110),(R u121 Z2942 121)⟩,⟨⟨Z605,Z4026,Z605,Z605⟩,Z1352,(R Z2221 u108 108),(R u64 Z3271 64)⟩,⟨⟨Z811,(R Z4115 u42 42),Z811,Z811⟩,Z1522,(R u64 Z2441 64),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z896,Z4138,Z896,Z896⟩,Z1566,Z2580⟩,⟨⟨Z300,Z3825,Z300,Z300⟩,Z1037,(R u100 Z1801 100),Z2798⟩,⟨⟨Z518,Z3947,Z518,Z518⟩,(R Z1206 u56 56),Z2011,(R u57 Z3015 57)⟩,⟨⟨Z677,Z4050,Z677,Z677⟩,Z1421,(R u110 Z2361 110),Z3351⟩⟩,⟨⟨⟨Z88,Z3666,Z88,Z88⟩,⟨Z929,Z4159,Z929,Z929⟩,(R u64 Z1610 64),Z2644⟩,⟨⟨(R Z352 u69 69),Z3874,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1068 85),(R u37 Z1875 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z546,Z3971,Z546,Z546⟩,Z1235,(R u120 Z2057 120),Z3105⟩,⟨⟨Z747,Z4069,Z747,Z747⟩,Z1437,Z2382,Z3437⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3752,(R u65 Z129 65),(R u65 Z129 65)⟩,Z967,(R Z1658 u128 128),Z2682⟩,⟨⟨(R u65 Z443 65),Z3905,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1108 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨Z567,Z4003,Z567,Z567⟩,(R Z1312 u28 28),Z2181,(R u110 Z3194 110)⟩,⟨⟨Z786,Z4089,Z786,Z786⟩,Z1496,Z2412,Z3512⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3783,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1001,(R u100 Z1752 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z492,Z3927,Z492,Z492⟩,(R u21 Z1145 21),(R u37 Z1961 37),(R u57 Z2947 57)⟩,⟨⟨(R Z616 u108 108),Z4031,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1365 u28 28),Z2233,(R u64 Z3280 64)⟩,⟨⟨Z816,(R Z4119 u42 42),Z816,Z816⟩,Z1533,(R Z2457 u46 46),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z822,Z4125,Z822,Z822⟩,Z1541,(R u57 Z2490 57)⟩,⟨⟨(R u100 Z186 100),Z3791,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1015 u28 28),Z1763,Z2770⟩,⟨⟨Z500,Z3933,Z500,Z500⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R u57 Z2955 57)⟩,⟨⟨Z622,Z4036,Z622,Z622⟩,Z1375,(R u37 Z2291 37),Z3321⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z903,Z4145,Z903,Z903⟩,Z1577,(R Z2592 u122 122)⟩,⟨⟨(R Z326 u5 5),Z3854,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1044 21),(R u100 Z1848 100),(R Z2829 u56 56)⟩,⟨⟨Z524,Z3956,Z524,Z524⟩,(R u120 Z1218 120),(R u120 (R u100 Z2043 100) 120),(R u121 Z3040 121)⟩,⟨⟨(R Z695 u46 46),Z4056,(R Z695 u46 46),(R Z695 u46 46)⟩,Z1426,(R u110 Z2368 110),Z3385⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z934 u81 81),(R Z4167 u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,Z1637,Z2651⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,(R u21 Z1078 21),(R u37 Z1885 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z554,Z3978,Z554,Z554⟩,(R u57 Z1251 57),(R Z2086 u42 42),Z3129⟩,⟨⟨Z771,Z4074,Z771,Z771⟩,Z1442,Z2389,Z3458⟩⟩,⟨⟨⟨Z152,Z3758,Z152,Z152⟩,Z972,(R u37 (R u1 Z1678 1) 37),(R u100 Z2687 100)⟩,⟨⟨Z462,Z3915,Z462,Z462⟩,Z1128,(R u37 Z1912 37),(R u121 Z2935 121)⟩,⟨⟨(R Z590 u28 28),Z4018,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1328,Z2194,(R u64 Z3221 64)⟩,⟨⟨Z793,Z4097,Z793,Z793⟩,Z1511,Z2426,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z827,Z4130,Z827,Z827⟩,Z1550,Z2560⟩,⟨⟨Z261,Z3813,Z261,Z261⟩,Z1027,(R Z1787 u36 36),(R u120 Z2790 120)⟩,⟨⟨Z506,Z3938,Z506,Z506⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u57 Z3002 57)⟩,⟨⟨Z645,Z4041,Z645,Z645⟩,Z1387,(R u110 (R u101 Z2310 101) 110),Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z4149,Z922,Z922⟩,Z1585,Z2615⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,(R u21 Z1050 21),(R (R u100 Z1866 100) u108 108),(R u120 Z2842 120)⟩,⟨⟨Z538,Z3963,Z538,Z538⟩,(R u120 Z1223 120),(R u120 Z2047 120),Z3087⟩,⟨⟨(R u110 Z716 110),Z4060,(R u110 Z716 110),(R u110 Z716 110)⟩,Z1430,(R u110 Z2372 110),Z3395⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R u65 Z115 65),(R u65 Z115 65)⟩,Z944,Z1646,Z2675⟩,⟨⟨Z406,Z3896,Z406,Z406⟩,(R u21 Z1085 21),(R u101 Z1891 101),(R u57 Z2918 57)⟩,⟨⟨Z558,Z3983,Z558,Z558⟩,(R u121 Z1271 121),(R u121 Z2102 121),(R Z3155 u127 127)⟩,⟨⟨Z777,(R Z4081 u42 42),Z777,Z777⟩,(R u21 Z1452 21),Z2395,Z3488⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z983 u81 81),(R u101 (R u65 Z1704 65) 101),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z473,Z3919,Z473,Z473⟩,(R u21 Z1132 21),(R u101 Z1935 101),(R u121 Z2939 121)⟩,⟨⟨Z596,(R Z4023 u42 42),Z596,Z596⟩,(R Z1339 u122 122),(R Z2218 u108 108),(R u64 Z3267 64)⟩,⟨⟨Z806,(R Z4101 u127 127),Z806,Z806⟩,Z1518,(R Z2433 u127 127),Z3528⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3609,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4134,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1559,Z2566⟩,⟨⟨Z287,Z3821,Z287,Z287⟩,Z1032,(R u100 Z1798 100),(R u120 Z2794 120)⟩,⟨⟨Z515,Z3943,Z515,Z515⟩,Z1188,(R u101 Z1999 101),(R u57 Z3012 57)⟩,⟨⟨(R Z668 u69 69),Z4047,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1391,(R u110 Z2356 110),Z3337⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z4156,Z926,Z926⟩,(R Z1603 u127 127),Z2641⟩,⟨⟨Z346,Z3866,Z346,Z346⟩,(R u85 Z1062 85),(R (R u100 Z1870 100) u108 108),(R u120 Z2895 120)⟩,⟨⟨Z543,Z3967,Z543,Z543⟩,(R u120 Z1227 120),(R u120 (R u100 Z2054 100) 120),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z742,Z4065,Z742,Z742⟩,Z1434,(R u110 Z2377 110),Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3733,(R u65 Z125 65),(R u65 Z125 65)⟩,Z956,(R Z1655 u128 128),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u65 Z434 65),Z3902,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1104 85),(R u101 Z1896 101),(R u57 Z2922 57)⟩,⟨⟨Z563,Z3997,Z563,Z563⟩,(R Z1309 u28 28),(R (R Z2167 u108 108) u122 122),(R Z3183 u46 46)⟩,⟨⟨Z781,Z4085,Z781,Z781⟩,(R u85 Z1475 85),Z2401,Z3505⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3778,(R u100 Z176 100),(R u100 Z176 100)⟩,Z990,(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z488,Z3924,Z488,Z488⟩,(R u21 Z1142 21),(R u110 (R u101 Z1940 101) 110),(R u121 Z2943 121)⟩,⟨⟨(R Z613 u108 108),Z4027,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1362 u28 28),Z2222,(R u64 Z3274 64)⟩,⟨⟨Z812,(R Z4116 u42 42),Z812,Z812⟩,Z1527,(R u64 Z2443 64),Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3614,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z897,Z4139,Z897,Z897⟩,Z1570,Z2583⟩,⟨⟨Z305,Z3830,Z305,Z305⟩,Z1038,Z1808,Z2804⟩,⟨⟨Z519,(R Z3950 u42 42),Z519,Z519⟩,Z1213,Z2020,(R u121 Z3027 121)⟩,⟨⟨Z683,Z4051,Z683,Z683⟩,Z1422,(R u110 Z2362 110),Z3372⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z930 u81 81),(R Z4160 u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,(R u64 Z1615 64),Z2645⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,(R u85 Z1073 85),(R u37 Z1878 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z547,Z3972,Z547,Z547⟩,(R u57 Z1239 57),Z2064,(R u57 Z3106 57)⟩,⟨⟨Z748,Z4070,Z748,Z748⟩,Z1438,Z2383,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3753,(R u65 Z130 65),(R u65 Z130 65)⟩,Z968,Z1659,(R u100 Z2683 100)⟩,⟨⟨(R u65 Z446 65),(R Z3907 u42 42),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1109 85),(R u37 Z1906 37),(R u57 Z2926 57)⟩,⟨⟨Z574,Z4011,Z574,Z574⟩,Z1313,Z2188,(R u110 Z3204 110)⟩,⟨⟨Z788,Z4090,Z788,Z788⟩,Z1500,Z2413,Z3514⟩⟩,⟨⟨⟨Z181,Z3784,Z181,Z181⟩,(R Z1010 u28 28),(R u100 Z1753 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z495,(R Z3929 u42 42),Z495,Z495⟩,Z1154,(R u37 Z1962 37),(R u57 Z2948 57)⟩,⟨⟨(R Z617 u108 108),Z4032,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1366 u28 28),Z2242,(R u64 Z3283 64)⟩,⟨⟨Z817,(R Z4121 u42 42),Z817,Z817⟩,Z1537,(R u110 Z2465 110),Z3564⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

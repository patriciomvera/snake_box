import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 62126769446953) (lf 122060556337312) (lf 17046896766)) (node (lf 6493974569610265067656) (lf 101717107875993) (lf 140203773255855) (lf 13087703092)) (node (lf 103914654638235) (lf 1581121) (lf 70927023743041) (lf 103914654638235)) (node (lf 2751782919) (lf 1695823) (lf 3359063) (lf 2751782919))) (node (node (lf 11074084997) (lf 8855234388183685070992) (lf 1062975421309026468) (lf 10603487262)) (node (lf 1946329107) (lf 12819341499) (lf 1085497268139327664) (lf 16644489270)) (node (lf 8191075032088930599054) (lf 1614019) (lf 3375389) (lf 8191075032088930599054)) (node (lf 101716705222793) (lf 16174948559) (lf 3457383) (lf 101716705222793))) (node (node (lf 13355901063) (lf 1387137825643986964) (lf 128108474212521) (lf 12214255651)) (node (lf 87421443301523) (lf 139101174472861) (lf 16712122600) (lf 16107044931)) (node (lf 10805813401) (lf 113812943986823) (lf 3309867) (lf 10805813401)) (node (lf 7315267629) (lf 581655) (lf 3359103) (lf 7315267629))) (node (node (lf 42333143965709) (lf 105015642841239) (lf 139104396091621) (lf 17046986878)) (node (lf 17044376608787) (lf 106115691405495) (lf 139105000063164) (lf 131956697071716)) (node (lf 29139809902597) (lf 1925327) (lf 3408193) (lf 29139809902597)) (node (lf 7449600047) (lf 139103053652125) (lf 10604445726) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 97318524493969) (lf 827491) (lf 98966515908636)) (node (lf 1204243) (lf 106115288703129) (lf 1974385) (lf 131953475846196)) (node (lf 8117414157133615939732) (lf 96718788228421268288176160) (lf 3252619) (lf 8117414157133615939732)) (node (lf 96218610196615) (lf 14027448519) (lf 3490135) (lf 96218610196615))) (node (node (lf 13221601413) (lf 3959857203) (lf 1612349146718060582) (lf 105563719991326)) (node (lf 3556941829) (lf 1548349) (lf 203417839222834) (lf 13087801408)) (node (lf 1318945) (lf 1613893) (lf 3522845) (lf 1318945)) (node (lf 8560118009301034107016) (lf 114912724066449) (lf 3375473) (lf 8560118009301034107016))) (node (node (lf 1188959098322862084) (lf 103915996881045) (lf 136904835670185) (lf 1335363)) (node (lf 100615582834823) (lf 7084401006900703232156) (lf 16712007864) (lf 2064451)) (node (lf 12953329809) (lf 128107132035209) (lf 3391797) (lf 12953329809)) (node (lf 12685025453) (lf 14967070875) (lf 3506559) (lf 12685025453))) (node (node (lf 112710479093893) (lf 7010591510958326464662) (lf 139104127590573) (lf 11274838056)) (node (lf 120407194837147) (lf 106115691307167) (lf 2089087) (lf 16107044971)) (node (lf 55528894275589) (lf 7315497029) (lf 3547567) (lf 55528894275589)) (node (lf 12819226791) (lf 6375989279) (lf 12080840756) (lf 12819226791)))) (node (node (node (lf 1335443) (lf 106114751766697) (lf 13134568226422340206628) (lf 13423050780)) (node (lf 10403094675) (lf 136901614280857) (lf 70926084186193) (lf 105565330604086)) (node (lf 86441664234464075638292494) (lf 869299194305118384) (lf 3449251) (lf 86441664234464075638292494)) (node (lf 26940786663433) (lf 16040714439) (lf 3375461) (lf 26940786663433))) (node (node (lf 1105927) (lf 12282405043) (lf 7047258153) (lf 131951999451166)) (node (lf 99516339658901) (lf 33538661785629) (lf 2023603) (lf 131954281152576)) (node (lf 35736342732817) (lf 125907840344261) (lf 3522847) (lf 35736342732817)) (node (lf 1925293) (lf 16174948497) (lf 3539313) (lf 1925293))) (node (node (lf 110510650499205) (lf 846776247694688404) (lf 1941739) (lf 1925155)) (node (lf 101715631349909) (lf 69823350956087) (lf 8255135803) (lf 15302459492)) (node (lf 811043) (lf 1044949476249747592) (lf 3522869) (lf 811043)) (node (lf 11611185293) (lf 6241869853) (lf 105562780467216) (lf 11611185293))) (node (node (lf 17043571204103) (lf 9076653869361651826838) (lf 8523751535) (lf 15771959336)) (node (lf 981886983952621714) (lf 105015642808479) (lf 14093889002893577273406) (lf 2064619)) (node (lf 125906229502117) (lf 14832771277) (lf 3293515) (lf 125906229502117)) (node (lf 16040583343) (lf 17114587343) (lf 1597592) (lf 16040583343)))) (node (node (node (lf 1409359877) (lf 132504104607917) (lf 130307766132901) (lf 131951865233436)) (node (lf 12013756563) (lf 136901614182553) (lf 132507057856721) (lf 125356540198966)) (node (lf 87421577519247) (lf 1597507) (lf 3178761) (lf 87421577519247)) (node (lf 10920940892388331913224) (lf 1712209) (lf 3539301) (lf 10920940892388331913224))) (node (node (lf 4764917767) (lf 6863008549520194945170) (lf 132506789388489) (lf 11274616867)) (node (lf 2080563219) (lf 139100906021021) (lf 1126035161941164210) (lf 1638467)) (node (lf 10805829785) (lf 1630279) (lf 3457321) (lf 10805829785)) (node (lf 1925307) (lf 565269) (lf 3252619) (lf 1925307))) (node (node (lf 110512261243017) (lf 1396149973036711958) (lf 1941613) (lf 2031779)) (node (lf 828746454143238280) (lf 69823216705591) (lf 17114816731) (lf 2031816)) (node (lf 1859747) (lf 1794253) (lf 3473719) (lf 1859747)) (node (lf 1433647) (lf 139103053766813) (lf 16644177936) (lf 1433647))) (node (node (lf 113811198697607) (lf 136901614297269) (lf 8523735087) (lf 139649252048936)) (node (lf 33537319477269) (lf 7084410014100092207262) (lf 1148555360443678910) (lf 139654083887216)) (node (lf 1368103) (lf 13758931085) (lf 3375445) (lf 1368103)) (node (lf 26941189333009) (lf 14967087265) (lf 1925272) (lf 26941189333009))))) (node (node (node (node (lf 1106053) (lf 62125695639569) (lf 14899970208) (lf 86871887822876)) (node (lf 7674566190327676371080) (lf 136901614297257) (lf 1144046262788374734) (lf 13423247412)) (node (lf 121508719730843) (lf 11806208975238779502624) (lf 3162371) (lf 121508719730843)) (node (lf 3691372583) (lf 7449731143) (lf 3408215) (lf 3691372583))) (node (node (lf 13221568645) (lf 8855301943827497320592) (lf 1612349146718289990) (lf 92369580261406)) (node (lf 3556941843) (lf 12685107355) (lf 1007715) (lf 16912924726)) (node (lf 8191210140627843104918) (lf 1630403) (lf 3391773) (lf 8191210140627843104918)) (node (lf 6789194545579406164104) (lf 14027448465) (lf 3506535) (lf 6789194545579406164104))) (node (node (lf 13356032135) (lf 11363464594523139899412) (lf 136905372803273) (lf 12215148598)) (node (lf 100615582834835) (lf 139100905971885) (lf 136905708339384) (lf 16107724912)) (node (lf 12953329821) (lf 113263053914246) (lf 3326251) (lf 12953329821)) (node (lf 7315365933) (lf 188022797156374) (lf 3383707) (lf 7315365933))) (node (node (lf 86321394720901) (lf 100617327796375) (lf 139104396091597) (lf 98967321215016)) (node (lf 32437673631771) (lf 106115691405471) (lf 139104999932092) (lf 16644866148)) (node (lf 55528894308389) (lf 1925339) (lf 3440961) (lf 55528894308389)) (node (lf 11879702695) (lf 1826911) (lf 1245219) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 132503030849705) (lf 1053967672365564066) (lf 100066027552796)) (node (lf 1543675923) (lf 136902151184565) (lf 70926084202605) (lf 16644472884)) (node (lf 8117414155484147122316) (lf 11806492703664705503264) (lf 3293443) (lf 8117414155484147122316)) (node (lf 100616656707719) (lf 14966989007) (lf 3539287) (lf 100616656707719))) (node (node (lf 11074183301) (lf 3557187603) (lf 1612349146315407398) (lf 10603749406)) (node (lf 86321931657363) (lf 35738222026805) (lf 2056439) (lf 13423345728)) (node (lf 18144022470673) (lf 6778626117) (lf 3359007) (lf 18144022470673)) (node (lf 10994736881380318609442) (lf 16174948557) (lf 3408241) (lf 10994736881380318609442))) (node (node (lf 84122371432583) (lf 846777897163571364) (lf 893035) (lf 1638435)) (node (lf 819742003734659206) (lf 1564735) (lf 2056315) (lf 2064579)) (node (lf 303139) (lf 1044949476249747652) (lf 3424565) (lf 303139)) (node (lf 11879686285) (lf 16846119067) (lf 3539327) (lf 11879686285))) (node (node (lf 918828891648401540) (lf 9076653869361651925158) (lf 139104127393965) (lf 13087604776)) (node (lf 981871590655615122) (lf 140200686117039) (lf 70927023825007) (lf 16108052592)) (node (lf 99517413531813) (lf 5167947789) (lf 3227973) (lf 99517413531813)) (node (lf 11745419407) (lf 8523603999) (lf 12215058486) (lf 11745419407)))) (node (node (node (lf 1597587) (lf 97318390276241) (lf 13134550210374361710628) (lf 125354795368476)) (node (lf 12013707411) (lf 106115288604825) (lf 111225898279995991999184944) (lf 12214362166)) (node (lf 86441664369572614550798358) (lf 869299194305118368) (lf 3514795) (lf 86441664369572614550798358)) (node (lf 10920940892388331929636) (lf 16040845519) (lf 3391845) (lf 10920940892388331929636))) (node (node (lf 4764803079) (lf 12550840499) (lf 7584161833) (lf 16644292638)) (node (lf 99516071190661) (lf 106115557187765) (lf 2056419) (lf 16644571200)) (node (lf 10805829789) (lf 125907571875973) (lf 3375401) (lf 10805829789)) (node (lf 1532079) (lf 8855378520966094717072) (lf 3359091) (lf 1532079))) (node (node (lf 92919001325701) (lf 846777897163456660) (lf 1958123) (lf 16107044899)) (node (lf 101715094446217) (lf 35738356146207) (lf 17114833147) (lf 1638507)) (node (lf 1351843) (lf 1044949476249731208) (lf 3359031) (lf 1351843)) (node (lf 15906218149) (lf 6241755165) (lf 9664225296) (lf 15906218149))) (node (node (lf 25840603766799) (lf 106115288719541) (lf 69826572574799) (lf 131952670539816)) (node (lf 1286173) (lf 140200551833775) (lf 14093889002892771967038) (lf 17047576702)) (node (lf 125906229436549) (lf 15906513101) (lf 3342667) (lf 125906229436549)) (node (lf 8781505959783715618958) (lf 14966972575) (lf 1638552) (lf 8781505959783715618958)))) (node (node (node (lf 4630683653) (lf 132504104607913) (lf 1062977070778040516) (lf 16644276252)) (node (lf 7748434236364146507923) (lf 7084382990303170461848) (lf 1085498367919587536) (lf 12214689846)) (node (lf 122606218076311) (lf 565315) (lf 3358995) (lf 122606218076311)) (node (lf 128104984289445) (lf 14027448521) (lf 3359079) (lf 128104984289445))) (node (node (lf 13355786375) (lf 1482805) (lf 132506789388457) (lf 11275624488)) (node (lf 2080563207) (lf 106115557138605) (lf 17114800375) (lf 1638595)) (node (lf 10805829777) (lf 647239) (lf 3522857) (lf 10805829777)) (node (lf 1053944579064430754) (lf 186923151294484) (lf 3449251) (lf 1053944579064430754))) (node (node (lf 7379454313395251101828) (lf 1396146124410372118) (lf 62129722662989) (lf 2064419)) (node (lf 828750302635278472) (lf 69823216705567) (lf 17114816699) (lf 2064584)) (node (lf 1351717) (lf 1925325) (lf 3506487) (lf 1351717)) (node (lf 3288719399) (lf 16980353229) (lf 16912613392) (lf 3288719399))) (node (node (lf 927837190414786694) (lf 106115288719529) (lf 140203907735759) (lf 100067638165556)) (node (lf 51131384602653) (lf 9371810785588751548574) (lf 1148555360443547838) (lf 2064632)) (node (lf 3154452519) (lf 15906611405) (lf 3391829) (lf 3154452519)) (node (lf 35737416605737) (lf 14966988961) (lf 16107372656) (lf 35737416605737))))) (node (node (node (node (lf 1204357) (lf 62126769446929) (lf 14899871904) (lf 10469269532)) (node (lf 7674638256168252850312) (lf 136901614297241) (lf 1080995317913600174) (lf 125356405981236)) (node (lf 121506572181645) (lf 11806492703664705601584) (lf 3187075) (lf 121506572181645)) (node (lf 3691307015) (lf 5302181903) (lf 3424599) (lf 3691307015))) (node (node (lf 10000375941) (lf 1466419) (lf 1612349146718289958) (lf 98966650126366)) (node (lf 1946329093) (lf 12819325083) (lf 1007667) (lf 139650191573046)) (node (lf 8191210140627843104910) (lf 1728707) (lf 3440925) (lf 8191210140627843104910)) (node (lf 8560118005452542083208) (lf 14027432137) (lf 3539303) (lf 8560118005452542083208))) (node (node (lf 1122313) (lf 1387141674136010772) (lf 136905372803241) (lf 12885426211)) (node (lf 87421443301511) (lf 139100905971869) (lf 16712122552) (lf 2031683)) (node (lf 10805780625) (lf 128107132035269) (lf 3440941) (lf 10805780625)) (node (lf 90673421238059478307602444) (lf 14967087323) (lf 3408255) (lf 90673421238059478307602444))) (node (node (lf 95118293082253) (lf 105015642742935) (lf 139104396091565) (lf 100066832859176)) (node (lf 50029859676187) (lf 106115691372719) (lf 1139548160517701820) (lf 16913301604)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 3473729) (lf 55528088969221)) (node (lf 12819243183) (lf 8523604059) (lf 1335448) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 106114751783057) (lf 1876069) (lf 105563585773596)) (node (lf 10109040946669330530323) (lf 101716973658265) (lf 62129856946225) (lf 16912908340)) (node (lf 8117414157133615890572) (lf 106115691421873) (lf 3326211) (lf 8117414157133615890572)) (node (lf 783718705347707014) (lf 16040730831) (lf 3318163) (lf 783718705347707014))) (node (node (lf 13221666949) (lf 3959873587) (lf 1908841) (lf 13423067166)) (node (lf 99516071190675) (lf 35738221977645) (lf 2023651) (lf 125357211287616)) (node (lf 35736342749213) (lf 6778560517) (lf 3408159) (lf 35736342749213)) (node (lf 1433773) (lf 16174948553) (lf 3457393) (lf 1433773))) (node (node (lf 92919001325703) (lf 846777897163571348) (lf 909419) (lf 1638563)) (node (lf 101715631349911) (lf 69823350956091) (lf 8523833435) (lf 17046683715)) (node (lf 319523) (lf 936859236700815496) (lf 3473717) (lf 319523)) (node (lf 15906250925) (lf 9224371956933029675162) (lf 10201726992) (lf 15906250925))) (node (node (lf 918828892453707908) (lf 9076653869361651925142) (lf 8855504637150434525356) (lf 13423149096)) (node (lf 981886983952629915) (lf 140200551866551) (lf 14093889002893577404510) (lf 2031723)) (node (lf 99517145063557) (lf 100344827939109294114897932) (lf 3162443) (lf 99517145063557)) (node (lf 16040452263) (lf 17114587355) (lf 12886147136) (lf 16040452263)))) (node (node (node (lf 873787397950718084) (lf 132503030833321) (lf 130307766132963) (lf 10469859356)) (node (lf 10403111059) (lf 136902151184553) (lf 111225344864161882050265136) (lf 13087719478)) (node (lf 86441664369572614550765582) (lf 869299194036617376) (lf 3547567) (lf 86441664369572614550765582)) (node (lf 10920940888539839889416) (lf 14966972559) (lf 3424613) (lf 10920940888539839889416))) (node (node (lf 4764852231) (lf 12148170899) (lf 62129454227497) (lf 16912728094)) (node (lf 810733704834072708) (lf 139101174472891) (lf 2056371) (lf 16913006656)) (node (lf 88521357598865) (lf 918844288368394372) (lf 3408169) (lf 88521357598865)) (node (lf 1925295) (lf 119860928987282) (lf 3391859) (lf 1925295))) (node (node (lf 110511187370117) (lf 1499191) (lf 1925347) (lf 16107462768)) (node (lf 720660063086346376) (lf 69823350956079) (lf 16980599003) (lf 1925320)) (node (lf 1368227) (lf 12175328519692063703106) (lf 3408183) (lf 1368227)) (node (lf 15906349229) (lf 16980353243) (lf 13422952464) (lf 15906349229))) (node (node (lf 43432789811215) (lf 101717107974313) (lf 69826572574767) (lf 16644374568)) (node (lf 33537051025429) (lf 140200551833759) (lf 14093884496544365527102) (lf 16644964464)) (node (lf 6641602578041397330052) (lf 14832738501) (lf 3440973) (lf 6641602578041397330052)) (node (lf 1450033) (lf 17114587295) (lf 15302066276) (lf 1450033)))) (node (node (node (lf 9463472261) (lf 7084346957107568115856) (lf 1062977070778040484) (lf 16912711708)) (node (lf 1220629) (lf 9150449853405299277976) (lf 1085498367919390896) (lf 15772074038)) (node (lf 122606218043535) (lf 581699) (lf 3490067) (lf 122606218043535)) (node (lf 101716168319113) (lf 132505178595529) (lf 3408231) (lf 101716168319113))) (node (node (lf 10134610055) (lf 1387141674136125476) (lf 136904835899593) (lf 12080021539)) (node (lf 3691241495) (lf 139101174472885) (lf 16712130743) (lf 15302418532)) (node (lf 12953329823) (lf 5302181895) (lf 3162411) (lf 12953329823)) (node (lf 1417261) (lf 778311) (lf 3187075) (lf 1417261))) (node (node (lf 15944059559941) (lf 1396149973036613654) (lf 62129722662957) (lf 2064547)) (node (lf 828750302635262088) (lf 69823216672799) (lf 139104127525053) (lf 17047289982)) (node (lf 29140078370853) (lf 1695939) (lf 3522871) (lf 29140078370853)) (node (lf 4228259887) (lf 14832738461) (lf 139647641436176) (lf 4228259887))) (node (node (lf 927837191354310790) (lf 106115288719513) (lf 140203907735727) (lf 105565196386356)) (node (lf 85837127663781805736280084) (lf 9371810785588751483038) (lf 1148555359906676926) (lf 17047683198)) (node (lf 30239321546759) (lf 14832738445) (lf 3424597) (lf 30239321546759)) (node (lf 26941055115281) (lf 14832771233) (lf 2031768) (lf 26941055115281))))) (node (node (node (node (lf 1335429) (lf 106114751783081) (lf 14765654176) (lf 92369446043676)) (node (lf 7674638256168252833928) (lf 106115288703145) (lf 1144045712696787118) (lf 15772057652)) (node (lf 8117288054694580748428) (lf 11806492703664705601568) (lf 3227907) (lf 8117288054694580748428)) (node (lf 100617059377319) (lf 100949364644900102929432590) (lf 3473751) (lf 100617059377319))) (node (node (lf 11074117765) (lf 3691421747) (lf 1612345847780524070) (lf 100066161770526)) (node (lf 3557007381) (lf 16845856923) (lf 811059) (lf 12885450816)) (node (lf 8191210140627843072142) (lf 1859779) (lf 3490077) (lf 8191210140627843072142)) (node (lf 8560118009301034123400) (lf 132505178579145) (lf 3178861) (lf 8560118009301034123400))) (node (node (lf 22541129293829) (lf 103916265447589) (lf 132506789159081) (lf 12886237248)) (node (lf 100615985504407) (lf 139100905906333) (lf 136905708339384) (lf 2031811)) (node (lf 12953329817) (lf 128106595131529) (lf 3375413) (lf 12953329817)) (node (lf 11879686309) (lf 14832853147) (lf 3441023) (lf 11879686309))) (node (node (lf 112710479126669) (lf 135801968320663) (lf 139104127590605) (lf 105564391079976)) (node (lf 87421711769747) (lf 140200686117047) (lf 139104060407996) (lf 139653278580836)) (node (lf 55528894341157) (lf 1679437) (lf 3522881) (lf 55528894341157)) (node (lf 16040468655) (lf 6376087583) (lf 11275534376) (lf 16040468655)))) (node (node (node (lf 1597575) (lf 132504104607919) (lf 13134568226422340206660) (lf 10469531676)) (node (lf 10134659219) (lf 136901614280873) (lf 70926084202577) (lf 139650057355316)) (node (lf 1302559) (lf 106115557171377) (lf 3350935) (lf 1302559)) (node (lf 1384489) (lf 14966972615) (lf 3514795) (lf 1384489))) (node (node (lf 13221798021) (lf 3691405331) (lf 7584161893) (lf 125354929586206)) (node (lf 86321931657349) (lf 35738221977629) (lf 2023635) (lf 15772155968)) (node (lf 35736342749201) (lf 11953940561512599404548) (lf 3490079) (lf 35736342749201)) (node (lf 1532077) (lf 14027399313) (lf 3482023) (lf 1532077))) (node (node (lf 110511187370119) (lf 828761849185206420) (lf 876643) (lf 15302156388)) (node (lf 101715094462601) (lf 35738356211743) (lf 8523833403) (lf 17047249022)) (node (lf 417827) (lf 1044945627757707400) (lf 3506485) (lf 417827)) (node (lf 12684992677) (lf 1810525) (lf 100065222246416) (lf 12684992677))) (node (node (lf 1171471) (lf 9076626847213796245654) (lf 1957999) (lf 125355600674856)) (node (lf 981886983818403986) (lf 140200551866527) (lf 14093889002893577404478) (lf 2031851)) (node (lf 125906229469349) (lf 14027432133) (lf 3244363) (lf 125906229469349)) (node (lf 12819226767) (lf 14967070879) (lf 1245251) (lf 12819226767)))) (node (node (node (lf 1089541) (lf 106114751766673) (lf 130307766132933) (lf 15771861020)) (node (lf 14161207443) (lf 136902151184537) (lf 111225898279995991730552880) (lf 13423263798)) (node (lf 105014166282395) (lf 869298094524989600) (lf 3383707) (lf 105014166282395)) (node (lf 10920940892388331929608) (lf 8781650092566125265038) (lf 3457381) (lf 10920940892388331929608))) (node (node (lf 2617434119) (lf 12550856883) (lf 136905372803301) (lf 139648580960286)) (node (lf 1237015) (lf 139100906021045) (lf 1859763) (lf 139650862661696)) (node (lf 106113677910169) (lf 1026932878448541828) (lf 3424553) (lf 106113677910169)) (node (lf 1532067) (lf 761925) (lf 3539315) (lf 1532067))) (node (node (lf 110511187435657) (lf 1396149973036711974) (lf 2056427) (lf 2031651)) (node (lf 828750302635278484) (lf 69823350956063) (lf 16980598971) (lf 16107765872)) (node (lf 1466531) (lf 1695949) (lf 3424567) (lf 1466531)) (node (lf 15906218125) (lf 14832853149) (lf 131951059927056) (lf 15906218125))) (node (node (lf 87420906365063) (lf 101717107974297) (lf 8523735119) (lf 16912810024)) (node (lf 51131384569883) (lf 140200551768223) (lf 1148555360443678942) (lf 16913399920)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 3490127) (lf 8412490009117514285188)) (node (lf 35737416622121) (lf 1144036915530023070) (lf 1245291) (lf 35737416622121)))) (node (node (node (lf 10000343173) (lf 8855301943827497320616) (lf 1044961022799544484) (lf 139648446742556)) (node (lf 29139004465171) (lf 4228358203) (lf 1085498367650955440) (lf 131953610063926)) (node (lf 7010483411371519295630) (lf 811075) (lf 3522835) (lf 7010483411371519295630)) (node (lf 128104447385737) (lf 114912858284177) (lf 3424615) (lf 128104447385737))) (node (node (lf 11208417415) (lf 1387141674136125460) (lf 136904835899561) (lf 12080930868)) (node (lf 3691175943) (lf 139101174472877) (lf 17114783927) (lf 1925187)) (node (lf 106113677893785) (lf 581639) (lf 3244331) (lf 106113677893785)) (node (lf 4094042157) (lf 778263) (lf 3416479) (lf 4094042157))) (node (node (lf 24740957921293) (lf 11437260579116744491030) (lf 13429734148749316948012) (lf 17046683683)) (node (lf 1269787) (lf 69823216607263) (lf 139105000063196) (lf 15772450916)) (node (lf 55528357437477) (lf 1794255) (lf 3375425) (lf 55528357437477)) (node (lf 7449485359) (lf 16980353181) (lf 10470227996) (lf 7449485359))) (node (node (lf 114908697059465) (lf 136902151184567) (lf 132507191861423) (lf 12080144436)) (node (lf 85837127663781805736230924) (lf 9371810785588483047582) (lf 1148553160883421374) (lf 17047715966)) (node (lf 3691323431) (lf 15906480269) (lf 3490133) (lf 3691323431)) (node (lf 35737416572945) (lf 14899970256) (lf 2064536) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0609682cf060d 0x9a613484b104e1 0x164a138c23104d9 0x16ae2d585938b7e) (w 0x1602035c37900d5 0x170c2a943798b86 0x140423884ee8e07 0x13c425282588e0b)) (q (w 0x144428985c70ab6 0x962288c5850b12 0x137a383c0bd044e 0x170c2e0470989a6) (w 0x1acc14c86668e17 0x1a3423086848e1b 0x12ac26f470f8d12 0x1c4e09c80da8e23))) (q (q (w 0xb8e17182e90375 0x148a174c4090845 0x134c27145238b7e 0x1c5e22484c88e2b) (w 0x1a0c33187198532 0x16ec292471b8d16 0x16fc2b0471d8a96 0x1c8614b870c8e3f)) (q (w 0x12ec36e84430df1 0x1322391c4c50992 0xa4c33a47258e42 0x12a2386c70d0e42) (w 0x19d22d9c5170b66 0x138a390c28d0522 0x152a393c4d30586 0x1c0c2a3454b8b76)))) (q (q (q (w 0x1a8438b86968e53 0x1c5c311472b8cca 0x15ea396c6330c5a 0x10f42fe457b8b7e) (w 0x1522397c5f30bea 0xa542fe471f8e3e 0x1cc638685e70bda 0xeec29285bb0af9)) (q (w 0xa64345452581fe 0x13822bec7210cc6 0xb44278472189a6 0x1cd614787168e67) (w 0x157a39bc5c30abd 0x152c12247398e06 0x132239dc3030ac6 0xa64303473d8886))) (q (q (w 0x12c4126473f8c36 0x1d0e10881ba8e83 0x95a10dc21b062d 0xeb420345538aa6) (w 0x1d1e2e185a88e8b 0x118427347498b36 0x144e28985268e97 0xd542a0858d0ae1)) (q (w 0x12f426245278356 0x1d3615e84e28ae3 0x150e0d5850f0a85 0x6923a7c4bf04d9) (w 0x62c13440438086 0x1d4e25384128ea3 0x6ea3aac2c509c5 0xdbc1a8475789ae))))) (q (q (q (q (w 0x71c0dd436f869e 0x1d6e2df85488eb3 0x1b1e32c86c70029 0x1d7614082990d41) (w 0x1d7e2bf858f0a9d 0x6ea3b0c2c50499 0x1cdc2e042ed85da 0x15fe2c7857e8ec7)) (q (w 0x6923b2c1470cf9 0x6ea3b3c15302aa 0x170c2cd4769839a 0x1db625f826e8ed7) (w 0x1dbe37e85010de9 0x13122a0c5410355 0xfd420247718976 0x1d1c2e047738272))) (q (q (w 0x1dd61e384028e8f 0x121a3bbc3df0ea9 0x71c11147798722 0xf141ba83648ef7) (w 0x1df62028407071e 0x69c0d282f30ef5 0x85425041a784d2 0x8c43b0477b88ca)) (q (w 0x4fc16083168ec3 0x1e0639c83068eff 0x17aa3c1c05701a9 0x19ea3c2c5e904f2) (w 0x1e163c282850522 0x95a3c3c2d104ad 0x14d23c0c2d10f02 0x8f40c985490b7e)))) (q (q (q (w 0x15260b18201086a 0x1e2629b85bb0ac5 0x15741e185150b15 0x1e360ad81928f17) (w 0x13da2c2c5bb0b09 0x16ec2ab478f89a6 0x16e428345578b8e 0x6ea3c8c0010a7e)) (q (w 0x16ec29b47938586 0x1e4e15b87928a6f 0x95a2dcc5b90add 0xb1c0dd4795844e) (w 0x58c20947978572 0x1436287850c8f33 0x64a287c58f0b11 0x8dc0dd458982c6))) (q (q (w 0x1e6e1688794846f 0x1e7611f871f060d 0x226dc4db0375 0x154a283c5090a0e) (w 0x8c412545098a2e 0x14ee28a853a8a2f 0x95c2a9c5150ab9 0x145628a85508abb)) (q (w 0x6aa2a8c7910355 0x15bc1aa453f8a7e 0x1e4615981ba8adf 0x6ea2d6c5af0b59) (w 0x73c12642138426 0x1cce25287328f3f 0x10723d0c0630219 0x129427847a388d2)))))) (q (q (q (q (q (w 0x141428180008f4b 0x14162d785388a07 0x97226dc45709b5 0x134c27c4539859e) (w 0x160639b85808f4f 0x42239bc5c30a65 0xb3c3ca47a981d2 0x1eb602c80dc8f57)) (q (w 0x8fa15dc2bb0f21 0x14ec0c947918e52 0x1ec62e185908f5f 0x1ece1f582d709e1) (w 0x1ed612084a70821 0x92a3dbc4a309e9 0x12ac25884e10832 0x92a3dcc4c9098a))) (q (q (w 0x73427084b5038e 0x38c07285268f77 0x17063d885c08f7b 0x171a3a3c747092d) (w 0x6bc17e47b18b76 0x1bc415d42fd835a 0xfd427d42bb857a 0x1aac21e86ac8f7f)) (q (w 0x8cc0bb824a8f83 0x8412747c3835e 0xf0a3e2c0b301ba 0x110c35545878b0e) (w 0x13d4252825e8f8f 0x16ec2d785c70ab2 0x1f0212fc59f0b42 0x11c412f84250812)))) (q (q (q (w 0x2f41f587c70d62 0x124a3e0c42d05ba 0xfac2c345ab8b56 0xfac12f4587817a) (w 0x47c1f780ee8f8f 0xf6c1d28406823f 0xb7405e87c68f93 0x97e12f84248f8f)) (q (w 0x1baa2cac5bb0b29 0x167a3e5c6d50886 0x16bc2d047b18f62 0x166e39b859a8b43) (w 0x154239bc0730f79 0x38c070807100e6 0x1c60958113022a 0x1ce37f83eb0c69))) (q (q (w 0x13d23afc75f0775 0x16bc2cb47cd8916 0x36c00f80d68b2f 0x16be0f18314803f) (w 0x6ea3e7c4b50499 0xc5c17082e50432 0xb840dd47d18626 0x1f56194834c8fa7)) (q (w 0x1f5e25f82e704d5 0x1bc23ecc46109c1 0x7943ac47db89c2 0x93412982330eb3) (w 0x12dc12547dd862e 0x1f861b984068fbf 0x1ef2286c50d0001 0x4ac07e80ff00be))))) (q (q (q (q (w 0xb942d7826a8f7b 0x1be410185dc8b5f 0x1a7c05e86308fc7 0xbb617982ec8fcb) (w 0x9aa0b9c173049d 0x134c17984f903da 0x7a413741ed897e 0x13ca3f3c23104e2)) (q (w 0x11c418487e98ec6 0x1f9c0dd47eb8a02 0x10923f3c4ab09ae 0x1e7c12747ed8812) (w 0x1400180ca8f3f 0x74c1ed846c8fdf 0x12ac27084e30f72 0x1fc626284b10496))) (q (q (w 0x1fce1f582d70fd5 0x175e10081ff0bad 0x49a2b3c5690acd 0x49e178826903d6) (w 0x9c20f5c1e304d1 0x4b43f9427185da 0x9c625f827085e3 0x1fd611881ed0f25)) (q (w 0x1fde2ed82030ded 0x1fe609e82e30629 0x167a3fdc7b109e5 0xf8c201459f8b76) (w 0xafc15a81ba8b77 0x1ff40f387a68ffb 0xb940f583148fff 0x200610186b083d7)))) (q (q (q (w 0x15aa298c5690a61 0xcbe19783550b72 0x15ae31a80bd0d45 0x136c0dd82ef09f5) (w 0x12d422884e085df 0xaf4189824d0fba 0x13f425584fe89b7 0x8c411a80ca89fb)) (q (w 0x9c0e881768197 0xa6014806a804f 0x8e2013c153004d 0x114c243406b82ae) (w 0x8e6229848283a3 0x1212191c3230685 0xc9c205434388a6 0xc9619283b48817))) (q (q (w 0xcd219bc321066d 0x5540c643358642 0xed6228846c831b 0x5d20bbc15302ed) (w 0x114c3bc417582a6 0x120e0a9875888db 0x14e222fc44b08bd 0xb0c3dd4485817a)) (q (w 0x13fe190877c890f 0x20dbc1b70f85 0x146c04640018a16 0x146e28e808c8a17) (w 0x6aa046c51f0119 0x15140e241ab8a7a 0x14762b68354838b 0xdb21aac57306a9))))))) (q (q (q (q (q (q (w 0x15dc1c3436d8aea 0x147e2da84a8870f 0x14aa254c5b70951 0x170c285452b8b86) (w 0x147e2df851e8a17 0x146a297c58f0a5d 0x163c1c3451b8b1e 0x14a62b48528870f)) (q (w 0x6aa046c5690119 0x16f428e41ab8b7a 0x62c680008a3b 0x521aec35d0029) (w 0xc6400a43218642 0xc9e19380148633 0x5229cc66b0029 0x1aec00a453d8d7a))) (q (q (w 0x15a635480148a8b 0x522b6c6cb0029 0x1b0c00a45738d9e 0x15de34a80148aeb) (w 0x522c6c5f10029 0x4c1b240158d02 0x2600483648027 0x102a007c00f06c9)) (q (w 0x192418c436582b2 0x5660ac83268633 0x14f2193c63b0a71 0x19342a2440b8c9e) (w 0x14f632385688a73 0x15ca2a2c65d0ad9 0x19542ba45698cc2 0x15ce32185768adb)))) (q (q (q (w 0x522bac5e50b19 0xc343ff40158c7e 0x16360b187b48aef 0x1c1c2c7c7390605) (w 0x1d4c11e45b5859e 0xabc30e45b782c6 0x8ac11485508b73 0x16f6122823f02c2)) (q (w 0x93c3cf802102ed 0x1d6c2c985b68043 0x3c00986c68b6f 0xd4a2dfc6ef0012) (w 0x170e21c83ad0666 0x17c606480c30641 0x30e06480c30d8d 0x18ee16780bd04b1))) (q (q (w 0x18fe1f683f1001d 0x191e1da81d509c5 0x1d3a327c1e50445 0x111c1a8465585da) (w 0x7c417c4661875a 0x19ae269878f09f6 0x1a92340c4710d11 0x18ea34ac2d7059e)) (q (w 0x5b412746a9844e 0x137a35ec2310d77 0x17429246478c8e 0x384285405d865a) (w 0x1cdc08a450b8456 0x1b0e08a80750226 0x1c1a2dac2af0b69 0xb3c365c2270f22))))) (q (q (q (q (w 0x15dc17583148d9f 0x85c3e942eb8ffa 0x85e18b8313041a 0x8342bbc2e50629) (w 0xc4a106c2170ffa 0x1e240c9421785d6 0x1cde015824a85d7 0x6ec0dbc1b70466)) (q (w 0xc5c189848703ca 0x74c1da473989b6 0x138c125874f86f6 0x1d4e25584b109c2) (w 0x139c27181cd0ead 0x5ec0c085508eaf 0x1de626984fa8eb3 0x5da39cc2bd0e71))) (q (q (w 0x92c126802b03a6 0x1df627384e3096a 0x6de11981b70499 0x1024238817f0849) (w 0x1eee25a84e48f6b 0x1940338251076a 0x1fb2033c10d004e 0x52c0c947c382fe)) (q (w 0x10d437147d3829a 0x13841bd83b48fbb 0x200e0bf84268fff 0x138a402c3410699) (w 0x4c29e480786f6 0x15a2404c009001e 0x15a63798009001e 0x202e0318051010d)))) (q (q (q (w 0x203620484710845 0x144004839f010d 0xb6c278405180c6 0xe7e2988112810f) (w 0x112c28e85a708bd 0x203e16c82568a3b 0x203a22fc1c108bd 0x9cc126480f845a)) (q (w 0xbd43bc42738462 0x113e227841085eb 0x1fb201cc039084d 0x9ca0efc1df03b6) (w 0xdc01c4273857a 0x94425a84e2806f 0x113e225844e8073 0x5da190c02f0641))) (q (q (w 0x3c205481188ca 0xaea205c0090026 0xc8215dc2bd0cba 0x1abc404432182a6) (w 0x13be26784ee9013 0x1502409c47b0f1d 0x9720fbc1f703f6 0x1fa418541fb8aa6)) (q (w 0x139626b84e48fd3 0x1c0c385873304b1 0x205626a85be8e67 0x10c43e18383084d) (w 0x13821c1c17f0812 0x3c190481789ae 0x206e2a985a49033 0xc0a284c5090a65)))))) (q (q (q (q (q (w 0x15a23c4c1970f12 0x6ea2b4c6f30026 0x92a107c219041e 0x15b210cc15702a6) (w 0x15b63758013001e 0x20762af870304b1 0xdbe1b78337069d 0xd92399c2d10e65)) (q (w 0x8c1a5436588aa 0x7fc400445586a2 0x14de29b878c9003 0xd0a39bc7370499) (w 0x201c39041f183e2 0x201e40d825c8f1b 0x13e240fc3370699 0x1302410c47d05ee))) (q (q (w 0x204412548238976 0x12ac25884e10e6e 0x20960c284269023 0x101204bc0970649) (w 0x20a61f988278736 0x48c09081ef00f5 0x1712091c35f07de 0xd0c27c482b8a3e)) (q (w 0x1bc042482d8976 0xbec0d982fe80df 0xe5401e807c85f7 0xdf4082806c80fb) (w 0x20c04281cb004a 0x1b61c78322804b 0x372082c7ef0169 0x1e9a17fc0550166)))) (q (q (q (w 0xfe4271437d897e 0x20be23084de87f3 0x85a418c3250971 0x15da10bc2e7097e) (w 0x1f4415a87fd041e 0x1f4622c840e85cf 0x12c09a80c501b5 0x20ce23884f28097)) (q (w 0x130a408c8110ea5 0xfc0c64835886e 0x11843888834831b 0x20de25d87788e23) (w 0x83207bc0f70225 0x10bc20841498292 0xeb4202420d8812 0x5340a782569073))) (q (q (w 0x86e143821a84af 0xf0a41dc1470805 0x16d241ec3eb0a22 0x18ac30785d303fe) (w 0x4a409c8141028a 0x100c353867f0cd2 0x131414b82910532 0x1a4c2f783c70792)) (q (w 0x210609c8402907f 0x210e1e383c90bde 0x14c408981290805 0x2f41f583c30b16) (w 0x37c18e88430c56 0x210e16883c70792 0x210c353883b0bdd 0x1a4c41f84bb0d9a))))) (q (q (q (q (w 0x20ee36283c70792 0x20fe146816f04a5 0x10021cfc39f0b15 0xc7441e48438736) (w 0x14c42c5483d817a 0xc741cf83c2908b 0x4c0048318873f 0x21261ef86c8908f)) (q (w 0x1b22425c0a7047d 0xb04273484d87b6 0xc7c18e8802909f 0x214626987769007) (w 0x3523d7c7af0b31 0x76057810d003a 0x1efa410c4d31041 0xbde25d84d305ee))) (q (q (w 0x101c1f983730011 0x1f2435c48539082 0x17bc42083f30012 0x3c4077813307be) (w 0x17ba420c6bf0546 0x135c078813310a6 0x1afc1ef84e709c6 0x20a435c48539082)) (q (w 0x215409c85ee90ab 0xa9c27183db0012 0x210442980ef01d6 0xc6618c883b0d7e) (w 0x1012420c2970bdd 0x14542cc48538746 0xa5c0a3831290ab 0x35a42bc2a50bde)))) (q (q (q (w 0x1da242cc297028e 0x1924189831703ca 0x4dc07646498d7e 0x17bc14b8649027e) (w 0x138a09fc4e110ae 0x4d43c1464987b6 0x1da6148824c826b 0x18ac2e983f310a5)) (q (w 0x1e0e094812d0262 0x29c11f871d01f9 0x1da433f8227055e 0xf7c30787830bde) (w 0x24404c80df079e 0x1a9c324801309c6 0x8fa09fc6bf027e 0xabc05385b30a8e))) (q (q (w 0x17ba2d9c31f044e 0x19262d9867f0ed2 0x174c38ec3b1080d 0x1404094812f0d82) (w 0x2f41f5883d073e 0x183c07383df0c56 0x24404c80df0c92 0x1704207409985a2)) (q (w 0x26604c86cc8b83 0x17ba2e9c28b0499 0x264353809510b2 0x4fc04884cb09a6) (w 0x3b409b80d68133 0x4fe15182c1052e 0x24406bc13901ad 0xf3c1dd4649812a)))))))) (q (q (q (q (q (q (q (w 0x153c26f857f0ed3 0x29c2d9823f0996 0x19fc11382a90636 0x1d7c11f457f8522) (w 0x15fa2d9c31b014e 0x192414882c903aa 0x1a9c15180e70c1e 0x143c2dd83c28aff)) (q (w 0x19fc113863b0ab6 0x2f416281010206 0xc742bf862b01da 0x24409f86a70546) (w 0xc642f78099012a 0x246362883b0d26 0x1c1a04cc2970991 0xb3c076c0bd0f16))) (q (q (w 0xf8c18e83f50c56 0x1c143d884228203 0x40e18f831d08e2 0x4fe16e83eb073d) (w 0x40a048c0910d91 0x50420141038866 0xe7c16786a68547 0x50e05e81290286)) (q (w 0xc66167812f0225 0x10721cfc1330805 0xa442f7457f848e 0xe2c1d5800e8b77) (w 0x192620184070792 0x6cc15382a51059 0xf241c580f107ee 0x2c20184070c92)))) (q (q (q (w 0xf240a180ea854b 0x50e31580df07c6 0x12ec27b81f109f5 0x7c409f86cc83e3) (w 0xe6c1d6800f0796 0x4a40a183ff074a 0x2c06f86bf054a 0x4fe31580bd0d72)) (q (w 0x4fc1e3884901d5 0x154c3c340eb8016 0x40c21584a50b4a 0x5fc18f831d08e2) (w 0x13fc1a9410385a2 0x17bc027813906a2 0x4fe04886bf075a 0x19a40a1c2990bdd))) (q (q (w 0x4fc3608103054b 0x24435c80eb0992 0xf243ba413f8d26 0x20a43e4800f054f) (w 0x40c33443c7827a 0x4fc22184490d82 0x1afc36483c70d4e 0x1a4c04886b901d6)) (q (w 0x7c641481f0827f 0x20dc26081170886 0x1b241fa84bb09a6 0x1ae4075813f0d9a) (w 0x24636286930122 0x147a075c7e109cd 0x134c4174117844e 0xf1e0078846827f))))) (q (q (q (q (w 0xf1a1e5c461102d 0x1542e143c78d7e 0x170e1ea83cc8857 0x1926144814709b5) (w 0x1afe1f983ef078d 0xfda382c84d07fd 0xd5c203875f8272 0x1c14148877106b2)) (q (w 0x4041fb4775909a 0x101c0a381390d4e 0x1c1442687750cfe 0x1b142f7835906ae) (w 0xb4412c41018d26 0x21043534259844e 0x50e0a186690206 0x1c1636286930992))) (q (q (w 0x130438284bb0d99 0x1dcc31547058d8a 0x1a4c353829b0f56 0x16942a988410cfe) (w 0x16ec0c7817f1006 0x1b14382842d0ee2 0x1b343b882a50d26 0x50c36242a58d8a)) (q (w 0x10120a1c693054a 0x161c315813d0d7e 0x40e18e81030d4e 0x19a42c3c7170d71) (w 0x108c2d081430206 0xc7c18e82a508e2 0x10b408086c50d26 0xb7407641038e0a)))) (q (q (q (w 0xfbc076c6cd0c56 0x50e1f1831d07da 0xf1c1f983f101d9 0x3b61f1831d0286) (w 0x3b607685bb0cfd 0x1a9c30782af0b65 0x1b142f782970282 0x1a4c33f8227079e)) (q (w 0x3b41ff84050b76 0x3b634986c50202 0x1b04076873d0d71 0x1ae2076c6c50206) (w 0xf54080c3c70736 0x17bc0a283b28207 0x75424c83b5087a 0xd7c26a84e309be))) (q (q (w 0x130408184030202 0xa9636286c901da 0x40c04883cd0201 0x1b2415284ab095e) (w 0x5fc12e409181da 0xb741e1858b0aa6 0xfbc366862b017a 0xf8c1c583c707da)) (q (w 0x3b4349831d0122 0xa3c0a1867e8203 0x2441c583c70b0e 0x1b1434981010cd2) (w 0xe9435c409181da 0x125a048c0ed0122 0x1dac21340ed8402 0x40e02c80208203)))))) (q (q (q (q (q (w 0x1d2a0a1c28b0985 0x13c06a42a5858a 0xece1d68352863f 0xf1e064804f01b5) (w 0x15c21e6c4710fd1 0x1b140488497850a 0x8c01680d88987 0x5bc056824e8047)) (q (w 0x16ce02c80da8b0f 0x204a081c10301b1 0x9d412645bb87e2 0x11541bb83368c1f) (w 0x8cc125462b8696 0x81c3a1466982de 0xe4401d83228cff 0xcda01dc34b06a6))) (q (q (w 0xbc0ba4693805a 0x107420d81cf0d4f 0x1d2c26f84b30d7f 0x1e5c27246c188c2) (w 0x4c2ba44e58376 0x15d62fc8009001e 0x1b261cd83a5001d 0x6ea1bec2ed06f9)) (q (w 0x138c26f81d50542 0x1bac004856c83ab 0x9e613c85708adb 0x1af2366c4710849) (w 0x195a35ec2750166 0x110c32946eb84f2 0x53421284710c96 0x192a382c42d02a2)))) (q (q (q (w 0x1e1c32247438886 0x154c3a187f1057a 0x132432f87050b4a 0x19440a7814d0ee2) (w 0x194632b86eb0c82 0x178c32882910cad 0x1bae0b887a28ca3 0x109209bc1370625)) (q (w 0x53436644258ff6 0xacc33446cd82a2 0x194432d4287850e 0x12ec366865e8567) (w 0x1b363cd86448ca3 0x75e1bf81d70769 0xb2c0fa82a90621 0x145412b87d3047a))) (q (q (w 0x52c0a785530a76 0x1e6a12bc2b30c7a 0x134c28f865f0aaa 0x5440a7814d0996) (w 0x138a0a8c2b30c7a 0xaa4302831187be 0xdfe120823d014e 0x16942a982570d99)) (q (w 0x194c32f86390ca2 0x1cf43b88717085a 0x18f40a684c50992 0x53c1bf42578566) (w 0x52e159863d0296 0xb2c31084bb0f7d 0x1e6c3ca87ab0cbe 0x5440a585470e06))))) (q (q (q (q (w 0x190412b82970c8a 0x5342f1864b092e 0x196c32b82b30c7a 0x4de14981368297) (w 0x101a0a6c05901a9 0x7341da414f8716 0x73614b84c482a3 0x128212bc02f0669)) (q (w 0x3aa159c4630756 0xec420240eb87b6 0x130c2f74335828a 0x1f608e807c86ff) (w 0x161a08ec3750d25 0x27c285438b851a 0x130e21987b48757 0x16d2285c42f1019))) (q (q (w 0x134c3c64587825a 0x176052805c8b6b 0x1f0a11ac2350715 0x10dc360438b8862) (w 0xd3c016836e8bc7 0x17be2048798805b 0x2062152c3df0549 0x75c08646058026)) (q (w 0xdc2a841d789ce 0x8f40ee829f0116 0x1e5412d81930482 0x89c2a9853b0a2a) (w 0x8f20eec14b02fe 0x14540ee8193037e 0x6fe0bf82270a76 0x77c0f085090325)))) (q (q (q (w 0x7761c5817f0862 0x6c01b808b0001 0x1c0c120841304b6 0x14d4299875b0b26) (w 0x102412a8091044e 0x52c0bf843102c6 0x6fc00c82408037 0x95404882270a2a)) (q (w 0xda4246845e8033 0x642cc84130822 0x169c00d81950326 0x5fc21885410356) (w 0x58c11381dd0812 0x6e0a5838b089a 0x147201bc4d10951 0x70400d803706d2))) (q (q (w 0x16642098411091a 0xe0c12a80910032 0x6540c9838b089a 0x66204817f0862) (w 0x3c201bc17f04b5 0x42c08680050266 0x1d52013c02702ee 0x101a045c4d507b2)) (q (w 0xdd412b410b875e 0x1184388841b083a 0x6fe25f82f48357 0x6940d481e30425) (w 0x18ba0e0c16f0cd2 0x1b7c20541dd87d6 0x134c25f84b883bf 0x119416184e683c3))))))) (q (q (q (q (q (q (w 0x95e1b983b48427 0x2e00580030169 0x183a0a7c14f0805 0x2074182429f8462) (w 0x13ca17ac2d1044e 0x117429343758e8e 0x52c209841106d2 0xb7405e825c86d3)) (q (w 0x13341f284ec8707 0x191c23484de87cb 0x1c60a580708817 0x16f2226c14b0f79) (w 0x52c3ac445f8296 0x12360a5850288cb 0x141a268c14b0a19 0x52c00044ed8296))) (q (q (w 0x140e0a585408003 0x150a283c14b0d85 0x52c29f45098296 0x14760a585268a1b) (w 0x1b1a0a5c14b03ed 0x140a055c0ab015e 0x5e40d141f78002 0x11c421784248a4f)) (q (w 0x123428c453f8812 0x146625d878e891b 0x150623183a70935 0x13122a1c4d106a9) (w 0x15462fe84bb0516 0x9022d3c4610941 0x1cc42f5822702c6 0x16f62fe85ed04fe)))) (q (q (q (w 0xb22307c28905fd 0x145a310c1ad0366 0x61c11b451784ea 0x5ca0c3c2690caa) (w 0x212a0b9c0b304ee 0x115c3ed4237855e 0xc36186826988a2 0x18e6228845709c1)) (q (w 0x23e06d808f01b9 0x9a231ec17f0f29 0x1ac25c4269861e 0x12e621e84c880d7) (w 0x1bc431c830f0daa 0x13e2187c6df0dde 0x114c18686ef0976 0x70c00d430d88ae))) (q (q (w 0x89c31e823d05b2 0x14cc3b587030eb6 0x58c29a85930822 0x9b200dc4310812) (w 0x10420c6c26b031a 0xaec31c41c38f5e 0x1bba136c1b50de2 0x6c0c942bb8ae2)) (q (w 0xaec34e817f05b3 0x7d4136868702c6 0x1bcc338830f0862 0x1b52134c269061a) (w 0x1bbc04c826d8892 0xd8c1b0857504d2 0x1a9c20d426986b6 0xec424d42bb883a))))) (q (q (q (q (w 0x87410f845108a6 0x1c4a186c1b50362 0xc12187c059018e 0xf7c164435b8e3e) (w 0xd8e14c84c886c3 0xb621d8c6ef0bf2 0xb66218817f02c6 0xc3613483b10619)) (q (w 0x1f2a024c48d0091 0x1bbc136821f0912 0xc3413481b50362 0x16242cd87ec836b) (w 0xc3614b85f884d3 0x6e40d8829106c1 0x114426f86390bf2 0x6c6378830d08ae))) (q (q (w 0x1c5c36a41b98992 0x151c381863d0ce2 0xc5416580a7047e 0xaa430b81b5028e) (w 0x12f434e82270582 0x18e415e8687098a 0x6e20dac6f10bf2 0x6e2136c67104da)) (q (w 0x116c28e430d8f96 0xaa4182431588ba 0x169437887530ace 0xb4416c84c30d0e) (w 0x80424484bd0d3a 0x9b40da86af061a 0x131436f87710de6 0x9b421e86d484db)))) (q (q (q (w 0x1dc437941b98372 0x1abc18681b90a02 0x8fa0d8c1b1036a 0x6c437741b58552) (w 0x52e000814a8363 0x5960b2832d0825 0x140a0dcc3af0801 0x213a136c2d5059a)) (q (w 0x57c28142d587be 0x6fe1fa81be861b 0x169a07cc0f90609 0x5fc24243618872) (w 0x177c42885fe8763 0x1782228c5e90c02 0xd520dfc5eb037e 0x15d2229c4d10676))) (q (q (w 0x9dc3b0445787da 0x9dc3b644898162 0x159e15e8316891b 0x147619d817b0a39) (w 0x15462f485510c01 0x136a2c4c1b10fcd 0x17ac14481470432 0x1432139c273057a)) (q (w 0x51c2b341f983f2 0x133c043459b8512 0x169e0b18018810f 0x1a422fcc1410e89) (w 0x7e230bc60b0582 0xf7c30941f983fa 0x18e61ef861083fb 0x652320c3df0c15)))))) (q (q (q (q (q (w 0x14340fc81db0092 0x11940c9837f09da 0xfbc2b441db86fe 0x191626e84208a1b) (w 0x15a207ac0f50605 0xf7c2fc464b89aa 0x19461ef87148bf3 0x194e0ae82b10489)) (q (w 0x10a20edc22903b5 0x10a232ac17f0ed6 0x9f43eb465782fe 0x38405c851a8cb7) (w 0x197e1c8849a8a37 0x13fa0ddc1b10375 0x6c417144ff8362 0x19c60d8879685c7))) (q (q (w 0xbb2241c1b10905 0x6c43fc42ed8362 0x1a4e0d887fc8d0f 0xbba34ec1b10f25) (w 0x6c43fa42ef8362 0x9c60d882708d5f 0x1ce2004c1b10011 0x6c43ab46c18362)) (q (w 0x3e0d8800e8d87 0x18fa009c1b10025 0x6c4028463f8362 0x83e0d8820e80a3) (w 0x85a173c1b105cd 0x6c40a442178362 0x7560d881d48293 0x19fa1bec1b106f9)))) (q (q (q (w 0x6c4364467f8362 0x13960d884e48d93 0x18120e0c1b10381 0x6c40c346058362) (w 0x64440781f8830f 0x1261bf84ed0092 0x15ca00ac0090029 0x86436041918cb6)) (q (w 0x18020fcc2bd0363 0xe941da41bf837e 0x1c9c1ff84df075a 0x4c2b9421989a6) (w 0x196e36485738012 0x24366c0130a89 0x1b561d2839b0d92 0x232186c0010619))) (q (q (w 0x111c1d9408d81c2 0x4741ff46df80b2 0x1bbe22383ad0766 0x56009800f0029) (w 0x54e0ab8153049d 0x642378c5530e0d 0x55c003800d02aa 0x16b424940078022)) (q (w 0x2400983268023 0xa1c26b87fe82ab 0x81c243867f0d86 0x55e15e85670436) (w 0xc5c18982e10cfd 0x1a4c33f85768323 0x10420c8c191056a 0x1abc14f421b8812))))) (q (q (q (q (w 0x12c4119866a850f 0xed441082ee853f 0x12c414f816b06f6 0x934129872109c6) (w 0xbbe14384d3107e 0xc9e004800f0d99 0x19821bdc1410f59 0x76434e449380b2)) (q (w 0x116422e87210a06 0x177c05385e88acf 0x12360c5848c8aef 0x2022d6c05901b1) (w 0x43408c86710412 0x752031c063020e 0x12fc26984fb05e6 0x46606487508103))) (q (q (w 0x85610582150375 0x17fa003c007042d 0x5bc28b41bf837e 0x16437785ac842f) (w 0x145e0fa830285e7 0xd522a8c5510bd9 0xd419e811101ca 0xe3c1c884f68223)) (q (w 0xbb40c3433d8646 0x13de0f3869c830f 0xe9c2a084e10942 0x11f424e43a788c6) (w 0xdc415b869d042a 0x134c23184df09c2 0xbbe1fc82ee842b 0xd341b8c0410645)))) (q (q (q (w 0x127a231c3f107f6 0x95a366c3ad088e 0x1641a7834d0882 0x236115808c84af) (w 0xe6c1fd83430f1d 0x3c0aa46ef869a 0x15ca379c7c902ab 0xb840dd4573801e)) (q (w 0xaf43e7874c8e0b 0xc5c10882e28e23 0x19fc3434137826e 0x4de09b82bf056a) (w 0x68a15ac2e50e09 0x68a172c189009a 0x1c4a33fc69d03ca 0xfcc00a468780b2))) (q (q (w 0x4e409b470587de 0x1c7e0e981ba826f 0x15d20a6c1410299 0x2c41bd473987de) (w 0x35e06380d686f7 0x9ac0d181c905d9 0x1aec061426b897e 0x30c13842ed8462)) (q (w 0x19fe124867e8d77 0xf4c19580610a49 0x30c24686c687a7 0x1d4a246c0b3015a) (w 0x162410b83f905e6 0x62c17e826f0cfe 0x16b405686c70232 0x1bec35e80c30b66))))))))) (q (q (q (q (q (q (q (q (w 0x16432c823109d2 0x16b208cc301061e 0x8c4246421785da 0x46437e821705db) (w 0x36c30780c28233 0x16408c86b3028e 0x17ca08cc5fd0db2 0x12f42638449092e)) (q (w 0x1c6c2f441198232 0x4660c78119042f 0x46414182750d15 0x30406286c68233) (w 0x111c10581a88183 0x4e417f80c08417 0x1b6434386d90bfa 0x118421d841c85e7))) (q (q (w 0xc3e3d181ba85fb 0x16424984470085 0x1fcc3d386fc8087 0x8140d181e503ce) (w 0x82c2ec803f0dea 0x1a740a284b10196 0x16b43d6824f0552 0x4b402c865904a6)) (q (w 0x1236319837b0c36 0x6240d181f50fd5 0x131e32c82a90d3a 0x149620485c11065) (w 0x149412584590f75 0xf0a292c3eb098e 0x103c19c859106f2 0xf8c1bb845904ae)))) (q (q (q (w 0x1c9c10c864709be 0xedc29286fd09a6 0x186c096840d079e 0x10c37a863306f6) (w 0x2b405986c70812 0x17f402c82f3091a 0xe142a142578db2 0x13341e1832b065a)) (q (w 0x161428d81150776 0x894298857b0a3e 0x172c2e285c70b92 0xfac26388330496) (w 0x8962048031025a 0x148c08a80750899 0x15841f183d30a56 0xc2427e85d90abe))) (q (q (w 0x19fc0fa81e70412 0x1a740ec81890346 0x27409686590552 0xf6c31f829e865b) (w 0x1bf419687150496 0x1bd412b809d044a 0x2b405986c70086 0x24418082cf091a)) (q (w 0x1b641bd861b00b2 0x17f41798633017a 0x55a112c6fb0d42 0xd641fb4157828e) (w 0xeb41ff8337071e 0xf0a12bc6df0926 0xf6c19b432d8672 0x207a12bc6df04ae))))) (q (q (q (q (w 0x7cc11c838d06ae 0x10401e836f0336 0x8cc06581bb007e 0x8143f582a9049a) (w 0x16b43d681450bb2 0x186c09680590cb2 0x13a40b6816b06f6 0xfe37a863307d6)) (q (w 0xebc2d9803d0109 0x7d410285d9028a 0x2b436383cd00b2 0xbec12b86f5007e) (w 0x1a8416784e907d6 0x19640ab86b3025a 0x1034319837b0c36 0x85419b403d82da))) (q (q (w 0xee4226403f8dbe 0x1024106841308b6 0xf8c1f48219079e 0x32e0ec840d0db2) (w 0x394071840906d1 0x32c08a811300ea 0x158429585230b26 0x8140ec83090abe)) (q (w 0xbbc2ec82a90d3a 0x1acc09687ad028a 0x18cc1bd861b02ae 0xfc37a84d305e6) (w 0x19642fe86d9081a 0x1c841ed83b48197 0x32c124819b8e2a 0x5b401e86fd007e)))) (q (q (q (w 0x1034112815b02d6 0xb3c05e86d90122 0x196437d81570d66 0x17f417986330d42) (w 0x7043d18222807b 0x1b1c34e80430fbe 0x6940d480b303c6 0x5bc11a8441091a)) (q (w 0x55c359803d0dc6 0x1b6417980590df6 0xf632c81190bfa 0x1a7433487df061d) (w 0x10e0d281a903c6 0x32e0b780590882 0xd4a0d4c4450991 0xdbc1ab8389066e))) (q (q (w 0x101c3af83fe8383 0x137c1ab835906e6 0x1d9c02141e38c8e 0x1c5c36d404382de) (w 0x18b409c812483e7 0x4c43f587f307c6 0x19fc0fa82090baa 0x1a7403c818905ca)) (q (w 0x3bc006804d001e 0x93c05680b30a72 0x1aac15b82a90c22 0x8143f9400d857a) (w 0x4e42ea862d00f3 0x92406e8129028a 0x1aac168800d033e 0xaa415e83d507b6)))))) (q (q (q (q (q (w 0x10fc3bb875303c6 0x132436b84ab0962 0x1a5c36e81a9098a 0x7cc38b800d8ee2) (w 0x13ba077c03d0232 0x1c5c2f941199056 0x85c01e80ef024b 0x15f42fe403d831e)) (q (w 0xf4147818f01df 0x63c2be85e88313 0xe7a01ec189007a 0xbb4143418987be) (w 0x16ca0cfc2750cb2 0x9d40a3860f0186 0x32c12b876e8413 0x1acc37d86bd033e))) (q (q (w 0x1b6413a82f30412 0x82635086590bfa 0xa3c26284bd0e55 0x82601e818f0412) (w 0x56210ac0ad0d8d 0x10c17e8053009a 0x10e0b782350876 0x95a0acc7ef0045)) (q (w 0x10c1798159007e 0x9542fe86d90dbe 0xffa021c6fb0cb2 0x134c26f864706e6) (w 0x92c0b583b482df 0xedc226416b8e42 0x4542078075042f 0x160c29885290b26)))) (q (q (q (w 0x2741e184090b16 0xd342d685d90672 0xf8c23181d9028a 0xd9c1d287c906ee) (w 0x5bc154869d08b2 0x24438a84df0c8e 0x16426987770c36 0x32c37182f30c66)) (q (w 0x5be2fe86590db2 0x13441aa806106d9 0x109c247848b030a 0x16442ca876b05d2) (w 0x102412a80910826 0x13443b5882480c3 0xcac22683550a42 0x95404880610772))) (q (q (w 0x211418c40618812 0x1841f380e50786 0xce41a0835d0112 0x68c1cb815b02da) (w 0x13f432781e903de 0x1a7402e81d90902 0x16418082a90586 0x2f432c80cb0dc6)) (q (w 0x186c1798633025a 0x17641c084d30eee 0x1b641cd8405028a 0x1bd428086fd07e2) (w 0xfc414f816b0bfa 0xf3c1ea83db0b7e 0x2f4167812d02de 0x1b6417980cb0c66))))) (q (q (q (q (w 0x134c3bb861b0bfa 0x10c37a85010dfa 0x1bec32c82550602 0x1acc0ab85fc8087) (w 0x82401e86fb0086 0x10e0c780ef0cb2 0x6a202ec28f0991 0x1b5a030c043051e)) (q (w 0x10c14780610e2e 0x1b7201ec03d0a02 0xa3c02e84490ee2 0x1863b8860080bb) (w 0xf6021803d00b9 0x561ea83db0029 0x1384189846905c5 0xd4c1c4832280bb))) (q (q (w 0xa642ff4091869e 0x39e07386c681df 0x30c06483330121 0x186a048c0590882) (w 0x32604e80a7029a 0x18da0a6c4ad083d 0x13fc36f416b8d9e 0x16fa0b7c3ad0926)) (q (w 0xfd41cf41e987da 0x7c61fa81f083df 0x8262fa87190da1 0x826104843f0991) (w 0x14e210cc33f08a5 0x14c02680010112 0x60c0c281a30a06 0x202c2ec404d82f2)))) (q (q (q (w 0x142029c1f5040a 0x17641d4806307b2 0x19640fa820500a6 0xaa43d4800880a3) (w 0x100417a839b074a 0x2dc06083df00a2 0x27405380c90c36 0x16fa028c13900b2)) (q (w 0x16fa029c3d507b6 0x1f24201882907aa 0x1f2436c40638db2 0x20a41f785be8307) (w 0xfb423585be830b 0xf7c040870907e2 0x20632c8281030e 0x18e2fe813900c5))) (q (q (w 0x68e16b85011065 0x612111c2050fd5 0x4e436c80630306 0x81c36140638bfa) (w 0x3da0c2c77f0582 0x6a436b40f781f6 0x103425581e2844b 0x1c6410484c50c72)) (q (w 0xacc19b42338532 0xd2c0ce81a105fa 0x6761d6866108aa 0x68634b87190bd5) (w 0x6860d082830ae1 0x20a211ac0a70c3d 0x1dac00c42398252 0x6c12085470493))))))) (q (q (q (q (q (q (w 0x122126c22702c6 0x6c0ca80191036 0x5fc113816305b2 0x12616083108037) (w 0x12f430586170621 0x10f434c41958956 0x14ec12442758d2e 0x58c20885990b22)) (q (w 0x1de2124c2270812 0xa1e26984f90726 0x138421e84430e9d 0x174c3a084b50286) (w 0xa2c15e871104a6 0x7320a1c5e90be6 0xf5432d42538976 0xace20184051052))) (q (q (w 0x55215bc24d0d2d 0x9fc26242e387aa 0x107415f86a685cb 0xbb623087d90836) (w 0x2042177c3ef0ae5 0x100a17ac28b057a 0x1f243828829002a 0x15ca09ec13d05f7)) (q (w 0x134c27185b5078a 0xc3e329845e85fb 0xde2a38703006d 0x170a1a0c43d0981) (w 0x6c21a5c3ef054e 0xa2c0a381570f72 0xbb42fd4157857a 0xa5c39885f50866)))) (q (q (q (w 0x12ac216828b052a 0xaf435341b1895a 0x1f6420d841d057e 0x12ac2fa85fb08c2) (w 0x6a435842bf895a 0x10c421786670e62 0xccc0e7817485db 0x11843ec841b083a)) (q (w 0xa4421986b10d56 0x12ac21687310532 0xbb435685ed095a 0x6161ef818482eb) (w 0xcc4302839d0941 0x107420d84d5041e 0x11843ec83cb0966 0x14142d08018839f))) (q (q (w 0x6611381630ab2 0x73a107c0630c65 0x1141a641cf8872 0xcc621786f485db) (w 0x14e21a9c3ad06c1 0xd560098009001e 0xd5e1ea83db1011 0x9021acc3390c55)) (q (w 0xd9e2e483618f4a 0x18f2124c4310491 0xdee168836d8032 0xdec34b43858bd6) (w 0x17e430543898da2 0xe76394863c872f 0x19c4163847d06f9 0x86e218821a873f))))) (q (q (q (q (w 0xea62a684590b2e 0x1e0418387630f49 0x20a400a430785a2 0x1f621dbc1390e8a) (w 0x118425584ad0d7e 0x16ec02943d9886e 0xfa609f84bf07cf 0x71e15d81c70839)) (q (w 0xa840c683350539 0x7241c982c9043a 0x20bc3ec81d107be 0x71c25684b3096e) (w 0xeb424d81e707d2 0x1b6421c846106a6 0x20a43e482e2831b 0x17941cf8576838f))) (q (q (w 0x53c32541c98c02 0x17ec24b869e83a3 0x1e9a14ec37b043b 0x1f240e842bb8686) (w 0x1b74300814103c6 0x16ac10641d187be 0x132c11481188593 0x117426f846504da)) (q (w 0x4164844b08b2 0x102423882690302 0xa7410084350a02 0x55208cc37f02c6) (w 0x6243e4814f07de 0x7c2114c3df0266 0xfcc1ff41f18272 0x31c06d426d8736)))) (q (q (q (w 0x8ac0ed42e3850a 0x76e29985470482 0x8ae23383e109bd 0x12ac25e864109c5) (w 0x12e425e829a8687 0x4e415943938682 0x1a5431342b38c4e 0x15cc1cc83ef06ea)) (q (w 0x8ac201814f080e 0x10cc23883df0282 0x140410084e90c16 0x18f42ab883286eb) (w 0xace3e482b2873f 0xb2c16787bf0c49 0xfc43b9866a87c3 0x1c540d780150736))) (q (q (w 0x66e25d83410336 0x191a0d7c2cb0c79 0x504203437386e6 0x4c192806a87d3) (w 0x53c335841507da 0x125c0a0882303de 0xae41ef84df0976 0x1ae269822b0622)) (q (w 0x115a0f7c2870575 0x8ae25d8837050e 0x101c20283db0e09 0x1d2407642b98272) (w 0xae433d83990cae 0x7a420140ed892e 0x17641ef810a8577 0x4a4096812f0c36)))))) (q (q (q (q (q (w 0x2bc3d0410b8db2 0xc961ad8244815f 0x60c271814f1029 0x10062fe814107be) (w 0x7a627d828703d1 0x137c310846703aa 0x75626986590e2a 0x8fa078c3c901e1)) (q (w 0x1584385875b0f4a 0x8fa208c3050abe 0xd6e11382d106b6 0x17ba0b9c23102e5) (w 0x5140dc44158862 0x1e12a80068373 0x32a046c09f0119 0xa4c09b409f851a))) (q (q (w 0x4de13d81908197 0xa7a0c8c31b065d 0xa34179427b8462 0xbce2258314853f) (w 0x6aa10cc31d0431 0x10c413441ab886e 0x616149818484d3 0x1472149c42f0591)) (q (w 0x4ac28342c9863a 0xc6e2278368862b 0x13218ec6610ddd 0x10cc076404d8da6) (w 0x1e13e800681db 0x1320cec4470339 0x2c43a0404d8d72 0x12b40d5432f858a)))) (q (q (q (w 0x119c28641ab906a 0xda626f814f0806 0x1f6220dc5a10cad 0x4221bc4610afe) (w 0x4620e856508b2 0x132220ec2cd05e5 0xf541ff443b8522 0x4e4414444587de)) (q (w 0x172c253855c8897 0x10962388833084a 0xaa412380110609 0x4c40ff87888023) (w 0x12c38985d5008a 0x93c0568539018a 0x91e09c87c502ee 0x10ea227c4970cc9))) (q (q (w 0x71c0f1443b8886 0x12e426284ab0272 0x71e21d829109d2 0x114e15481fd0e29) (w 0xa0e14c82830bd5 0xaa426f83a90489 0x134c0b1865107be 0x8ac31085b48753)) (q (w 0x4b439d82cb03de 0x8041d485df055e 0x954221821d037e 0xa6c0b184bb1046) (w 0x17a42f386010be6 0x151a0dfc30100c2 0x96c12083c10202 0x58c0bf82270032))))) (q (q (q (q (w 0x1a94080c4090862 0x8ae41186790d1e 0xa1c0f7862105f9 0x4b439d82cb106e) (w 0x182c1008627055e 0x58c1d4869f03e2 0x19ec22184bb09a6 0xc0433286970d4a)) (q (w 0xabc2a44255892e 0x744113817f0c3e 0x103433c868f0df2 0x18c4167836c85fb) (w 0xabc30144558ce6 0xea40bf863b0a92 0x181a1d4c2270032 0x1b3c15482af0ca2))) (q (q (w 0xea622a83a90c46 0x1f2430483df0c8d 0x157c1818129025a 0x80415484850e06) (w 0x1a240cd862502fe 0x7c41d4866307c2 0x110c17e84bb09a6 0x95424b840d0602)) (q (w 0xf541ed835485fb 0xfd428c8403071a 0x18ec31681390ee6 0x89c12085470e06) (w 0x19b434186dd02c6 0x125c115825505fa 0x1cbc41141bf837e 0xaa40b5422b8c02)))) (q (q (q (w 0xf7c0a0831106d2 0x15a20b5c4970d4a 0xda441487c907aa 0x187c2c386370272) (w 0xf6437c820102d6 0x1a3c36e86a50dce 0x130441184ab0cf2 0x10f4373416b892e)) (q (w 0x161c22942558dba 0x1a14100862f0d9e 0x10f437081f10cde 0x1efa17ec4d30886) (w 0x151c3168703035e 0x184415782370d9e 0x1a0c368822700d6 0x12ec26982fd0cda))) (q (q (w 0x125c0b5827504aa 0x5ae18081bf0456 0x1c2c2c9816503b5 0x6be20481630b8a) (w 0x1da20dfc3eb0345 0x12ac0a684e30652 0x1f2439c414d8982 0xf7c0998189029e)) (q (w 0x1dac164850a8267 0xc3c1928547059a 0x178409985df055e 0x11740d781bf07ca) (w 0xa4c0c0817b08b6 0x1404238820104d2 0x12f426084430bf6 0x17dc0b183850862)))))))) (q (q (q (q (q (q (q (w 0xdfc2f485e70be6 0x116401d849a8313 0x165c20a821b0652 0xeb415782450a9a) (w 0x107201dc163072e 0xe040d7832507ca 0x6040bd845d055e 0x9a4149860b0ae6)) (q (w 0x8041ef83d507b6 0x8740f1850108e2 0x1a6c0b184310076 0x1034274837f0cca) (w 0xee26084ab092e 0x11140bdc8290de5 0xabc36786230272 0x76e2fc83ad0e7e))) (q (q (w 0x1b3c3ce82390c45 0x140439f8155055e 0x19cc1ef83d507b6 0x89c1bd81db03c6) (w 0x1034274803b05a2 0xee26084ab0992 0x168424d8359084d 0x121412f855908de)) (q (w 0xeb431280bd07d6 0x18920aac2d1076e 0x10941cd83eb0572 0x78c34480150a02) (w 0xb440bf840902aa 0xec33187850862 0x13a426084c90956 0x560b58189081a)))) (q (q (q (w 0x20a43e482ef0565 0x6fc313803b8272 0x9a422e8181035e 0x140423882010526) (w 0x58c1bd829d0d36 0xf540f14181892e 0x4e40bd421b89aa 0x1c1c2ab81be82f7)) (q (w 0xb440bd862304d3 0x125c0c086650ce6 0x606274840d0436 0x10942d283bf03f5) (w 0x5fc1c5850103f7 0x19ec340868905a2 0x10b422181810cc6 0x5ac0c48497002a))) (q (q (w 0x19b41c48682802b 0x10340c48497002a 0xe4c2fa401582d6 0xe7411f41818be6) (w 0x1a6415782d1044e 0x125c2fc83d90c26 0x7f4157835a8313 0x1b840f185010402)) (q (w 0xd0a0fec4e90d32 0xea149c2a9055e 0xfac208403b821e 0xa4c01d86270d2a) (w 0x13a410e85010402 0xaa40a6410f892e 0x15ec120823f02b6 0x18f42aa814d8eb6))))) (q (q (q (q (w 0x7f408782d1044e 0x130425584970312 0x181a087c3010302 0x62615482af0622) (w 0x188c094834b02f5 0x14040c486cf0f3a 0x76c33982d1044e 0x60424b810f0cca)) (q (w 0x12ac2648301002a 0x43e0b584c1095e 0xfac1de80ed0c49 0x1a242808433084a) (w 0xb440bf83d90d02 0x43c331867b0d0a 0x540c084970982 0x106a076c16b0602))) (q (q (w 0xe7c2ac810f877a 0x1b8431e850108e2 0x10f4168866f0d0a 0x3b421682750886) (w 0xc0400a8181092e 0x13541aa40ed82d6 0x5040a7831101d6 0x8fc30886390552)) (q (w 0x18f42aa875b046e 0x1a0c34b822705a2 0x60424b80ed0cda 0x56180816b002a) (w 0x89c3b585050b4d 0x16f42f585470a9a 0x1842f385ed04fe 0x94c35240618aa2)))) (q (q (q (w 0x94c33c40eb8d22 0x94c34740ed8cce 0x3ac07681010cfa 0x18600a8061092e) (w 0x3ae41180990d6d 0x10f425d81cd0d59 0x18411580eb04aa 0x94c36e4061802a)) (q (w 0x5403086ab0be6 0x3b625e82e480c3 0x167412d83c10cad 0x534080c17f0aaa) (w 0x6c415f814d88e2 0x17d439784b90682 0x3b42f58227049a 0x17a42f385f30bda))) (q (q (w 0xc5a0b5c061002a 0x173a0a8c4e102a2 0xcac1a6844d00ae 0x165c28984150652) (w 0x9140ec854d0a9e 0xe3c0a882a90d26 0x15cc1c0839b080a 0x654323821b079e)) (q (w 0x189c3e484430956 0x51c04c81cd052e 0x190c34d803b02c6 0x103424b86650d22) (w 0x65612687248313 0x54438382a90f21 0x1cb43e484ab05ba 0x1cc40bd8147039a)))))) (q (q (q (q (q (w 0x110c10d824d0cce 0xdfc0c48227032a 0x10340b5806109d2 0x1a0412f417b802a) (w 0x110c05e83eb05ba 0x1894204843102fe 0x4f4331867b0132 0x125c030817b0cfa)) (q (w 0x1a0a09ec01502d6 0x18409e866d056e 0x26209ec16b092e 0x1ac20bdc69104ea) (w 0x19f41ec8227029a 0x26439281750d5a 0x125c0bd84c10992 0x5443ad81b4829b))) (q (q (w 0x11c43e484ab0202 0x51c0e68297044e 0x1ab433786850dc2 0x5342168443087a) (w 0x1eda0a6c49702f6 0xfac2a9825f0b96 0xb2c316863d017a 0x8fc154831300ba)) (q (w 0x5fc23881010eb6 0xf6421684ab0dae 0x2640e68297044e 0x193434186d1028e) (w 0x5ec0a6866d0d56 0x1840b58497027a 0x1143ea4015802a 0x14ec2bd81970776)))) (q (q (q (w 0xe441c585a50b3a 0xfc41cd851908de 0x16d41e783d50aea 0x176218817f0e2a) (w 0x186242812d0b1d 0x1a7417b85e1059e 0x17ec100805d0552 0x180422888230886)) (q (w 0x17ac0bf85e50476 0xca41d9405d84f2 0x7d40cb83bb008a 0x167424f853b0af6) (w 0x15d421383910b4a 0x18ac1e783d50672 0x102420684e109c6 0x109a04cc3ad0862))) (q (q (w 0x167412e81018782 0x137424d413d8aaa 0x11142ba826d08fe 0x145c24f414d875a) (w 0x97c381846f0abe 0x2f41f58485025a 0xaa434e814d0bc2 0x17941d683a70132)) (q (w 0xb44218840902fe 0x14040fd84c28133 0x5ae168843102fe 0x12ac3bb80990bbd) (w 0x5ac2fd84430982 0x9e42f585f300ba 0x97440d865680bb 0x11c421283bf077a))))) (q (q (q (q (w 0x10dc2fd85010866 0x12e41a084ab095a 0x8ac2fa872f05a2 0x9e42f5817f00ba) (w 0x12e43a9405d8be6 0xa2c15e84c50e7a 0x179c2f9805d0bda 0x804178405d802a)) (q (w 0xec305821d0c4e 0x18204cc4970d4a 0x80422586370d2a 0x1c8c30f856902fe) (w 0x39410c842680c3 0x156407e85a101c2 0x18c4195825d025a 0x112c1dd81650fca))) (q (q (w 0x1864291857b0b26 0x5ac09e86e90ada 0x5ee0bf82d10812 0x140422581dd0849) (w 0x5fc0bd86e103be 0x125c04c806105a2 0xf3c10d84c9085a 0x12ac3b881e307b6)) (q (w 0x1c02030c4b9098a 0x188c28081bf0ec6 0x71c22786730c0e 0x1d4c15480610cf2) (w 0xcbc3b8843b0972 0x52a030c291098a 0xc0c116822f067e 0x16842af84a9084e)))) (q (q (q (w 0x1564381855309d6 0x4b4242825f060e 0x18b40b280bd07d6 0xb0c09e82470b26) (w 0x1b4440884090552 0x184436984b106fe 0x19b40bf82d1065e 0xef432a855e8133)) (q (w 0x80421283050297 0x1b5c15484710a02 0x5fc04c81ab0f72 0x19b436e869705a2) (w 0x131424b877100c2 0x18614884c9085a 0x112c0bf87c10c51 0xd5c33386b70d22))) (q (q (w 0x10ec25c81e305ea 0x12ac26484970ee2 0x55a04cc291098a 0x18404c86ab0c9a) (w 0xc0a00ac01500ba 0x1b3441c81f50252 0x1d6c1c8838f0ac2 0xf6c15782370aea)) (q (w 0xc4427185df07aa 0x17638b8283044e 0x126c2ba84dd04d9 0x1114310846d0a82) (w 0xaa436785e10266 0xa541d6819d00ba 0xb4426084ad0956 0xa0c22488230c02))))))) (q (q (q (q (q (q (w 0x8e42f0405d8e2e 0xabc2ba86cf0f3a 0x138c2ef83d507b6 0x13ca030c2270622) (w 0x1c0c3858259077e 0x184154823f0a8e 0x1742fd84710a02 0x89c30084ab05a2)) (q (w 0x1cc414188230982 0x17a42f987170892 0x9a202ec015031e 0xe8c2ea406185a2) (w 0x4e41f98205080a 0x184157862d06b6 0xcac10c40998a02 0xeec26683c302d2))) (q (q (w 0x15ec08b85850486 0x17142e38515011a 0x2f420482270b96 0x59c026408d87d6) (w 0x90a026c15b02d2 0xbcc026820d10aa 0x23427a84cd099e 0xb740ec820704be)) (q (w 0xaa434980bd07d6 0x51c06581510c5a 0xd541c080990d56 0x78c23883cf07b6) (w 0x89411384090436 0x10fc369864d0dba 0x82411984ab085a 0x13141b187170342)))) (q (q (q (w 0xa6438d87710352 0x540c7837f00ba 0x1cd424b800c809b 0x134006c28f024a) (w 0x1040c34015802a 0xeb4249877b0646 0x1b64020c4bf0b76 0x1d74350842d0cb2)) (q (w 0x17619e8350809b 0x16cc00581d507fa 0x1b8c04885ad0102 0x134c2168059085e) (w 0x1bd435084bf0eba 0x1baa026c6d9009a 0xf2c3ec81bb0966 0x10e424d81e70d3a))) (q (q (w 0x206371835308c2 0x1f6412581710b11 0xf1c10a408d8462 0x31c09c80d7003e) (w 0x39c084401f84ee 0xf7c162801d063e 0x47a00ec1390162 0x87c0dc81b303ca)) (q (w 0x21401280830396 0x2b405986c700ee 0x4e402b8135075e 0x1a4421800880ef) (w 0x424060811b01d2 0xf7c162801d021a 0xf3200ec1390162 0x2f410740698262))))) (q (q (q (q (w 0x1c840db871e8107 0x9dc0f686af0496 0x92c0b882708133 0x9dc0b986af0186) (w 0x27c21786e28183 0x56436f40e78cb2 0xe542df403f807e 0x1c740428183078a)) (q (w 0x176402b8145066a 0x1cec042c1f503fe 0x63416b86e302c6 0x1a8431982af025a) (w 0x17e404180630c36 0x19d436c85fd075a 0xd82074c68b0602 0x6bc0d141178eb6))) (q (q (w 0x104415686ed086a 0x804280863305ae 0x90208dc6fd0cea 0x10a4253846502c2) (w 0x171c28a859f0846 0x11c421981a30b96 0x2e420882ab055a 0x1bb4031863305ae)) (q (w 0x1a2c1df83c10d8a 0x3a437a82010a02 0x2e600a86750dfa 0xf6c08e88050b7d) (w 0x11dc10b40e987aa 0x148c2c982e9081e 0x11642af85610ed6 0x137c18183d303b2)))) (q (q (q (w 0x1df42c482a90d3a 0x17640ff80e90426 0xf1c0a284090862 0x2b405986c7009e) (w 0x1b14376840d0206 0x4b41d686750cb2 0x9dc11885f90c36 0x13dc24d411f85ae)) (q (w 0x10e42308353011a 0x9dc08f81358dc6 0x20c03186a10c66 0x1b642fe8659075a) (w 0xf0405b80150dfa 0xc3418d40838172 0x1a20a8c43502ca 0x1a8430d85d905a2))) (q (q (w 0x17f400f801d00ee 0xefc05b83010db2 0x80437e85010172 0x5433a80830dea) (w 0x186c09683cc80d3 0x2f435080778912 0x804034863305ae 0x2e404186f50a02)) (q (w 0x1bf433a85fd077e 0x5140374069802a 0x14ac2ec811500ae 0x1cec2a381f503fe) (w 0x6343718163048a 0x1a2c15786cf0d42 0x4b41d683010cea 0x1b642fe85f90c36)))))) (q (w 0x1be00a80630c66 0xcdc1bb858909bd 0x13c074834d0426 0xce405680b30d8e) (w 0xeb432c811f0206 0x20e20682770462 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994134176776196),(3,9408978994412750373017),(4,119860593524869),(5,98966516703367),(6,139104932503721),(7,119860593524871),(8,21194327484269990530925875182092342954205941055536),(9,119860593524883),(10,16980582420),(12,1400675013140848681),(13,21103644626025582137097803485763649540),(14,76473708581008896813146265),(15,9150490384702501019801),(16,68915560935102388437680265),(17,887310291930628229),(18,66800826099900788803485832),(19,37887460549781589250162963966414004372),(20,108313439240333),(22,8560316181430479790216),(27,1391642524783026198),(28,9335043396581295685780),(29,9334957824888364277814),(30,6678482521300979425332),(31,2843689418615596700388565362804465439601836185),(32,42374274412031141370936930273854767257),(33,9150400305008338599988),(36,139104999710877),(37,828749752879423623),(38,5172640921551539537097813262147638),(40,189339731844330801550734971772403585295600045684858901),(41,139104865722574),(46,631424986976112888263321124998),(48,4685981937217938300959),(49,16980574367),(51,344405636788797412577180640848649682845841),(52,9372085492513515954196),(53,631425893781144544081075216537),(54,14966907014),(55,5132046371230668582592338486018068),(56,389300641935207681905832873525591345864708),(57,139654889455711),(59,23112760181816289664422526219533487433470888509471),(60,38387564029692097931239441),(62,122607224676495),(64,626472622171486028871352205412),(65,189339732056187883263371134397633836764045931628978196),(66,5132063720828813548498717593968681),(67,14093889002891697938463),(69,139102919237789),(70,5132046386040748148023339894718614),(71,828750302635253896),(72,74961850330216909564485783),(75,14631461015),(76,5172640915506578402139889053483161),(79,76473007604734096521314457),(85,1116979029519540358),(87,66497856775238581711151237),(96,5172640921552904609676665399034009),(97,1116993323170717828),(100,74960817168417099803435029),(101,9334921788944721109145),(107,828762947421675668),(115,626472620695624888190583578729),(117,1121523860832763968),(118,16711688375),(119,138555176722601),(120,1004404982089474194),(122,792301272474824569175759085589),(123,708130115659372115451963482134),(124,792320313167227023218662678549),(128,1612345847780261911),(129,564561413225786108994502443156),(130,55012766331986676053876882),(133,1139547049528926239),(135,15680227915793110065193),(136,4549741321142182353316714040956773695020515335),(139,8458710629603072721351335924236308),(140,344407132413681567412287010614477794197508),(141,345768094267378847892624500349817705365510),(142,125359158239381),(145,66194592298161547586437254),(146,136901547073688),(147,67102172214685994126139542),(153,1139521217314922648),(154,344406966280434815708702072817953344241764),(155,9334921796641772290208),(158,15348159497567824437286),(159,1148557009375502556),(161,9335174003717322211380),(164,9334921797192467628177),(165,11843305148461523329065),(166,5132046386948032885109162278903960),(167,14765645984),(168,32519671567012813976063171308809729868356290494470),(169,101167217795220),(170,189339092548904951086326748463059004364069475765878822),(171,9335174003719268483225),(172,7268845927439162089605),(178,13134550210374361489413),(181,4685981957009818705961),(183,1085478022457589913),(185,1031424932129742981),(186,76473745681668676149649472),(187,1026915284316102788),(192,9187343338803133874276),(193,139104865591456),(194,9334921788944721092761),(195,77075810226505036154028182),(200,32040223973969267557703684),(205,347130056145638193980852432709720172863540),(206,76473450439192853297438889),(207,77078356169927231970549913),(209,14093884491595489222687),(211,347127895805225232848442309977061838684296),(212,136905372401833),(213,9335174030110769086648),(220,999920077045440657),(221,102266259734690),(224,8560316184729215893636),(225,267426484283635801780595769380),(226,126941195826498353548787724),(228,626470504632727718067000295445),(230,136905708019865),(231,76473450452703651844030626),(232,9372085532106874396798),(234,5172640921553532006162195799244956),(235,626470203840285489743847989396),(239,1026940575633997924),(240,9408979012556504359090),(244,77078356178970169715556542),(245,7121271975400382398614),(247,9408979023553633960110),(248,77078245493997726764097689),(249,138555176714409),(251,262463237744553761983627837444),(252,76472970675218802156044448),(261,72845197051657589062140040),(263,16980574238),(267,3166850110876437556895062664536548022245556241),(268,3911115109379095019524),(269,9372085532106874904729),(273,314470925601171357020625043473),(276,9334957817191782916136),(277,136899399237732),(281,76776124719558509580197916),(282,1144000075715223573),(283,1387144422915194909),(292,486444288784637993),(294,4685927888524717400084),(298,1144051210187161700),(299,5152358509833595942497164553560196),(300,11437553318590417379350),(303,2576138397908092222693037859717142),(309,42372976196676532995588376372647837832),(313,1139516820744732726),(314,1121524412534521910),(316,16711606453),(317,77078356052838589461323934),(321,136901614182454),(323,1148557009710866622),(335,1116992224732897433),(337,122060555919513),(338,1139543212245295261),(339,14698152091),(346,869299743725289634),(349,9408956491259564359840),(362,139104060186781),(364,4685927888524717457449),(369,9187302795410767290504),(371,76473450290564718738555040),(372,1612349146718314566),(373,11843278096073809510436),(374,936859236700815369),(377,279807395833728110513388732462),(379,1148557009911931039),(381,9334957823788919808052),(383,7416419879479216906373),(391,51177427936563469212387985891740778502),(392,139104999669917),(394,389300641935232441916208542080267184160785),(396,708130114626322905633826979857),(398,42374274424401172478062293452210839688),(399,7416311777694326096007),(400,108312969494662),(401,13826056326),(403,138553096519884),(406,188029843783702),(408,136355548831845),(414,1148555360443359366),(416,136905708314825),(425,1139543212245459120),(429,316951035850177090650483589140),(430,932334193106534532),(434,1868003),(435,8681633920117426859734070617997332),(436,628950013739467287070516699262),(438,454897650916302889),(439,8560316181430479683716),(440,13826056343),(441,76473782543656368075407569),(442,2821384588033887922606852787472748355489439772),(444,3383639),(445,4685927894022409855017),(446,9408979019151762096290),(449,1396185707164516383),(451,129661352860747545828704270),(453,1612349146516611113),(462,1391646373409366057),(463,316951037621217647962356097065),(467,626473226634503924777362038946),(469,15237249312708716838931),(472,1396151622304079903),(474,1080994217999302828),(483,7416419880578728534151),(486,316951037621217649612093259808),(489,30528218014090309706874897),(492,76473745681695617137934504),(499,9408979024653548658909),(500,120960238985369),(508,1139548159645024417),(512,139104865452189),(517,9335178533160036696237),(520,2596462894449547417784606192435220),(522,1603336997244936233),(530,316951037621262701551285624870),(533,1085493417767805061),(539,626473226634503937973179326645),(546,139102919458975),(577,105015844151461),(578,1396151622304055327),(579,1139511872942645421),(580,1139511323186667673),(582,344406965469079004395566971630473067003969),(587,16711606425),(604,136904567234744),(609,13208440776057900425257),(621,76471679362599595298521236),(626,76473265944715673285705885),(630,1787965337157812228),(638,140203706269886),(641,1819512527466643500),(642,3481897),(644,1842030525603495980),(647,3514711),(648,103670111970446155260026902),(649,3514653),(650,3547445),(657,3416349),(659,6789194545579271716903),(661,3383583),(663,3514655),(664,3547423),(667,15532901661179784798246),(670,864771401797632064),(671,38690312209625145355517990),(674,138548264091780),(677,3449141),(681,3547447),(691,67131186428039552506594390732633317434),(693,138550680207383),(694,1080983771162443888),(695,14610298737421724516418),(698,119860593524888),(699,98966516727829),(701,3416405),(702,101715093651496),(704,2810177),(707,2398324456702026702877),(710,881506399244266231986032812052),(711,11474167581912007573536),(713,3416421),(715,3481957),(717,1139516820744962201),(720,3481959),(726,7416419872881677353108),(727,74356059178275094828277920),(729,7416419872882147139734),(731,126034354072493372836585513),(732,1134992872366907445),(747,1080943079768596521),(753,76473745654667421699965096),(760,7268841412844082880644),(764,1139543210366050457),(775,7416460411875863240837),(779,9334903781686459678748),(784,864795044384989340),(797,1396151622304153631),(802,76473007717346079250292900),(803,9335178533160573698252),(804,9334921795541790826644),(808,140204712624285),(809,11363433064927097757716),(815,8892393620597372477639),(816,1085478024403820680),(832,1080962875139153972),(841,1139516821281816738),(842,1144014365272825887),(846,1139514621721690274),(852,1396151622304178207),(861,5172628522808001532572920202862724),(862,824258248953766021),(864,626466575771392427262316134560),(865,9335043396581027332258),(867,136349240836228),(868,119860794826887),(869,2287666511357753417748),(871,2398346975800010727444),(874,138553096544457),(879,1085478024269602969),(888,1950092727203307551),(897,3383607),(899,1396149973036736543),(901,3383679),(902,101715093749800),(903,1067452075250319412),(905,828749752879464584),(906,140204712886460),(909,98966314582056),(912,140204713017532),(919,15637610596),(920,12415664168),(921,124826313813702166018711574),(923,846777897163571333),(925,160950945671151468505186172948),(926,136905372541112),(930,132505916743840),(941,3416373),(942,101716168220726),(946,810736453880905780),(949,3383655),(952,17114800312),(953,140201692487833),(955,139104999612573),(957,9335137996364538290345),(959,9334921797191997825177),(973,11437553318590417379366),(975,828761849185280148),(977,9335097462319832473764),(982,7416419872882147139732),(985,14093889002893577035807),(991,1148555360443285663),(994,6789217068524942598277),(995,13245334262552964939807),(996,139101979877536),(998,945825182557735597820303097918),(1000,13135149190774271000644),(1002,936859236700323909),(1004,1139548160853319868),(1006,1117018059497611305),(1009,9372026932528314458153),(1012,316951037510537185169835950112),(1014,1612349146718314534),(1015,100066162565253),(1017,38387564029692099004989471),(1019,1135039057156775977),(1024,1080969466973855761),(1027,1616826354777767958),(1028,981897982156210240),(1041,17114800360),(1043,122059683864736),(1044,113812943667359),(1048,9224480046622554079378),(1049,14093889002892973293630),(1052,132506050961568)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xce418185810785 0xbc2ec834d03fe 0x1f1412782a9028a 0x19d402a80b30e6e) (w 0x4d2059c2770462 0x9dc05980c30106 0x186c09683ad0cb2 0x1bc36c85fd0bf2)) (q (w 0x18c31983eb05ae 0x20e03480150dfa 0xcc07180e103ed 0x65c213811302be) (w 0x14142d0852f0326 0x15642ad847902ca 0x4f41c1825f0b26 0x1bb40bf84090862))) (q (q (w 0x4b403486750d8a 0x1b642fe85f90c36 0x18c31982d707d6 0x5404186a10dfa) (w 0x20e1d680848067 0x1bc04180330101 0x18c31983eb05ae 0x1b642fe8659075a)) (q (w 0x1a400a86fd0cea 0x1be38581168067 0x18a040c55f0ac2 0xc40554085802a) (w 0x2bc061811b01aa 0x4bc1ef85d900ae 0xabc185861b0252 0xb5c20880810552)))) (q (q (q (w 0x17f435080850c66 0x80437e85010db2 0x1a2c0b180330dea 0x902018c0150cea) (w 0xc411387330a8e 0xcc37a850100d2 0x19d434581630dfa 0xfac1074031802a)) (q (w 0x5437e80310103 0xd425181508063 0x1ecc04380e101ca 0x164c08981150786) (w 0x158429583790e16 0xc2c23984750abe 0x4b41f582d70fd2 0x122400f861b0c66))) (q (q (w 0x1b642fe86c50dda 0x80437e850100d2 0x5433a80330dea 0xebc3ea40358062) (w 0x2162ec83bb00ae 0x1762057c13101f6 0x2c43198067025e 0x2bc30d83df003a)) (q (w 0xc2c19c82a90252 0x157c2bc83c3060a 0x1b642fe87330a22 0x1bd4100850100d2) (w 0xc420686750066 0x1bf401a86a105a2 0x5437e8081002a 0xabc200861a8063))))) (q (q (q (q (w 0xb5c20880358552 0x1bf428080630c66 0x19d401986f50402 0x1bf404080150d16) (w 0xce40574067802a 0x15e41e183050616 0xb4439985110abe 0x7c00e86a10c36)) (q (w 0x5437e86d90bfa 0xb5c2808076803b 0x6cc272401f8dfa 0x2540788065082e) (w 0x43406a834d06a2 0x15c1d781b90212 0x186c2ec83df0162 0xaa4094812d025e))) (q (q (w 0xf0c182830b0672 0x1a8439985110abe 0x7431982d7003e 0x140436c85fd0cb2) (w 0x20200ec0150dfa 0x1b8c033801d002a 0xcc37a82010062 0x5437e867500d2)) (q (w 0x7e13e82e6803b 0x93415481cf0dc5 0x7c35082dd0d96 0x1bf433a86d90cb2) (w 0x18c31985fd028e 0x7e00a801d0d66 0xc629a806f0a65 0xce06e811d0699)))) (q (q (q (w 0x9042c684a50f99 0x1d6c2c9870b00cb 0x10d429a85330062 0x1d6c1b3403182c6) (w 0x712033c52d0a5e 0xac422e805f0a96 0x17e0b182030ca6 0x1d6c2c985c900c9)) (q (w 0x1c4296852f00ce 0x2ac05b861b00be 0x11402380dd01b6 0x1b1437680310332) (w 0xc60b184350406 0x5c1e181110001 0xeac1e985090a06 0x2dc061852b06f2))) (q (q (w 0x7ac2a3812b00be 0xb0434982450c36 0xb6c16f83130552 0x1bb40b180310596) (w 0x18cc1f586750d8a 0x7c37a86fd00c6 0x176436c8147078e 0x1acc13e86590292)) (q (w 0x5e00a85fd003a 0xd1c19985f101b5 0x138425987a30842 0xb8415a848308d2) (w 0xc613e83170626 0x11625684b70b5d 0xde4187833f0785 0x12542d885a90a2a)))))) (q (q (q (q (q (w 0x10b4203839908e2 0x108420f864508b2 0xccc06e802b008a 0x7ac05b80c300aa) (w 0xb04349861b03b2 0x5c37180310552 0x9f40a485d90406 0x1b6432c86c50dda)) (q (w 0xfac2fe81470cea 0x7435980630c66 0x5400f86f50dfa 0x3dc0388084802f) (w 0x58419c84010c36 0x143c12083c302ba 0x156c3ad857b0a5e 0x1b2c38382a90aaa))) (q (q (w 0x1a8411382dd017a 0x17f436286ed002e 0x18cc1f586750db2 0x5e00a86fd00c6) (w 0x9406d807d0809 0x884361804f075e 0x2b40e781e50d8e 0x183c24386c10626)) (q (w 0x166c15e828909b6 0x1acc0a380170d16 0x1b642fe8659003a 0xf9c3a24017802a) (w 0x2ac1f686c8803b 0xf7c0eb84070806 0x7e15482af0c36 0x7c39d82cb03d1)))) (q (q (q (w 0x42c00e86f50402 0x17f400381830d66 0x18c31984d30db2 0x1e25f8163081a) (w 0xba419d82170829 0x11bc36286ed0862 0x1dac2cb851309f2 0x15342a782cb05a6)) (q (w 0xf4c122873b0a8e 0x176435982af03fe 0x5040a281470c36 0x17f425f80070252) (w 0x5c031863309a6 0x1e00a867502c6 0x89c05e80370481 0x19d40b180070d42))) (q (q (w 0x1e00a80630c66 0x209a00ec14f0575 0x60c00e805307e2 0x3940c8401d8db2) (w 0x3fc07e83bb06d6 0x5842b085230af6 0xa1c165873b0606 0x7541e780530702)) (q (w 0xabc2c386a1097e 0x1bb434580070dc6 0x186c09480630c66 0x5142ec81ff0282) (w 0x5c00e81470d66 0x1e00a86750bfa 0x94200fc2310131 0x960ad824b01a2))))) (q (q (q (q (w 0x5fc20484310386 0xfe4390827b08b2 0x5142ec81ff09a6 0xec2018c1470d66) (w 0xde181855f0e06 0xb3c01880458552 0x1964206801f0d42 0x7fc09480630c66)) (q (w 0x51c35981450bb2 0x19d42fe8017003a 0x302023c007002a 0x64a02ac6590462) (w 0x12142ac8505004a 0x1bd413d817f0866 0x18cc26987d907f2 0x1acc0a285d903fe))) (q (q (w 0x9602a86a1028e 0x15435082cf008a 0x7fc00380470dc6 0x5140a385d90d66) (w 0x18c319801d0252 0x542fe8675002e 0x14fc0fa8526800f 0x186c01582af0fe6)) (q (w 0x2d416b810b0a02 0x37404786b30156 0x19641408137078e 0x1bd41f5868b00b2) (w 0x1b3a00bc6d902de 0xae0318633006a 0xb543bf82110769 0x23c2d987ef016a)))) (q (q (q (w 0xac359873101ba 0x5bc0c180170d42 0x1b640038059031e 0x103434586fd0bfa) (w 0x5e00a80630c66 0x6ec1af84d71061 0xd94191826304ce 0xc01181a50416)) (q (w 0x95c3bd802f000a 0x111c33083ad0dbe 0x1e437a402f80b2 0x1b3c350875d005e) (w 0x186c2ec86b3055e 0x4a40a08145028e 0x19640318633002e 0x1bf42fe86d9000e))) (q (q (w 0x5e20680150d16 0xbe14080910b65 0x1b8c017802b0d41 0x17f436c8007002e) (w 0x16ca015c0150d16 0x61406e808f020a 0xac35987310196 0x1640c78659005e)) (q (w 0x1b8c2fe86d9000e 0xc8a015c015002e 0x19841d684610cbe 0x2c11186f50882) (w 0x1a843ae80910b5a 0xfac16b82af0d9e 0x18cc30d85d90d66 0x4e40a08145028e))))))) (q (q (q (q (q (q (w 0x5c371802b0252 0x1b6400380590d16 0x5e00a86fd0bfa 0xcc436f815904ad) (w 0x27c371829f051a 0x10c36c86590bfa 0x5437680070476 0x95c198402b802e)) (q (w 0x10c371802b0d7a 0x5c11d809f053e 0x1b642fe86590dda 0x10200bc007002a) (w 0x9940d2402b888e 0x3641fd832109f6 0xcf40168351069e 0x12fc02c80050006))) (q (q (w 0xcf40c581a6805b 0x164016836f0186 0xb625f8147028a 0x61c01181ad0639) (w 0x782011c4bf00b2 0xf5427d809704c2 0x12fc269871507f2 0xc19e802306ca)) (q (w 0x1a843ae84bf09a6 0x50430d82af0d9e 0x51c35980630c66 0x1c00b801d0d16) (w 0x5432c85fd0db2 0x984190826a805f 0x18840f7831d04ca 0xc19e8023005e)))) (q (q (q (w 0x12fc2698059000a 0x1a843ae86590056 0x50430d82af0d9e 0x1a2c35980630c66) (w 0x1c00b801d028e 0xe00a85fd0db2 0x14ac3b581010629 0x15bc03a8386800b)) (q (w 0x14c418a80bb09da 0x8643f685a50b46 0xf440b4848b0922 0xc241dd8413081e) (w 0x142af85790b22 0x4740bc83ff07c6 0x9bc1658329068a 0x22404981ef063a))) (q (q (w 0x2d40d681bd067a 0x30c2d681870016 0xf4c204802d0006 0x16436286ed0dc6) (w 0x12fc026812909a6 0xac2ec86f5040a 0x1b3c350875d0cb2 0x18cc0a0861b055e)) (q (w 0x51c34586b300c6 0x1c00b801d028a 0xe00a85fd0db2 0x16b41fe800b00b9) (w 0xc220809103aa 0x1b3c350875d097e 0x1c02c868b055e 0x18c31984d30db2))))) (q (q (q (q (w 0x51c35981410c36 0x542fe8017003a 0xa3404f803e8007 0x1407386f4800b) (w 0xc11d819f007a 0x7403181470d66 0x17f436c8007002e 0xe00a86ed0cb2)) (q (w 0x160bf88070985 0x1aea003c0f90615 0x9dc11881730f3e 0x74c01340158cb2) (w 0x22c273803909ae 0x5e1ef8777058a 0x3640bb81390fdd 0x84127879f01ba))) (q (q (w 0xa4424b84c50962 0x56c22c81c28047 0x12c4255825109c2 0x9c0a6869c804f) (w 0x20a409d85cd03fe 0xe9c1d684450aea 0x9e22184c10956 0x442b1853704a1)) (q (w 0x8042198471000e 0x5fc21b85fb0a02 0xd0425584ad0962 0x2742f9872f0972) (w 0x1a008c2d1081a 0x1404100817f05d6 0xb4433686110dae 0x17b422181188057)))) (q (q (q (w 0x17cc25e80ed0982 0x17ac16e836c805b 0x2a41ef85e1005a 0x17a42bb81330146) (w 0x18042f385f30bea 0xbe10d83f6805b 0x100c34b87450076 0xd61ef8141029e)) (q (w 0x4c160816b0a79 0x15b40ef8009001e 0x1f2410d81d103ae 0xf7c0a0814f0e8a) (w 0x6c05f825a8013 0x89c00c817f001f 0x1a0c21880a30152 0x2436e86d30da2))) (q (q (w 0x8a40174009813a 0xd4004866d0e8a 0xf7c0a08403029e 0x182a004c02d092e) (w 0x1a0a009c67b014e 0x1a3a00dc611014e 0xdec0aa402f846a 0xd60bf84310812)) (q (w 0xee34280a70c25 0xf633e80a70c19 0x1cf42218297006a 0xd601d84970026) (w 0xfe0b5837b0d11 0x89c00c8615001d 0x5fc05380a30152 0x1f1c1c5400f8862)))))) (q (q (q (q (q (w 0x1d9434082fb0c4a 0x5fc01a803f001e 0xec00d84970026 0x181c053871a801f) (w 0x24017800f006b 0xbb2004c003005a 0xddc17481990672 0x16742378201074a)) (q (w 0xdf42fd86470a6a 0x7242f681630b6e 0x17cc2fa85e90536 0x1dc427485e50bce) (w 0x137c0248823085a 0xb1c15484d307be 0x12641b9400f8ca2 0xf7c26f800f07d2))) (q (q (w 0xbe2007c82309a6 0xb631081ef0542 0x29c22c82490c0d 0x7c4016819b0e42) (w 0x125c0e684430026 0x3c2bb801b0076 0x2426984bb1046 0x97a004c0030772)) (q (w 0xfac05e849b08de 0x9c20785e108b2 0x17ec2c983ad0886 0xee4168816b027a) (w 0x8ec0a185ed0bca 0x17ac0bf8409013a 0x3e2f9843104f2 0x4f439085930fa1)))) (q (q (q (w 0x1efc17b82cb0d3a 0x9e25d84d30812 0x103c1c5848b000d 0x1c0c2c985a10abe) (w 0xb3c242813d0ab2 0x17ec10080270bc2 0x3c30088230886 0x17b4204817f0862)) (q (w 0x179c2f985df0bea 0x8c0a185eb0bca 0x2411d8279002e 0x2600183b9013a) (w 0xd04007c4ab0091 0x8e20685f30302 0x1a9430b83750d3d 0x1214097858e804f))) (q (q (w 0x1f8c2ee86370d2a 0xb624b80eb06d2 0x15b401483c9020d 0xc140ad8501083e) (w 0x1c0c3ad855f047a 0xb44113879b0aaa 0x10cc28084248053 0xb442eb80290e1e)) (q (w 0xa60bf83e3081a 0x18a42d882dd0de1 0x11c41f78801092a 0x19f435888090ba2) (w 0x5fc016802902ea 0x53c24b80f3004e 0x10f420183e30732 0x12e414b83e9075e))))) (q (q (q (q (w 0x5043e4840b095a 0x137c22c83110552 0x9e1ef83410956 0x1c3431180610ce5) (w 0x19e4332871b0452 0xf7c2f184b9004e 0xe7a013c023092e 0x732014c2d10a02)) (q (w 0x1b5c01486ab001e 0x1b7433686970d06 0x50420183e3004e 0xf7c2f18023092e) (w 0x11c40878028801f 0x1e6c30c85590866 0x1092011c17f014e 0x80428080070296))) (q (q (w 0x182434486810866 0xd40bf82d10046 0x4c14b83d9007a 0xbc24b84b90682) (w 0x27400785770036 0x6a003c0090006 0x8ac1a081cd00d6 0xc00384e90976)) (q (w 0x1302003c009081a 0x12ac01c84e70832 0x3e1ef8777058a 0x17ac2ef80110bd9) (w 0x10342f3822b0286 0x27400782790476 0x1aac0ad802a8023 0x10b412a8275049e)))) (q (q (q (w 0x12e40d584b102ae 0x13143b881530992 0x9e400780110522 0x274004840d000e) (w 0xb5c18140078006 0x16dc35985610216 0x1f7415482c11002 0x18cc37a81d70bb2)) (q (w 0x101c03183ad075e 0x1bf436c83df0dc6 0xee42fe8141003a 0x27434580a70c36) (w 0x2600386750006 0x24001809d002d 0x5dc05b80b2801f 0x8c4127879f0206))) (q (q (w 0xb3c01b401184ee 0x1acc15481ff0027 0x5140a380310bb2 0x7c00e86a10252) (w 0x18cc37186750cb2 0xb5c008401780c6 0x1a8413986b3025a 0x3d4089401187d6)) (q (w 0x156c381852f0abe 0x5fc1c1401b825a 0x1b6433a80830036 0x6e16e80bd07d6) (w 0x8e0a3828903f1 0x5c37e801b0021 0x18cc36c809d075a 0x4601186b300c6)))))))) (q (q (q (q (q (q (w 0x8b40008567081d 0x121431d817d094e 0x157c2b087030b26 0xc416782a90606) (w 0x1bb400f801d0d42 0x18cc37186590d8a 0x19d410087dd00c6 0x103a000c0230d66)) (q (w 0x21c25184cd05e6 0x11d4385859309e2 0x1fa42af856108e6 0xfac16b85010616) (w 0x1f7410080010dfa 0x1acc09680110dea 0xee403186330046 0x2437186750d8a))) (q (q (w 0x186c05080a50bfa 0x60018007001e 0x18a004c0070bf9 0x4bc111400f800e) (w 0x1bd42ec86b305ae 0xf8c15482c10dfa 0x100400e83ad075e 0x50420384030db2)) (q (w 0x1a2c053861b07be 0x3c31980090006 0x79427e4011800e 0xfc41d0847b093a) (w 0x4fc39080530d3a 0x23200bc4610cb2 0x30c13b81e70d3a 0x10ac1d686a10936)))) (q (q (q (w 0x1b6400d843906a6 0xa9430d84610cb2 0x1aca00bc0170dfa 0x79c00b869d039e) (w 0x10e41a983ad0936 0x432c800308c2 0x4400786330012 0x4a00bc0070db2)) (q (w 0x176435982a91002 0x4a40a28147004a 0x18cc00a801d0d42 0x80428083cc8027) (w 0x561f5810b05ae 0x1bf400a86490d65 0x4400b86f50026 0x274004800f0c66))) (q (q (w 0x1c33a86590006 0xcb40ce40018002 0x1842ad85fb0a1e 0x18041f580bd0c76) (w 0x89c41185e1095a 0x1cc422481330982 0x17a409285f30506 0x40c780030aee)) (q (w 0x1c6c0538232800f 0x1c14c87710352 0x34000818f0006 0xf8c02840078002) (w 0x140403088330c66 0x29c30d85f90dea 0x9642a985cb05a2 0x1d74066801d0dfa))))) (q (q (q (q (w 0x1b6400180c9016e 0x1c2fe857d0e1a 0xdba004c001031e 0x10b40b681c106e2) (w 0x1a2c021809f091a 0x4e430d86b3014e 0x1eb42d68141028e 0x17f436c80590012)) (q (w 0x400386ed0cb2 0x12000c003013a 0x14041ad400385ba 0x1e000868c800b) (w 0xa8a004c0ef0ced 0x8dc35a400d87ae 0xa44262400f852e 0xa9c0914011800e))) (q (q (w 0xc7a009c6d5075e 0x4e436d80130016 0x7cc33b40138476 0x1b5436d40098012) (w 0x44009800d002b 0x4e3b983f50976 0x8dc20383dd0c39 0x155436d875b0daa)) (q (w 0x1a8c35a82270d52 0x441428297019a 0xfc41f683270976 0x4c439d40178ee2) (w 0x18742dc82cb014e 0x176c3fb816309f6 0xebc37284d9001a 0x1b6c41c83410daa)))) (q (q (q (w 0xa5c06686b5080a 0x12ec00880090ee2 0xfd400b86348037 0x125c35140178036) (w 0xd0400c86e48037 0x1a8c35a86a90db6 0x243b88285052e 0x18d200ec4bb0022)) (q (w 0x4e00b801d0026 0xf7430e839d001d 0x2436a8327080e 0xb44148868d044e) (w 0xa5c35a82850d46 0x1200bc0130dfe 0xebc37b87f7014e 0x101441c861d0b72))) (q (q (w 0x2400b83ef001a 0xa1435180130dfe 0xa4434682970d6a 0x1512002c1391052) (w 0xb64062800705fe 0xd24372808f0e26 0xebc26484b90fee 0x2436d8005075a)) (q (w 0x1e09c80130dfe 0x484005807f00f5 0x9e406b82e3024e 0x1c35180c7050a) (w 0xd7c1f7800d054e 0x1b92003c139002a 0x1bfc00484b9049a 0x1a3405386db0026)))))) (q (q (q (q (w 0xfcc19383dd0c3a 0x1c203840507de 0x2e24b86a30272 0x151425c80ad0041) (w 0x13c36d400d80b6 0x1f14004818f001a 0x8ec00881390962 0x3142a2400d8016)) (q (w 0x1f14006808f0e26 0x2c11d80110962 0x1436d400b8272 0x15c0368032800b) (w 0x2c02586db0972 0x1c2028407000a 0x2f400140058272 0x1cf437286f70036))) (q (q (w 0x4c37f80090972 0xe36d80050c6a 0x176c04d80df0631 0x33c02b804f06ba) (w 0xf141a883f701a6 0x10ac1d684af0962 0xd0421e88390e8a 0x640d186e50dee)) (q (w 0x18741e181410672 0xa5c35a865d001e 0x1b6c2b58073044e 0x143c29785550eb6) (w 0x1c1c2a985cb0ab6 0xb7400482910d1a 0x1431a80130dfe 0x17fc00182850d46)))) (w 0x10df6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h44 h51 h58 h59 h62 h112 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u108 := (R u44 Z2223 44)
  have u36 := (R u44 (R u43 (R u42 Z2225 42) 43) 44)
  have u60 := (R u44 (R u43 (R u42 Z2226 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2227 42) 43) 44)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1200,(R u112 (R Z2483 u108 108) 112),(R Z3939 u12 12)⟩,⟨Z400,Z1428,Z2852,Z4037⟩,⟨Z700,Z1606,Z3273,Z700⟩,⟨(R u51 Z946 51),Z1958,Z3716,(R u51 Z946 51)⟩⟩,⟨⟨(R u65 Z64 65),Z1231,(R Z2592 u122 122),Z3961⟩,⟨(R u42 Z466 42),(R u85 Z1475 85),(R Z2911 u128 128),(R Z4062 u60 60)⟩,⟨Z772,(R u101 (R u65 Z1692 65) 101),Z3451,Z772⟩,⟨Z1032,(R u112 Z2045 112),Z3789,Z1032⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1312 u28 28) u58 58),Z2689,Z3985⟩,⟨Z539,Z1542,(R (R (R Z3099 u108 108) u122 122) u128 128),Z4095⟩,⟨(R u112 Z816 112),Z1798,Z3524,(R u112 Z816 112)⟩,⟨(R u21 Z1080 21),(R u44 (R u43 Z2179 43) 44),Z3880,(R u21 Z1080 21)⟩⟩,⟨⟨Z262,Z1379,Z2790,Z4016⟩,⟨Z619,Z1580,(R (R Z3206 u122 122) u128 128),Z4144⟩,⟨Z897,(R u101 Z1896 101),Z3615,Z897⟩,⟨(R u21 Z1144 21),Z2375,(R Z3919 u12 12),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1214,(R u57 (R u51 Z2490 51) 57),Z3944⟩,⟨Z406,Z1432,Z2859,Z4046⟩,⟨Z720,Z1630,Z3322,Z720⟩,⟨Z968,(R u101 Z1985 101),Z3722,Z968⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1242 57),(R (R u51 Z2619 51) u59 59),Z3966⟩,⟨(R u42 Z479 42),Z1500,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4066⟩,⟨Z777,Z1712,Z3458,Z777⟩,⟨Z1041,Z2050,Z3826,Z1041⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1331,Z2693,Z3991⟩,⟨Z546,Z1547,(R (R (R Z3104 u108 108) u122 122) u128 128),(R Z4099 u62 62)⟩,⟨(R u112 Z823 112),Z1863,Z3564,(R u112 Z823 112)⟩,⟨(R u85 Z1104 85),(R u101 Z2317 101),Z3885,(R u85 Z1104 85)⟩⟩,⟨⟨Z291,Z1388,Z2797,Z4020⟩,⟨Z648,Z1587,Z3211,Z4154⟩,⟨Z903,(R u37 Z1911 37),Z3620,Z903⟩,⟨(R u85 Z1166 85),(R u43 Z2400 43),(R Z3923 u12 12),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1219,(R Z2563 u58 58),(R Z3949 u36 36)⟩,⟨(R u65 Z437 65),Z1436,Z2873,Z4050⟩,⟨Z746,(R Z1654 u128 128),Z3333,Z746⟩,⟨Z995,(R u101 Z1996 101),Z3775,Z995⟩⟩,⟨⟨Z88,(R u121 Z1265 121),(R u51 Z2651 51),Z3977⟩,⟨Z497,Z1517,(R u121 Z2938 121),Z4075⟩,⟨Z791,Z1750,Z3467,Z791⟩,⟨(R u85 Z1064 85),(R u112 Z2057 112),Z3832,(R u85 Z1064 85)⟩⟩,⟨⟨Z180,(R Z1339 u122 122),(R u101 (R u85 Z2736 85) 101),Z4006⟩,⟨Z603,Z1560,(R u57 Z3124 57),(R Z4106 u36 36)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1869 u108 108),Z3570,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1108 85),(R u42 Z2336 42),Z3903,(R u85 Z1108 85)⟩⟩,⟨⟨Z305,Z1392,(R u51 Z2811 51),Z4029⟩,⟨(R Z670 u69 69),Z1596,(R Z3234 u59 59),(R Z4159 u62 62)⟩,⟨Z927,(R u101 Z1933 101),Z3668,Z927⟩,⟨(R u85 Z1170 85),(R u112 Z2416 112),(R Z3927 u12 12),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1223,Z2580,Z3957⟩,⟨(R u65 Z449 65),Z1440,Z2897,Z4057⟩,⟨Z761,Z1659,Z3351,Z761⟩,⟨(R Z1015 u28 28),Z2011,Z3783,(R Z1015 u28 28)⟩⟩,⟨⟨(R u1 Z103 1),Z1282,Z2685,Z3981⟩,⟨(R u43 Z525 43),Z1536,(R (R u121 Z2945 121) u122 122),(R Z4079 u36 36)⟩,⟨(R u112 Z810 112),Z1765,Z3512,(R u112 Z810 112)⟩,⟨(R u85 Z1073 85),(R u44 (R u42 Z2132 42) 44),Z3854,(R u85 Z1073 85)⟩⟩,⟨⟨Z187,(R (R Z1364 u28 28) u59 59),Z2753,(R Z4012 u60 60)⟩,⟨(R Z615 u108 108),Z1566,(R u121 Z3143 121),(R (R Z4111 u36 36) u60 60)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1891 101),Z3577,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1129,Z2365,(R Z3915 u60 60),Z1129⟩⟩,⟨⟨Z345,Z1424,(R u51 Z2824 51),Z4033⟩,⟨Z683,Z1600,(R Z3259 u128 128),Z4164⟩,⟨Z936,(R u101 Z1938 101),Z3707,Z936⟩,⟨Z1188,(R u112 Z2465 112),(R Z3935 u12 12),Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1201,(R (R u112 (R Z2484 u108 108) 112) u128 128),Z3940⟩,⟨Z401,Z1429,(R Z2853 u115 115),(R Z4038 u36 36)⟩,⟨Z707,(R Z1627 u28 28),Z3317,Z707⟩,⟨(R u51 Z954 51),(R u37 Z1970 37),Z3718,(R u51 Z954 51)⟩⟩,⟨⟨(R u65 Z65 65),Z1232,(R (R u51 Z2615 51) u59 59),Z3963⟩,⟨(R u42 Z469 42),(R u85 Z1481 85),(R u57 Z2923 57),(R Z4063 u62 62)⟩,⟨Z773,(R u101 (R u65 Z1698 65) 101),Z3452,Z773⟩,⟨Z1036,(R u112 Z2046 112),Z3791,Z1036⟩⟩,⟨⟨(R u65 Z130 65),(R Z1313 u58 58),Z2690,Z3986⟩,⟨Z541,Z1544,(R (R Z3100 u122 122) u128 128),Z4096⟩,⟨(R u112 Z819 112),(R (R Z1817 u107 107) u115 115),Z3525,(R u112 Z819 112)⟩,⟨(R u21 Z1085 21),(R (R u43 (R Z2196 u41 41) 43) u59 59),Z3881,(R u21 Z1085 21)⟩⟩,⟨⟨Z284,Z1381,Z2793,Z4017⟩,⟨Z621,Z1582,(R (R Z3207 u122 122) u128 128),(R Z4145 u60 60)⟩,⟨Z898,(R u101 Z1901 101),Z3616,Z898⟩,⟨(R u85 Z1156 85),Z2382,(R Z3920 u12 12),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1215,(R Z2537 u115 115),Z3945⟩,⟨(R u1 Z408 1),Z1433,Z2861,(R Z4047 u60 60)⟩,⟨Z722,(R Z1631 u28 28),Z3325,Z722⟩,⟨Z970,(R u101 Z1986 101),Z3724,Z970⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1245 57),(R (R u51 Z2620 51) u59 59),Z3967⟩,⟨Z486,Z1501,(R u121 Z2935 121),(R Z4067 u36 36)⟩,⟨Z779,(R u42 Z1729 42),Z3460,Z779⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u112 Z2051 112),Z3827,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z172,(R Z1336 u122 122),(R u37 (R u21 Z2710 21) 37),(R Z3993 u36 36)⟩,⟨(R Z564 u107 107),Z1553,Z3105,(R Z4100 u62 62)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1865 u108 108),Z3566,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1105 85),(R u101 Z2322 101),Z3886,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1389,Z2799,Z4021⟩,⟨(R Z666 u69 69),Z1588,Z3213,Z4155⟩,⟨Z920,(R u37 Z1912 37),Z3635,Z920⟩,⟨(R u85 Z1167 85),(R u43 Z2401 43),(R Z3924 u12 12),(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1220,(R Z2565 u58 58),Z3953⟩,⟨(R u65 Z440 65),Z1437,Z2881,Z4051⟩,⟨Z747,(R Z1655 u128 128),Z3337,Z747⟩,⟨(R Z1011 u28 28),(R u101 Z1998 101),Z3776,(R Z1011 u28 28)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),(R u51 Z2654 51),(R Z3978 u60 60)⟩,⟨Z499,Z1527,(R u121 Z2939 121),(R Z4076 u60 60)⟩,⟨(R u112 Z807 112),Z1754,Z3508,(R u112 Z807 112)⟩,⟨(R u85 Z1066 85),Z2060,Z3833,(R u85 Z1066 85)⟩⟩,⟨⟨Z181,(R Z1340 u122 122),(R u101 (R u85 Z2742 85) 101),Z4009⟩,⟨Z605,Z1561,(R u121 Z3132 121),(R Z4108 u36 36)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1870 u108 108),Z3572,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1109 85),(R u42 Z2347 42),Z3904,(R u85 Z1109 85)⟩⟩,⟨⟨Z308,Z1421,Z2814,Z4030⟩,⟨Z671,Z1597,(R Z3236 u59 59),Z4161⟩,⟨Z929,(R u101 Z1934 101),Z3670,Z929⟩,⟨Z1180,(R u112 Z2417 112),(R (R Z3928 u12 12) u36 36),Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1226,(R Z2588 u122 122),(R Z3958 u60 60)⟩,⟨Z455,Z1441,(R Z2906 u128 128),Z4059⟩,⟨Z763,(R u37 (R u1 Z1666 1) 37),Z3401,Z763⟩,⟨Z1028,(R u112 Z2042 112),Z3784,Z1028⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2686,Z3982⟩,⟨(R u43 Z530 43),Z1537,(R u121 Z3026 121),(R Z4080 u36 36)⟩,⟨(R u112 Z812 112),(R u51 (R u43 Z1782 43) 51),Z3515,(R u112 Z812 112)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3861,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z190,(R (R Z1365 u28 28) u59 59),Z2765,(R Z4013 u62 62)⟩,⟨(R Z616 u108 108),Z1569,(R u121 Z3144 121),(R (R Z4112 u36 36) u62 62)⟩,⟨Z883,(R u101 Z1892 101),Z3578,Z883⟩,⟨(R u21 Z1130 21),(R u112 Z2369 112),(R Z3916 u62 62),(R u21 Z1130 21)⟩⟩,⟨⟨(R Z349 u69 69),Z1425,Z2840,Z4034⟩,⟨Z687,Z1602,(R Z3260 u128 128),(R (R Z4165 u60 60) u62 62)⟩,⟨(R u51 Z943 51),(R u101 Z1939 101),Z3708,(R u51 Z943 51)⟩,⟨Z1193,(R u112 Z2470 112),(R Z3936 u12 12),Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1202,(R (R u112 (R Z2486 u108 108) 112) u128 128),Z3941⟩,⟨Z404,Z1430,(R Z2855 u115 115),Z4042⟩,⟨Z715,(R Z1628 u28 28),Z3318,Z715⟩,⟨(R u51 Z956 51),(R u37 Z1971 37),Z3719,(R u51 Z956 51)⟩⟩,⟨⟨(R u65 Z66 65),Z1235,(R (R u51 Z2616 51) u59 59),Z3964⟩,⟨(R u42 Z477 42),(R u85 Z1487 85),(R u57 Z2925 57),Z4064⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),Z3454,Z774⟩,⟨Z1039,(R u112 Z2048 112),Z3792,Z1039⟩⟩,⟨⟨Z141,(R (R Z1314 u28 28) u58 58),Z2691,Z3987⟩,⟨Z543,Z1545,(R (R (R Z3101 u108 108) u122 122) u128 128),(R Z4097 u60 60)⟩,⟨(R u112 Z821 112),Z1856,Z3530,(R u112 Z821 112)⟩,⟨Z1102,(R u101 Z2304 101),Z3882,Z1102⟩⟩,⟨⟨Z287,Z1384,Z2794,Z4018⟩,⟨Z622,Z1584,(R Z3209 u122 122),(R Z4146 u62 62)⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),Z3617,Z899⟩,⟨(R u85 Z1157 85),(R u43 Z2394 43),(R Z3921 u12 12),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1216,Z2541,Z3946⟩,⟨(R Z429 u41 41),Z1434,Z2863,(R Z4048 u62 62)⟩,⟨Z723,Z1634,Z3327,Z723⟩,⟨(R Z985 u115 115),(R u101 Z1987 101),Z3756,(R Z985 u115 115)⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1248 57),Z2647,(R Z3969 u36 36)⟩,⟨Z488,Z1511,(R u121 Z2936 121),Z4071⟩,⟨Z780,(R u42 Z1732 42),Z3462,Z780⟩,⟨(R u85 Z1060 85),(R u112 Z2054 112),Z3829,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,(R Z1337 u122 122),(R u37 (R u21 Z2716 21) 37),(R Z3994 u36 36)⟩,⟨Z597,Z1557,(R u57 Z3117 57),Z4101⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1866 u108 108),Z3568,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1106 85),Z2325,(R Z3895 u12 12),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1390,Z2802,(R Z4022 u36 36)⟩,⟨(R Z668 u69 69),Z1592,(R Z3232 u59 59),(R Z4156 u60 60)⟩,⟨Z923,Z1931,Z3661,Z923⟩,⟨(R u85 Z1168 85),(R u112 Z2411 112),(R Z3925 u12 12),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1221,Z2568,Z3955⟩,⟨(R u65 Z443 65),Z1438,Z2882,Z4052⟩,⟨Z749,(R Z1657 u128 128),Z3339,Z749⟩,⟨(R Z1013 u28 28),(R u101 Z1999 101),Z3778,(R Z1013 u28 28)⟩⟩,⟨⟨(R u1 Z101 1),(R u121 Z1271 121),Z2660,(R Z3979 u62 62)⟩,⟨(R Z510 u106 106),Z1530,(R u121 Z2941 121),(R Z4077 u62 62)⟩,⟨Z808,(R Z1760 u106 106),Z3509,Z808⟩,⟨(R u85 Z1068 85),(R (R Z2112 u106 106) u107 107),Z3835,(R u85 Z1068 85)⟩⟩,⟨⟨Z182,Z1341,(R u101 (R u85 Z2745 85) 101),Z4010⟩,⟨(R Z613 u108 108),Z1562,(R u121 Z3137 121),(R Z4109 u36 36)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),Z3574,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1111 85),(R u112 Z2358 112),(R Z3906 u36 36),(R u85 Z1111 85)⟩⟩,⟨⟨Z309,Z1422,Z2815,(R Z4031 u60 60)⟩,⟨Z677,Z1598,(R Z3237 u59 59),(R Z4162 u60 60)⟩,⟨Z930,(R u101 Z1936 101),Z3674,Z930⟩,⟨Z1182,(R u112 Z2418 112),(R Z3932 u12 12),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1229,(R Z2589 u122 122),(R Z3959 u62 62)⟩,⟨Z459,Z1446,(R Z2909 u128 128),Z4060⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),Z3408,Z768⟩,⟨Z1029,Z2043,Z3786,Z1029⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1310 u28 28) u58 58),Z2687,Z3983⟩,⟨(R u43 Z531 43),Z1539,(R u121 Z3029 121),Z4088⟩,⟨(R u112 Z813 112),(R u43 Z1783 43),Z3517,(R u112 Z813 112)⟩,⟨Z1076,(R u44 (R u43 Z2175 43) 44),Z3866,Z1076⟩⟩,⟨⟨Z258,(R (R Z1366 u28 28) u59 59),Z2766,(R Z4014 u62 62)⟩,⟨(R Z617 u108 108),Z1572,Z3204,(R Z4113 u36 36)⟩,⟨Z894,(R u101 Z1894 101),Z3579,Z894⟩,⟨(R u21 Z1131 21),(R u112 Z2370 112),Z3917,(R u21 Z1131 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1426,Z2841,Z4035⟩,⟨Z694,Z1603,(R Z3261 u128 128),(R Z4166 u60 60)⟩,⟨Z944,(R u101 Z1940 101),Z3710,Z944⟩,⟨Z1194,(R u112 Z2476 112),(R (R Z3937 u12 12) u60 60),Z1194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1213,(R (R u112 (R Z2487 u108 108) 112) u128 128),Z3943⟩,⟨Z405,Z1431,(R Z2858 u115 115),Z4045⟩,⟨Z719,(R Z1629 u28 28),Z3321,Z719⟩,⟨Z967,Z1983,Z3721,Z967⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1239 57),(R (R u51 Z2618 51) u59 59),Z3965⟩,⟨(R u42 Z478 42),(R u85 Z1493 85),(R u57 Z2927 57),Z4065⟩,⟨Z775,(R u101 (R u65 Z1704 65) 101),Z3456,Z775⟩,⟨Z1040,Z2049,Z3810,Z1040⟩⟩,⟨⟨Z153,Z1325,Z2692,Z3988⟩,⟨Z544,Z1546,(R (R Z3102 u108 108) u122 122),(R Z4098 u60 60)⟩,⟨(R u112 Z822 112),Z1860,Z3563,(R u112 Z822 112)⟩,⟨(R u85 Z1103 85),(R u101 Z2311 101),Z3883,(R u85 Z1103 85)⟩⟩,⟨⟨Z288,Z1387,Z2796,Z4019⟩,⟨Z645,Z1586,(R (R Z3210 u122 122) u128 128),Z4147⟩,⟨Z901,Z1905,Z3619,Z901⟩,⟨(R u85 Z1159 85),(R u43 Z2395 43),(R Z3922 u12 12),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1217,(R Z2562 u58 58),Z3947⟩,⟨(R u65 Z434 65),Z1435,Z2867,Z4049⟩,⟨Z724,Z1643,Z3328,Z724⟩,⟨Z989,(R u101 Z1995 101),Z3763,Z989⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),(R u51 Z2648 51),Z3973⟩,⟨Z496,Z1512,(R u121 Z2937 121),Z4074⟩,⟨Z785,(R Z1735 u36 36),Z3465,Z785⟩,⟨(R u85 Z1062 85),(R u112 Z2055 112),Z3830,(R u85 Z1062 85)⟩⟩,⟨⟨Z176,(R Z1338 u122 122),(R u37 (R u21 Z2719 21) 37),Z4002⟩,⟨Z599,Z1559,(R u57 Z3118 57),Z4102⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1868 u108 108),Z3569,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1107 85),Z2329,Z3902,(R u85 Z1107 85)⟩⟩,⟨⟨Z300,Z1391,Z2806,Z4026⟩,⟨(R Z669 u69 69),Z1595,(R Z3233 u59 59),(R Z4157 u60 60)⟩,⟨Z924,(R u101 Z1932 101),Z3665,Z924⟩,⟨(R u85 Z1169 85),(R u112 Z2412 112),(R Z3926 u12 12),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨Z35,Z1222,Z2579,Z3956⟩,⟨(R u65 Z447 65),Z1439,Z2884,(R Z4053 u36 36)⟩,⟨Z753,(R Z1658 u128 128),Z3341,Z753⟩,⟨(R Z1014 u28 28),Z2009,Z3780,(R Z1014 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1274 121),Z2684,Z3980⟩,⟨Z512,Z1533,(R u121 Z2943 121),Z4078⟩,⟨Z809,(R Z1763 u106 106),Z3510,Z809⟩,⟨(R u85 Z1069 85),(R u44 (R u42 Z2128 42) 44),Z3841,(R u85 Z1069 85)⟩⟩,⟨⟨Z185,(R (R Z1363 u28 28) u59 59),(R u101 (R u85 Z2746 85) 101),(R Z4011 u60 60)⟩,⟨(R Z614 u108 108),Z1563,(R u121 Z3138 121),(R Z4110 u36 36)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),Z3575,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1112 85),(R u112 Z2359 112),Z3914,(R u85 Z1112 85)⟩⟩,⟨⟨Z331,Z1423,(R u51 Z2823 51),(R Z4032 u62 62)⟩,⟨Z681,Z1599,(R Z3258 u128 128),(R Z4163 u62 62)⟩,⟨Z932,(R u101 Z1937 101),Z3686,Z932⟩,⟨Z1187,(R Z2434 u107 107),(R Z3934 u12 12),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1230,(R Z2591 u122 122),Z3960⟩,⟨Z465,(R u21 Z1449 21),(R Z2910 u128 128),Z4061⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),Z3410,Z771⟩,⟨Z1031,Z2044,Z3787,Z1031⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1311 u28 28) u58 58),Z2688,Z3984⟩,⟨(R u43 Z532 43),Z1541,(R u121 Z3038 121),Z4092⟩,⟨Z815,(R u51 (R u43 Z1785 43) 51),Z3521,Z815⟩,⟨(R u21 Z1078 21),(R u44 (R u43 Z2177 43) 44),Z3875,(R u21 Z1078 21)⟩⟩,⟨⟨Z261,(R Z1367 u59 59),(R Z2777 u62 62),Z4015⟩,⟨Z618,Z1573,(R (R Z3205 u122 122) u128 128),Z4143⟩,⟨Z896,(R u101 Z1895 101),Z3614,Z896⟩,⟨(R u21 Z1133 21),(R u112 Z2371 112),(R Z3918 u12 12),(R u21 Z1133 21)⟩⟩,⟨⟨Z386,Z1427,Z2842,Z4036⟩,⟨Z697,Z1604,(R Z3262 u128 128),(R Z4167 u62 62)⟩,⟨(R u51 Z945 51),(R u101 Z1941 101),Z3713,(R u51 Z945 51)⟩,⟨Z1199,(R (R u112 (R Z2482 u108 108) 112) u128 128),(R (R Z3938 u12 12) u62 62),Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

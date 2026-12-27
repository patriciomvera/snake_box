import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (lf 57349) (lf 62126769446929) (lf 6510338139) (lf 3408193)) (node (lf 44531361882121) (lf 106115557073053) (lf 9076870067985174806694) (lf 3482023)) (node (lf 10551960982613844549658) (lf 6912811079) (lf 62129856716849) (lf 10469900316)) (node (lf 1035923583082487942) (lf 62128917192783) (lf 70927023743041) (lf 126456722931776))) (node (node (lf 11074084997) (lf 1482931) (lf 140202699514015) (lf 3195211)) (node (lf 1466515) (lf 12953575611) (lf 66528037642313) (lf 3408255)) (node (lf 18143888220177) (lf 119310502125705) (lf 1859763) (lf 139648580960286)) (node (lf 1044931881915957384) (lf 6241689621) (lf 141303956119745) (lf 2064451))) (node (node (lf 1630343) (lf 1466535) (lf 123709890961569) (lf 3424599)) (node (lf 98966516703364) (lf 9371810785588751483038) (lf 909419) (lf 139647641436176)) (node (lf 303139) (lf 1925327) (lf 2056315) (lf 98967321215016)) (node (lf 7315267629) (lf 8120967257) (lf 3375385) (lf 15772418144))) (node (node (lf 110512261177481) (lf 16845873339) (lf 1062975421309026468) (lf 3457381)) (node (lf 51129237069845) (lf 1614019) (lf 1957999) (lf 16643981336)) (node (lf 125906229502117) (lf 6376005711) (lf 14093889002893577404478) (lf 13087703092)) (node (lf 7449468967) (lf 14967070931) (lf 3408169) (lf 16913317990)))) (node (node (node (lf 9518817198302440767492) (lf 106114751783057) (lf 6510338079) (lf 3547567)) (node (lf 6493974569610265067656) (lf 139100905971885) (lf 57731273498697) (lf 3252619)) (node (lf 14966595743) (lf 127007486189767) (lf 111225898279995991998988336) (lf 10603487262)) (node (lf 7046766629) (lf 62128917192777) (lf 70926620958785) (lf 136352327729216))) (node (node (lf 11074183301) (lf 1466515) (lf 53332690051153) (lf 3342667)) (node (lf 3556941843) (lf 12953575583) (lf 136904835916005) (lf 3244417)) (node (lf 53328528744465) (lf 8560226109437932765320) (lf 2040055) (lf 548899)) (node (lf 483375) (lf 186922882859028) (lf 3187075) (lf 123158724870216))) (node (node (lf 22541666164743) (lf 4362510377) (lf 15504023779) (lf 3178845)) (node (lf 2214797333) (lf 106115691421873) (lf 1958123) (lf 11274616856)) (node (lf 1351717) (lf 6241787981) (lf 16980599003) (lf 109962437656616)) (node (lf 12685025453) (lf 6510288969) (lf 3522841) (lf 139653010145376))) (node (node (lf 95118293082253) (lf 35738222026781) (lf 13208364209916567371814) (lf 3424615)) (node (lf 85837127663781805736230924) (lf 1613893) (lf 69826438291535) (lf 10469269532)) (node (lf 1026919682362613892) (lf 7449731143) (lf 141304358887615) (lf 126455917625396)) (node (lf 11879702671) (lf 6241869853) (lf 3244331) (lf 16643981419)))) (node (node (node (lf 1204359) (lf 106114751733905) (lf 8523604047) (lf 3227975)) (node (lf 1204243) (lf 9298023808194401632412) (lf 62129454243881) (lf 3473785)) (node (lf 1318945) (lf 1035941177349128326) (lf 1007667) (lf 109961766567966)) (node (lf 97318121824421) (lf 123709085573321) (lf 141304359002337) (lf 15033172035))) (node (node (lf 1006706695) (lf 4094074901) (lf 106389051217826615441096736) (lf 3375445)) (node (lf 3556974613) (lf 140200686117023) (lf 136904835915945) (lf 98965710602256)) (node (lf 106113677910173) (lf 745539) (lf 2039929) (lf 15301640227)) (node (lf 10994736881380318609442) (lf 22952001624) (lf 3326211) (lf 15772221512))) (node (node (lf 22541666230281) (lf 8120606761) (lf 13134568226422340206660) (lf 3375457)) (node (lf 32437673631771) (lf 869299194305052832) (lf 62129722662989) (lf 1597464)) (node (lf 88253503491431971867082756) (lf 100344827939109294114897932) (lf 141304224653501) (lf 11275165736)) (node (lf 15906218149) (lf 136904298930377) (lf 3522845) (lf 15301738596))) (node (node (lf 918828892453707908) (lf 106115557187741) (lf 128108608643239) (lf 3309933)) (node (lf 6936696433977169445004) (lf 6778560517) (lf 140203773452463) (lf 10469531676)) (node (lf 11745435815) (lf 100949364644900102929432590) (lf 9445881521099197104318) (lf 136351522422836)) (node (lf 16040452263) (lf 12839366271999406604316) (lf 3277107) (lf 17046683755)))) (node (node (node (lf 1089541) (lf 1466419) (lf 140202833862875) (lf 3424585)) (node (lf 10403094675) (lf 69823350956079) (lf 62129454227529) (lf 3219847)) (node (lf 35736342749209) (lf 99135754491495030974873608) (lf 2023651) (lf 10604077086)) (node (lf 128104447385737) (lf 123709085524113) (lf 141304358772929) (lf 1925315))) (node (node (lf 11208302727) (lf 103366241173668) (lf 123710025212121) (lf 3490133)) (node (lf 99516339626117) (lf 12819226783) (lf 128108474212521) (lf 126453501706256)) (node (lf 106113677893777) (lf 1794253) (lf 140754200477928) (lf 917539)) (node (lf 1925295) (lf 729161) (lf 3383707) (lf 139651399532616))) (node (node (lf 110510650499207) (lf 8120705049) (lf 130307766132901) (lf 3490145)) (node (lf 120407194837147) (lf 1153027620096835744) (lf 139104127590573) (lf 15435874328)) (node (lf 99517145063557) (lf 15906611405) (lf 1139548160517701820) (lf 16912810024)) (node (lf 1433647) (lf 8255152219) (lf 3227943) (lf 15435915366))) (node (node (lf 113809185431687) (lf 139100906021021) (lf 9076870068535266394310) (lf 3375473)) (node (lf 8117414155484147122316) (lf 918844288368394372) (lf 1144045712696787118) (lf 125354795368476)) (node (lf 15503532199) (lf 16040845519) (lf 70927023808625) (lf 13087801408)) (node (lf 35737416605713) (lf 139103322218653) (lf 3506485) (lf 17046683760))))) (node (node (node (node (lf 155655) (lf 91882494582086001678942224) (lf 69825498701915) (lf 3440961)) (node (lf 97317584773261) (lf 139101174472877) (lf 1908841) (lf 3539313)) (node (lf 10551960982613844549646) (lf 6912860231) (lf 111225898279995991999184976) (lf 136349911810076)) (node (lf 1384489) (lf 53331750412305) (lf 70927023611969) (lf 12885778496))) (node (node (lf 13221568645) (lf 12550840499) (lf 1144037465621479630) (lf 3244363)) (node (lf 1728659) (lf 106115691405471) (lf 66528037642281) (lf 3441023)) (node (lf 35736342732825) (lf 119310502109321) (lf 1126035161941164210) (lf 11274616867)) (node (lf 1044931881915941000) (lf 186923151458372) (lf 1157564759124410592) (lf 2064579))) (node (node (lf 13356032135) (lf 1564839) (lf 9445746397716005126304) (lf 3473751)) (node (lf 1302675) (lf 1581121) (lf 876643) (lf 10469212184)) (node (lf 319523) (lf 1925339) (lf 8523833435) (lf 105564391079976)) (node (lf 4094009381) (lf 6510288921) (lf 3408153) (lf 15033303136))) (node (node (lf 900812293645844612) (lf 12819325083) (lf 1062977070777794724) (lf 3506533)) (node (lf 51131384569883) (lf 1630403) (lf 69826572574823) (lf 2064408)) (node (lf 125906229436549) (lf 7449747535) (lf 14093889002893577273406) (lf 109963242962996)) (node (lf 7449468943) (lf 9224371956933029675162) (lf 3457321) (lf 139653412798566)))) (node (node (node (lf 1106053) (lf 106114751766697) (lf 69825498701855) (lf 3178821)) (node (lf 7674638247921714299016) (lf 139100905971869) (lf 57731273498665) (lf 3375481)) (node (lf 10671579279) (lf 127007083520135) (lf 111225898279995991730552880) (lf 92369580261406)) (node (lf 3288670217) (lf 62127843385361) (lf 70926084087873) (lf 16913006656))) (node (node (lf 13221666949) (lf 1482805) (lf 70925010329693) (lf 3457357)) (node (lf 29139004497941) (lf 17114341567) (lf 128108608659657) (lf 3309953)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 17114783975) (lf 1597475)) (node (lf 876591) (lf 186923151294484) (lf 3227907) (lf 125357748158536))) (node (node (lf 40133852209159) (lf 4362510361) (lf 1053968771944571074) (lf 3211615)) (node (lf 10330573015638421438472) (lf 141300197744817) (lf 1925347) (lf 12080021528)) (node (lf 55528894308389) (lf 6241755205) (lf 16980598971) (lf 123156577386536)) (node (lf 15906250925) (lf 8120967257) (lf 3277083) (lf 126459138850916))) (node (node (lf 112710479126669) (lf 35738221977645) (lf 13208337187768711561254) (lf 3457383)) (node (lf 88521223348365) (lf 6778593349) (lf 69826438291503) (lf 92369446043676)) (node (lf 1026919682631049348) (lf 5302181903) (lf 9445881521099734106334) (lf 12080472116)) (node (lf 16040468655) (lf 6510321741) (lf 3309867) (lf 16644923512)))) (node (node (node (lf 1597575) (lf 864788446912544936) (lf 6375989279) (lf 3260743)) (node (lf 3422724115) (lf 9298010295745849426076) (lf 66527500755017) (lf 3506553)) (node (lf 18144022470681) (lf 1646665) (lf 811059) (lf 123155906297886)) (node (lf 128104447402149) (lf 114912858284177) (lf 141304359002305) (lf 15033983072))) (node (node (lf 2617319431) (lf 3557072917) (lf 106390194929471084095537184) (lf 3391829)) (node (lf 3557007381) (lf 12819325087) (lf 128108608430249) (lf 105562780467216)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 1693423836756508760) (lf 15435874339)) (node (lf 1433773) (lf 22951952454) (lf 3350935) (lf 13422690376))) (node (node (lf 40133852274697) (lf 8120606745) (lf 13134568226422340206628) (lf 3408225)) (node (lf 50029859676187) (lf 1153027620231151792) (lf 62129722662957) (lf 13422362648)) (node (lf 99517413531813) (lf 14832738501) (lf 1153060609606910172) (lf 15771959336)) (node (lf 12684992653) (lf 15034163400) (lf 3440927) (lf 136354743648356))) (node (node (lf 1171471) (lf 139101174472891) (lf 131407277777063) (lf 3211631)) (node (lf 8117288054694580748428) (lf 97926681079912863791333380) (lf 131407143362735) (lf 13087506460)) (node (lf 96218610196615) (lf 16040730831) (lf 9445881518900173848766) (lf 16912908340)) (node (lf 16040583343) (lf 139103322218715) (lf 3309875) (lf 17047576702)))) (node (node (node (lf 4630585349) (lf 3959857203) (lf 140202833862863) (lf 3457353)) (node (lf 12013707411) (lf 69823350956063) (lf 62129454227497) (lf 3416479)) (node (lf 53328528793625) (lf 99135754527523827993837576) (lf 2023603) (lf 10604118046)) (node (lf 792726454291169416) (lf 1008921229322191048) (lf 141304224751841) (lf 1597552))) (node (node (lf 13355786375) (lf 103366241173652) (lf 123710025179345) (lf 3539285)) (node (lf 85771907383428) (lf 17114325167) (lf 136904835670185) (lf 9664552976)) (node (lf 123708011454621) (lf 1925325) (lf 140754200477912) (lf 16643981347)) (node (lf 128655344124076) (lf 991321) (lf 3326223) (lf 125359358771296))) (node (node (lf 110512261111943) (lf 8120508441) (lf 1062977070778040516) (lf 3514795)) (node (lf 120407060603027) (lf 565315) (lf 139104127393965) (lf 876568)) (node (lf 125906229469349) (lf 14832738445) (lf 1153060608667254972) (lf 139649252048936)) (node (lf 4228259887) (lf 6241869851) (lf 3260711) (lf 15772467302))) (node (node (lf 96217938927759) (lf 106115557138605) (lf 9076870068535266394278) (lf 3408241)) (node (lf 8117414157133615890572) (lf 1026932878448541828) (lf 70926084202605) (lf 126454307012636)) (node (lf 127004935774343) (lf 1712209) (lf 70927023808609) (lf 109964048269376)) (node (lf 62126769446957) (lf 139103053652125) (lf 3522869) (lf 16913465464))))) (node (node (node (node (lf 286727) (lf 106114751783081) (lf 6510338127) (lf 3506497)) (node (lf 114910844559501) (lf 139101174472861) (lf 62129454243941) (lf 3359091)) (node (lf 10805829787) (lf 6912794631) (lf 111225898279995991999184944) (lf 16912711708)) (node (lf 3288670247) (lf 62128917192781) (lf 70926621089889) (lf 15772155968))) (node (node (lf 10000375941) (lf 12148170899) (lf 1008928926708908190) (lf 3260747)) (node (lf 1220629) (lf 140200686117051) (lf 62129453998121) (lf 3506559)) (node (lf 53328528777241) (lf 128107668971721) (lf 17114800375) (lf 12080021539)) (node (lf 876589) (lf 1531274456746983444) (lf 1157564759124213952) (lf 17046683715))) (node (node (lf 1122313) (lf 2023591) (lf 1859683) (lf 3490135)) (node (lf 1302663) (lf 4362592289) (lf 1007723) (lf 10603446296)) (node (lf 417827) (lf 1053962173398220994) (lf 8523833403) (lf 11274838056)) (node (lf 7315365933) (lf 5973286937) (lf 3424537) (lf 136354475212896))) (node (node (lf 42333143965709) (lf 9224227824150620029082) (lf 1892455) (lf 3359079)) (node (lf 51131384602653) (lf 1728707) (lf 69826572574799) (lf 17046683672)) (node (lf 810742502202318980) (lf 5436465167) (lf 14093889002892771967038) (lf 123157382692916)) (node (lf 11879702695) (lf 1810525) (lf 3162411) (lf 917611)))) (node (node (node (lf 1204357) (lf 97318390276241) (lf 8523604059) (lf 3227973)) (node (lf 7674638256168252850312) (lf 139100905906333) (lf 66528037642343) (lf 3408249)) (node (lf 12819095707) (lf 927851487757353094) (lf 111225898279994892218925104) (lf 98966650126366)) (node (lf 7046832169) (lf 62128917192721) (lf 14167680482237615964224) (lf 139650862661696))) (node (node (lf 13221798021) (lf 3557187605) (lf 53332555735073) (lf 3359055)) (node (lf 1946361877) (lf 106115691307167) (lf 128108608659625) (lf 9663873040)) (node (lf 53330676293649) (lf 745551) (lf 2089207) (lf 13422362659)) (node (lf 483363) (lf 188022797303878) (lf 3252619) (lf 126457259802696))) (node (node (lf 13745036271621) (lf 8120705077) (lf 1876069) (lf 3293535)) (node (lf 1269787) (lf 106115557105825) (lf 2056427) (lf 12885426200)) (node (lf 55528088969221) (lf 7315497029) (lf 17114816699) (lf 125355600674856)) (node (lf 12684992677) (lf 6510288921) (lf 3326235) (lf 15301697636))) (node (node (lf 95118293049477) (lf 35738221912093) (lf 13208364209916567142438) (lf 3506535)) (node (lf 121506840682645) (lf 4899512325) (lf 110620845065368920025317422) (lf 98966515908636)) (node (lf 1368103) (lf 7449862223) (lf 9445881521099734106302) (lf 15772057652)) (node (lf 12819226791) (lf 6510321693) (lf 3326251) (lf 2064491)))) (node (node (node (lf 1597587) (lf 797232803100295312) (lf 8523603999) (lf 3375433)) (node (lf 1234013787435204627) (lf 1564735) (lf 57731273269289) (lf 3539321)) (node (lf 35736342749213) (lf 44535120437257) (lf 203417839222834) (lf 125354929586206)) (node (lf 128104984289447) (lf 123709085556937) (lf 141304358969569) (lf 15302418532))) (node (node (lf 4764803079) (lf 11363464594523139899412) (lf 106390194929471083827036192) (lf 3424597)) (node (lf 3556941829) (lf 17114325179) (lf 136904835899593) (lf 109960827043856)) (node (lf 106113677910161) (lf 1695949) (lf 141303956185305) (lf 876579)) (node (lf 1532077) (lf 1777753) (lf 3416479) (lf 136352864600136))) (node (node (lf 40134926016521) (lf 4362412057) (lf 13134550210374361710628) (lf 3440993)) (node (lf 10404369013426366930962) (lf 1153027620231151776) (lf 13429720636300764741676) (lf 15033171992)) (node (lf 95119098552453) (lf 15906480325) (lf 1153060609606910140) (lf 11275206696)) (node (lf 15906349229) (lf 16644833497) (lf 3522847) (lf 16913301604))) (node (node (lf 43432789811215) (lf 103916399665309) (lf 128108608413863) (lf 3285391)) (node (lf 8117414157133615939732) (lf 125907840344261) (lf 140203773255855) (lf 109961632350236)) (node (lf 127005338443943) (lf 14966972615) (lf 9408965512754617893054) (lf 139650057355316)) (node (lf 1450033) (lf 139103053766813) (lf 3375413) (lf 16643981424)))) (node (node (node (lf 4630814725) (lf 3557187603) (lf 140202833862815) (lf 3490121)) (node (lf 14161191059) (lf 69823216705567) (lf 66527500738633) (lf 3359103)) (node (lf 53328528793617) (lf 99135754527527676485877768) (lf 2056419) (lf 136350046027806)) (node (lf 1044931881915957412) (lf 14698569875) (lf 141304224751809) (lf 16643981379))) (node (node (lf 1171591) (lf 99517749035156) (lf 123710025179297) (lf 3359063)) (node (lf 98966516703378) (lf 17114325151) (lf 1049465172316979368) (lf 136349106503696)) (node (lf 123708011454609) (lf 1695939) (lf 136905708339416) (lf 2064419)) (node (lf 1417261) (lf 729113) (lf 3391763) (lf 126458870415456))) (node (node (lf 92918464454789) (lf 12819341499) (lf 1062977070778040484) (lf 3375461)) (node (lf 981871590655615122) (lf 581699) (lf 1067481769849749676) (lf 1925144)) (node (lf 125905424130181) (lf 15906480269) (lf 2089087) (lf 105565196386356)) (node (lf 7449485359) (lf 8255168603) (lf 3309863) (lf 15435956326))) (node (node (lf 44531361898505) (lf 106115557138589) (lf 9076843046387410583718) (lf 3441009)) (node (lf 1302559) (lf 1630279) (lf 62129856946257) (lf 10469859356)) (node (lf 15503581351) (lf 53331750412361) (lf 70927023808577) (lf 123158187999296)) (node (lf 62126769446953) (lf 1008927827197264028) (lf 3350935) (lf 139654620758136))))) (node (node (node (node (lf 286739) (lf 97318524493969) (lf 8523620447) (lf 3522881)) (node (lf 114910844690577) (lf 103915996946589) (lf 66527500755045) (lf 3391859)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 111225344864161882050265136) (lf 139648446742556)) (node (lf 2751782921) (lf 62127843418129) (lf 70926621089857) (lf 12885819456))) (node (node (lf 11074117765) (lf 1532083) (lf 1843297) (lf 3293515)) (node (lf 1677893651) (lf 12953575599) (lf 66527500509225) (lf 3539327)) (node (lf 53330676293661) (lf 7969930299079227113608) (lf 16712130791) (lf 12885426211)) (node (lf 385059) (lf 186923151458324) (lf 3162371) (lf 17047249022))) (node (node (lf 13745036271623) (lf 135252682358950) (lf 6913040483) (lf 3539287)) (node (lf 10604396678) (lf 96718788228421268288176160) (lf 1941739) (lf 286744)) (node (lf 811043) (lf 5436448837) (lf 17114833147) (lf 13087604776)) (node (lf 11879686309) (lf 8120901657) (lf 3473689) (lf 16913268832))) (node (node (lf 86321394720901) (lf 1548349) (lf 13208364209916567371846) (lf 3408231)) (node (lf 85835946946058649289785356) (lf 1859779) (lf 69826572574767) (lf 86871887822876)) (node (lf 1026915284316102788) (lf 6375989319) (lf 14093884496544365527102) (lf 125356405981236)) (node (lf 12819243183) (lf 6510321755) (lf 3195179) (lf 1925232)))) (node (node (node (lf 1597573) (lf 106114751766673) (lf 6376087583) (lf 3211591)) (node (lf 7674638256168252833928) (lf 9298023808194401697964) (lf 62129454243913) (lf 3449251)) (node (lf 8191210140627843104910) (lf 1035937878814244998) (lf 1007715) (lf 105563719991326)) (node (lf 89464347790445215167578120) (lf 101553901283135817486237712) (lf 141304359002361) (lf 13422362691))) (node (node (lf 1105927) (lf 29140480991253) (lf 106390194929471084095537232) (lf 3211601)) (node (lf 1677893637) (lf 140200686117039) (lf 136904835915977) (lf 92368640737296)) (node (lf 88521357631633) (lf 876623) (lf 2023655) (lf 15033172003)) (node (lf 876603) (lf 188022797303878) (lf 3293443) (lf 13422649416))) (node (node (lf 22541666164741) (lf 3557105689) (lf 57731139018789) (lf 3318163)) (node (lf 17044376608787) (lf 141300197728433) (lf 1941613) (lf 548888)) (node (lf 55528894341157) (lf 7315628109) (lf 141304224768189) (lf 126455112319016)) (node (lf 11611185293) (lf 66526963769369) (lf 3440925) (lf 15772450916))) (node (node (lf 918828891648401540) (lf 106115557187765) (lf 13208364209366475784230) (lf 3178861)) (node (lf 103914386137229) (lf 6778626117) (lf 110621361578709332567638062) (lf 105563585773596)) (node (lf 10846892702916925472774) (lf 7449731087) (lf 9445881521099733975230) (lf 12080513076)) (node (lf 11745419407) (lf 6241755165) (lf 3211569) (lf 2064619)))) (node (node (node (lf 106662426886276) (lf 864788446912544912) (lf 105785658228184424664121374) (lf 3408201)) (node (lf 1220755) (lf 69823350956091) (lf 66528037642341) (lf 3187075)) (node (lf 18144022437905) (lf 99135754527527676485877828) (lf 2056439) (lf 126454441230366)) (node (lf 128104984289445) (lf 114912724066449) (lf 141304358969537) (lf 15436636262))) (node (node (lf 1122439) (lf 103915996881045) (lf 106390194929469984315408416) (lf 3473749)) (node (lf 99516339626131) (lf 140200551866527) (lf 136904835899561) (lf 125353990062096)) (node (lf 123708011454623) (lf 1679555) (lf 1153058410315186392) (lf 1925155)) (node (lf 1532079) (lf 794713) (lf 3547567) (lf 16913072200))) (node (node (lf 40134926082057) (lf 8120705065) (lf 13134568226422339960868) (lf 3473761)) (node (lf 102815008792731) (lf 1153027620231053472) (lf 139104127590605) (lf 15301640216)) (node (lf 125905692598437) (lf 13758931085) (lf 1153060609606779068) (lf 136350717116456)) (node (lf 15906218125) (lf 6376104027) (lf 3260709) (lf 139653278580836))) (node (node (lf 9961593105863934074886) (lf 139100906021045) (lf 127008828350631) (lf 3342703)) (node (lf 8117414157133615939724) (lf 125907571875973) (lf 1076488969238724782) (lf 123155772080156)) (node (lf 11342766215) (lf 16040714439) (lf 2105473) (lf 12885450816)) (node (lf 62126769446959) (lf 139103322218701) (lf 3391797) (lf 2064496)))) (node (node (node (lf 10000343173) (lf 11289668610479358230546) (lf 140202699612319) (lf 3162443)) (node (lf 1269907) (lf 69823216607263) (lf 66527500738601) (lf 3383707)) (node (lf 53330676293663) (lf 99135754527527676485861384) (lf 2056371) (lf 16912728094)) (node (lf 1044928033423917192) (lf 119860928987282) (lf 141304224555201) (lf 16644595832))) (node (node (lf 1368199) (lf 103366241058964) (lf 123710025113761) (lf 3408215)) (node (lf 98966046916740) (lf 140200551768223) (lf 893035) (lf 16912613392)) (node (lf 1008894837821505680) (lf 1794255) (lf 140754200363224) (lf 17046683683)) (node (lf 3288703013) (lf 6510288969) (lf 3522835) (lf 15033262176))) (node (node (lf 110512261111941) (lf 12685107379) (lf 1044961022799544484) (lf 3391845)) (node (lf 1286173) (lf 811075) (lf 1135037413930401964) (lf 917528)) (node (lf 99517413499013) (lf 8707854109071898083468) (lf 14093889002893577404510) (lf 12080144436)) (node (lf 4228243495) (lf 14967087323) (lf 3375401) (lf 136354877866086))) (node (node (lf 44533509398543) (lf 139101174472885) (lf 9076870068535266164902) (lf 3457393)) (node (lf 10551960966121102983182) (lf 5302198343) (lf 62129856913489) (lf 15771861020)) (node (lf 15503515783) (lf 62127843434569) (lf 70927023743073) (lf 125357211287616)) (node (lf 62125695639569) (lf 1826911) (lf 3375425) (lf 17047715966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb2192c3250735 0x8fa1cdc301077e 0x6ea400c0b902b2 0xca2152c2a5055e) (w 0x1a6c32f48038966 0x201e34f863c900b 0x148423d48098c2a 0x138c2b0480b8a36)) (q (w 0x201c2e0480d8b02 0x106c20c8344901f 0x204e1dc83a69023 0x176a40ac69f0d39) (w 0x166c3be45db8cea 0x16843c548178b3a 0x206e40b87c71033 0x1f1c3c581370e3d))) (q (q (w 0xa8c15681ba903b 0xab622384668547 0x1b8436983d10da9 0x151c2c98556903f) (w 0x208e25d853e9043 0x18f4412c69f0c61 0x1c7409b8788904f 0x163c3c548298f8a)) (q (w 0x16743c6482b8b2e 0x155a416c82b0ffe 0x9fc410482f8a8e 0x20ce34f86509063) (w 0x145241ac4350d3a 0x155a342c5b90d0a 0x20de2c885470512 0x1e2241cc48d0a15)))) (q (q (q (w 0x20b43fd87fd0b26 0x20f634086429077 0x1a6c319483f8cd6 0x1dfa421c6531083) (w 0x21163a18789096e 0x1b4c36b84b50dc1 0x1dec25c877e908f 0x20cc31e48498e86)) (q (w 0x196632d86589067 0x212e16384350c0a 0xeac2e7868f0c69 0x151c2aa40e981d2) (w 0x173e34f85fe8757 0x99231ac591105d 0x54c0dd484d8a96 0x214628d823a909f))) (q (q (w 0x1562429c20b0375 0x138c3c3485586ba 0x1a7c33c48578aca 0x216e294853c90b3) (w 0x147c2aa485d8976 0x17ac327862690bf 0x14ea430c1b10666 0x89411d48638a52)) (q (w 0xdae1b583ac90cb 0x155a433c153047d 0x16cc2f6486984fe 0xa9416945ed8362) (w 0x155a435c27f02a6 0x152c0dd486d8516 0x21c60e381ba90df 0x5a2fbc69b0bed))))) (q (q (q (q (w 0xaec0dd479f8f3e 0x1984340863690e7 0x21de22a83a910eb 0x21e636f84970dad) (w 0x5e423fc52f08fd 0x21f6145823a90f7 0x1a7243fc2b50375 0x196c31c45cf8b9e)) (q (w 0x220e2c785389103 0x1a32442c4cf0ab5 0x1a7c33248879082 0x158a444c65d0ccb) (w 0xfd41a2488b8a86 0x223e2c087f4911b 0x14ea2f5c5eb0361 0x216434e48918a4a))) (q (q (w 0x12cc0bd81a090b3 0x22561fc886c9127 0xf8a44bc1c90375 0xec206dc39d01b6) (w 0x19441cec5b90c7a 0x21f244cc43507c7 0xf24369489b8442 0x227e1aa84de913b)) (q (w 0x1902450c11f0d89 0x229635188a38d1e 0x1a3c30c48a7875a 0x22ae2a3856a9153) (w 0x137c0e581d10345 0x22be14481ba915b 0x22c62dc863d0759 0x8ec457c277115d)))) (q (q (q (w 0x213e427823c9167 0x8f245ac6890c45 0x101c1d648b78442 0x18cc34d86169173) (w 0x14f245ec3171177 0x11d4213852707a6 0x135c22e48bf8626 0x9e414681ba9183)) (q (w 0x22361fd888c84f3 0x5c26d802b06bd 0x35c04c83450376 0x9e407d80f701b2) (w 0x152406d44db911a 0x1ac0338345002e 0x16c206dc88d09b6 0x72c44f44db8b66))) (q (q (w 0x56c22e81a308be 0x16d431983a28b63 0x223605b80168b67 0x1b8a44fc2270a45) (w 0x196c32248c38b3a 0x1b140be80da918b 0x49c08f86ad0d86 0x10cc1bd838d0222)) (q (w 0x1b7402182e3085e 0x219206dc6e5080e 0x2dc44d4865816e 0x232612486ca918f) (w 0x2e444d48cb918e 0x232c00b88c9119b 0xfb436181790d92 0x18f42dc865101b6)))))) (q (q (q (q (q (w 0x163c3728407075a 0x1b7c46186cd0dc6 0xc242bb804305c6 0xbf41db88bf0da6) (w 0x1524120852281b7 0x1b8c2c7842307c2 0x109c29380db06ea 0x2cc1d340db88ee)) (q (w 0x149c29c442387da 0x36e06d847508ef 0x22fe3bf82eb0ef5 0x1aca421c8430865) (w 0x20cc21948c3811a 0x232e2a681ba9193 0xa8a2e4c5b70b91 0x4c416c82d70502))) (q (q (w 0x23461c68434919f 0x1bb2469c2eb0745 0x16ac00448d5815a 0x209c45c45ab8b5a) (w 0x79416945ad874e 0x18cc1d348d783da 0x1d8c175876691b3 0x2376110823891b7)) (q (w 0x17ea46fc1750375 0xbb43d545b78b6e 0x58446e42ed85e2 0x17a62f481b08bf7) (w 0x238612a81790eb5 0x6ea311c6230665 0x9d40dd48e384de 0x9844274275850e)))) (q (q (q (w 0x19fa427c4cd0a3e 0x239632b867f8d02 0x239e1758499062d 0x23a63ea858f0fad) (w 0x23ae3fc858f0fed 0x8ea476c0ad0e01 0x8403148ef8052 0x23c60e6823a80c7)) (q (w 0x2352479c6810c35 0x136422e48d58162 0x117c17483a891eb 0x4ac09286ee91ef) (w 0x23ee288856291f3 0x2247ec8410b85 0x1d622d3c5a90b4e 0x23fe12785a982f2))) (q (q (w 0x2362480c2a905a1 0x23662e185b58b6a 0x237411d80291119 0x148a446c22104ea) (w 0x49421949038146 0x5f4446870507da 0x1d6412a882d080e 0x1dcc2bb87ef02f2)) (q (w 0x9542d448ff91fe 0x16e431e88b9105a 0xb8c29c88ff0ca2 0x11d4021852705fa) (w 0x232a2d4c0db076e 0x5f444645b9899a 0x22e406488c8911b 0x20b2064c4070b5a))))) (q (q (q (q (w 0xbf406445ad91c2 0x93c446875c8193 0x5e43a187850dde 0x1d0444686ea9197) (w 0x232c12582550ea6 0xfb4064488d82f2 0xedc02182e3111a 0x11d429385390aee)) (q (w 0x14e42ce858f0b5a 0x1712021c4750a4e 0x232445c40c98d1e 0x151c2b64475880e) (w 0x36c02185a88b5b 0x36e11088b28087 0x1d6a2d4c2bd0ae9 0xadc2ba45c5880e))) (q (q (w 0x23260bc87429167 0x22ca2efc69f0bbd 0x9ec47148b38a9a 0x23860e682909197) (w 0x1412471c0a3073d 0x1ffa47fc55f10b2 0x1a7c32e49058b36 0x105414d8562920f)) (q (w 0x25c01480169213 0xf4a485c8dd0476 0x71c0b3490d8612 0x8ec11c82d90172) (w 0x2062487c13b04fa 0xf44213853b102e 0x97c0dd48198a52 0xb541238209041e)))) (q (q (q (w 0x143c2b3425f85ae 0x244e271891188ce 0x1c343ba8915882a 0x97c14a82a90556) (w 0xc741c586b1027a 0x196c30a86a30cda 0x1904322869f0d1e 0xc043b783b30c7a)) (q (w 0x125402b853b076a 0x1d743b487630b42 0x245e294824f0eda 0x25c0b0890f0175) (w 0x6ec11d88dd0052 0x148a48cc2211196 0xd0c265879911c6 0xa9c48c8799899a))) (q (q (w 0x88429485a10542 0x7c088808e91c7 0x29404b80bb0196 0x22dc13a81c903a6) (w 0x1c3a0e9c16111ba 0xacc48ac78d122a 0x6ea48dc295056a 0xae448a41d383a6)) (q (w 0x1acc48d81d30576 0x22fc1bd87870716 0x1a8c336831b063a 0x1a3c32d85c10c2a) (w 0x18f432086450d3e 0x14ec1da83010766 0x1dec3c282950a52 0x245640b878a83a7))))))) (q (q (q (q (q (q (w 0x1dec24a805703a6 0x88412388e30f02 0x60c2138529122e 0x82446548199032) (w 0x8e248dc2d705aa 0x145c28d855508b2 0x2ea48ec53f0a76 0x83c152491f812e)) (q (w 0x8e2490c2d505b2 0x72c2aa851f038e 0x203e40780ca9247 0x2372492c27f0ff5) (w 0x249e11088ef91de 0x157a03dc07b0119 0x167c3fd492989c6 0x4ec496c2d51257))) (q (q (w 0x8ec49380970176 0x167c48c492f8442 0xa8415387fb1233 0x1fac0c18925125e) (w 0xe64045492f8f12 0x1cc3da86bd1263 0x40c022805700a2 0x1a3c2e085d30196)) (q (w 0x1ce31e86410d3e 0x34606880d310c1 0x1dc2069c8590a15 0x96c40c824f125e) (w 0x23f647e80ca9033 0xef4039c0730761 0x24ce35e8117125f 0x24d605284150116)))) (q (q (q (w 0xf449a83991265 0x29404b80c7006e 0x105446e81cf038e 0xaac3fe82a90e3a) (w 0xa9c0dd88cb052a 0x14bc12382a10fd6 0x1ca1ccc7890442 0x24ca039c4150226)) (q (w 0x1cc381813b0112 0x1ed401b803d078a 0x29404b8399018e 0x23740e381cf0476) (w 0x232c0dd87fd082a 0xa8415382ab0e3a 0x14bc12382950552 0x1fac3c487710442))) (q (q (w 0x884471824680e7 0x22435886b30733 0x2fa499c111022e 0x24c435949358442) (w 0x32c02b80510ef6 0xec431e869f0b82 0x29420a8933077a 0x91c471803d006e)) (q (w 0x31c00580bf126a 0x24c60c180fd012e 0x79c16081b50425 0x6cc0da82c08427) (w 0x12a4224847c926f 0x3bc05d49398a4e 0x24c449b816711ba 0x91c05f88e30426))))) (q (q (q (q (w 0x25c063800b126a 0x157407e85270306 0x24c645b875c81df 0x97c15082a70375) (w 0xe2c46a86b10276 0x1854318831f0752 0x236c02b863d0d3e 0x1db43b787630762)) (q (w 0xed41e88483116e 0x24c42d0853b0a72 0x31a49dc527049e 0x8ea49ec00d0016) (w 0x59c0e6893f8442 0x3ea0b4c93d02d2 0x1ac409d828100d2 0xe8c1c588d507ca))) (q (q (w 0x1854318831f0752 0x236c02b863d0d3e 0xed41e887630762 0x16843b3853b0936) (w 0x93c49888b70ede 0x24ec0c181690a4e 0x93c0c180ef02d2 0x3be20a80fd1272)) (q (w 0x24f404b8935048d 0x15b427881ba926b 0xaac123851f044e 0x22dc2d0876d0eea) (w 0x1e3249dc5271262 0x238c12e878510e6 0x25c49a80bf11ba 0x149c49e81671276)))) (q (q (q (w 0x1a6c2e180ca90e7 0x71c0e786331266 0x22fc02b88dd0752 0xf4405d877b050e) (w 0x24dc2ca853b076a 0x2fc01b803d11c6 0x29404b8935018e 0x170e07e893d0306)) (q (w 0x10f416b81c905a9 0xaac123851f0ade 0x22dc2d087750a76 0x21cc2e181691262) (w 0x93c0c180fd01de 0x1c3a077c9390a4e 0x8520b4c70d0732 0xb5c16a81eb0392))) (q (q (w 0x168409b825f0b87 0x884240876d0eba 0x60c29382470a42 0x22ec18f4873849e) (w 0xa243c548bb8752 0x5c0dd815f11ba 0xae43bc875d0f0a 0xaa406180c50566)) (q (w 0x149c077816910e6 0xea2077c183049e 0x57e08980ad11fa 0x93c40c80ef00e5) (w 0x24ac16c407384b6 0x71c052892f0222 0x105446e823b039e 0x232c38e87fd0376)))))) (q (q (q (q (q (w 0x7b415482ab0542 0x1dc411087eb052a 0x8ea0b4c25b049e 0x24b20e7c0c7012e) (w 0xfc11081cf026e 0x18f20e7c789124a 0x209c1d345df8bbe 0x5a40e748198762)) (q (w 0x96c12787890ee2 0x14435a416980e6 0x105437341cf80ae 0x32c3ff83b1015a) (w 0x178c34085c70c86 0x22dc0a481cf031e 0x10f40638573012e 0x9f40888137027a))) (q (q (w 0x7b446b82d704fe 0x120c0b681f103ca 0x14ec1e883b50a72 0x232a0e7c5290b42) (w 0x8ea2e3c27f0fde 0x171c35ac927123e 0x12a42d08221121e 0x73c29c81830302)) (q (w 0x73e01f85290b42 0x11b4439c65b0cd9 0xa0c3b948fd8c8a 0x243e3b682a10376) (w 0x57c0dd82810dd9 0x1d9c02b82eb04c2 0x12a41da87630a46 0x14e429d84af08e2)))) (q (q (q (w 0x6ea130c76d0b42 0x982238c2710502 0x60407e80c70146 0x9cc3b942618306) (w 0x4dc16b81c90376 0x168429482610e1a 0x9040e7876d121e 0x32a120c24f007e)) (q (w 0x235440742618b92 0x1dd41da84150762 0x1ac42d680510a76 0x4dc09e82930e1a) (w 0x7b416b81110276 0x6cc0db81f103ca 0x1684294824f0482 0xfc0c04241839e))) (q (q (w 0x168446b81830527 0x83c1c586b0921f 0x4ec30a82d9063e 0x57c31e86ed0d3e) (w 0x1d9c02b82eb0762 0x12a41da876f0ec6 0x14e429d8483095e 0x1c343ba81bb082a)) (q (w 0x14a415482ab0542 0x57a495c76d0b42 0xed43b1876705d6 0x14e429d84af0952) (w 0x236646c80ca925b 0x1c3435880511259 0x4ec09b813d0dda 0x235c487892b05aa))))) (q (q (q (q (w 0x93c2d081cf0482 0x22fc1d442418a52 0x24ae18083b2921f 0x243c254892d8f02) (w 0x178c34086370c86 0xf443bd8057031e 0x14e429d8483076a 0x29446e81490a52)) (q (w 0x109c48a82210476 0x5a4120875d02da 0xeca2f1c24f00e6 0x15c180818f0bbe) (w 0x5f43bd87810bbf 0x14ec0dd848307a2 0x166c13b82890a72 0xef43c2852902da))) (q (q (w 0x177e1de85de84ef 0x24be1e884b50a79 0x9043ae82770f15 0x22bc3c54277849e) (w 0x24d63c2817d1267 0x11b449dc83f0765 0x1dec4a1c3011283 0x5b42cd853b07a2)) (q (w 0x138c3c589458a52 0x9dc0c489350f02 0xef412782410eba 0x9de439861c8313) (w 0x1e2c26b88110885 0x11141d3846107ca 0x11ac08882e906f6 0x19b4065831b063a)))) (q (q (q (w 0x2942e086150c62 0x191445b869f0cb6 0x177c1d981490c7a 0x60c3c084bd0602) (w 0x120c1de87850ef2 0x15c29485950a72 0xaf42b944618ef6 0x22fc0af870f083a)) (q (w 0x5fc44684730952 0xf443bd805708c2 0x1e342ca85390a76 0x14a40b687870312) (w 0x93c120875d0ef2 0x5a42f18189877a 0x59c11c407380e6 0xe620b4c1b50446))) (q (q (w 0x73e0c181cf0a52 0xe6630d883d0765 0x1e7a230c69b0ccd 0x8ec46e80970052) (w 0xddc27c44bd8442 0x13a427588608bbf 0x1fec13f84bc89d7 0x96c03981cf0082)) (q (w 0x178e1e8853a839f 0x14a42f18241122d 0x93c0e787710b42 0xe6418d424184b6) (w 0x12a43b382eb0733 0xbf429c83c50906 0x1dc42d080730a52 0x90412d824f039e)))))))) (q (q (q (q (q (q (q (w 0x14e4257876300ae 0x1dc429485a10482 0x73e12d824f039e 0xe62120c8090635) (w 0xc6e1e28313117e 0x12a41ccc44908f5 0x129418683770636 0xb8c17e831300ae)) (q (w 0x96c3c485290082 0xf44257853c8637 0x1dec18d87868bc7 0x96c3c485290bc6) (w 0x178e04b80168637 0xb8c18d81891215 0x93c3ae82210082 0x1cc0e7825b0f12))) (q (q (w 0xb8c1e8830e8313 0x1876347867c8c37 0x14ea33ec6690a0a 0x1040c4861b122a) (w 0x1cc0e787890a52 0x11a2039c42704b6 0x109c48a41898cfa 0x186e41383b2839f)) (q (w 0x19f618083b91026 0x1b320e7c1cf0a75 0x9fc371481180e6 0x20f629485389027) (w 0xa9c23848738b42 0xeb2446c2d705b2 0x1b9420a84e311fa 0x23f615482ab0d8a)))) (q (q (q (w 0xb5412381e5112d 0x10f428f854d05ae 0x138c37285730ada 0x23f44a086dd09c2) (w 0x97a44bc301076a 0xc741c586ad027a 0xecc31e869f0c2a 0x19b4489425f8dba)) (q (w 0x1914347865b0d46 0x1b9420a83ad0c82 0xa5415482ab0d8a 0x5b40c3825e8c8b) (w 0x120c36f8645112e 0x207c18083b510e6 0x168429d84270a62 0x21d4228425f8a52))) (q (q (w 0x21ce26785548c8b 0x19aa34ec8250d39 0x1184319466b8d02 0x236c1dc83a888c3) (w 0x1cc12f48258626 0x97e03986d91022 0x5b427082fd0901 0xe2c0c785070632)) (q (w 0x105438f405580aa 0x83c446418f8ffe 0x19041d843198376 0x159a283c6a30d1e) (w 0x19822b3c56309f6 0x12a429e48118d02 0x97447048758a4e 0x186244bc23d0476))))) (q (q (q (q (w 0x79416b46198c3a 0xb6410782a28c3b 0x147c11d48e185aa 0xf94052855711fb) (w 0x115a489c3a30752 0x8ec0a4851f10e6 0x72c16c4873847e 0x155c1ac844109ba)) (q (w 0x110416c49158aaa 0x59c26781c70ab6 0x8e40a4802908ae 0x198c43989150a3e) (w 0x9fc48986390cb6 0x12a436b82eb0dc6 0x14e41da881f0906 0x14c40c184270a76))) (q (q (w 0x21ce2d086dd0a4e 0x198c20a856708ad 0x1a6c32d86c50d42 0x18cc31c82950552) (w 0xf9422083a305aa 0xa9c18c4567876a 0x2cc09e86c305aa 0x18dc02a83a90d5a)) (q (w 0x1a042f086170cf6 0x115c32f86610d36 0x1b942b3855b099e 0x14742a0854b0a8e) (w 0x1b7c1da86dd122a 0x1b8c36b814b05d6 0x14e440f84830952 0x149c29884270a76)))) (q (q (q (w 0x15643986cb0b42 0x91a18cc5f90469 0x196c18c445782fa 0xea412386390432) (w 0x6ec05982a702fa 0xa0c14282730d86 0x1b5c0a582eb0dc6 0x14e41da881f0952)) (q (w 0x1b2c02a82670a76 0x1b7436685a110e6 0x109c298825f0a4e 0x201c345405580e6) (w 0x94440986ca84bf 0x97c1d843198dc2 0x159e1dd825f8a66 0x167c16a813b0175))) (q (q (w 0x249c11d80970dc6 0x9443658221054e 0x155c1fc80ba8bc3 0x18ce00580110b3e) (w 0x99231cc2a10375 0x18cc371465b81ae 0x1b2c11085170476 0xba4193463384a2)) (q (w 0x60c48c86e28cbf 0x178436e82510d96 0x88431982470542 0x91a2f0c2510d96) (w 0x242a319c52d0556 0x1b2c36885e10442 0x8411f45e184a2 0xfc2f14661803e)))))) (q (q (q (q (q (w 0x178446e823b0052 0x94436582210632 0x1cc36886cd0dc2 0x221c1d3431980aa) (w 0xc043d945e18a66 0x1154483863c8bc7 0x111c18082eb0766 0x204e0f388708cf7)) (q (w 0xb6411d823f0446 0x21ce20a856690e3 0x8f2443c5210471 0x136c00449078a42) (w 0xa9c30e824689b7 0x128c24f87d08c3b 0xb5c15388ca893f 0xaec43f48cb85b2))) (q (q (w 0xe8c070810090ff 0x1a3c31885d30752 0xec431e86410d3e 0x91a070c3b905d6) (w 0x18f62b685d383e2 0x190629685470576 0x138c16385cf0ac9 0x186418e45cf8b02)) (q (w 0x18661c584e30a16 0x242e2b385790f0d 0x8f2489c44708d1 0xa6c2e748f191e2) (w 0x197c3da4915882a 0x181e30486068cbf 0x11aa48bc295048d 0x251e1808919888e)))) (q (q (q (w 0x247a4a4c11501c1 0x8ec11c813b0052 0x8842cf827f1196 0x1ab40ff86de9297) (w 0x167c465894d827a 0x1b3437186dd03ea 0x3ba4a7c31904b6 0x14a40e7431b8636)) (q (w 0x25120e7c94f0f12 0x24d649a878109c6 0x91c18d81d30f01 0x8842cd893503a7) (w 0x138c4a1431b8a52 0x1e1c18d878a926b 0x1b3418c818d0316 0x1e240e783d1076a))) (q (q (w 0x1904457431b929e 0x7fc46149438442 0x15cc3c3843b087a 0x60c0c081f103de) (w 0x7be2ca852903ea 0x5f423985b90ad9 0x24c4478806303de 0x88418c822b0306)) (q (w 0x14a42ca853907a2 0x15ca031c94f0f12 0x7c20e81ef08e6 0x18c04b8017018e) (w 0x1de418c803f0486 0x14a42ca8539039e 0x16540e9894f0f12 0x88418c818d0316))))) (q (q (q (q (w 0x73c1e885290d9a 0x3ba031c94f0f12 0x5c3c0803f0082 0x8ec3c38097126a) (w 0x18c3c6831b124e 0x73c1da83d10ef6 0x63436687790f12 0x8844a78319030a)) (q (w 0x1afc0ff87f680c7 0x168447182d7027a 0x7d40c1827f124a 0x3be031894f0632) (w 0x7d43f5894b0ff5 0x168447182d2830b 0x7d40c180ef030a 0x18e031894f0632))) (q (q (w 0xb5a077c7851265 0x1b7a0c2c1370546 0x62e031825503fa 0x12a436189490dad) (w 0x24d437186d90516 0x1b14241829b082a 0x73e01f8246831b 0x250c37141d3818e)) (q (w 0x1b7436f818d0dca 0x109c40f83b50a72 0x95c37085290a76 0x1b5a0c6c06304aa) (w 0x245407086d90952 0x1b0c3728115082a 0x14e436e828b1286 0x1b7c37182670a52)))) (q (q (q (w 0x6340b68247052a 0x207c0c582210d8a 0x1b84294853b084e 0x62e031825504ae) (w 0x91c49a817d0db1 0x22bc4a182b90dca 0x6020c6c2210dba 0x634371418188e6)) (q (w 0x14ec1da85390906 0x22bc371418d8a52 0x6320f7c6dd0572 0x62c0f7824702da) (w 0x14ec213881f0dbe 0x95c37082210a52 0x74a0c5c06304aa 0x636110887f012e))) (q (q (w 0x24241fc854110d9 0x10542c085070dc6 0x7441d586e283a7 0x2ec0e986e5031a) (w 0x1b7c36e86c5012e 0x249c294853b076a 0x8840c5823b11ba 0x18c12b82550dc2)) (q (w 0x30c0628016831b 0x1b440c58927031a 0xec20c5c06304aa 0x1a3c334418d8772) (w 0x62c2cd86e283a7 0x18c12a82570dc2 0x62e2bc887280c7 0x7be14182730375))))))) (q (q (q (q (q (q (w 0x7ac2d643198ee6 0x147c2b6431b83de 0x175630485d48877 0x19a6365825b0ee1) (w 0x1a3e128824f0dc1 0x7fc3b746698cd2 0x1d74039813d0d62 0xc620ffc06304aa)) (q (w 0x1db416b82d9054e 0x1d742d0807303ea 0x18c33486cb04aa 0x1ce03186cb03fe) (w 0x924366894d00a9 0x1cc12780630cd2 0xa9c0f786e283ff 0x1b740ff82d705b2))) (q (q (w 0x1b342d0805503ea 0x93c03186690492 0x22d4306405580e6 0x15ba031c2f30666) (w 0x1ce2dc81bb056e 0x21c428f84c70aa9 0x7fe13f82d50476 0x15ca15bc5790ffd)) (q (w 0x1f5218cc5710a2e 0xc422b8c7b705d6 0x132427b431185c6 0x112e173844a89ef) (w 0xe7a186c2e30619 0xb8417d439f85ca 0xbe617082f885f7 0x13e2187c2e3061d)))) (q (q (q (w 0x131c26e44f98992 0x137e26384de89bb 0x13522b9c4c90bbd 0x50c0b744d5897e) (w 0x87e0a2821e82df 0xc1a179c2db05e5 0x5040a8430785ba 0x13be26084ee82a3)) (q (w 0x224a276c4c109d9 0xedc45c45df80b6 0x21ce244894690e3 0x22b2449c2891245) (w 0x4d447048ad898e 0xdae208836a916b 0x24d218dc2cf0635 0x130427548c3891e))) (q (q (w 0x215e2bb885689d7 0x2230cc48f0c31 0x16f404a40098b5e 0x2562df80948b5f) (w 0x6c22dec5e50361 0x17c410f41b18bce 0x87e2f9821e8b7f 0xcca2f2c61f0665)) (q (w 0x189419945e78c42 0x17ce31383328be3 0xd42199c6290665 0x18b41b843518c56) (w 0x1456343851486e3 0x16ba1b8c69f06e1 0x1a6c28a45af8d36 0xd4634083508a2b))))) (q (q (q (q (w 0x2522e8c6090ba1 0x1a5c2de40958c12 0x179634b85e48b7b 0x179a0d8c6990361) (w 0x1a242ec45e78d32 0x1826344860c8bb3 0x175a306c6890c21 0x19d430945d78cea)) (q (w 0x17c633a85f08c23 0x22309c64f0c99 0x193c2f940098c9e 0x16ee2fe85ba8be7) (w 0x5a2e6c5fd0b99 0xb9400b433d867a 0xb86170801685cb 0x5a2fec72b002d))) (q (q (w 0xb9c00b42e385c6 0xcde19b801685cf 0x5a30fc747002d 0x1de400b46218f2a) (w 0x189e3d180168c4b 0x5a314c7a7002d 0x1e5c00b462b8f36 0x193636880168c5b)) (q (w 0x5a327c793002d 0x1bcc00b46758ec2 0x5600a8344802f 0xd12007c00f0689) (w 0xb2418d40138026 0xc6e25b85b08593 0x1e7a1a2c4890cf5 0x1fac0078013002a)))) (q (q (q (w 0x5e4297847c8b63 0x1a0644b82468cf7 0x1a1e26e81d50aad 0x5aa344c1e7042d) (w 0x12cc2ef819f038e 0xa4411d41c782f6 0x1a5e28f854d11e2 0x1a660ad82250479)) (q (w 0x12fc0e0834d10c1 0x1da234dc45308aa 0x1da234fc7630602 0x1ee2368c76f09c6) (w 0x8f2379c7d705d6 0x1d1e110872b82b2 0x1d863b784970ecd 0x1de63eb84970ff1))) (q (q (w 0x1e4e24b84a10f55 0x1e563ea84970fed 0x1f723cbc3bb0761 0x154a3cdc487092e) (w 0xabc16b46878d0e 0x18e2157c1ef0592 0xb6416a8209041e 0x1e9e15382d68f47)) (q (w 0x23863d181ef0412 0x8e2157c2af05a9 0x5a60b482230052 0xb5444981e70376) (w 0xc7a471c1ff05b2 0x74426e431f8712 0x21041d4491586b2 0x155c0e5886e9247)))))) (q (q (q (q (q (w 0x151c2b7486f8ab6 0x238e13f88e2924b 0x8ec01481d102cd 0x156c2ab851f0472) (w 0x88c0b4823a9263 0x83c10481ba82d3 0x222e201888a841f 0x24ce1c083850665)) (q (w 0x19c62f9867109a9 0x100e1f384030865 0x24d615482ab0e41 0x10cc2dac5b50ca5) (w 0x2516270850a8ca7 0x155a4a3c4e31225 0x4c314494986b2 0x24924a5c7f3001e))) (q (q (w 0x133c281494d8b26 0x111c2718466929f 0x254e14e856292a3 0x5040a384530e61) (w 0x255e2f6893292ab 0x15924acc2db0745 0xeaa0edc1db03ba 0xaf4492495b8b26)) (q (w 0x257e261845292bb 0x7c626481f1115d 0x258613f827d0e09 0x23724b1c27f127d) (w 0x29c2d5496584fe 0x13042af49678c46 0xd3c2284969898a 0x25b606a810092d7)))) (q (q (q (w 0x257a4b7c4cf0aa5 0xd1c2d9495f897e 0x12fc2618450868f 0x25c633586908b67) (w 0x15624b9c2a705a5 0x59c46e49758a96 0x59a4bbc8cd0516 0x3da4bcc8dd124e)) (q (w 0x544a5497b87ca 0x20142d9494b8fe6 0x25f62c783aa8b67 0x2ea4bfc1d111b9) (w 0x132c225498181da 0x237414580ba8897 0x162c3fb4983916e 0x13da4c3c78b130b))) (q (q (w 0x25244be498983e6 0x262e27089129293 0x115a4c6c94312f1 0x25fc2aa44578572) (w 0x163c2a38943131a 0xdce1b984f892ff 0xe924c6c171048d 0x11a21d2c2f1015e)) (q (w 0x28c1cf498f89c2 0x264e32c86929323 0x14ea4cac59b0eb1 0x9fc3ac49978b36) (w 0x266e1dd85e09333 0x16b20ffc59f03fd 0x14b4157499d8a5a 0xa5448842af8556))))) (q (q (q (q (w 0x18661808618933f 0x10ca448c5971121 0x125c3aa43e387c6 0x264c29949a18e9a) (w 0x268e2c982ae9327 0x20624d2c5930b59 0x16143aa49a787da 0x26ae2ce853a9353)) (q (w 0x18c24d6c3ed0ca5 0xe343aa49af873a 0x26ce27185649363 0x1d624dac29b0816) (w 0x15fc3aa49b78b1e 0x241c22f49b98eb6 0x169c30582f2920f 0x8f447881668b4f))) (q (q (w 0x182e034808e82cf 0xda4273854510c1 0x20541d685650ac6 0x47438549bb900e) (w 0xb5449082b10d5e 0x63208ec1110ea6 0x162c3aa418d900e 0xea411984549243)) (q (w 0x11e4021847a8467 0x2104402823288f3 0x47c20484348467 0x12a4224845a937b) (w 0x174e0f985d2937f 0x1b2409583cd07c5 0x270644d86eb07da 0x1d64364824b0e82)))) (q (q (q (w 0x27161f683e29387 0x1d6409588cd0dd6 0x1b241258741079a 0x2dc4d686ea938f) (w 0x2941e689c70c3e 0x92c3a0812b1386 0x5fc49c49c38d92 0x88429481ce938f)) (q (w 0x24de0628936839f 0xb0c3a9897912fe 0x26d43aa49c9839e 0x1c2c1d888c50d4a) (w 0x21fc3a7875b018a 0x8dc4e48161138e 0xf340e780410ea6 0x1d6412587411306))) (q (q (w 0x2c36482590eae 0x1d044e089c30022 0xf363ac86c90496 0x151c2c789430aad) (w 0xf3649083cc9307 0x1904239837909ed 0x14b415589a5124a 0x20f43ac84738c66)) (q (w 0x15dc4d482210eae 0x1c4045813e9243 0x208414182850592 0xdc19c83df064a) (w 0x31c49e8425007a 0x11cc01ec2290212 0x26ac49283790a72 0x1d5c3ac89a5055e))))))))) (q (q (q (q (q (q (q (q (w 0x14b4490874104a6 0x109c36487530556 0x1c62bb83cd0e86 0x7ac0e5820f0429) (w 0x4fe3a989a505a6 0x5f4278843b0c65 0x9c410788ce864b 0x1c2c35786eb0877)) (q (w 0x46c0948125023a 0x1b2208ec6c90ea6 0xf432044738786 0xb5c4d2892509ea) (w 0xa0c0f782c9054a 0x149429c89ab0ea6 0x7d4282403d8b26 0x164c4d282d309c2))) (q (q (w 0x133c24187550556 0xf9421986570cfe 0x14e401e897d1042 0x47403884270a4a) (w 0x1d0c23987590b26 0xf7c06e403d879a 0x424132809701da 0x258c4ad8925027e)) (q (w 0xaac2968221055e 0x94c3a0827f1062 0x164c2a3803d0eae 0x1d0c36487530eb2) (w 0xfc30f403d879a 0x97a038c247012e 0x1c4297874f091a 0x255a06ec2210af6)))) (q (q (q (w 0x158c21a84e70a8a 0x205432c85651116 0x125c299868b0d26 0x46c0de81610e9a) (w 0xa9c150870b0376 0x1d5406e82950552 0x1d4c4b1896511de 0x1d0c3a887450e46)) (q (w 0x1d6c2bd83cf079a 0x94c3a08221007a 0x26643ab87590d92 0x1b243ab82530e82) (w 0x11e206ec3cd0e86 0x42629384a90892 0x47629384a90a71 0x139417f836b06e1))) (q (q (w 0x16743ac413f900e 0x97e41f8466837b 0x83c16c42af875e 0x26c4357420f8272) (w 0x10d42ab854b041e 0xe743758651050a 0xf343a1875307da 0x6f43ac83e307ca)) (q (w 0xb2606e83cd0e86 0xf6164803d1371 0x22d2164c8590a05 0x49437581bd0876) (w 0x46c38581290d5e 0x1d4c3648473007a 0xf606e83cd0e86 0x149449240dd8812))))) (q (q (q (q (w 0x15bc2e985b8837b 0x91a1b5c87f0632 0xaf418c81cf0302 0xdac0d980dd0e16) (w 0xf41ff8753107a 0x14a412587410442 0x1b243a182590eae 0x1d0c12c8757136e)) (q (w 0xbac43b40dd8d92 0xf406e85c48303 0xdc62e2803c81bb 0x1c2c15889250eb1) (w 0x165c01e83ff0812 0xdc61b8852501ba 0x1c2a1e6c5970add 0xaac154875b0816))) (q (q (w 0x1d044cc80dc8877 0x1b241b8875704a6 0x23bc038893e88e7 0x171429684730442) (w 0x1d5c12987410876 0x1b2401e80dd06e2 0x3760298618807b 0x17021b8c8070765)) (q (w 0x22ea0c6c0cb031a 0x1d3c254874d05d6 0x1d2c09d891e8877 0x24fc11088ef007a) (w 0xa8440944739332 0x11cc16a88cb08f3 0x11ce4cc88dd0ea6 0x1d2c239859f0eb1)))) (q (q (q (w 0x11e446e4473807a 0xc7630a831c88f3 0xea227ac0e30201 0x186c1d445c58c8a) (w 0x186e09e88e08c33 0x10ec18083710639 0x186c35780530716 0x14e43a487550906)) (q (w 0x1d644cb83b507a2 0x1d5c2d085290162 0x1d4c239874104a6 0xc7601e874b0d92) (w 0x19f41b580a511e1 0xe2e11083e50872 0x1d62143c2870bf5 0x1d243a9838b1306))) (q (q (w 0x1d04294853b07a2 0x1d0c12c87570496 0xf43a586c9063a 0x91c14a880c8717) (w 0x230c233816d0a1e 0x1a941c5875b09c6 0xecc32188c50cd6 0x1d243aa83010442)) (q (w 0x14a429d83b507a2 0x20f4241803d0e96 0x9643ab824b0e82 0xe2e364831d0e86) (w 0x5243ac88af11b9 0x6cc241875308aa 0x2941d486371022 0x1d24175822111e2)))))) (q (q (q (q (q (w 0x1d3c254874d07a2 0x14ec1da883d0716 0xf43a5824b0e82 0x1d0c12c87570a52) (w 0x158221dc6c9063a 0x1d644bf875b0b02 0xbf4121848109c2 0x10ec2878619088a)) (q (w 0x2941d48631102a 0xed4110875311e2 0x12a43a682eb0eaa 0x1d2441e838b0e9e) (w 0x92c3a0853b07a2 0x1d5c294803d0e96 0x1b2418e874304b2 0x25dc375443b852a))) (q (q (w 0x46420a80e10eb2 0x1d6c0dd82b90e16 0x10ec4bc887f04ba 0xf443a48753052a) (w 0xf43a585290a76 0xe2c3a784a90e9a 0x1d5c1258741107a 0x1b2418e874304b2)) (q (w 0x36c493807081c3 0x91c0be8753115e 0x92c3a0822101c2 0x1d0c12c87570a52) (w 0xe2c3a786c9063a 0x9643ab89950eb2 0xf43a5831d0e86 0x1214229403d8d92)))) (q (q (q (w 0x25cc31c40e1888e 0x2c41d4431d85a6 0x10ee27081088717 0x160c1f681270865) (w 0x21a2239c3b7080e 0x201c45c44818b3a 0x17ee0ad823e8ac3 0x18e62c982850aad)) (q (w 0x13642a382830aa9 0x195e2a388948c8b 0xb52349c59b1129 0x163c0de46af826e) (w 0xe2e16d838a837b 0x15ba385c4af0a71 0x1d16292856b1312 0x117a3a5c4830a71))) (q (q (w 0xee4469480d8892 0x22561f9868690b3 0x142a45ac4b10a79 0x102421948b983fa) (w 0x232e0bc819e9177 0x25ba470c58f0a75 0x1452490c45107ca 0xddc1864957845e)) (q (w 0x16a24b7c47d08f6 0x56c45b45a98a5a 0x1bc613e86f092ef 0x12cc4c4c05f033d) (w 0x26660f584f8932b 0x26a60ad82230471 0x91a429c20510a5 0x14bc44f49b18a5e))))) (q (q (q (q (w 0x23462bf88d0913f 0x19ea4dbc28b0ddd 0x4ac45049b98892 0x6ec13c89749143) (w 0x2a405a84da92eb 0x4c00a864c9383 0x1f724e1c6dd001e 0x26724e4c4930942)) (q (w 0x9740dd499d90fe 0x7562ab855303aa 0xf062c483c10865 0x272e014801f0335) (w 0x18724dcc4ad1371 0x23141d849cd8a3e 0x21cc41f83ae939f 0x25c2fe43af8602))) (q (q (w 0x5c445789270476 0x88439b81cf048e 0x13fc4aa49d18a52 0x15640ad84cf0e72) (w 0x274e39b88af0472 0x354071807f058d 0x40c080807f80ee 0x17544e982b90e12)) (q (w 0xccc32385cb0b76 0x15041b183b10be2 0x142b185651116 0x1ca40d681a7000e) (w 0x274414a82210e6a 0x10d41a4865d0bfe 0xe74328843307ca 0x1fa06ac4070b06)))) (q (q (q (w 0x17c419985cb0b76 0x10cc1a4836507b6 0x69c0038005086a 0x1639a8729035a) (w 0x1ce439889470e65 0x14f424184b70962 0x40c0808005076a 0x181c2ea81d30cb2)) (q (w 0x50c35386a30d4a 0x16205811f0b06 0xeba003c9cb0e8d 0x1cc43968733078a) (w 0x12dc25d84b1082a 0x50c01b86c70342 0x1cb41d7873280ff 0x69e0a184bb0962))) (q (q (w 0x166c397800501a9 0x105429481a70a72 0xf0c4cb872e800b 0x1cc408c8005076a) (w 0x17f404b86990d8e 0x1e294800700fe 0x1c8c06ac2550d8d 0x1c9c384873f000e)) (q (w 0xae40f681e70576 0x14f2003c295054e 0x1fc0028197076a 0xb0c08c82c102d2) (w 0x1cc411c82950a52 0x31438486c70486 0x88411d80970bfa 0x1cdc00388af124e))))))) (q (q (q (q (q (q (w 0x3b449840058aba 0x11e416c80bb00fe 0x90c00287270b3a 0x25c2fe80c50e12) (w 0x22bc49382210476 0x25fa002c737000e 0x22bc11c887f02a6 0x1fe1108737000e)) (q (w 0x1603f80050e7d 0x1c8c15080d50e4d 0x140b0815b0376 0x1cdc00388af0472) (w 0x95439140058442 0x1e393800513a2 0x1a03fc9630d8e 0x17f4363892704fe))) (q (q (w 0x140e7807f012e 0x1e0e489ca800b 0x22a03fc2a71319 0x11aa045c08d01d6) (w 0x2360a381430602 0x11a2002c0050e79 0x3ae39980d589c6 0x51c0a082eb08a9)) (q (w 0x1cb425980ea834f 0x1a2c4028665034e 0x50c1e585330d1a 0x1cc42bd8483028e) (w 0x64c319873f02b6 0x1cec110873d12ca 0x1c9a075c739000a 0x1cec075819384b2)))) (q (q (q (w 0x1b1a075c6c7000a 0x3ac39181ad84b6 0xc72075c0050e76 0x9fc39b8153032e) (w 0x2594075872f0b3e 0x15439141978e7a 0x3ae075872f032e 0x65e39881a70e59)) (q (w 0x1b1a0f6c97108d1 0x1cec075872704b2 0x258c39e40eb800a 0x7c0cf431d8e4e) (w 0x11e40c9436582b2 0xdc0cf81a1046e 0x1cdc12183650bfa 0x1b1c07580050e76))) (q (q (w 0x259439e4193812e 0x17f40ac82590e4e 0x25c0c98247007e 0x1b1c002873b0442) (w 0x138c0f685328327 0x1cc424387390af2 0x17f401b819f02b6 0x50c04b824506ca)) (q (w 0x14b439f80eb028e 0x64c1e3852f0e66 0x3ae002873b0d8e 0x64e0bb809f018d) (w 0x1b1c00282590e75 0xe62075c0eb063a 0x6b439d417d82fa 0x160758723000a))))) (q (q (q (q (w 0x3ae1fb84dd0aa9 0x6720d6c16111e9 0xd5417c41ed82a6 0x14942ca8538848b) (w 0x51c0a180d4863b 0x50e2cb853881ab 0x22ea1ccc26f1351 0x93c39143af8236)) (q (w 0x1c9404687330962 0x22240d343c7800a 0xf2e1138246834f 0xfde00282530e49) (w 0x75e1ae81d709b9 0xd7639d83f70d8d 0xf4436383c70e59 0x199444084230e5e))) (q (q (w 0x2cc11a85f50bf2 0x51413382850dd2 0x26ac00287250282 0x25520a0c4830a52) (w 0x1c8c31b84b71022 0x1c94058824f074e 0x133c3638483000a 0x5042ab855507ca)) (q (w 0x65a0a0c5290a72 0x35439984af0952 0x1a1439f86670cba 0x5142a085470a2a) (w 0x1ce40a08483028e 0x1cf41ae85290a72 0x1cb40d3808c81ab 0x12dc25d87330e62)))) (q (q (q (w 0x14a429c84830962 0x2341248722811b 0x1439280d50e4e 0x92c363408d86ba) (w 0x167439380050e4a 0x161ae808d0e7a 0x155a046c4070761 0xef436340d587f2)) (q (w 0x81c03d4005800a 0x506297817c80f7 0x227a0a2c2270cb5 0xe2c36741478a96) (w 0x65e2c9864482fb 0x50a0d3c52511c1 0x121c48c41438a4a 0xe2e243891286bb))) (q (q (w 0xf321e3c52f08ad 0x12144a843cd8a4a 0x115e2a3869687ef 0x2522235c5811369) (w 0x164c43544798a8e 0xd161dc83448b97 0x19c20e3c00b038d 0x14bc19245f1897e)) (q (w 0x17f62cf861a864b 0x4fa30dc3b91185 0x14b41b5413f8822 0x1916203889886d7) (w 0x302338c3c50c31 0xf2006c0bd001a 0x163c23c40bd84ae 0x71e02d81c68183)))))) (q (q (q (q (q (w 0x206212bc349068d 0xaec19243478776 0x4fe1bf813e864b 0x1af21bfc5830c89) (w 0x1e7a23cc75700c2 0x3da34bc75700b6 0x25921a9c35306ae 0x444c0435782a6)) (q (w 0xfac19940118016 0x255c1d446c787ce 0x156c0eb80fa8dd3 0x169e00285a683af) (w 0x21f2384c5170a71 0xfe437747238a3e 0x15241fa886c8e4b 0xea44e086c68e4f))) (q (q (w 0x2572394c00511a6 0x12dc0ce472d8a5a 0x119e18084668e5f 0xadc3fb4731888e) (w 0x151c2968522856f 0xce019816e8e67 0x192e2f3864b082d 0x1cd620484070e41)) (q (w 0x1e4c3e8849d0f65 0x1ce62c287f68e6f 0x17c239dc1790c65 0x17c6281850b0382) (w 0x159239ec8351251 0x134c43040d381a6 0x1422a8453069a 0x150c206855e869b)))) (q (q (q (w 0x1e4e2c8872c8e7f 0x20d621a83490865 0x13aa068c00501a1 0x1434d44eb800a) (w 0x136e00284da8d37 0x222d5c0050b55 0x142f54009800a 0x17b600285ec8bd7)) (q (w 0x16f22f4c0050bd1 0x140d845bd800a 0x218600288608363 0x26ea435c00512cd) (w 0x144e0487d800a 0xe3c1cd84ec800b 0x2184317867303f2 0x20d428083630bce))) (q (q (w 0x77436784c1086a 0x12c425b87ca83f3 0xb1c1db81f8871f 0x17dc40386590c02) (w 0x159408f85f50bf2 0x102c2b185451116 0x1b620fcc29b0b06 0xf4125846b02f2)) (q (w 0x158432845f58492 0x13b41c18369086a 0x194a1b4c40b0aca 0xda427483838d8e) (w 0x47c0ce85f50406 0x92401e824b0d9e 0x19cc2f785ed03ea 0x159426081dd0362))))) (q (q (q (q (w 0x160c20585630a8a 0x13a43ee41b18536 0x6c4258838309ca 0x7740df85ed076e) (w 0x1b3c2a285650982 0xf40fc82350292 0x23ec08f824b0492 0xa6c2c1840b0ac6)) (q (w 0x6fe12586de8363 0x74304814f05e5 0xea41c4862310c2 0x216c1da884b106a) (w 0x13040df84e709ca 0x1b3c2a2888b0aca 0x180442085630496 0x160c16386050cb2))) (q (q (w 0x173c1c487ac803b 0x1f440a784ea837f 0x212c41a81bf0fba 0x160c16386050cb2) (w 0x1ecc2e787ac837f 0x12dc25d81bf0792 0x15940d8801d0962 0x8d436785451116)) (q (w 0x92c124803d03f2 0x102c2b188fb023e 0x92c370829b0b06 0x92401e401d849a) (w 0xccc2e6896c8363 0x194421a883506c6 0x130432388070baa 0x1b3c1d880a90166)))) (q (q (q (w 0x159444585630a8a 0xa6c2c1840b023e 0x12ec2f187dc837f 0x92c0df41dd8962) (w 0x11ea00ec3b7003a 0x6fe2248179095a 0x1b4c36f830107ed 0x12dc25d86d90dae)) (q (w 0x92c35181d30962 0x1b7a0e9c01d0362 0xc4c44e84350712 0x86c11a41f98816) (w 0x68c2f680050292 0x1844998871060a 0x8041da86ad086a 0x1b7c42d81f703f6))) (q (q (w 0x102c0fc86d307ce 0x196435188a30b6e 0x6c416381f50d4a 0x92c36d81d30d9e) (w 0xa6c00e86a70c0e 0x10ca002c583023e 0x1ab20fbc583076e 0xe2410086d300c2)) (q (w 0x6841db84350dbe 0x7dc00286d902f2 0x7d412581b103a6 0xa6c3538607058e) (w 0x7435286590b06 0x92c370840b023e 0x17640b74005849a 0xe24285401d8bd2)))))))) (q (q (q (q (q (q (q (w 0xbac119866683a7 0x194a0fbc4470e62 0x6020fcc40107ce 0x162c3fc4181888e) (w 0x160c3e142038f92 0xcca101c2030b02 0xfd44e1421b89b6 0xbfc18b423387f6)) (q (w 0xde44e1424986fa 0x164c4d2892507be 0x9fc4ad883106b2 0x1932179c2ab0a5a) (w 0x12cc2ef81a100be 0x684010819c85ff 0xd8e28f85528043 0x148428d84b308f5))) (q (q (w 0xdf61de83b086d3 0x1e2a1c1c87f0ae9 0x13342aa43c98b0e 0x14bc0df440b898e) (w 0xee01d830c89d3 0x13ae311860d060d 0x1db2276c51b11dd 0x16743f7456184a6)) (q (w 0xd0c19d83fc8b9f 0x1334263855300aa 0x1d4c3f7840b050a 0xa4e14982468677) (w 0x6e43f785c70815 0x178e11082928687 0x13342aa85c70ac1 0x15863f784c70372)))) (q (q (q (w 0x1e622f4c25b0ea5 0x14bc23d45ed8442 0x1f6c0bc84c90996 0x132e29589a48993) (w 0x1b722f7c0550079 0x134c00e45f584b2 0x17de1108246803b 0x70e0e181c508a5)) (q (w 0x17b20e2c5251105 0x248c33345ed8a52 0x17d62fa87ea8bf3 0x180647384fd0e61) (w 0x8e22f6c5ed0ed9 0x64423146058a36 0x2741cf4191832a 0xbac1808670832b))) (q (q (w 0x18362e7883c8c13 0x119a317c80911cd 0x1cf4328850f0cca 0x138c1c4848f086a) (w 0x92c2f64671880e 0x17b636e860d0f0a 0xcea306c0090bb9 0x19ce2e785ed0962)) (q (w 0x1db437f80ab0c11 0x1fbc1a1840b050a 0x12dc3e786730fb6 0x1b742f684bb0f62) (w 0x239a055c5cf0676 0x1f3c25887db0602 0x1f9c25d87b1096e 0x10bc32a88a90bda))))) (q (q (q (q (w 0x10e43e0858b0712 0x1d140d383ff076a 0x12c405587850682 0x17b43f384bb0f62) (w 0x1334263855307ca 0xefc203842e8677 0x210442c43418712 0x138c1f287310cce)) (q (w 0x13342a9833b0fe6 0x12c43ed8483098e 0x12ec3d884b70f9e 0xcee3f785ed0fce) (w 0xcec29a81a70fdd 0x1b721a1c5ed0ea6 0xefc338440b8256 0x1e142cd87c10816))) (q (q (w 0x1ec425887db0156 0xcec2bb87e70976 0xd0c3f985ed0ea6 0x95436e433b8fde) (w 0x2ae05587850676 0xc0419dc8a71251 0x102e47281d28687 0x115221cc5bd0cdd)) (q (w 0xd720a6c14d05e2 0x95c286435d860a 0x5b4123425789a2 0x1fac2f486dc8b7b) (w 0x123426445cf8156 0x2ac2fa44c98906 0x1e142cf85608bd3 0x1b7405587eb0bd2)))) (q (q (q (w 0x1faa2b0c7ef0f82 0x173c3f380ab0992 0x2941f285e08993 0x1db44b185c70ab2) (w 0x132412c82530f0a 0x131c0dc84cd0fde 0x15841e787e70b0a 0x2ae36e80ab0fd6)) (q (w 0xc620dcc3490a19 0xa5c2f543498b32 0xaa416b42978532 0x24a428784688533) (w 0x8c17c43cf89c6 0x179432483f085f3 0xdb41b0850a87e3 0x2e405b862086c3))) (q (q (w 0x132620e8792898f 0x133626d83050765 0x1bec3f086570fc5 0x25ac1d1450d8f7a) (w 0x16fc342456185de 0x6be26184c5035e 0x253a2dfc27f136d 0x21b42ac87870aee)) (q (w 0x2ea2e7c78d0a8e 0x17864b189650052 0x2b40a486f1047d 0x1ddc1d48455014a) (w 0x201442082db05be 0x167c1fc81d685bf 0x96c01e41d78276 0x17a62a0855e8bcb)))))) (q (q (q (q (q (w 0x240416c859f0e25 0x4ec38945ed84fe 0x13243ba45f58262 0x182638687730eca) (w 0x75a10fc009043d 0x167c16c41d7850a 0x173c377462184fe 0x1b922e7c78b0b7e)) (q (w 0xbce36586e305e6 0x1bb431cc5470c71 0x19562f286d48c93 0x1b3232bc57b0acd) (w 0x195c179466f85e6 0x2f432a85e50d9a 0x258c3e3465780aa 0x1a9e2a289528ce7))) (q (q (w 0x2672363c9630d95 0x2ac43f46dd8156 0x1bfe392877c8de3 0x1543be86730ec9) (w 0x1c960528251017a 0x2ac37181ef1041 0x1d9441887c68ea7 0x20c4372476d8f92)) (q (w 0x1e4e4b187748f0b 0x1ffa3ccc2f30f0d 0x94432b47938f26 0xfc41a781b88caf) (w 0x25320dcc36107ae 0x1dfc1a7c52d0556 0xf5e2cf87c886c3 0x1ec62c985910ef9)))) (q (q (q (w 0xf5e3d883d70f19 0x151c2c985a90e1d 0x1ec6396870e8b53 0x1ec449a852d1299) (w 0xd261a487c68f83 0x1f3e29682ab0add 0x1d923edc3670765 0x1f9e3e3877d12ca)) (q (w 0x1e143ba85930f81 0x102420386e30d9a 0x94432b83ff0bca 0x19523c2c3e5017a) (w 0x16143cc465580aa 0x101c05e87851336 0x94432b85e50caa 0x1d742a387ce8cab))) (q (q (w 0x147422d47858eea 0x1c9639286548f33 0x1e123e0c9630d99 0x1f3e3ba875d0b26) (w 0x101c37180bd0f82 0x179432a80a50e4a 0x946128865707fe 0xa920b2c4d902c9)) (q (w 0x2ac0dd42a58156 0xa8e05582a28377 0x233a2e5c0ab0b95 0x2ac18d46558156) (w 0x9e605582788637 0x11c213ac0ab04e9 0x2ac06d44718156 0x195e055888c81b7))))) (q (q (q (q (w 0x612392c0ab1025 0x2ac0f741858156 0x1f0605588ae83df 0x250a039c0ab00e5) (w 0x2ac48d47eb8156 0x3e055800e8fdf 0x1e8a3f9c0ab11c5 0x2ac43747a38156)) (q (w 0x4e05580129013 0x25fa00ac0ab0029 0x2ac4c148138156 0x216605589a29097) (w 0x17f21b5c0ab06d5 0x2ac10745fd8156 0x75605581d4841f 0x25d2429c0ab10a5))) (q (q (w 0x2ac1c1486f8156 0x2ae05588de8707 0x171a128c18304a1 0xac418c82d509e2) (w 0x4dc362487f8b32 0x9f416a48818daa 0x1ffc43f87e09107 0x1df243fc7c70e3e)) (q (w 0x1f3c3b9476d8eda 0xe0c2e987c08f9f 0x151c444c8f10476 0x15ba445c2210a5a) (w 0x151c41b852d0de2 0x1b9437188378b22 0x252a446c6cb0daa 0x1b221c8c3950722)))) (q (q (q (w 0xcca1cac2510bca 0x256405382ef099a 0xeec1d283a70746 0xeec39c85329133) (w 0x1cee110873a913b 0x201c44c878b0fc2 0x2274346868b1082 0xe543718401080a)) (q (w 0x171c16a44018ffe 0xac4110852d0c3a 0x1b1436a88810b32 0xab2202c6cd0dca) (w 0x192c1b3836d1276 0xeec1d1895905de 0x1144268858c8c3b 0xecc16e864b05de))) (q (q (w 0xeec20b86130d56 0xdb41564417888e 0x1a34299841706ce 0x210440386651022) (w 0xeec30e86310c6e 0x1664158888286cf 0xaf44d8436d8266 0x1cec38788c90442)) (q (w 0x207443f44178fba 0x14cc20b83c90c27 0x192a20bc2510776 0x201c1d182ef0fb6) (w 0x1a34345884105be 0xffc1dd8367082e 0x17740d4816e85bf 0x11a41828009043e))))))) (q (q (q (q (q (q (w 0x87a1b3c447055a 0x13bc0d481e106ba 0x24c266867706ce 0x145433283a5074e) (w 0xeec346868b1082 0x1a120d4c44704a2 0x87e223866506ce 0x1e1c38d836d0e01)) (q (w 0x5b4319435d815a 0x24d418c84e108d2 0xc640b6898a86cf 0x1c3c29682bd048e) (w 0x1994342821906ce 0x15dc1ae83a70c62 0x1f0c22383bb0a66 0x1a2c40381a88633))) (q (q (w 0xd220d4c22b0632 0x87c270878b126a 0x14541d283a70126 0xeec346868b1082) (w 0x171a10fc44704a2 0x24d414c82d5040a 0x15dc1e4881d0e3e 0xeec0d4821f0a66)) (q (w 0x184c3c541a98456 0xcb419883dd0352 0x10143ff83ff05be 0x23720d4c401072a) (w 0x8841b5815304f6 0x2560678094843f 0x1f1c16fc599043d 0x10241ff878b072a)))) (q (q (q (w 0x1dca0d4c7ff0352 0x2c43b9431984a6 0xc6618c86e2865b 0x153442941a98352) (w 0x1d7412986cc8663 0x1dd412986e48693 0xb6413d82a486bb 0xa9416a427b85ae)) (q (w 0x9ec102820b0b8e 0xd9e413892a84f7 0x1b8c2fd80ad12c1 0x1b9a1b6c0a50faa) (w 0xe962fa86f7026e 0x6a61ca81a906d9 0x171a1b6c577043d 0xdb415b43dd82e2))) (q (q (w 0xe541ff81a91336 0xcb619686e28353 0xb5416c820b0549 0x6a60d4831886db) (w 0x1d0c42484ad1259 0x6a43c544018efe 0x6a41ff834e8353 0xa8c42982d0880b)) (q (w 0x54c1118131082f 0x2b411f823b0e0e 0x16143fc44cd814a 0x1cd4266899b09df) (w 0x2b40eb8706899b 0x1aba2a6c6e5014a 0x110a309c721126a 0xfe409d87270722))))) (q (q (q (q (w 0xe1c03283508723 0x188c2c682ef09a2 0x1c1c04885ab0d52 0x14c3dc83910bc2) (w 0x23641d98035009a 0x184c209840f022e 0x18dc40385fd0d82 0x15341d3899b0c62)) (q (w 0x9fc26683d70f92 0x101437287a506ba 0x6a41ff83bb089a 0x56c4b24117872a) (w 0x45c20287d706ba 0x214a08bc1a9072a 0x8fc11d85cb0446 0x9cc429435184fe))) (q (q (w 0xa9442982d686bb 0xdb41418273070f 0x152c07543918b26 0x224c42988090732) (w 0x3ae13f8621040a 0xb6416a82a110a5 0x7bc42987a6880b 0x1bba207c40504e6)) (q (w 0x29405684139136 0x1ec2266c3490d9a 0x10241ff899b0aee 0x54c1b544cd899a) (w 0xf5c11087eb11ba 0x1d0c1ff8349099a 0x6a408b878d04a2 0x6a60ae819e822f)))) (q (q (q (w 0x64a266c7eb127d 0x89c1328247020a 0x1c320c9c52d0376 0x1b8a132c6c50162) (w 0x12e448344d184b2 0x134408b454d82b6 0x16ae256880c8b1b 0x172e36a80b10ec9)) (q (w 0x5c431382751001 0xaf412380c50186 0x270a309c2210a5a 0x294444461d89ae) (w 0x14b436f85871336 0x96411086e50a8e 0x16362c6811707fe 0x1dba0b9c173033d))) (q (q (w 0x1b2a325c6df0162 0x19de46a86c30166 0x1d9c342c0b10dad 0x1a403584dc8d53) (w 0x200a355c0fb0ab2 0x1b2a1c9c3930612 0x1b0612686af84b2 0x1b02390c4610e61)) (q (w 0x251208bc1170b1a 0x8423f837b03ea 0x16360bc84b31006 0x184e38f86130e09) (w 0x173c3d884e10b51 0x5dc12345a99062 0x56c26e86f1066e 0x233446e855902a6)))))) (w 0x14b4110828b118e 0x3378a8e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,4685909879624235917343),(3,6973648475517619445893),(4,1823994134176776196),(6,12080873621),(7,119860593524869),(8,121506840617095),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(14,2292182188181463694130599703142406),(16,1044931881915957381),(25,1324083581899038729),(29,113263121064073),(30,1376296),(33,1121523314164293729),(42,1843241),(49,2150183033198643116711202311913476),(56,74355948470780806523027496),(57,77380661402821424854696095),(61,62870599741582824055120008),(63,1107991623152033961),(69,62870636581021727692275848),(70,188025011970136),(74,15975105564858216775699),(85,1040433780048076967),(94,11275280449),(96,1148557009912176828),(100,3449113),(104,2150128559605231334346751075393563),(105,2596462900193605457090606491222064),(106,9445872513899069669533),(109,139100369043604),(110,2596462900193347130604433499693073),(112,13134590746619634556964),(116,27807802878564067291856908),(117,77380587521253595392843936),(119,864795044452089920),(132,1121527164602982497),(139,4649124500410815209564),(142,140754200355045),(159,15237582624165078884425),(160,1071984270167023791),(161,140204444549313),(162,9224227824150619873437),(163,1139537714486067387),(166,13134550210374361489413),(168,10773132750418941878276),(175,3246933218791918870536),(178,76473302878739515617616004),(179,8412530547011919970436),(180,1026924081684324520),(183,1324083581899038726),(185,8560077473055761301639),(190,186922882850869),(192,31435871794171488485277716),(194,9445746381770133438623),(196,2596428236965737314760591606677542),(197,572023680713687071),(198,28413003716681125148655624),(199,139654889455711),(200,8707894634869595381927),(201,631424984909879374930603483297),(202,14631461013),(203,1148557008569901229),(211,140204713124056),(212,8560320667435773526149),(214,9335097462319832539309),(215,1860206555610644498),(216,11274821685),(220,500916914047728736808634654312452399169564),(221,12483674284),(222,1148557009912316094),(223,1108016365720871081),(225,13134550210374361653293),(226,140204713124072),(227,8523422693281852891271),(231,136901949825159),(233,911162558709727164257830248496),(234,9445872513898734149806),(235,9335079445720085012628),(237,14093889002891697856559),(238,1121524411662204999),(246,8560104498502420471974),(247,139101174472878),(248,1139542110049312935),(251,33249297426095926753697845),(252,4722803382067185057812),(255,9335065917328211574932),(257,139653010169921),(263,9445602263833949479057),(265,9371810785588147454110),(269,262470492037476332790507159556),(271,9445881505703014080681),(281,1139532215585316888),(288,103669226351078687398985736),(290,130305551278212),(292,99135754568064471581401156),(296,8121024553),(299,8458675967281456266927013980905520),(303,12654961887705280823366),(304,15975276702193544232968),(306,98966649946133),(314,103915996954781),(315,2941257),(316,139100905914525),(317,9445881489759290073248),(323,125906229502109),(329,9076834016644946051240),(331,14905541226988472623148),(332,1153027619291398303),(337,106115691282591),(338,140200686117036),(342,13208364209916567396422),(343,33249297426094277889032262),(347,139654889218169),(356,115759370103550851404333136),(367,9408852909566773862569),(368,108311694327940),(369,109411205955716),(370,116008275722372),(371,124804368744580),(374,125357747904517),(377,106111328223256),(380,112163609419913),(381,125358017388676),(383,69822882466588920370053144),(387,12027736546106405347334),(390,113263121064070),(391,126457260597382),(392,126457663250566),(396,16912908409),(397,76171514145718916993065096),(398,140204444549345),(399,812122821762973238486863740936),(402,1153061707843117231),(406,16912908309),(408,1148555906642223273),(409,15053020595190753755202),(411,9408979009256023203997),(413,316951037953344632224653967430),(414,113809252466820),(416,106390195064589518612693065),(417,316951037953344632224653967433),(418,56631627423780),(419,66526762467348),(420,105565196853312),(422,3969686470582679748221268326546125840978395172),(423,140204712902849),(424,9408978994412616229012),(425,7564052382712339865754),(427,1139516820744937641),(430,1139516821281841321),(432,9408979013656820613184),(433,1153060608667254963),(434,8560104494653659848837),(435,187473645469769),(436,8781690621112601616550),(437,1153061707239014572),(438,9445881489759759835296),(440,27716681798),(441,139654017458350),(446,22952001561),(447,4685909892269961912352),(449,9408965512754617893036),(451,77380661164110853260517536),(453,13208413752811003355174),(455,1121524411662123108),(456,1148557006153785504),(457,69823103940122639177228424),(458,11275280488),(460,1031430430090764457),(461,1540287703919870025),(462,27716730968),(463,14631461010),(466,869283245211238428),(469,1153061709319864508),(471,106390194929469984315007001),(480,106389936675054052161626144),(483,127005539819679),(484,1135012667871666289),(485,135252682432678),(486,9408965514402811355326),(487,7748766872353378643851472991404070),(491,1157564200911634496),(494,869298644079419559),(497,4722803383716721393696),(504,262472305979671133941301526556),(507,13208440776058035019846),(512,103371754624535253031059496),(513,106390195064580722116984864),(514,1153027620096778400),(517,874024357531165756010856521776),(519,1153060605781156000),(521,9334917291941223202844),(523,58337607609941672504590495),(529,1531277205525930013),(540,1643872141999194156),(541,1121523316177100897),(549,15436906723),(555,9408969986663605567636),(560,2941269),(563,13208364209916567371849),(565,115457101755155197662339103),(568,106115557081245),(569,1585336894332870685),(570,38690312137562603112677408),(571,140754200363239),(572,9150490359409638965264),(575,1071984270166769830),(576,9335178538107838931125),(591,125352446599209),(606,1116996073828696184),(611,8412530535465772695652),(612,140204712927391),(613,9408979019154983493822),(614,1153061709319413908),(616,16912425025),(618,1639370194458083372),(621,1842008532686258180),(622,130307430383788),(623,138554371571884),(628,130857387729065),(629,2150187984958800258232302042628102),(630,135802303979653),(631,1143985232308805729),(634,708130115659372115452030607389),(635,131407076245678),(636,139654017433774),(643,25703465048),(646,77379738772830982207438876),(650,229256362475570),(678,8449514117048363720852),(688,107606942200102012205072461),(691,70376865202270),(696,138553767559237),(697,139654017376430),(710,500934029643254321497061058547104789438568),(723,247610980104290664207699984388),(724,4103684246585232621653605783636701338411450396),(725,1040457421158686884),(726,9445881522749001547966),(727,1878028534149185555),(728,1117012568181407864),(729,1878059875465732164),(730,194069977038868),(731,3547445),(732,140204578291884),(733,3350799),(734,135252682358823),(735,1139514621720789020),(737,77380070868302693309612176),(738,32644834507279763644121108),(739,106115557138606),(740,3547417),(741,123157382692885),(742,3350811),(744,3547421),(745,135255970693295),(746,3547423),(747,3285285),(748,3252519),(749,3285287),(751,1040442026653720711),(752,1139516820744798354),(753,9076834016645147377832),(754,11275280409),(755,14499618272979467206722),(756,14094442946197835333726),(757,1819512527466643500),(758,76471679349086047502598174),(759,1843368),(760,500916914047738640329096488782097111679042),(761,14942340130748496445506),(762,869283249305419806),(763,135252682383526),(764,197368243322900),(765,1031427680908943508),(766,139103321989265),(768,59489605721532379004811555042629328966),(770,135802303979684),(771,3547457),(772,810717208602116126),(773,62870636653085369849487496),(774,1328598175166021636),(776,3285319),(777,9408974484215112646684),(780,48383209799700),(781,572019281995833382),(782,9335119980317432725528),(783,756685010740740136),(784,9335065917328211706016),(785,14610298737421724516418),(786,864771401797632064),(787,138548264091780),(788,1143994578694602878),(789,80273342496880),(790,1035908187637710950),(791,103669558451027056335069254),(793,140200686010534),(794,1148557008301686972),(796,1148557007965921437),(798,77380661420849018577502383),(800,1153061709319389359),(802,4722938493354541449248),(804,77078356043831939894247452),(805,12080513045),(806,80273342496792),(807,1008886589873487968),(809,38689205319407381657157652),(810,1153027619291390109),(811,1153027619291398301),(812,3514721),(813,75564874335441879278280861),(815,614083549154545128489636921413),(816,103366240837765),(818,3383655),(820,16644472873),(821,3481959),(823,69273527943192),(824,316951037621258199602670673952),(825,1008912431550988384),(826,810728206269186100),(827,12080873493),(829,1044962122311188649),(830,56631023443988),(831,3481969),(832,623996135822102931948101140628),(834,125351036887061),(835,9445872513899271258316),(836,864796143695265936),(839,16643432489),(841,9335178538108174377117),(843,74960817064825511073480744),(844,1031423831812767891),(845,484579372508127609298420768501293839138852),(846,3137877),(847,1035937877538168884),(851,14093889002891697938463),(852,125356405981205),(853,5132068668660404439587100711616657),(855,98964167204916),(858,103366241173660),(864,12080586817),(867,1139516818529353752),(872,1035926878865449012),(878,1153061709319880876),(884,1032544755960121347877407989797),(888,17114325164),(889,1144039663100477509),(895,9335047902374241239068),(900,140754334720232),(901,1153058410315178185),(912,12581174911410442641481),(913,1139548706582012052),(914,105015844151461),(916,462801633332184017381191570540257448730630),(917,815249400431542405),(918,1153061709319749791),(919,9187509969790390550692),(920,13208364209916567396425),(921,1148557008368713906),(922,139648580722783),(923,125357748330601),(924,138547123134561),(926,21270224100669843269107834645945909280),(927,1720445434923434075),(930,77380661420850670529659086),(931,99517144924293),(933,140754200477801),(937,1148538864211968024),(944,1026919679208005684),(950,8265132206215576158260),(956,1144039658134380649),(962,77380587507735645993304116),(969,1144020418157330484),(970,138553766912105),(971,22952222814),(972,1130533264413204676),(973,126451958227045),(975,1116972980930379896),(977,1153027620096704657),(992,139100905971886),(999,999898081778991156),(1011,1008896482927444020),(1013,1153061709319479477),(1015,9445602264933125587089),(1017,77380587534764394274947232),(1024,846776247090651269),(1025,69823140833611887920095368),(1026,3416421),(1027,3383639),(1028,9445872497403912134830),(1029,1071984270166614182),(1031,12654862768925824942088),(1032,3481957),(1033,9408979025202096021672),(1034,3383679),(1035,1157564209166024768),(1036,51683221241876),(1037,141303955062848),(1038,1134995623226376222),(1039,977347096280104984),(1040,1148557007965921468),(1041,1153058408301666473),(1042,12544812889798481444884),(1044,9150310206077084893214),(1045,141304358969408),(1046,141303955308608),(1047,1153061709319733436),(1048,1148557007965921461),(1049,2892119),(1050,106390194929471083827011616),(1051,9408979012007554154677),(1052,911162559004888583535002779696),(1053,141295700869184),(1054,17181909224),(1055,2941271),(1056,3416405),(1057,103065648925530853865095200),(1058,8597047495454515265576),(1059,1049404690586468376),(1061,1148557009912299701),(1062,9334908288592877338778),(1063,9261116804849248575636),(1064,135802303979668),(1065,106115355779241),(1066,9335178522163913654413),(1067,945863870582062508035707240510),(1068,140204712665248),(1069,16712007896),(1070,136903694819497),(1071,1153060608666992819),(1072,262470492037476332793191841836),(1073,17181909208),(1074,103366241001619),(1075,846776247359185044),(1076,9445872513898734166197),(1077,2150158270771006118223683948429316),(1078,9445872513898734067869),(1079,9335115471767049961629),(1080,188025011970118),(1081,1612345298226061350),(1082,136904701681880),(1083,31435797993684394429415444),(1084,125352446599192),(1085,1071984270166769833),(1086,4605278129172223807062872598278588722674384940),(1088,869283245211238424),(1090,1153060607593250925),(1091,124807187701924),(1093,1148557008100040852),(1094,8191345229920737853464),(1095,1116963634611683393),(1096,140204444418241),(1097,1153060604975915181),(1098,77380587633862830483792076),(1099,76169411045732989051043988),(1101,139100368904340),(1103,1126026915603955899),(1104,86867928686625),(1105,3449175),(1106,3137879),(1109,9445881522749001547998),(1110,9298226493818341236872),(1112,227055460089926),(1113,9408947493956987871391),(1114,1121531562649387177),(1115,12148048020),(1116,911162558709727164256689332265),(1118,103064763441275221303672900),(1119,1026930679088717888),(1120,9335097462319832735908),(1122,3514711),(1123,139100368904339),(1124,1040437078246555688),(1125,1044962118485704840),(1126,139100368904325),(1128,871548175221081539510446325777),(1129,1531279404817907785),(1130,98966515687445),(1131,1153027620096827559),(1132,3394597243923630030856),(1133,1026930678283411508),(1134,12617949348),(1138,3023201),(1140,1157562008733728868),(1141,141303955308656),(1142,85769423364117),(1143,103366241173637),(1144,99517749108884),(1145,3481929),(1146,9335097462319832473764),(1147,102767254987942251570331668),(1148,864776896871931929),(1149,14093889002891697963059),(1150,138001327235220),(1151,2596462902913799258717260348112944),(1152,869298093987987615),(1153,1126035161940902035),(1154,1157564758922895486),(1156,14093889002893577035807),(1157,7084121747984577445952),(1158,1040454673789214919),(1159,102767107283366575902031892),(1160,7748766872050519959116362566647870),(1162,130307430523045),(1163,135251876954175),(1166,77380587629359780008001717),(1167,10470203524),(1168,7221171720673890716718013046562884),(1170,9445881522749001416894),(1171,12617949317),(1172,115457138711704186299146334),(1173,188023401283657),(1175,1121531562515243209),(1176,77380587534779238151790760),(1177,123314603042287727034376258),(1179,1144019871287582855),(1180,1121523316177813670),(1182,1294469),(1183,12617949332),(1184,4058752127208102871078),(1199,1603340298196131876),(1200,106115557138460),(1201,139101174407316),(1202,139101174407332),(1204,1720445434923409502),(1206,47525620721578902731620967879989755922),(1207,74357498236005667636035718),(1209,1153027620096835759),(1211,125906229469332),(1212,1026924081281597608),(1213,6936696433977169379421),(1214,1148557009912430780),(1218,138547122937921),(1219,138551351058529),(1220,8560194566646207381637),(1222,1107989973884592297),(1223,13208945174268498165798),(1224,1786067),(1225,1589841045326987352),(1226,8523301078498788278405),(1227,1139547611433017560),(1228,139654017433777),(1229,576527279736979476),(1231,7748766891393960289271083610914886),(1232,1026913082138239016),(1235,436900846807261204),(1236,1031427681311695017),(1237,1139547611432943809),(1238,38689205319405178875781140),(1239,22884892760),(1240,127006345150630),(1241,115457138711699237825658942),(1244,127008962560169),(1246,106390194929467784755159071),(1247,1121526065091354820),(1249,119860593524760),(1250,4722803383716452499485),(1251,1121523316177813639),(1252,126451958227017),(1253,792726454291046533),(1254,9445863504498644082848),(1255,28790472792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a419b82590d85 0xf941ff83950c26 0x19fc21483ed0812 0x45c21585330d22) (w 0x56c2d544298776 0x1b5412c876c8857 0x16a6214811707ca 0xaec378827510cd)) (q (w 0x94441b87588b9f 0x1cee12c878a8e4f 0x1cea31ac7eb0c69 0x1c9c446883705be) (w 0xf941ff84290b52 0xa041c342df822e 0x9c62cc836d04e2 0x42c13c82070111))) (q (q (w 0x22603380f301f6 0xb7c1ff86af0f9d 0xbf44dc869e8217 0xb7e15d81d48503) (w 0x189a1b6c2530da9 0x10a638f8387818a 0x1666099813b0e1d 0x1b34138c13b04e1)) (q (w 0xd3c36645a98d86 0x94c12687278dc6 0x16e2085c10b07fe 0xd3c3a1473b8416) (w 0x56c46e476d8eb2 0xae415981ba8f4b 0x1c1c46386288f4f 0x23bc39a83ed018a)))) (q (q (q (w 0x17823d8c22104fe 0x3ac09d87db812e 0x1ec43e483d7101b 0x1e343ff87750f26) (w 0x4ec142840487af 0xa661ae82988f63 0x1d6c08b825307ad 0x96408586e504a2)) (q (w 0xea2085c10b0dca 0x56c3554117917a 0xa2c11d823f0a3e 0x24fc052834686bb) (w 0x2b41a343d78b7e 0x1ce42df893e8d57 0x294056876f104f 0x19bc2b383470b0a))) (q (q (w 0xf042c489928b0b 0xf061dd81110b0a 0xf5c2c2c7390acd 0xe443b943d78d56) (w 0x19bc1eb83490d57 0x159a1e0c3c1072a 0x1bba1e0c3c10b12 0x209a1ebc831066e)) (q (w 0x5dc2b380c7012e 0x1c1411081310c66 0xf941ca83d70f16 0x19243b9458987da) (w 0xfb41f285890eba 0xf5c2c245898782 0x1d722c2c3ed07ca 0xe542c485850d56))))) (q (q (q (q (w 0xcdc36145858782 0x9641ca86cb0dc6 0xf041f283ed0b0a 0x82c0c943378216) (w 0x64e15582d3040a 0x64c1428677068d 0xe4437185470b26 0xe541a482530dc6)) (q (w 0xa140c943498456 0x1b0c2a388590b26 0xe5412986cd0dc6 0x42c19b834907da) (w 0x1d7219bc337049a 0x15aa1a4c78b099a 0xdd6188837506ee 0x24942d683790849))) (q (q (w 0x10960a988dc8783 0x23c07d820704f1 0x1d722b5c39700d6 0x226c3e3458584e2) (w 0x1c12138c2710eca 0x2b4138867706a2 0x15dc052866f0692 0xcdc0858567068e)) (q (w 0x16143b24271872a 0x64c19882d28693 0xcc6155827d080a 0xf5c19883c90f0d) (w 0xe5406f857707ca 0xb4a198c3950692 0x9ec2e381930e76 0x884155863302e2)))) (q (q (q (w 0x151c3f5855684f7 0xd261f2827b0f16 0xc94193804106e9 0x11402981ef0ec6) (w 0x64c358843f087a 0x151c2fe83910196 0x1f3c3b982e90226 0x1bb43b283a90c12)) (q (w 0xd24365875d0cee 0x172442083310a5a 0xec42bb86470c7e 0x9c41ca83bb0ace) (w 0x159a089c3370216 0x96436f42718216 0x44c138c2710b0e 0x2dc05c864c8227))) (q (q (w 0x8a433a43258d86 0xcdc1b681128663 0x25610e8094866f 0x5ac10ec0370335) (w 0xd8c49e80c709ae 0xb340b886410452 0x270c0c981ef0506 0x106c20c85470722)) (q (w 0x1c9c37183e5083a 0x1b342d480b3068e 0x8ac2b382530aee 0xcdc089810b072a) (w 0x6ea089c113049a 0x13bc2b343378542 0xd461298774868f 0x44c08583470f91)))))) (q (q (q (q (q (w 0x1ffc4068792868f 0x9443ad85670aee 0x1b941a382530eea 0x42e089878d0216) (w 0x294056889b0e0d 0x42e138810a8227 0x9c636686c70dc5 0x42c2bd84070acd)) (q (w 0xd8e209878a868f 0x54c037851f10a9 0x8fc07d823b06ba 0x5e44d8435d9002) (w 0x35e06b841686db 0xb44105837581ea 0xd6c108806e8793 0xa8c1ba80f105a2))) (q (q (w 0x75c0c7406f81ae 0x1c12037c06f0e26 0x56403786f703fe 0xe942fd823f02a6) (w 0x22040ff406f92c2 0x1bc05686d50dc6 0x16641ae406f814a 0x2b42df86ff0dde)) (q (w 0x1bc3be86cd0f16 0x258c40e406f814a 0x3ae2cf80ea83af 0x10a21adc6d50dc6) (w 0x5640ff871f0186 0x1cac21441ff847e 0x9fc38f82210186 0x75e0eb867303fe)))) (q (q (q (w 0x7fe40e85f50fb5 0x193c42980991099 0x8842f6827f02b2 0x1f1c3f380c50552) (w 0x13b42de40998e26 0x24427180bb0716 0xecc02384db09d6 0xccc06f81210196)) (q (w 0x95c0dc82eb05e2 0x201c332867f0752 0x1a4435f85c91082 0x84434a868d0d16) (w 0x2404299899b03ea 0x1f543fb82b70552 0xeec07587a10e3e 0x104420684150aba))) (q (q (w 0x1e94110835b0216 0x272c04b84288373 0x9bc2e3885302e2 0x7fc04c80eb0372) (w 0x10542ae806f03ae 0x2661ca83470216 0x1d1c06280c30c49 0x884477891e81d7)) (q (w 0x1774019838a8373 0x19942f980cb0802 0x1a2c1f785c9100e 0x138c299899b0d2a) (w 0x2ec1b287870af2 0x5c41e38781012e 0x1bbc0dc87c103b2 0x9441dd81110266))))) (q (q (q (q (w 0x3ac1108411081a 0x105438787770d9a 0x25c31241b98216 0x75e11088ef018a) (w 0x32c07380811071 0x1a442e485d10cfe 0x48406685330d2a 0x1acc087857909c6)) (q (w 0x7d410381e90f0e 0x1e0404b80bb1396 0x1f043d38171078e 0x99c2df828b0512) (w 0x88407581b903ae 0x1df4366878b0e1e 0x15741dd806f0132 0x10541ff8347072a))) (q (q (w 0xa64202406f8216 0x2662cf8081826e 0x1d943ae87730e1a 0x10541a3839500de) (w 0x258c382406f8216 0x39c09d840481cf 0x2b44b085670aee 0xd1c05282710ce6)) (q (w 0x21a2073c39500de 0x25ca075c27f11fa 0x21a42a581bb10a6 0xf9415b827f06ae) (w 0xeec2b388190aee 0x39c1ca810b0aba 0x2b41b140e780de 0x39c485410f814a)))) (q (q (q (w 0x1ec2037c06f0216 0x62c3b740e78b3e 0x1d743b980990e1a 0x42c1a3806f0eca) (w 0x152c0dd406f872a 0x62e10582a28243 0xa0c13988530309 0x6e61538336830b)) (q (w 0x193a0ebc9b30ed1 0x1d1c0f4c0c3018a 0x314061864c83ff 0x9be36282578e8e) (w 0x10541ca806f04b2 0x138c36f42898216 0x1f040ec816f0716 0x136c04880bb11de))) (q (q (w 0x2ea048c221060e 0x5e4259809706ca 0xccc04880628533 0x179c30785f30bba) (w 0x6448f409185b6 0xa6418286d88033 0x104420686d30122 0x1b644dc86d68123)) (q (w 0xbf4048892b05d6 0x199440383bb0766 0x42c12886e30032 0x1a2c1f880df04b2) (w 0x10344cd834b080e 0x2941d482db0822 0x15f4299868d1082 0x1bc14483bb0216))))))) (q (q (q (q (q (q (w 0x1bc2be8567072a 0x111c2b040198216 0x6fa048c8051082 0x6fe29789b90ae6) (w 0x6600c86af00dd 0x1be3c080990fc1 0x5aa144c2530dbd 0x264366406980d2)) (q (w 0x6214cc6c50dc6 0x94c00c424d849a 0xadc14c86d4856f 0x42c20a8407049a) (w 0xa661a583f0849b 0x159c128824d0079 0xc0412083ac849b 0x1b8c07386cc8483))) (q (q (w 0xade11580b10cee 0x9342bc82890031 0x176431140198216 0x15e43f2410b82de) (w 0x1f344dc87d8849b 0xecc4af82fd060a 0x26412c87828513 0x1efc38c86db0fda)) (q (w 0x20542af8407082a 0x13141dd85330d16 0x6412887510982 0x1f62126c019049a) (w 0x13040b6817908d2 0xbac22842f18986 0x119c3ec89b90f9a 0x1d4426184c1097e)))) (q (q (q (w 0xc1a19bc2510032 0x176c308816f08d2 0xf9441b87ec82df 0x5bc0d780931336) (w 0x102417e87bf066e 0x91c15e87190766 0x1454403866505e2 0x14cc346868b100a)) (q (w 0x6ac19784c50776 0x9443a884c30982 0x88412687f10a5a 0x24e1ff80190ed6) (w 0x5be3c185870fc9 0x6ae3f88577043e 0x6bc2eb81510511 0xc0008805100e))) (q (q (w 0x14cc049868d0d16 0x6941dd83ff0356 0x1dac12682510ea2 0x18cc0b740018032) (w 0x23143cb40038442 0x159c00182f10cda 0x1dac12887510002 0x600c824d0fe2)) (q (w 0x6400082530db5 0x195c10284708003 0x8843404003880a 0x9d43d3898c8033) (w 0x884294823b11e2 0x314061879e8127 0x5be3a3809302a3 0x696495883f10e5))))) (q (q (q (q (w 0x1b444a041ab8ec6 0x1da4294892f0502 0x6bc0d28766835f 0x12c44b741af8ed2) (w 0x12ec1e8853c843f 0x1c0c05686e0849b 0xc5c13b83f684a3 0x1da434f876711b6)) (q (w 0x1d8c25884b706f6 0x9343b7883d0886 0x1dcc294859b07f2 0x4099816f0ee2) (w 0x1c3444d871e8267 0x4cc0ff876482df 0x2b400b413382de 0x56406282570186))) (q (q (w 0x7fe0528221047a 0x7fc37380ad04dd 0x105409980a50cee 0x4ce1ff80a5080e) (w 0x91c0b88275127d 0x8843fe852d0b9e 0xab441f892a83ff 0x95e18987690d3e)) (q (w 0xc7213bc3d11045 0x16541b54281896e 0x226c0ff88f10ffe 0xfe416f42898442) (w 0x1dcc0de85910a8e 0x414487710eea 0xaec39a87c88513 0x8ec13a8171048e)))) (q (q (q (w 0x8840ff85290126 0xbc6174832885bf 0x15d41cf833f09ed 0x239428543078a46) (w 0xaf40de8772865f 0x1dd43b284090e1a 0x414482df0ee2 0x44c372428987fe)) (q (w 0x1c1c05686e485bf 0x112c4818306866f 0xe0c00c85d302f2 0xcdc22b888b0de2) (w 0x25dc128852911e2 0xb0c05280010442 0x4cc144867707fe 0x226c3fd4133814a))) (q (q (w 0x94400080a5068f 0xebc3e3435b8002 0xe842b8824d0dc6 0x5bc3ea850f08aa) (w 0x5c412382950ac6 0x25dc44d809304ea 0x524110823b0a52 0x11521aec0a5116e)) (q (w 0x22521b1c7d50ae2 0x112c29189910672 0xd8c2cd883d0962 0x14a411085410a1e) (w 0x5c06186e686c7 0x9bc14a80ad039e 0x9341b189090ac6 0x22dc0ac814912ee)))))) (q (q (q (q (q (w 0x194446286a506ba 0xec431f8805100e 0x1f1a00bc0a50a52 0x1c4a137c70508e6) (w 0x1b521b1c6e708e6 0xb1a1b5c6f7015a 0x22844de87010a02 0x15941b1836b08e6)) (q (w 0x5c412382950572 0xd7400b826f0f82 0x181c40286510d4a 0x191c31f8807118a) (w 0x14a411d82670762 0x4cc052822106b6 0xeb441f83f6802f 0x12dc3b4869f0ece))) (q (q (w 0x166c3b7883d0962 0x14a40998773049a 0x9be00080170ee2 0x30c09780890ce9) (w 0xa6c353896c86b7 0x184017835b0e1a 0x1ac443587630b9a 0xf941c483811266)) (q (w 0x20d421a88d10806 0x29c057812b07c6 0x175432886a50d96 0xec43238807118a) (w 0x1dbc06f875f014a 0x12c43b4435b8ee6 0x1d8c1e986710a7a 0xd6c3b2435d8eca)))) (q (q (q (w 0x19dc00b813304de 0xaec3ff4017802e 0x9be13a8171048e 0x226c0ff85290476) (w 0xb921adc2210002 0xd8e22585230146 0x1bc40e7824702f2 0x23c40ac833708ae)) (q (w 0xd6c1288529116e 0x294000822112ee 0x183401943378586 0x69412081e10096) (w 0x2bc3af876904ae 0xc7425886cb014e 0x1d9c13b876311b6 0x1dc40c182810b2a))) (q (q (w 0x1dca025c7750002 0x1dca057c3d3034e 0x12ec0f0c83d0b1e 0x1dd402580af0483) (w 0x4cc00b83370ee2 0xf7431240178002 0x3143d380c3048e 0x258c3fd404b8442)) (q (w 0x226c13e878a8267 0x1bba18ec2210476 0xc7413880ad12c2 0x9c605282210476) (w 0xcde09d85a10005 0xf4c1bac4bb1079 0xcdc3b9859d1356 0x1dc433b85290eba))))) (q (q (q (q (w 0x1fc2e3427184e2 0x20f425d80ae8717 0x1d743ba8597066e 0x400b8270815f) (w 0x9c60008346802f 0xd1e20a81510e39 0x15941b783db0531 0x1a9408181010752)) (q (w 0xa6c08c85d51082 0x1c74323863f118a 0x1e740a8881906fa 0x1e9c13a84248533) (w 0xd1c14c43958572 0xa6606f8001084e 0x32c1d483150cbd 0xdfc2e4884106f6))) (q (q (w 0x1041be86470c7e 0xf540958407006e 0x1b843cf82990f8a 0x5c13880b70172) (w 0xfb42da42718002 0x1d1c0a8429988e6 0xdbc287869a862b 0x24243538565068f)) (q (w 0x201435282c70206 0x5240ec86070baa 0x191c31f88c504ce 0x8ec11e87c107d2) (w 0xa6c3fd881906fa 0x48c18a871d082a 0x8844bb87d30dc2 0xc5600087030f3a)))) (q (q (q (w 0x32423480330195 0x3262ff86030cca 0x624341803304c1 0xb1c14b84d30a0a) (w 0x176427184470192 0x3a2019c6230be6 0x1961f782ef00ca 0x32620684110065)) (q (w 0xabc1f483030065 0x111c03280c91032 0x3743da84b90fa6 0x81c3fa86bd09c6) (w 0xd944e587df03ea 0x1f040ec8171078e 0x60c0a888ef04ce 0x1b84091879d0442))) (q (q (w 0x438180010ff6 0xdbc018821a8067 0xea42b2801b019e 0x1a9406581010206) (w 0x23142e485d51082 0xfbc1f486470c7e 0x105414d881906fa 0x1b8409180330e3a)) (q (w 0x5c1388703062a 0x8e2019c0010f3a 0xaec378827502a6 0x2e43cf8177048e) (w 0x14b411081ff016e 0x19600080330ffa 0x148c44583e11321 0x14b4110844b0ff6)))))))) (q (q (q (q (q (q (q (w 0x1fea064c00112ee 0x26c415d80e98f82 0x411080c902f2 0x3261618457127e) (w 0x5c4477800101d1 0x2ec49e82bd048e 0x3242968221012e 0x401987fd00ca)) (q (w 0x15941ed83468067 0x40408189090d4e 0x175440286a5058e 0x191c31f88c50c0e) (w 0x5bc40c837d0232 0x1b8c3ea87a1031e 0x7640b88247052a 0x24c0a4826704ea))) (q (q (w 0x25dc44d88b70476 0x1962ae85290442 0xe540f3821d018d 0x88413a8171048e) (w 0x2dc11b80938a52 0x148c0b881208193 0xb9c31382e5048e 0xd32074c0c50f4e)) (q (w 0x143c2a184e709ca 0x1a9448486a70aca 0xec431f88c5100a 0x1b5c36284150dbe) (w 0x101c06941218d9e 0x684389837b03ea 0xba425d824d0652 0x1c6c43b871109c6)))) (q (q (q (w 0x1c5438b84470302 0x1f403b40d38a52 0xccc1f885bb06fe 0x78c1b782db0696) (w 0x40c1d4856507b6 0x210435280cb0202 0x18fc46285c90baa 0x46440c837d0c8e)) (q (w 0xbec1c94077882a 0xf4c3448999066a 0x14f40d0847f0b36 0x34c03ec4b1107a) (w 0xa5409080770e3e 0x73c0bb8041006e 0x54c07480c7005e 0x32446e87a50292))) (q (q (w 0x5c03280b70172 0x37c29482c30442 0x16e2032c55d0066 0xb94123852302e2) (w 0x3143d3862905ce 0x9342d2883c82df 0x6260c087b90976 0x169443b824d0de5)) (q (w 0x12c441e847d088a 0x6263eb81890fc6 0x21c042897b1031 0x1c94344873504c6) (w 0x93419481a10f92 0x21dc3dc82e90976 0x2160a484470302 0x624042807d0fc5))))) (q (q (q (q (w 0x10401b86f10fae 0x5bc06381cf02ee 0x23743d2814902a6 0x2dc29482210192) (w 0x1941ad807d8172 0x19601982c3002e 0x105448488a506f9 0x12ec0cc830f01a6)) (q (w 0x148c2a0854f107a 0x8ec4bb85290896 0x21645b81490442 0x166c48683210619) (w 0x20f429e81a108fe 0x28c04280878962 0x86a042c529018e 0x6c067836f05b6))) (q (q (w 0x40408183a90aca 0x175442086a50196 0x191c31f88c50b92 0x20641be83ef07d2) (w 0x34c20a811900ee 0x10401b81a10962 0x4842e98085005e 0x225c12e87c10e4a)) (q (w 0xb0c14a82430f4e 0x23c411d89770a52 0x19445b81490442 0xd8a042c0170066) (w 0x33e0b88179109e 0x56404281cf048e 0x8844bb88b70476 0x1e9a042c0330a52)))) (q (q (q (w 0x1fda003c243000e 0x1f1c12687b70c36 0x1f0438287e10532 0x91c0b6817102f2) (w 0x2ec493893d000e 0x88400b8085012e 0x21603280330a52 0x148c3dc854f06e9)) (q (w 0x8843f1844b0302 0x28c04387d70a52 0x1f0439286290ba6 0x91c00c825d0de2) (w 0x884478823b12ee 0x14a445b81590292 0x8ec4bb8529019e 0x6645b81590442))) (q (q (w 0x12ec3f181810f71 0x1c943eb81a10962 0x5dc01b825d0de2 0x23c40a48019039e) (w 0x8844bb88b70476 0x2ec00380c68033 0x54c3784087812e 0x21c49388dd0c52)) (q (w 0x25c2948221048e 0x1994222898e810f 0xffc31883071166 0xa043e340a3874e) (w 0x69433e87d507da 0x6ec2dc80a2819f 0x1f1c0e483ed07c6 0x1edc25d824d0346)))))) (q (q (q (q (q (w 0x184c3f08123019e 0x7c07e87ff0dc6 0x8dc3e08627127a 0x5b404b85290442) (w 0x21c121817902e2 0x21400b82c30032 0x189a00fc03300ca 0x18a417382e50e66)) (q (w 0x25c110801f124e 0xcc03280850032 0x2ea00fc0170586 0x7c005c0970016) (w 0xcc16180170032 0x225a00fc08500ca 0x72019c23b0f82 0x26cc1e780e1053e))) (q (q (w 0x54c0dc89b10fbe 0x1a9c3fa82390292 0x2314402866b0d4a 0x10541be863f0c86) (w 0xbc0bb86330ffa 0x1c7409980b70f3e 0x8840c181510dc2 0x9f43d287d31002)) (q (w 0x7600087890002 0x20f423f88570f01 0x243c2b284bb09c2 0x18fc46288410d4a) (w 0xa54387841506fa 0x73c0bb80c50082 0x31a032c6cd0c4a 0x1940dc81cf01d2)))) (q (q (q (w 0x1960a985290442 0x5bc0dc81cf018d 0x1e940a9806500fa 0x14a411080c911ba) (w 0x7418e80b9016e 0x1fea00ec01f002e 0x1e2409980970bc2 0x93448740658002)) (q (w 0xfb431f877d1082 0x1c3c20a881906fa 0x23c40ac804b0d9a 0x25dc45b80190476) (w 0x6637785290442 0x1c123817101dd 0x2c06380bb124e 0x14a41108019012e))) (q (q (w 0x6e44c6400780ca 0x88411d88f10b8e 0x8841c540198a52 0x12c49380ba8097) (w 0x14a40038019012e 0x5c00f801d00ca 0x32c0188102800f 0xec432385c90baa)) (q (w 0x1c3408c841500ee 0x1dca00cc2950f4e 0x64365401d851a 0x1bc200cc0df003a) (w 0x1c00c8775003a 0x57447b4019802e 0xdc43b38631096e 0x1dc43b1869f04ae))))) (q (q (q (q (w 0x20cc468401f8002 0x101c09586b10762 0x9340108765040e 0x43b8801f0976) (w 0x1c3414d80768063 0xc2017c02f018a 0x82018c76f0da2 0xc4258880b03d6)) (q (w 0x1b2c01786750063 0x1dc429480170376 0x148406f8001000e 0x1d8a032c2270452) (w 0x1d9c368807784ae 0x67439784b10976 0x91c03281cd0392 0x1c00087710a52))) (q (q (w 0x9e43b940658032 0x1c032807d82e2 0x138403b876680cb 0x1b7425884b70976) (w 0x74147858f107a 0x1dc42948247044e 0x93446d401d8002 0x21043b283a90502)) (q (w 0x1dd403e801c80ef 0xb0c003801900ca 0x12ec0d587668033 0x7ec163401d896e) (w 0x21843b3811f0386 0x143c1ec84e907e2 0x138436884e509ce 0x15942b186a70696)))) (q (q (q (w 0x210440286a50752 0x191c31f88c50c0e 0x1d7c20a88190762 0x1b407840658ede) (w 0x1e9c08681070cea 0x19438680c50186 0x37c0038017052a 0xc43b8406d8032)) (q (w 0x2622018c5210002 0x1b4400f407d8976 0x6ec0aa807d043e 0x1b2c01786750062) (w 0x91c2908229044e 0x1dc4294801700da 0xbe06f8001000e 0xf943b9858f105d))) (q (q (w 0x12c40f040319032 0xa24018877480db 0x1dc400b802f010b 0xbe00c8001000e) (w 0x231433586a5079d 0x101c1d880878c86 0x20f42cd876f0eca 0x43b8801d0ee6)) (q (w 0x5b40bc8769010a 0x1c3b88017005e 0x1ac2017c0190002 0x7d4106876301ba) (w 0x2fc0aa89cb00fa 0x19438687a70d96 0x1dbc04b8017052a 0x19600380010ee2))))))) (q (q (q (q (q (q (w 0x2fc014807d003d 0x1b4403282470a42 0x25c06f85290ed2 0x43b88017005e) (w 0xa44ca401f800e 0x20f42cd80bf07a6 0x1dcc00f84b10a7a 0x400387710a52)) (q (w 0x2fa00fc02f012e 0x1dcc2c7872d127a 0x7c3ba803107fe 0x40038771002e) (w 0x6601780970032 0x7e3b181af07a5 0x19ac35283cf0edd 0x101c1be8643118a))) (q (q (w 0x14f400f824d0eca 0x1dc43b4801d0a52 0x1dd200fc6cb0002 0x1da400e801f03c2) (w 0x1dc400c816d02f2 0x35200cc001000e 0xec0d0401d8b36 0x209423083f6803f)) (q (w 0x12dc3b4869f0ece 0x20f43b787630962 0x1d943b9859b049a 0x18fa017c5290532) (w 0x19f449583ed00ee 0x1dd429480318ec6 0x1da40008771005e 0x1bb401787750482)))) (q (q (q (w 0x1c00c80010ee2 0xbc3ba806d002e 0x1dc400b80190dda 0xd7200cc001000e) (w 0x20f43b781110976 0xcdc3b9859d0006 0xbe3ae8529015e 0x236c3b187210751)) (q (w 0x1b4425b84bb0ece 0x1da43b9859d107a 0x269a032c0010ee2 0x20f42d08765080e) (w 0x43b880650962 0xc43b440658eba 0x165c41e84b10976 0xbc37680650eea))) (q (q (w 0x1dc429480190eba 0x1e0008017000e 0x1b4a00bc0010dc1 0x5c294853d0976) (w 0x1c1de83b9076a 0x67c04b8696800f 0x25dc0c184b906ca 0x1e9200cc17102b6)) (q (w 0x11da017c15b0126 0x2c06340318962 0x133426483f9012e 0x1f5447487d71096) (w 0xa04482883c80cb 0xf4a032c065096e 0x20f4036c53b0976 0x1de032852911d2))))) (q (q (q (q (w 0xcd41cb83110651 0x1f040e4821709be 0x5c40bc81a30322 0x2ec1b2805f0056) (w 0x25c01783d30016 0x25dc0ad87a50a7a 0x1942948077096e 0x1e9400c87c08017)) (q (w 0x663fd87d30f6a 0x21da017c15711e9 0x8e411d8149014a 0x80423c81a080ef) (w 0x1c0a042c18303ea 0x24e1f283ed10da 0x15940fd836f01a1 0x1a9416381030202))) (q (q (w 0x191c46286070baa 0x28e08a84150762 0x6ea057c36711a5 0x1f044d4888711ea) (w 0x2fe0cf81a303ca 0xb840dd869702e5 0x117c47a82250056 0x26a411f88870472)) (q (w 0x32625c815b0306 0x1172067c13905a1 0x22c432e40d1848a 0x133c3a2845107fe) (w 0x163c3438553066a 0x35627e831681a7 0x37606084dd12f9 0x67205fc15b017d)))) (q (q (q (w 0x22d2074c175040e 0x1c8c34940ef8a4e 0x3c605280ad0dea 0x117c22e802b0489) (w 0x146428d823d0057 0x4060f582fe81fb 0xdcc19a82fb1005 0xc2c23f81eb1332)) (q (w 0x41e02d817b0bbe 0x8fc11181530375 0xf8a08ac2750476 0x41c32741198236) (w 0x486145880110ca 0x4ce2ce87090901 0x200443281070c49 0x16fc09986ef0f02))) (q (q (w 0x12ec0e283e507da 0x5be2cd827682af 0x5ce2a6869905c1 0x16fc37788650c49) (w 0x4ce1f283ed0266 0x5ee38682b10799 0x92208cc4090231 0xe8a09fc13f0c2a)) (q (w 0x165429b41819242 0x7cc0ea41898a4a 0x1b3413f8076831f 0x1b5c2c0844705d6) (w 0x9dc25b86df0da6 0x1b94371883d0442 0x15dc01886d50db2 0x64442586e28323)))))) (q (q (q (q (q (w 0x2bc36b419187ca 0x20f413b84b70da6 0xc40c886d50db2 0x64600380170aee) (w 0x1ad20ccc13b0005 0x444741a58442 0x9fc07381a48357 0x6ac31a87fc835f)) (q (w 0x1fec2bb81af0f12 0x16043c441ab8002 0x1fac3fe827f0fea 0x1fec0d583f9034a) (w 0x6962bb80010f8a 0x6ae22382eb00ed 0x1f743e887b30096 0x1e020e1c2210f0e))) (q (q (w 0x7363bd8845015e 0xa2c38080ad0c31 0x1f4422382eb00ee 0x1fdc3ee81dd0f66) (w 0x12dc11080310b02 0x7562bb883d0976 0x1f743d987eb0355 0x6ae11087f90fee)) (q (w 0x776110828b04dd 0x54c2b880dd0de5 0x111c0ee88dd00ee 0x88401880df0a1a) (w 0x20f425d84b70a52 0x18c433282ac81bf 0x2b42e283a909f6 0x15c43828301088e)))) (q (q (q (w 0x1cc20eec7b70fc2 0x18c42e2866509f6 0x1ee437983a9088e 0x652089c1130fc6) (w 0x212c266873307e6 0x6ac06f81dd0226 0xc425b844b0442 0x14ec41e84bb07a6)) (q (w 0x75400585770a52 0x111c03b40df8586 0x22fc3c088450516 0x8840c183370f16) (w 0x17e203bc4bb096e 0x1bbc18083f7015a 0x6bc3bd88bf0f02 0x1f520cac3d303ba))) (q (q (w 0x1dc0ca8845035e 0xc40c180010386 0x20f425d83d3096e 0x6562bb85290a76) (w 0x44c13d83490399 0x1dc0ca806503ba 0x14ec1e980df0386 0x20f429484b70976)) (q (w 0x15dc01881830002 0x56c07e853880cb 0x1940d24077896e 0x1b82032c0070322) (w 0x1941da83bd10c6 0x19600385770002 0x37e000858b0fe9 0x9ec3fe857f0fe9))))) (q (q (q (q (w 0x15dc00080df0f12 0x20f4294806c81bf 0x37c07ec42700db 0x19600380650aee) (w 0x112406fc4ad0055 0x44e3da83010fbe 0x6462fd88870055 0x5ea0afc05302bd)) (q (w 0x1dca0bdc3ff0812 0xf94057419580ca 0x1da434f844701a6 0x1d9c00087710062) (w 0xee446d87750a8e 0xf440c440af8ec6 0x1dd43b280af0976 0x1dc42bb85810b16))) (q (q (w 0x95a069c76f0002 0x1d8c05783b90da2 0x1dc4018876702de 0x18bc1cd40af8002) (w 0x12ec3b1869f0712 0x1dd42a381c502f6 0x2bc3b283b70afe 0x34c3ae80310ed2)) (q (w 0x43b885770ece 0x12dc41e40af8ede 0x1dc40ca80af01a7 0x4003857700ca) (w 0x18fc42086e8815f 0xbac1dc892b068a 0x8bc22a4189888e 0x210440285150752)))) (q (q (q (w 0x69600087fa832b 0xf1c23d830909f1 0xaba0d5c1790cf6 0x1b8a0d7c4110606) (w 0x118a0e1c0af0496 0x73625c815d05ee 0x1eb20eac179043d 0x21820eec4b10976)) (q (w 0x2cc14c41e183c6 0xe2418081168167 0x92c057411785d6 0x7ce061838683c7) (w 0x4361e4810d01e9 0x3da0fdc4e510c1 0x35e10582cf01ae 0xb3c23881710041))) (q (q (w 0xb4401280d681ef 0x1fea012c0f7021a 0x70c06bc0011036 0x4360e1878a81ef) (w 0xc7c18b80350e51 0x21042b887d5027e 0xc4c32188f30c7e 0x143c12f40358712)) (q (w 0xd0c180839b027f 0x10e20ffc4e3080e 0x7040ed84d50a8a 0xfac0e985030abe) (w 0x1134084834109c2 0xd433f86510d4a 0x101c3218807118a 0xd60ff87e10712))))))))) (q (q (q (q (q (q (q (q (w 0x706094838d086d 0x30c09880250c4d 0x68a012c0c50552 0x4e4047844d00d2) (w 0xe0435f80630422 0x2344022801b06f6 0x24f408d80cb086a 0xea425d80250e3e)) (q (w 0x210432887b70e0a 0xfb41f583e70b92 0x18fc403803507ca 0x8ac1be88190c8e) (w 0x101c3fb87a10162 0x69408686e31076 0x40e180af0aee 0x494421402581ee))) (q (q (w 0xf2a01ac42307da 0x35a034c8530596 0x960e18025076e 0x1712047c52903a9) (w 0x111c180873101aa 0x199447980310fc2 0x1edc1d486310c6e 0x34c13b87d50ae2)) (q (w 0x35e125878a81ab 0x14e207bc2b50e49 0xcdc37d410d896e 0xc840d041c38062) (w 0x8d20e9c1790cf6 0x9dc3d541d58292 0x22443eb41db8f76 0x1fda105c53f096e)))) (q (q (q (w 0x15c206ac0b101aa 0x35210bc3a901a6 0x2bc37181a5004a 0x1f8408b87d481ab) (w 0x14fc25884b70fee 0x45e3e3831307a6 0x876468883306f9 0x35408b83750f6d)) (q (w 0x9405786e30162 0xc0c10d4025834a 0xef437140d5860a 0x77c0854025804a) (w 0xf3c0d7873f060a 0x138c04883f71366 0x19ac31f8183088e 0xec446286a50c86))) (q (q (w 0x83410381ba8217 0x167c20387c4822f 0x92c0d2c7891076 0x2bc00b8001004a) (w 0x167c125878883bf 0x5c00080250f8a 0x78c00b421b815e 0x11e409480ca83c7)) (q (w 0x1a40d0421f808a 0x14bc0bc84b30447 0x15dc3ce810b0fbe 0x1ed410f87890fea) (w 0x18fc42083a905d6 0x20ec1be86470b92 0x2c410d81df03c6 0x40c18017015e))))) (q (q (q (q (w 0x1c741088900844b 0x444094811b0d7a 0xe241c08062845f 0x6e06584350036) (w 0x210432883a9045e 0x191c31f88070b92 0x1fd41be83eb07ce 0x92c3c482851032)) (q (w 0xd438180b10f3a 0x86c11280638aee 0x94057801703be 0x1cb43fe41df8002) (w 0x26bc1d4421b880e 0x269c381422585d6 0x8de1188004845f 0x13d211ec3fb0ad5))) (q (q (w 0xf941f140e581ca 0xbd43cc85528483 0xffc10d424389ae 0x10541a787fc8437) (w 0x134c3fa424587fe 0x53c11a851308a6 0xa7414f80e30bd6 0xccc03a810301fe)) (q (w 0x11c02684db0012 0x16dc04a88050196 0x191c31f85c90baa 0x20641be83ef07d2) (w 0x1c0c05780b10f3a 0x4442fe86bd01ce 0x91400b81df081e 0x78c3c480990e3a)))) (q (q (q (w 0x66a004c001004a 0x1e7c0b587b500b6 0x1f7c49e822903ee 0x138427881710c82) (w 0x15b414181ef059a 0x151c155852d0326 0x8ac22680090ffa 0x1e242078099015e)) (q (w 0x9400081df03c6 0x13402985a68013 0x210406583a9008e 0x191c31f85c9012a) (w 0x2c440c837d07de 0x1e740578009008f 0x1af40738703002e 0x77c20781110bfa))) (q (q (w 0x1e2404c871d048a 0x1f14000802503c6 0x86c38e40098002 0x151c0c9404d8812) (w 0x8743fa4053881e 0x4e435e80530ffa 0x1342078111050a 0x136058804d045e)) (q (w 0x5c0f187890012 0x94057800103be 0x2bc12586d48013 0x24012859b1036) (w 0x101c2c786e480eb 0x101c41680af0496 0x38e03a80250012 0x166c36c83d301dd)))))) (q (q (q (q (q (w 0xda207fc009004a 0x163412383091332 0x26540aa802d0f4e 0x30c17f864d00be) (w 0x3fc36c8179038e 0x2bc115844d0216 0x1b3c012858f0aee 0x38c1d886430cfe)) (q (w 0x234207fc0090a52 0x30c080412d825a 0x4060bc84e9037e 0x30c0b681a90c99) (w 0x40436c83cf018a 0x12dc42d83d300c2 0x8ac07f86a90d5a 0x163c2cd8577015e))) (q (q (w 0x190c33580250012 0x38c1d888c50d4a 0x1b7c09686df0d8a 0x2bc03a8231000a) (w 0x38c1d888070ca2 0x94004859d0d9a 0x15941c081e081ff 0xdfc353826b0206)) (q (w 0x40608f80050536 0xf4c0ff80ef0db1 0xf3c36c41038da6 0xa403e88cb02da) (w 0x30c326805d0112 0x40c25d812f018a 0x19ac36186c50d5a 0x40446286a50c86)))) (q (q (q (w 0x166c2bb86df025a 0xf9436780250012 0x20641f383eb07da 0x194432385d500ea) (w 0xec446286a5100e 0x1b3407f80af01c6 0x17601280090b3a 0xe34100832f0259)) (q (w 0x163c02e86e48203 0x3a202ec009004a 0x9e403389bf02d6 0x3d40798551051a) (w 0x4bc11e89c301b2 0x1841c982330976 0x2bc125805c80cf 0xf4c077878081b3))) (q (q (w 0x222074c31303fe 0x30c46586250052 0x6ba044c061018a 0x24a408585f10a1e) (w 0x1c3c044878109c6 0x444094811b0d66 0xd43778777086a 0x166c074877b0976)) (q (w 0xfac1f286790ca2 0xe7431883a707ce 0x242bb859d0f0e 0x1d4057805d0162) (w 0x38c1d888c50d4a 0x9400080d91076 0x152c159865a8113 0x9e40dd880b127a))))) (q (q (q (q (w 0x834103899902d6 0x10c18488cb0342 0x113408583290f02 0x32c00d86b3008a) (w 0x2241bd842d071a 0xd437787770456 0x166c074877b0976 0xea417486510b82)) (q (w 0x18c41d383e707d6 0x441d8787073a 0x16742c780e301b2 0x2c40048577004a) (w 0x10e03a80af00ba 0xc0419d813f0759 0xc436c405d89c6 0x1f0c12687b280eb))) (q (q (w 0x207c43140898a52 0x38e0ee883c81b3 0x150442088050301 0xbac49581890c7e) (w 0x15040c040e9888e 0x3ce4208805032a 0x1d407480d30d09 0x185c33386008207)) (q (w 0xbac22385c501e6 0x42c06986d68217 0x1d418086df0206 0x9400480430496) (w 0x3f406c4025815e 0x9402180090002 0x1ca012c0af0496 0x155411984d90842)))) (q (q (q (w 0x1ce2a382790aae 0x10844e182330485 0x1cc15f81bd083e 0x42c36b40738a4a) (w 0xc0436a80d3056e 0x406c86df00ea 0x111c17580f280eb 0x42e2bf81fe8207)) (q (w 0x10c05780fd00e9 0x47e13381d480eb 0x7416c854b10a5 0x712097c2850276) (w 0x4fe37a87070976 0x1bd20a7c18b05a9 0x53c16c416b86ea 0xf440408710829f))) (q (q (w 0x22ac220818e8303 0x149444883910ade 0x62613b87b90a8e 0x3520a7c137029d) (w 0x18fc04a80f305da 0x5ac1f783e90c8e 0x4bc40c83b1055e 0x6043c78447082a)) (q (w 0x1b425d81db09c6 0x20f4069808910c6 0x25605780b10086 0x1ada079c0d30e29) (w 0x17f437c8111008e 0x61407980d3081e 0xeb431f884102fa 0x40c03682850602))))))) (q (q (q (q (q (q (w 0x5ae18083ad0c7e 0x1f4416984e3133d 0x145c2a5810d10a6 0xe9c1f2816b0aae) (w 0x2104081866b0d4a 0xeb431f8643118a 0x3ca081c3010162 0x40c20a808101d2)) (q (w 0x2bc07e806d012a 0x2112040c04300ea 0x1dec41e809581d2 0x9dc0c185310102) (w 0x20602180af00da 0xe3c35c82eb02bd 0x70c41e85fd0e2e 0xc43c080e300de))) (q (q (w 0x10f4207406f80da 0xd82071c18910c6 0x1f5c1058859087a 0x38c074883d096e) (w 0x1dea071c06f00da 0x20441e80e3012a 0x14c4036827700de 0x2bc02180750306)) (q (w 0xb540f3880880df 0x1b64257847680eb 0x1541e940818da6 0x26ac36c84af012b) (w 0x352071c5290a72 0x18fc04885150a86 0x1b3c22383b1055e 0x138c20380a9016a)))) (q (q (q (w 0xc4c42386df045a 0x246298842707a6 0x4ec1fc80750cad 0x19dc14280910b96) (w 0x14a429c89ab0456 0xa14442407581c6 0x108c1f286c301c2 0xe74318865d074e)) (q (w 0xc4c42386df0296 0x14c4213840707a6 0x38c29485391356 0x38e02a86d48123) (w 0x1bc36480750122 0xa941e040758d9a 0x211c36b8073032e 0x151c00e85250a62))) (q (q (w 0x1b4c142882107ea 0xe3420484308123 0x196435686c50222 0x198c107865505b2) (w 0x37422981b50396 0x52c04084470dbe 0xeac2678091089a 0x7436a882107ca)) (q (w 0x151c1158677050a 0x3760cb82a48123 0x24418983d3034d 0x8ac33b8285003a) (w 0x1b0a00ec5470d92 0xe9c21183e50c72 0xa9410c863c8123 0x99c14181ef046a))))) (q (q (q (q (w 0x204407084cf0756 0x1b7c31d86370b6e 0x207c42380910296 0x14c444881c50102) (w 0x2242040c5250a8e 0x740408313012a 0x1d403786c90dca 0x15b41bc8924803b)) (q (w 0x7436640758a8e 0x155425a8914803b 0x8ec428851f0a72 0x1b4c13f80eb047e) (w 0x20600e80a50d96 0x4441f2857f0ca5 0x101c3f989310dbe 0x26ac29c881f096a))) (q (q (w 0x14a413f86d30a62 0x1bc04082f30d96 0x116442f4081803a 0x24c2048c23f0476) (w 0x25613f87f30882 0x188416a88930545 0x109c13f86c51102 0x5b414a85f681c3)) (q (w 0x19ac352846d1222 0x10541d68643118a 0x1b64271830101c2 0xf4c04a84a90dbe) (w 0x14a418989ab0a72 0x1bc04082f30d96 0x12a4409401d803a 0x7600e86cc8103)))) (q (q (q (w 0x7600e859d0d99 0xf9435285e90aad 0x2561d88819118a 0x26aa070c59d0e15) (w 0x38621380e107a6 0x1bc074c24f0079 0x3541fb40eb803a 0x29c352866d0e7e)) (q (w 0x29e2bf8407139e 0x249c49880ed123d 0x167413f89630fe6 0x1bb4142809481db) (w 0x53405383a707da 0xe74318865d0ac2 0x1d9c3b784470afe 0x1da43a0875f0da2))) (q (q (w 0x14e41e984b501da 0x101c07080eb0a76 0x167400e806f084e 0xf4c25a80ec81c3) (w 0x167429c853b0eca 0x38407480f38bde 0x386294801d00de 0x40e12388d70525)) (q (w 0x8ea0a5c4b507a5 0x147c2a3877504fe 0x5ae0bd881882bf 0x167429c814b1239) (w 0xf0409883fc8297 0x208442c82ab07be 0x16743ba87850182 0x14ec1e984b501da)))))) (q (q (q (q (q (w 0x5aa060c59d0a72 0x1dd446a815f07da 0xa1413f800d0dda 0x38400e806f0182) (w 0x3629480eb084e 0x3403780eb01e5 0x14942f787c88183 0x34070806f0182)) (q (w 0x157c21d8780801b 0xec446286a51252 0x24c2060c57f080e 0xe9c1f283ed0b7e) (w 0x19742b0814d014e 0x101c271839d0c62 0x1dfc40984470f1a 0xf4c25784b50f02))) (q (q (w 0x17bc29d85390efa 0x1ddc0378743003a 0x34075875d0f0e 0x271c1a6877e80df) (w 0x1394273850f0a8a 0x215c2b285630f02 0x52402081cf052a 0x231c46688dd0c4a)) (q (w 0xfb41f386ef0b7e 0x15dc3c387771032 0x34075875d021e 0x1a9431f8805003a) (w 0x20b420383b1118a 0x36294806f102e 0x1f3400ec2eb0b89 0x167407e80e880df)))) (q (q (q (w 0x3436d800d0f06 0x52c25d80ec814f 0x29c3b5827f07a6 0x167429c89ab084e) (w 0x72053c00d0f06 0x1ebc37e87cd015a 0xf44097810d0db6 0x26ac05387bf0bde)) (q (w 0x1e0c2ce84c3097e 0x14e2006c529001a 0x7600684830b3a 0x1b32053c74b0019) (w 0x20b429c40e1803a 0x6fc0f581d281d7 0x3ec08280f881db 0x18944ca8029004e))) (q (q (w 0x20c0d040278186 0x3d407c86b3008a 0x25c04f88d10196 0x9c38780c70236) (w 0x86448b88fa804f 0x8d413380268107 0x120c226844f038e 0x3b408440278456)) (q (w 0x20c013877f0892 0x210432886a50752 0x23141f285c90b6e 0x2064323863f100e) (w 0x14f446483d30762 0x1e1c37780e90306 0x1e040538577006a 0x74213800d0906))))) (q (q (q (q (w 0x38405884070aba 0x27e34e8564804f 0x30c0d1815d0c49 0x3a6267850903ea) (w 0x3a42ac811f08c5 0x1acc3878061018a 0x6c094811b085a 0x19fc32883a905d2)) (q (w 0x15042e485b71082 0xf941f583e70a22 0x191c31f8643100e 0x120c1d888190182) (w 0x15dc05884070eee 0x1dec248874309c6 0x1e1c242877f091e 0x7401380a7001a))) (q (q (w 0x18403d401b81c2 0x23e41bd86b3022a 0x10bc0e080a50222 0x11340ab881907c6) (w 0x201c32887870afe 0x227a013c4070762 0x6ec19f854b1322 0x1124084816109f2)) (q (w 0x8841e387c111ba 0x55c08c870e80f7 0x1e1c2bf844d004e 0x1e1c006849b0e86) (w 0x4644938132804f 0x15cc38787c1138e 0x1dfc084807b0ba6 0x14f41e98221004e)))) (q (q (q (w 0x109c00684830f02 0x1e1c2bf855d01c2 0x9e00e801b0eba 0x117c2318551110d) (w 0x56c05f853d0646 0x1d0c3bd877f0a72 0x9c248848f090a 0x120c00d875d0f0e)) (q (w 0x120c075801d001a 0x205c29c401b801a 0x14a400684830036 0x1e0c2ce883c8037) (w 0x3600684830036 0x20841ac83df0b61 0x1d427881ef0756 0x65c15289250996))) (q (q (w 0x761f687028037 0x5a00dc52b0035 0x59422f4017801a 0x5e40d0402788b6) (w 0x29e00686e080f7 0x117a060c4990fe9 0x1fd2070c2f702c6 0x56c01540e9894a)) (q (w 0x1d5c3e984490bf6 0xc4c24184a50932 0x1b2425186de8057 0x3b610282d281d7) (w 0x3ce2ae81bf0372 0x3d60dc82291361 0x9cc42980ab05fe 0x1b5c224802f01e6)))))))) (q (q (q (q (q (w 0x3ac24186df092e 0x5c05386d90da6 0xf7c30e83aa81e7 0x1d4278875303de) (w 0x65c15289250996 0x14ac36f84970dae 0x5c36c80f30dca 0x127c4d040f3814e)) (q (w 0x3ee42981a081f3 0x3f63ad84a30ff1 0x5400782e1004d 0x249403a83df0026) (w 0x20841d5835901ba 0x3e422480fd0a56 0x13c4265400f8906 0x3f406e81ef0027))) (q (q (w 0x1f72007c00f01f2 0x2944b140158946 0x29c0758016804f 0x37610281be80eb) (w 0xbc42980ab0339 0x3ae224839902b6 0x1b7a00ac0150e9d 0x5c07980fd8942)) (q (w 0x28417f40f3814e 0x5e40dc824700d2 0x5742d540698a5e 0xbc034410585ee) (w 0x3cc43c84830892 0x1d43698017014e 0x5c05380fd0db2 0xb2c30581b8802f)))) (q (q (q (w 0x424686de80d3 0x1fd200bc017014e 0x15fc01a4075891e 0x7ac0a040a7880e) (w 0x3f6006868e81e7 0x1144d882a101f5 0x71c06580c70142 0x11c323844d0b92)) (q (w 0x105438186bd0762 0x20a409d814f027a 0x103c0bc87c50222 0x8ac006879d009a) (w 0x28625980170162 0x284086c0530ff9 0x1f7c3da80fd0eae 0x105441440a1801a))) (q (q (w 0xf9440c40fd880e 0xfc25e410f9262 0x5840dc81159362 0x8844b28407021e) (w 0x1f7c01385ef0f8a 0x60c00680a10ee2 0x13740e88964823f 0x6c41883ab06b2)) (q (w 0x1dc43ef811f0ffa 0x26c200dc00d0142 0x8840bc83570372 0x1dc400d8757023f) (w 0x6e00687df0142 0x6c050c27f0cd1 0xa94009412f801a 0x1a5a009c1ef0506))))) (q (q (q (w 0x214c07d802101ea 0x4bc3ab84b30156 0x1ed400d828304e6 0x19a200dc00d0fbe) (w 0x3341a940ab801a 0x20c2d784ab05f6 0x5fc26d832b064e 0x1241bd89330616)) (q (w 0x10d43cf8045009e 0x1a9446381390196 0x1c0c35e85c90ca2 0x191c31f8807118a) (w 0xec41f683e7043a 0x54438e81190236 0x258c4b2852f0052 0x1e743f480ab004e))) (w 0x6942bb87df0f6a 0x167c1ea87c50fea 0x6c41d800d002e 0x93)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,1153027618821636253),(2,4685909879624235917343),(3,761178712884183092),(4,1116985623434821720),(5,9187343339352956584036),(6,139104931741760),(7,5192923326017293367647182372413545),(8,121506840617095),(9,1148557008704118973),(10,1035920281392980070),(11,1139516814502920216),(12,9150400305009278091336),(13,633901771793189026531822338112),(14,1116978477548707933),(15,70125298497036199161831590),(16,1044931881915957381),(18,761166618121928769),(19,139101174407189),(21,614088081888422350410432192585),(23,9335097462319832473769),(24,140754200354985),(25,58035486812987758201766036),(26,38689205319405180285067289),(29,113263121064073),(30,1376296),(33,1157518020081156184),(35,16617256711711587814067013104418627601),(36,5131927531402977973925572476665897),(37,1107991623890280617),(38,42540427928823628197424088992524443673),(41,9445881522745444368553),(42,1843241),(46,316951037621262706501235703881),(49,2865990164976004957105423577954470594743803929),(50,815244448400998452),(51,23478191432854865236356748186501215046907659952152),(52,636364051456608909967416762504),(54,140754200297641),(55,564533302859334660358784229396),(56,74355948470780806523027496),(57,42540468506039163179874047270621257752),(58,1116958685332824137),(59,9445854487954010316969),(61,1044962118955507848),(62,9187383865152332136581),(63,1107991623152033961),(64,77078356174458322744156328),(66,5030612046638600864382017795006513),(67,849265557261980495376026419238),(68,1121489223464779848),(69,62870636581021727692275848),(70,188025011970136),(71,9187519004479516385414),(72,77380587557302184090968212),(73,633901773896694355119871631453),(74,5192923313018942491337668267016212),(76,1139534413736255647),(79,12581255988848588734526),(80,1139547058120138793),(81,11693429349792573944447533757594630067182773723165),(83,38387564173822680579153945),(85,1139509667677339689),(87,92915846938676),(89,4685909892268955181085),(94,11275280449),(95,9335097462316812542088),(96,1116958685332807753),(100,626472621728732638758105849976),(103,7121298999746992775313),(104,70126147164357731277897860),(105,140754200338601),(106,262474421489111940856354586628),(107,138551350435865),(108,9445854428023646388248),(109,139100369043604),(110,9371986446865409646761),(111,69823915709454072105173141),(112,8560320698774204096645),(113,6442786840),(114,86441664509200697687007261),(115,1139534413736255645),(116,1116958685332578345),(117,76473118420332917489574057),(118,9445602264933595472041),(119,136904701575337),(120,626472923812609082370488999957),(121,1044962122512343215),(123,140200551784613),(124,125355600846953),(125,8560158547195238596744),(126,9150310209926986457152),(127,636352261994514612844018991125),(128,21270224078386015904499766873299623953),(129,633899657538392573543294845096),(130,1040457421494231173),(131,628943666177933521422002479236),(132,1121527164602982497),(133,38387564205356127261229129),(134,633901773822659684697107316856),(135,5192923325110414539999070875484180),(137,614087477868180381861017485383),(138,74961924067656358086197368),(139,102266461036689),(140,4722803382616940863513),(142,140754200355045),(143,1139537712271237289),(144,345768926333131202105643332793650646327392),(150,871548175221081539510446596113),(159,76473745330368110045757468),(160,1071984270167023791),(161,140204444549313),(162,9224227824150619873437),(163,1139537714486067387),(167,9445746381770938720415),(168,136350113235064),(179,8412530547011919970436),(180,1026924081684324520),(183,1139547610023534761),(185,69218419579299602711494788),(198,28413003716681125148655624),(200,70126147047257542822797476),(204,1153045212618367133),(210,9482766000939929952320),(211,140204713124056),(213,5152341175953073646112426792657055),(214,9335097462319832539309),(216,11274821685),(220,12953575596),(221,12483674284),(223,1144041314314469545),(226,140204713124072),(230,1062975419631083653),(231,136901949825159),(233,70126220951343372233474217),(235,7748449975419394198034767487156276),(241,1116985623434821697),(244,123155973701728),(246,8560104498502420471974),(247,139101174472878),(248,1139542110049312935),(249,16912736388),(252,4722803382067185057812),(253,21103786620225480697436294949256937516),(257,139653010169921),(265,9371810785588147454110),(267,841876607264794442617919832084),(270,314470925711982440143848153105),(271,46528010387747067095598532822156124180),(273,77682560753265417339060360),(274,454915245317103636),(283,4685909879623765975061),(288,8154037394664548139040),(290,9335169500115546923039),(296,136349911810069),(306,98966649946133),(314,103915996954781),(315,1153058408905646249),(316,139100905914525),(323,125906229502109),(329,9076834016644946051240),(332,4685909892268954984468),(356,115759370103550851404333136),(367,1144053405720756245),(369,109411205955716),(376,8560226109437932273733),(380,112163609419913),(396,16912908409),(397,76171514145718916993065096),(402,815233455163146264),(406,16912908309),(408,810746348211044404),(413,316951037953344632224653967430),(414,113809252466820),(424,1144013269855313945),(437,123155772080149),(438,127006345150633),(449,9408965512754617893036),(458,860287045972779165),(460,1031430430090764457),(462,27716730968),(483,127005539819679),(494,869298644079419559),(497,4722803383716721393696),(517,874024357531165756010856521776),(519,1153060605781156000),(530,103366241132713),(533,1040457421158785193),(549,15436906723),(565,115457101755155197662339103),(568,106115557081245),(569,1585336894332870685),(570,38690312137562603112677408),(606,1116996073828696184),(611,8412530535465772695652),(616,16912425025),(622,130307430383788),(628,130857387729065),(635,131407076245678),(636,139654017433774),(643,25703465048),(697,139654017376430),(729,1878059875465732164),(737,77380070868302693309612176),(740,3547417),(741,123157382692885),(745,135255970693295),(746,3547423),(753,9076834016645147377832),(754,11275280409),(759,1843368),(763,135252682383526),(766,139103321989265),(770,135802303979684),(771,3547457),(783,756685010740740136),(787,138548264091780),(788,1143994578694602878),(789,80273342496880),(790,1035908187637710950),(793,140200686010534),(800,1153061709319389359),(802,4722938493354541449248),(805,12080513045),(806,80273342496792),(809,38689205319407381657157652),(811,1153027619291398301),(816,103366240837765),(820,16644472873),(821,3481959),(826,810728206269186100),(827,12080873493),(829,1044962122311188649),(852,125356405981205),(864,12080586817),(888,17114325164),(914,105015844151461),(920,13208364209916567396425),(922,139648580722783),(923,125357748330601),(926,21270224100669843269107834645945909280),(927,1720445434923434075),(944,1026919679208005684),(950,1148539962044973096),(956,1144039658134380649),(970,138553766912105),(973,126451958227045),(977,1153027620096704657),(978,125906699329705),(979,12819202207),(992,139100905971886),(1013,1153061709319479477),(1015,9445602264933125587089),(1017,77380587534764394274947232),(1027,3383639),(1029,1071984270166614182),(1031,12654862768925824942088),(1033,9408979025202096021672),(1036,51683221241876),(1039,977347096280104984),(1044,9150310206077084893214),(1045,141304358969408),(1048,1148557007965921461),(1053,141295700869184),(1054,17181909224),(1056,3416405),(1065,106115355779241),(1068,140204712665248),(1069,16712007896),(1070,136903694819497),(1079,9335115471767049961629),(1080,188025011970118),(1082,136904701681880),(1084,125352446599192),(1085,1071984270166769833),(1086,4605278129172223807062872598278588722674384940),(1091,124807187701924),(1101,139100368904340),(1103,1126026915603955899),(1104,86867928686625),(1105,3449175),(1110,9298226493818341236872),(1116,911162558709727164256689332265),(1120,9335097462319832735908),(1122,3514711),(1123,139100368904339),(1125,1044962118485704840),(1126,139100368904325),(1128,871548175221081539510446325777),(1130,98966515687445),(1132,3394597243923630030856),(1134,12617949348),(1141,141303955308656),(1142,85769423364117),(1143,103366241173637),(1151,2596462902913799258717260348112944),(1163,135251876954175),(1171,12617949317),(1173,188023401283657),(1179,1144019871287582855),(1180,1121523316177813670),(1182,1294469),(1183,12617949332),(1200,106115557138460),(1201,139101174407316),(1202,139101174407332),(1204,1720445434923409502),(1211,125906229469332),(1212,1026924081281597608),(1214,1148557009912430780),(1218,138547122937921),(1219,138551351058529),(1224,1786067),(1226,8523301078498788278405),(1227,1139547611433017560),(1228,139654017433777),(1238,38689205319405178875781140),(1240,127006345150630),(1241,115457138711699237825658942),(1244,127008962560169),(1246,106390194929467784755159071),(1249,119860593524760),(1250,4722803383716452499485),(1251,1121523316177813639),(1252,126451958227017),(1254,9445863504498644082848),(1255,28790472792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x14bc0bc821f0445 0x12cc2cf87c50162 0x1d5c1d886470b92 0x13c08f8770809f) (w 0x340d280170eae 0x1c0c0538770809f 0x13c024828504fe 0x167c41d87f50f8a)) (q (w 0x1ed400b87df0036 0x24c219401b801a 0xe7408885170ca2 0x6e42bf82d50206) (w 0x101c08781610fea 0x9c3e2822112ca 0x340c184650bde 0x19042f140498156))) (q (q (w 0x1ff4110852d0556 0x340c180ab0092 0x12143fa404988ca 0x1c0c35e8047009f) (w 0x44407385fd082a 0x13420787c51052 0x1fa4004879d002e 0x13c3e94083801a)) (q (w 0x2404187710192 0x343f480490eae 0x340248757021a 0x32c08d871c8093) (w 0xec4043818702a2 0x23bc248839d0b82 0x5c05580270442 0x1fd40d2883b0aee)))) (q (q (q (w 0x13e006859f0f8a 0x1f4c06480630ee1 0x13c3ab8009090a 0x167c0d287f50f8a) (w 0x1ed43f480170092 0x28400dc01b001a 0x203c1d84049801a 0x20a40d08245008a)) (q (w 0x13420781710222 0x1d5c00488530906 0x7bc13987e90092 0x1dc400b828511aa) (w 0x126006801b04fe 0x167c0d280350f89 0x1c0c3b880490aee 0x3400d828504fe))) (q (q (w 0x3c00a401b802e 0xd6129876e801f 0x1e9408f879b0fa1 0x96c01a80010eaa) (w 0x6fc15380ec8093 0x13e05886a90ed2 0x1da427484e10129 0x13c00082530ec2)) (q (w 0x125c246855d007a 0x1c2027c5790002 0x88407081ad0372 0x54224852f12c6) (w 0x5624187490e9a 0x1e94038c11f0f95 0x125c246804f002a 0x12612d80490002))))) (q (q (q (q (w 0x1d54027c0530ff1 0x3c02983508107 0x3e0008083091a 0x120c3bc80eb0fc5) (w 0x1234007801500a6 0x1240008083092e 0x53c38d400f84b6 0x105412d87550f86)) (q (w 0x1c52024c00f080e 0x1d92041c7bb0132 0x103c129870d026e 0x101c20a825b007a) (w 0x1e940414087801e 0x123424b8087002a 0x105412d80010092 0x1d6a024c00f080e))) (q (q (w 0x3c1ff825b0eda 0x3e00b801b0092 0x1240008497009d 0x20e00780170036) (w 0x1de43f180dd05a5 0x6fc3eb408780a6 0x21c02982a70fc6 0x4041804f091a)) (q (w 0x3c00b801b0092 0xdc19889b0801f 0x5c43b480210342 0x94c3b7848d0372) (w 0xf442980010906 0x9fc139828303de 0x5c00d800f04b6 0xb8c1148246801f)))) (q (q (q (w 0x14bc0bc82a70616 0x1da408281bf1372 0x1d8c3b0876f091a 0x5c2f2800104a6) (w 0x3e00785930036 0x11343cd811f01f1 0xde007801b0002 0x563aa848d0029)) (q (w 0x47c3e8848d0f95 0x96c01b80150f4a 0x6c0008017001e 0x22007c00f04fe) (w 0x11a00ac7e90182 0x20a438186bd048a 0x103c0cc85fd0222 0x1d5c00a804d0f8a))) (q (q (w 0x343ce87710156 0xd200ac00f002e 0x5400dc0010942 0x18a00ac00f002e) (w 0x19a43ab80090932 0x1dc40d287f50f8a 0x3c00b800d0fd2 0x7a00ac0150b3e)) (q (w 0x13a40bc80f309e6 0x1d54224867b037e 0x12844e487370906 0xc4c00a8001094e) (w 0x1f7a00ac55d001e 0x1f143fa810b022a 0x9fc0b081b90bde 0x7e4b282210306)))))) (q (q (q (q (q (w 0x7c3f980fd021d 0x3c0c180e9004e 0x7e006801504fe 0x1f7a01ac15b0321) (w 0xd43e98489023e 0x7c3ab80090906 0x5413f800f0626 0x63200fc00d0fd2)) (q (w 0x23bc0a8871d0236 0x9fc02b8221004e 0xac24787de804f 0x1f1401387570012) (w 0x7c2cf81a50fea 0x3c00b800d0fd2 0x1c200fc01504fe 0x9fc1898755006a))) (q (q (w 0x120c24e84a1094e 0x5400f80010926 0x1d43ef4015801e 0x1d5c00480530026) (w 0x12f2004c7e90cd2 0x9fc4b188590022 0x20ec3fe80091062 0x2600a800f001a)) (q (w 0x4600b800f0036 0x4413f80350fa1 0x128424e84830eaa 0xc4c0048001094e) (w 0x94c3668009801e 0x2400687890eba 0x5d4079819c801f 0x56c008c7a50f82)))) (q (q (q (w 0x12343a1877f0f02 0x3c3c384a3092e 0x243c480010906 0x5140dd4009801a) (w 0x1ee41e887c8801b 0x15241fa8558801f 0x133c2a088fe8027 0x7ea00ac55b0aae)) (q (w 0x1e9c006401789ce 0x1b62006c55909b2 0x6e27084e30212 0x1b2a00fc1b10011) (w 0x7c3a0800904aa 0xe5c035835e803f 0x9e26b82f507f6 0xa62015c52d0705))) (q (q (w 0x12cc0e94035876e 0x11e16e80d4806f 0x172024c57f0e79 0x160c080404d891e) (w 0x14e1e18118809f 0x6aa02bc4b500e5 0x1224398405d8a5e 0x1ae1db81f880c7)) (q (w 0x15a038c3bf0215 0x9e400640578b1e 0x176259805c801b 0xb02039c4af0389) (w 0x18a40d981cf018a 0x23340b4881312f2 0x271a03ac28b118e 0x12a40e286290082))))) (q (q (q (q (w 0x1d646688c700ea 0x20e40982550dc9 0x2740a340878012 0x4242e980bb0376) (w 0x58443a81c5001e 0x237404384a90892 0x884293823b11de 0x3e00482c300ea)) (q (w 0x1f0425485d30281 0x884293800f010e 0x1d24039875a801f 0x102c21b400f801e) (w 0x4241f6838909c2 0x1f2425281fd024e 0x15dc2cd88eb0e0e 0x20c254883d038a))) (q (q (w 0x712039c2c300ea 0x3c039875b0102 0x22007c01f0012 0xf444cb407384aa) (w 0x1d6c03986e480eb 0x1bc426c897c8103 0x190414988130fd6 0x20e11085290b1e)) (q (w 0x3e007801f0102 0x25e41928937039d 0xd4361828b1136 0xcf2040c55d0586) (w 0x249c2a5889f013a 0x24e406d81f10376 0x174c2b984f9138e 0x12a42248109035a)))) (q (q (q (w 0x157400480730102 0x1ea2043c2210a52 0x207c29e8997095e 0x7c007808700e6) (w 0x14d419340878a52 0x16402080150652 0xdec19283e505d2 0x226c1d383a90d5a)) (q (w 0x19e402788b90516 0x7f427186c30c62 0x122c36f8035073a 0x160c20386d30dae) (w 0x22a00ac6d90012 0x16403c87a70426 0x4c19289c3039e 0xa2c44d8287004e))) (q (q (w 0x22e436184cf06f6 0x19e435684730a0a 0x6c1ce804f0ca2 0x1b4c36f849103fa) (w 0x160c203855d0586 0x1cc00a86d90012 0x1eb403a87bc8027 0x207c4cb86d4802b)) (q (w 0x14a4043801300e6 0x1bea009c00f003e 0xf2013c7bd006a 0x20436a40138026) (w 0x1b7c24a8070809f 0x13a038c6d50db2 0x13e00485ef00e6 0x17bc18983d310e9))))))) (q (q (q (q (q (q (w 0x1cc2f78071009e 0x7c0078013007a 0x1dd412586e4801f 0x13e3d780248027) (w 0x24036858f0025 0x1ebc24180248027 0x4c2cd816f107a 0x1c600780138012)) (q (w 0x13e24184bb009d 0x1aec1d4806105e1 0xdec1c682fd1082 0x1f94024833b0d42) (w 0x101c26287d912d2 0x6ec27989988093 0x1e9c4d882271016 0x7a44ca802102aa))) (q (q (w 0xbc0dd402182f2 0x36006851d0a96 0x20f2017c24b0011 0x89c48b40738b36) (w 0x81c27f81bb0aca 0x1a940d08435041a 0x201c46280610ca2 0x5e410e83b10d62)) (q (w 0x1dbc3b580af080e 0x1e60ae807c80eb 0x5c406280c30cea 0x141c235407d801a) (w 0x1f43764081880e 0xf9404083ed0e1a 0x1da424286530ece 0x2bc294876f00ea)))) (q (q (q (w 0x1d8c20385830256 0x1cc01787650ed6 0x1932043c009009e 0x5c406280c300f2) (w 0x19c3564079801a 0xb43288029025a 0xec43268807132a 0x240bc80c3018a)) (q (w 0x27a014c6df080e 0x160c32983a7058a 0xb41f28078805b 0x1b6427184850dae) (w 0x1b7c41e84070052 0xb600486db004a 0xbf435188a310e1 0x13fc03083290aca))) (q (q (w 0x26f417486ad06f6 0x18c432883a9025a 0x194c13583eb10fa 0x2284002829b00d6) (w 0x1b7c012802d0d8a 0x101c36786db0d86 0x1b4c00480b30b06 0x160048087009e)) (q (w 0x1b2a016c81f10b5 0x13c043802d000a 0x160388009001e 0x231c1ca8107018d) (w 0x54c4654067919a 0x236439a80450f4e 0x19c09f83ed0ca6 0x12143f18179048e))))) (q (q (q (q (w 0x14a4110812b089a 0x2bc3fc82030016 0xb0c3f887b90f92 0x13c03981c50456) (w 0x1e94033400b8012 0xf8c1f687010516 0x149c1108179048e 0xce44c84045838a)) (q (w 0x152c437852309ba 0x194c39281e707ca 0x16c0bb81cf0342 0x18ac0a9844b00d7) (w 0xa2c46388dd0f4a 0x1c61108529119a 0x11403889ad0e01 0x1160048583080e))) (q (q (w 0x25a42b284ff015d 0x231432886a5086a 0x91c14a83b1100e 0x101c115822102f2) (w 0x242c1852700e3 0x14a4035862c80f3 0x54c46388cd0442 0xa2c3d2844b11ba)) (q (w 0x1c5406284c680d7 0x12140248006810f 0x1e940358081010e 0x101c115828b1136) (w 0x126004812b0b06 0x121432983ed0df1 0x9e2c18407004e 0x56c2a8832308c5)))) (q (q (q (w 0x1bf2035c7a5017e 0x9c003865307da 0x20f442d804900d6 0x4ac2c184070456) (w 0x4ac02280790012 0xf4c42d40078012 0x3940ec80a2804f 0xfbc04b85d50066)) (q (w 0xec440c80c70c8e 0x91c20a829b020e 0x5e4389893d0dee 0x121400a80210242) (w 0x15dc057806b0f76 0x14a4110885b0112 0x1c3c8806d0f7e 0x8ac161800b004e))) (q (q (w 0x240278073038a 0x5e40338246800f 0x121401a86d90d86 0x1b7c057806b0dae) (w 0x14a4110883d10b6 0x1b940e2822b0db6 0x1c01686d3038a 0x3c0028009009e)) (q (w 0x12fc261806e800b 0x166c1e94007804a 0x2e189885b107a 0x2c24184b7000d) (w 0x1600780050012 0x141de83b701c5 0x1e00283bd0d92 0x2e369816f0da9)))))) (q (q (q (q (q (w 0x3e1db83bd0772 0xef43d484bb0059 0x141db83b9000e 0x1c2cd80d8800f) (w 0x141de83b70772 0x1b841de802e800b 0x5600280078ee2 0x14010c2550dc1)) (q (w 0x7423a402d8012 0x25dc3d281130516 0x1ed411287d302b6 0x4ac3fe8583080e) (w 0x5400480050dc2 0x1f7c2978070803b 0xc4c00c87f5090a 0x4ac3ab81e3003a))) (q (q (w 0x1f142c186e1005a 0x1ff400a80090fd2 0xb62f7801d800a 0x1594134826d002d) (w 0xfa430386a5058e 0x206432388c507de 0x221a00bc5810762 0x1740a887c102b2)) (q (w 0x5c20a871d078e 0xa5403387030246 0x1f7c0bc80851362 0xb40f18483090a) (w 0x1ff4004879d0fd2 0x1b843fa80150442 0x1d5a00bc44d000a 0x1ed424c806504aa)))) (q (q (q (w 0x5411587e9002e 0x1437080090fea 0xc4c00c85ee802f 0x1400b801d002a) (w 0x56c06f8976805b 0x1343ef84490bde 0xbe3da87fd0b02 0x123c3e083c70fbd)) (q (w 0x1c742f781e30f4a 0x243f4802f082a 0x7400a82210ffa 0x1ed400b87d30fea) (w 0xbe200bc005005a 0x56c21580bf1182 0x1f04212401d8892 0x5e412382bb0de2))) (q (q (w 0x14b400c84850fbe 0x843ab40198442 0xb600480050043 0x5c00a80190fe9) (w 0x1fa4004802d03c6 0x743ef4017800a 0x120c24c848f0fa6 0x78c00b87f50626)) (q (w 0x1fa40048015005a 0xef43704015800a 0x1baa002c005002a 0x226c00480ad04aa) (w 0x101c4e24015814a 0x226c00a86e50d86 0x4ac3614015814a 0xdac00a8017824e))))) (q (q (q (q (w 0x14052889b0406 0x1b5200ac01f0012 0x5400cc3bd076e 0xedc0108008802b) (w 0x204c3f58090803b 0x7c00280a50a72 0x542c78525076e 0x204c3e2401d803a)) (q (w 0x8600a801f003a 0x842c7811d0105 0x5400e87c5003e 0x4c00ac5ef0032) (w 0x24027883c8027 0x12143b44019802a 0x4ac03a876b015e 0x1b6200ec5830162))) (q (q (w 0x1b6c07f8029090a 0x19dc00a8529003a 0x64002864b0012 0x1435485cb0026) (w 0x4e00a8009009e 0x4c36980b10ec5 0x12643254013800a 0x143b580af0033)) (q (w 0x64012401d802a 0x4c00e80b10db6 0x2400a80050d52 0x6606980148027) (w 0x1dd4203824100f9 0x4ac00c85770b1e 0x2400286770162 0x45a00cc015096e)))) (q (q (q (w 0x7612381a1044e 0x11c1f28385085d 0x5b40b8846f001a 0x143c14a8061003a) (w 0x157c4d9873f0d5a 0x19ac32886a5025a 0x2343218807118a 0xa432586d90036)) (q (w 0x101c2c18529107a 0x15c05480b50dca 0x19dc00c86db0d96 0x5425b8009000a) (w 0x5400984b7004e 0x712006c0050b96 0x1dac00a80af0906 0x1b92009c0050162))) (q (q (w 0x9424181c5046e 0x2400a86db0d96 0x142e5800d04ca 0x192c35281d68033) (w 0x160c4e7829b00ea 0x228400987750a52 0x3413284090012 0x5405784830b96)) (q (w 0x1400c80b10ed6 0x1dac0578483004e 0x5400280190162 0x4e241883c801b) (w 0x54058876b015e 0x66002800d0b36 0x6436d80130049 0x54004800d0b36)))))))) (q (q (q (q (q (q (w 0x25a2006c015001e 0x1f9420383890592 0x9425f84c10f7e 0x1b7c44d88ec8027) (w 0x18435c4019814a 0x68409689b300e2 0x79c32886a51142 0x201c46282950572)) (q (w 0x5c420383b1048e 0x88444d87c106d6 0x140528529127e 0x340e280090406) (w 0x9c16f8019002a 0x2402781c5000a 0x216a00cc015001a 0x1416f80130906))) (q (q (w 0xf4c0d380090406 0x5400680190626 0x14078800a8027 0x166c0068277084e) (w 0x4a005c0150026 0x16cc333401980e6 0x1f643e6806305d6 0x6424180250982)) (q (w 0x9dc03b80310016 0x3400480130b36 0x2e00a800f002a 0x29444d4007800e) (w 0x141288007000a 0x2f400440058016 0x21e2003c0050776 0x41dd800904b2)))) (q (q (q (w 0x1b04004400b800a 0x42006c0050776 0x56c00280010906 0x1e003800b001a) (w 0x96436f848d0db1 0x1400083bb0012 0x10433d4005800e 0x17da003c4b1011e)) (q (w 0x22b2004c1790a5e 0x12c3d2400b8046 0x94c30f8675001b 0x14313400f84b6) (w 0x88401f86328023 0x5610484708027 0x15b200cc0050ee5 0xd54005401b8b86))) (q (q (w 0x2e0ae845d08be 0x5632b80150f45 0x4200ec12911a1 0x1b8a00fc0b70172) (w 0x121c3ea4021800a 0x1426840238fc2 0x198404d800e804b 0xf7411f82390c0a)) (q (w 0x214c0ce81a30072 0x17bc0ad84830732 0x3c002878a801f 0x7b2007c0250002) (w 0x2415081b910a6 0x143ca402582f2 0x3e010800f0002 0x3e00780050631))))) (q (q (q (q (w 0x863ac84a30fed 0x9e05289770659 0x1124215815b01a1 0x6dc27b802a8053) (w 0xf4442e402b836a 0x21040588216805b 0x123c31f8043015e 0xbe3db87ed1256)) (q (w 0xf1401887e10fee 0x1d6413b87b70dc6 0x1f5422480068067 0xbc02187e10932) (w 0x1fdc3ac87ed078a 0xb437187b70066 0x8a003c0550eb2 0x1ffa011c483004a))) (q (q (w 0x1f1c2bf89870286 0x33a012c7f7000e 0x11c435f82950422 0x1a94382801d1366) (w 0x201c46283ed0ca2 0x14a403f83b11032 0x1c3e38407076e 0x5dc02d80fa805b)) (q (w 0x8a4113800b0c4e 0x1b8c196802d0a42 0x12143db87d5001a 0x943fb8529091e) (w 0xb624181430ffe 0x3ec1bb80370075 0x202c42d867b10a6 0xbe0bc8521044e)))) (q (q (q (w 0xedc094838d0c89 0x1edc03086bf0dc6 0xa843ea80fb0932 0xbc03f836d037e) (w 0x1ffc01687e102f2 0x120c3fb80250286 0x9629480070f8e 0x1e003800f0ff5)) (q (w 0xf43c580270045 0x4196825b04b2 0x1e94011400f8ff6 0xf4382877304fa) (w 0x1e2c1f6825b04a6 0x15ec00782590ca6 0x1c3e383b7080e 0x8a007c7fb0002))) (q (q (w 0x1e2c3b9852d001a 0x96c12c8253007a 0x400787ff001b 0x34000400f8ff6) (w 0xc010400d8ff6 0x1e2c382800d0b46 0x3c088812b024a 0x1fec00080070f8e)) (q (w 0x95437140018dc6 0x93c3b940038eb2 0x6c4e68214801b 0xaac16b82d50392) (w 0x3c3f7800c801f 0xaac00085290eb2 0x25c0b3400d8dc6 0x24f41e980c7096a)))))) (q (q (q (q (w 0x14ec41e82210026 0x1c09a824f0032 0x1b8c00085290eb2 0xfb405688d8801f) (w 0xf4c257810312c2 0x6429d883d0442 0x14a400387c7076e 0x14412786e30002)) (q (w 0x34088800f0d7e 0x1d6441582ab0dc6 0x1afa006c0010f16 0x1c143288139003a) (w 0xf8c1d883ed100e 0x101c3c583b70222 0x1fdc00687ff0afe 0x1a2007c0070f8e))) (q (q (w 0x24fc00f81cf00b2 0x1c144b087b7002a 0x10d41f6837b0712 0x19443fb800107c6) (w 0x1f1c1db83b1100e 0x249c0f94013800e 0x49408d89610e3e 0x194400e86bf0026)) (q (w 0xedc00c83b1100e 0x1f1c3fb857f080e 0x1d64007824f000e 0x1b8c00687ff0f16) (w 0x9402140038006 0x4003806c801b 0x1fb4006800f8006 0xc00387c7076e)))) (q (q (q (w 0x1b8c06b800d8002 0x112400580288027 0x123c24c87e10faa 0x2e3fb84830f6e) (w 0x4c057848300f5 0x232a00ac7ed0006 0x120c00a800901ee 0xc42d287ed015e)) (q (w 0x400980030032 0x21ea00ac007001a 0x5419080090ad2 0xc42d280ef0906) (w 0x643f680af0016 0x3400080030026 0xcd44564009800e 0x7cc1ff81cd0056))) (q (q (w 0xfb4029871f07c6 0xa443718705002e 0x147444382750392 0x26141db85a50636) (w 0x1c3e3800d0f16 0x68c0cf81e50016 0x1f8424287d502b6 0x400c87f70012)) (q (w 0xc00980af0906 0x25c0b940018fda 0x402f805b0022 0x1f8424287d5001e) (w 0x2bc3fb800b0012 0xc00980190fda 0xa 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h42 h43 h58 h59 h62 h75 h76 h81 h91 h120 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1202,(R u43 Z2383 43),Z3615⟩,⟨Z366,Z1540,Z2646,Z3830⟩,⟨(R Z747 u11 11),(R u43 Z1773 43),Z2869,(R Z3957 u120 120)⟩,⟨(R Z985 u81 81),Z2019,Z3273,Z4072⟩⟩,⟨⟨(R u65 Z64 65),(R u121 (R u91 Z1265 91) 121),Z2428,Z3663⟩,⟨(R u75 (R u65 Z446 65) 75),(R u91 Z1580 91),Z2664,Z3882⟩,⟨Z788,Z1853,(R u121 Z2943 121),Z3980⟩,⟨(R Z1040 u92 92),(R u42 Z2135 42),Z3309,(R Z4099 u62 62)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),(R u91 (R u75 Z1381 75) 91),Z2474,Z3719⟩,⟨(R (R Z511 u76 76) u106 106),Z1603,(R u37 (R u21 Z2716 21) 37),Z3917⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1896 101),Z3105,Z4017⟩,⟨(R u21 Z1080 21),(R u43 Z2229 43),Z3432,Z4136⟩⟩,⟨⟨Z186,(R u85 Z1482 85),(R Z2592 u122 122),Z3780⟩,⟨Z678,(R u101 (R u65 Z1692 65) 101),Z2806,(R Z3937 u76 76)⟩,⟨Z927,(R u37 Z1960 37),(R Z3233 u59 59),Z4037⟩,⟨(R u21 Z1142 21),(R u101 Z2313 101),Z3509,(R Z4152 u62 62)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1216,(R u43 Z2389 43),Z3620⟩,⟨Z400,Z1544,Z2650,Z3854⟩,⟨(R u75 Z757 75),Z1797,Z2883,Z3961⟩,⟨(R u28 Z1004 28),Z2028,Z3283,Z4076⟩⟩,⟨⟨(R u65 Z69 65),(R u121 (R u91 Z1277 91) 121),Z2437,Z3670⟩,⟨(R u42 Z469 42),(R u91 Z1585 91),Z2675,Z3889⟩,⟨Z795,Z1867,(R u121 (R u91 Z3029 91) 121),Z3989⟩,⟨(R u21 Z1050 21),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3318,Z4105⟩⟩,⟨⟨Z149,(R u28 Z1405 28),(R u121 Z2516 121),Z3742⟩,⟨(R u28 Z577 28),Z1634,(R u101 (R u85 Z2742 85) 101),(R Z3922 u76 76)⟩,⟨Z883,(R u37 Z1907 37),(R u121 Z3137 121),Z4022⟩,⟨(R u85 Z1104 85),(R u42 Z2234 42),Z3439,Z4140⟩⟩,⟨⟨Z287,Z1503,(R Z2616 u59 59),Z3787⟩,⟨Z697,Z1712,Z2823,Z3941⟩,⟨(R Z933 u81 81),(R u37 Z1970 37),Z3246,Z4043⟩,⟨(R u85 Z1158 85),(R u42 Z2336 42),Z3521,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1225,(R u43 Z2399 43),Z3645⟩,⟨Z406,Z1550,Z2654,Z3862⟩,⟨Z777,(R Z1817 u107 107),(R u57 Z2925 57),Z3969⟩,⟨Z1016,Z2042,Z3293,Z4085⟩⟩,⟨⟨(R u1 Z89 1),(R u28 Z1300 28),Z2457,Z3707⟩,⟨(R u42 Z475 42),Z1589,Z2682,Z3901⟩,⟨Z806,(R u37 Z1882 37),Z3052,Z4001⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R u43 (R (R Z2193 u11 11) u41 41) 43) u59 59),Z3327,Z4109⟩⟩,⟨⟨Z158,(R u28 Z1409 28),(R Z2562 u58 58),Z3758⟩,⟨Z621,(R Z1653 u92 92),Z2765,(R Z3927 u76 76)⟩,⟨Z904,Z1931,Z3199,Z4028⟩,⟨(R u85 Z1109 85),Z2266,Z3458,(R Z4144 u120 120)⟩⟩,⟨⟨(R Z298 u69 69),Z1529,Z2624,Z3816⟩,⟨Z718,(R u42 Z1732 42),Z2850,Z3947⟩,⟨(R u91 Z967 91),Z1983,Z3261,Z4047⟩,⟨(R u85 Z1168 85),(R Z2353 u62 62),Z3559,Z4160⟩⟩⟩,⟨⟨⟨Z35,Z1235,Z2411,Z3654⟩,⟨(R u65 Z437 65),Z1562,Z2659,Z3868⟩,⟨Z783,Z1841,(R u121 Z2936 121),Z3975⟩,⟨Z1031,Z2055,Z3300,Z4094⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1336 u92 92) u122 122),Z2462,Z3713⟩,⟨Z502,(R u91 Z1596 91),Z2689,Z3911⟩,⟨Z817,(R u101 Z1891 101),(R (R Z3100 u92 92) u122 122),(R Z4009 u120 120)⟩,⟨(R u85 Z1068 85),(R u43 (R u42 Z2225 42) 43),Z3341,Z4113⟩⟩,⟨⟨Z174,(R u28 Z1413 28),Z2580,Z3762⟩,⟨Z648,(R Z1658 u92 92),Z2797,(R Z3933 u76 76)⟩,⟨Z923,(R u101 Z1939 101),(R Z3209 u122 122),(R Z4032 u62 62)⟩,⟨Z1129,(R u37 Z2284 37),Z3501,Z4148⟩⟩,⟨⟨Z333,Z1536,Z2641,Z3826⟩,⟨Z722,(R Z1760 u106 106),(R Z2856 u120 120),Z3953⟩,⟨(R u91 Z971 91),(R u101 Z1998 101),Z3269,Z4066⟩,⟨Z1196,Z2371,Z3569,(R Z4164 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1205,Z2385,Z3616⟩,⟨Z393,Z1541,Z2647,Z3832⟩,⟨(R Z749 u11 11),(R u43 Z1782 43),Z2880,Z3958⟩,⟨Z989,Z2020,Z3274,Z4073⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),(R Z2429 u107 107),Z3665⟩,⟨(R u75 (R u65 Z447 65) 75),Z1582,Z2665,Z3883⟩,⟨Z789,Z1859,(R (R u121 Z2945 121) u122 122),Z3981⟩,⟨(R Z1041 u92 92),(R (R u42 (R Z2138 u41 41) 42) u58 58),(R Z3311 u120 120),(R Z4100 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 (R u75 Z1384 75) 91),Z2485,Z3721⟩,⟨(R u91 (R u75 Z550 75) 91),Z1606,(R u37 (R u21 Z2719 21) 37),(R Z3918 u76 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),(R u57 Z3117 57),Z4019⟩,⟨(R u21 Z1081 21),(R u43 Z2230 43),Z3433,(R Z4137 u120 120)⟩⟩,⟨⟨(R Z191 u76 76),(R u85 Z1487 85),(R Z2593 u122 122),Z3782⟩,⟨Z681,(R u101 (R u65 Z1698 65) 101),Z2811,(R (R Z3938 u62 62) u76 76)⟩,⟨Z929,(R u37 Z1961 37),(R Z3234 u59 59),Z4038⟩,⟨(R u21 Z1145 21),Z2325,Z3512,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1219,Z2392,Z3632⟩,⟨Z402,Z1545,Z2651,Z3858⟩,⟨(R u75 Z761 75),Z1801,Z2884,Z3963⟩,⟨(R u28 Z1006 28),Z2030,Z3284,(R Z4077 u62 62)⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2438,Z3675⟩,⟨Z471,(R u91 Z1586 91),Z2676,Z3891⟩,⟨Z796,Z1869,(R u121 Z3036 121),Z3990⟩,⟨(R u21 Z1052 21),(R (R u42 (R Z2142 u41 41) 42) u58 58),Z3321,Z4106⟩⟩,⟨⟨Z150,(R u28 Z1406 28),(R Z2537 u81 81),Z3752⟩,⟨(R Z587 u11 11),Z1641,(R u101 (R u85 Z2745 85) 101),(R Z3923 u76 76)⟩,⟨Z898,(R u37 Z1910 37),(R u121 Z3138 121),Z4025⟩,⟨(R u85 Z1106 85),(R u42 Z2235 42),Z3446,Z4141⟩⟩,⟨⟨Z288,Z1511,(R Z2618 u59 59),Z3789⟩,⟨Z708,(R u42 Z1726 42),Z2824,Z3943⟩,⟨(R Z934 u81 81),(R u37 Z1971 37),Z3258,Z4044⟩,⟨(R u85 Z1159 85),(R u42 Z2340 42),Z3524,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1230 u120 120),(R u43 Z2400 43),Z3647⟩,⟨(R u1 Z414 1),Z1551,Z2655,Z3863⟩,⟨Z778,Z1818,(R u57 Z2927 57),Z3972⟩,⟨Z1019,Z2044,Z3294,Z4086⟩⟩,⟨⟨(R u1 Z91 1),(R u28 Z1302 28),Z2458,Z3708⟩,⟨(R u42 Z478 42),(R u91 Z1591 91),Z2683,Z3903⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),(R (R Z3073 u58 58) u59 59),Z4003⟩,⟨(R u85 Z1060 85),(R (R u43 (R (R Z2194 u11 11) u41 41) 43) u59 59),Z3328,(R Z4110 u120 120)⟩⟩,⟨⟨Z159,(R u28 Z1410 28),(R Z2563 u58 58),Z3759⟩,⟨Z622,(R Z1654 u92 92),Z2766,(R Z3928 u76 76)⟩,⟨Z920,(R u101 Z1936 101),(R Z3205 u122 122),Z4029⟩,⟨(R u85 Z1110 85),(R (R (R Z2271 u76 76) u106 106) u107 107),Z3463,Z4145⟩⟩,⟨⟨Z300,Z1530,Z2627,Z3820⟩,⟨Z719,Z1735,Z2851,Z3948⟩,⟨Z968,(R u101 Z1987 101),Z3262,(R Z4048 u62 62)⟩,⟨(R u85 Z1170 85),Z2358,Z3560,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1242 57),Z2416,Z3656⟩,⟨(R u65 Z440 65),Z1563,Z2660,Z3875⟩,⟨Z784,Z1842,(R u121 Z2938 121),(R Z3977 u120 120)⟩,⟨(R Z1036 u92 92),(R Z2058 u120 120),Z3302,(R Z4096 u120 120)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1337 u92 92) u122 122),Z2466,Z3715⟩,⟨(R (R Z507 u76 76) u106 106),(R u91 Z1597 91),Z2693,Z3912⟩,⟨Z819,(R u101 Z1892 101),(R (R Z3101 u92 92) u122 122),Z4011⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u43 (R u42 Z2226 42) 43),Z3390,Z4133⟩⟩,⟨⟨Z177,(R u28 Z1414 28),(R Z2588 u122 122),Z3763⟩,⟨Z651,(R u37 (R u1 Z1666 1) 37),Z2799,(R Z3934 u76 76)⟩,⟨Z924,(R u101 Z1940 101),(R Z3210 u122 122),Z4033⟩,⟨(R u21 Z1131 21),(R u37 Z2285 37),Z3503,Z4149⟩⟩,⟨⟨Z334,Z1537,Z2642,Z3827⟩,⟨Z723,(R Z1763 u106 106),Z2861,Z3954⟩,⟨Z972,Z2011,Z3270,Z4067⟩,⟨Z1197,Z2375,Z3570,(R Z4165 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1213,(R u43 Z2387 43),Z3618⟩,⟨Z395,Z1542,Z2648,Z3833⟩,⟨(R u75 Z751 75),(R u43 Z1785 43),Z2881,(R Z3959 u62 62)⟩,⟨(R u28 Z994 28),Z2025,Z3281,Z4074⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1271 121),(R Z2430 u107 107),Z3666⟩,⟨Z459,Z1583,Z2666,Z3885⟩,⟨Z790,Z1861,(R u121 Z3026 121),Z3983⟩,⟨(R u21 Z1048 21),(R u42 (R Z2139 u41 41) 42),(R Z3314 u120 120),Z4101⟩⟩,⟨⟨Z141,(R u91 (R u75 Z1387 75) 91),Z2488,Z3722⟩,⟨(R u91 (R u75 Z555 75) 91),(R u28 Z1612 28),(R u37 (R u21 Z2720 21) 37),(R Z3919 u76 76)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3118 57),Z4020⟩,⟨(R u21 Z1085 21),(R u43 Z2232 43),Z3434,Z4138⟩⟩,⟨⟨Z262,Z1496,Z2594,Z3784⟩,⟨Z687,(R u101 (R u65 Z1703 65) 101),Z2814,(R Z3939 u76 76)⟩,⟨(R Z930 u81 81),(R u37 Z1962 37),(R Z3236 u59 59),Z4041⟩,⟨(R u85 Z1156 85),Z2329,Z3517,(R Z4154 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1220,(R u43 Z2394 43),Z3635⟩,⟨Z404,Z1546,Z2652,Z3859⟩,⟨(R u75 Z762 75),(R Z1813 u107 107),Z2885,Z3964⟩,⟨(R u28 Z1007 28),Z2031,(R Z3288 u62 62),Z4078⟩⟩,⟨⟨(R u65 Z71 65),(R u28 Z1291 28),Z2450,Z3680⟩,⟨(R u42 Z472 42),Z1587,Z2677,(R Z3895 u76 76)⟩,⟨Z797,(R u37 Z1879 37),(R u121 (R u91 Z3038 91) 121),Z3993⟩,⟨(R u21 Z1053 21),(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3322,Z4107⟩⟩,⟨⟨Z152,(R u28 Z1407 28),Z2541,Z3755⟩,⟨Z618,Z1646,(R u101 (R u85 Z2746 85) 101),(R Z3925 u76 76)⟩,⟨Z899,(R u37 Z1911 37),(R u121 Z3144 121),Z4026⟩,⟨(R u85 Z1107 85),(R u42 Z2236 42),Z3449,Z4142⟩⟩,⟨⟨Z290,Z1514,(R Z2619 u59 59),Z3791⟩,⟨Z710,(R u42 Z1727 42),Z2829,Z3944⟩,⟨Z936,(R u37 Z1972 37),Z3259,Z4045⟩,⟨(R u85 Z1166 85),(R u42 Z2342 42),Z3525,(R Z4158 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1231 u120 120),(R u43 Z2401 43),Z3652⟩,⟨(R (R Z429 u11 11) u41 41),Z1553,Z2657,Z3864⟩,⟨Z780,Z1831,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3973⟩,⟨Z1022,Z2048,Z3296,Z4088⟩⟩,⟨⟨(R u1 Z92 1),(R Z1313 u58 58),Z2460,Z3710⟩,⟨(R u42 Z479 42),(R u91 Z1592 91),Z2687,Z3906⟩,⟨Z811,(R u101 Z1889 101),Z3095,Z4005⟩,⟨(R u85 Z1062 85),Z2223,Z3331,Z4111⟩⟩,⟨⟨Z160,(R u28 Z1411 28),(R Z2565 u58 58),Z3760⟩,⟨(R Z643 u5 5),(R Z1655 u92 92),(R Z2778 u62 62),(R Z3931 u76 76)⟩,⟨Z921,(R u101 Z1937 101),(R Z3206 u122 122),(R Z4030 u120 120)⟩,⟨(R u85 Z1111 85),(R (R (R Z2272 u76 76) u106 106) u107 107),Z3467,(R Z4146 u62 62)⟩⟩,⟨⟨Z309,Z1532,Z2630,Z3823⟩,⟨Z720,Z1750,Z2852,Z3949⟩,⟨Z969,(R u101 Z1995 101),Z3263,Z4049⟩,⟨Z1182,Z2365,Z3563,(R Z4162 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1245 57),Z2418,Z3658⟩,⟨(R u65 Z441 65),Z1569,Z2661,Z3880⟩,⟨Z786,Z1843,(R u121 Z2939 121),Z3978⟩,⟨(R Z1037 u92 92),(R u121 Z2109 121),Z3303,Z4097⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z1338 u92 92) u122 122),Z2468,Z3716⟩,⟨(R (R Z508 u76 76) u106 106),(R u91 Z1598 91),(R Z2696 u120 120),Z3915⟩,⟨Z823,(R u101 Z1894 101),(R (R Z3102 u92 92) u122 122),(R Z4013 u62 62)⟩,⟨Z1076,(R u43 (R u42 Z2227 42) 43),Z3403,Z4134⟩⟩,⟨⟨Z179,(R u85 Z1475 85),(R Z2589 u122 122),Z3775⟩,⟨(R Z666 u69 69),(R u37 (R u1 Z1672 1) 37),(R Z2802 u120 120),(R Z3935 u76 76)⟩,⟨Z925,(R u101 Z1941 101),Z3211,Z4035⟩,⟨(R u21 Z1133 21),(R u37 Z2290 37),Z3505,(R Z4150 u120 120)⟩⟩,⟨⟨Z360,Z1538,Z2644,Z3828⟩,⟨Z724,Z1765,Z2862,Z3955⟩,⟨(R u91 Z980 91),Z2016,Z3271,Z4070⟩,⟨Z1200,(R Z2377 u106 106),Z3613,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1214,(R u43 Z2388 43),Z3619⟩,⟨Z399,Z1543,Z2649,Z3835⟩,⟨(R u75 Z756 75),Z1788,Z2882,Z3960⟩,⟨(R u28 Z997 28),Z2027,Z3282,(R Z4075 u120 120)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 (R u91 Z1274 91) 121),Z2435,Z3668⟩,⟨(R u42 Z463 42),(R u91 Z1584 91),Z2667,Z3886⟩,⟨Z793,Z1866,(R u121 Z3027 121),Z3987⟩,⟨(R u21 Z1049 21),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3317,Z4102⟩⟩,⟨⟨Z146,(R (R u91 Z1389 91) u92 92),(R u57 Z2490 57),Z3724⟩,⟨(R (R (R u75 Z560 75) u76 76) u107 107),Z1630,(R u101 (R u85 Z2736 85) 101),(R Z3920 u76 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1906 37),(R u121 Z3132 121),Z4021⟩,⟨(R u85 Z1103 85),(R u43 Z2233 43),Z3436,(R Z4139 u62 62)⟩⟩,⟨⟨Z284,Z1500,(R Z2615 u59 59),Z3786⟩,⟨Z692,(R u101 (R u65 Z1704 65) 101),Z2815,Z3940⟩,⟨(R Z932 u81 81),(R u37 Z1969 37),(R Z3237 u59 59),Z4042⟩,⟨(R u85 Z1157 85),(R u42 Z2330 42),Z3519,(R Z4155 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1222,(R u43 Z2395 43),Z3644⟩,⟨Z405,Z1548,Z2653,Z3861⟩,⟨Z774,(R Z1815 u107 107),(R u57 Z2923 57),Z3966⟩,⟨Z1012,Z2034,Z3291,Z4079⟩⟩,⟨⟨Z88,Z1296,Z2456,Z3690⟩,⟨(R u42 Z474 42),Z1588,Z2681,Z3900⟩,⟨Z805,(R u37 Z1880 37),(R u121 (R u91 Z3040 91) 121),Z3999⟩,⟨(R u21 Z1057 21),(R u43 (R (R Z2192 u11 11) u41 41) 43),Z3325,Z4108⟩⟩,⟨⟨Z155,(R u28 Z1408 28),Z2557,Z3756⟩,⟨Z619,Z1647,Z2753,(R Z3926 u76 76)⟩,⟨Z901,(R u37 Z1913 37),Z3188,Z4027⟩,⟨(R u85 Z1108 85),Z2242,Z3454,Z4143⟩⟩,⟨⟨(R Z296 u69 69),Z1527,(R Z2620 u59 59),Z3810⟩,⟨Z714,(R u42 Z1729 42),Z2830,Z3946⟩,⟨(R Z957 u27 27),(R u37 Z1974 37),Z3260,(R Z4046 u120 120)⟩,⟨(R u85 Z1167 85),(R u42 Z2347 42),Z3546,(R Z4159 u62 62)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1232 u120 120),Z2406,Z3653⟩,⟨(R u75 (R u65 Z434 65) 75),Z1557,Z2658,Z3866⟩,⟨Z782,Z1839,(R u121 Z2935 121),Z3974⟩,⟨Z1028,Z2050,Z3297,Z4090⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),Z1331,Z2461,Z3712⟩,⟨Z491,Z1595,Z2688,Z3910⟩,⟨Z813,(R u101 Z1890 101),(R Z3099 u122 122),Z4006⟩,⟨(R u85 Z1066 85),(R u43 (R u42 Z2224 42) 43),Z3339,(R Z4112 u62 62)⟩⟩,⟨⟨Z161,(R u28 Z1412 28),(R Z2567 u58 58),Z3761⟩,⟨Z647,(R Z1657 u92 92),Z2796,(R Z3932 u76 76)⟩,⟨Z922,(R u101 Z1938 101),(R Z3207 u122 122),Z4031⟩,⟨(R u85 Z1112 85),(R u37 Z2278 37),Z3493,Z4147⟩⟩,⟨⟨(R Z323 u5 5),Z1533,Z2636,Z3825⟩,⟨Z721,Z1754,(R Z2855 u120 120),Z3952⟩,⟨(R u91 Z970 91),(R u101 Z1996 101),Z3264,Z4065⟩,⟨Z1191,Z2369,Z3564,(R (R Z4163 u62 62) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1256 u27 27),Z2424,Z3661⟩,⟨(R u75 (R u65 Z443 65) 75),Z1573,Z2662,Z3881⟩,⟨Z787,Z1844,(R u121 Z2941 121),(R Z3979 u62 62)⟩,⟨(R Z1039 u92 92),(R (R Z2112 u106 106) u107 107),Z3306,Z4098⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z1340 u92 92) u122 122),Z2470,Z3718⟩,⟨(R (R Z509 u76 76) u106 106),Z1599,(R u37 (R u21 Z2710 21) 37),(R Z3916 u62 62)⟩,⟨(R Z825 u76 76),(R u101 Z1895 101),(R (R Z3104 u92 92) u122 122),Z4015⟩,⟨(R u21 Z1077 21),(R u43 Z2228 43),Z3410,Z4135⟩⟩,⟨⟨Z183,(R u85 Z1478 85),(R Z2591 u122 122),Z3776⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),(R Z2803 u120 120),(R (R Z3936 u76 76) u120 120)⟩,⟨Z926,Z1957,(R Z3232 u59 59),Z4036⟩,⟨(R u21 Z1140 21),(R u101 Z2304 101),Z3508,Z4151⟩⟩,⟨⟨Z363,Z1539,Z2645,Z3829⟩,⟨(R Z746 u11 11),(R u43 Z1770 43),Z2865,Z3956⟩,⟨(R u91 Z982 91),Z2017,Z3272,Z4071⟩,⟨Z1201,Z2382,Z3614,(R Z4167 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

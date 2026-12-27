import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2675390 : Store4 := (node (node (node (node (node (lf 57349) (lf 105015642808479) (lf 15906709713) (lf 138551351017536)) (node (lf 30238650327059) (lf 1794253) (lf 1024121) (lf 30238650327059)) (node (lf 55528894275589) (lf 9076798002144061571270) (lf 3178845) (lf 55528894275589)) (node (lf 6863008549520194945170) (lf 55531981545509) (lf 123155906297886) (lf 6863008549520194945170))) (node (node (lf 13221601413) (lf 1613893) (lf 2023651) (lf 126458065109076)) (node (lf 14563877015) (lf 7449747535) (lf 3350935) (lf 14563877015)) (node (lf 15637749927) (lf 136904298930391) (lf 3252619) (lf 15637749927)) (node (lf 12282306713) (lf 8781695141208057757862) (lf 16643981347) (lf 12282306713))) (node (node (lf 110512261177481) (lf 8412634141899923931268) (lf 8121147447) (lf 110512261177481)) (node (lf 846764701413228684) (lf 15101206729) (lf 3506485) (lf 846764701413228684)) (node (lf 12684992677) (lf 6376087635) (lf 136349106503696) (lf 12684992677)) (node (lf 12819341499) (lf 15638241449) (lf 16644374648) (lf 12819341499))) (node (node (lf 46731190509587) (lf 7896134315035445444742) (lf 136905708339416) (lf 46731190509587)) (node (lf 123705863954585) (lf 102762974726248130400632852) (lf 3162443) (lf 123705863954585)) (node (lf 8781505959783715618958) (lf 123710025097375) (lf 15436284006) (lf 8781505959783715618958)) (node (lf 139100905971869) (lf 16980484325) (lf 123157516910646) (lf 139100905971869)))) (node (node (node (lf 1335429) (lf 12953559217) (lf 130857723297968) (lf 15033983072)) (node (lf 47832447049751) (lf 1053962173398220994) (lf 794689) (lf 47832447049751)) (node (lf 125905424130181) (lf 9076798002144061472918) (lf 3514795) (lf 125905424130181)) (node (lf 11363716796102272647188) (lf 107598678076773038304034852) (lf 1376419) (lf 11363716796102272647188))) (node (node (lf 2617434119) (lf 55531042086981) (lf 2056371) (lf 125358687682646)) (node (lf 102815008792731) (lf 14966972615) (lf 3522833) (lf 102815008792731)) (node (lf 11879653513) (lf 136904298930389) (lf 3473785) (lf 11879653513)) (node (lf 12953493657) (lf 66527500755045) (lf 12215189558) (lf 12953493657))) (node (node (lf 918828892453732493) (lf 47834058006599) (lf 7986798679) (lf 918828892453732493)) (node (lf 88521357615255) (lf 5839167571) (lf 3506487) (lf 88521357615255)) (node (lf 15906218125) (lf 105181121531399715726917660) (lf 1335448) (lf 15906218125)) (node (lf 35738222026805) (lf 16712016041) (lf 13087703092) (lf 35738222026805))) (node (node (lf 46732801122309) (lf 99135754527527676485877828) (lf 16980599003) (lf 46732801122309)) (node (lf 123705863905425) (lf 118761551708356) (lf 3342667) (lf 123705863905425)) (node (lf 11879702697) (lf 123710025113761) (lf 16912679036) (lf 11879702697)) (node (lf 35738356211759) (lf 139104127590605) (lf 138550679928886) (lf 35738356211759)))) (node (node (node (lf 1597575) (lf 565315) (lf 958547) (lf 16913031292)) (node (lf 118209782161559) (lf 7315628109) (lf 8120967233) (lf 118209782161559)) (node (lf 1368103) (lf 66526426882133) (lf 3539301) (lf 1368103)) (node (lf 846776247694688404) (lf 1062977070777794724) (lf 12886237248) (lf 846776247694688404))) (node (node (lf 13355786375) (lf 125907840344261) (lf 8121131093) (lf 136354475212896)) (node (lf 51131384602653) (lf 1712209) (lf 3211559) (lf 51131384602653)) (node (lf 1532077) (lf 136903762026649) (lf 3219847) (lf 1532077)) (node (lf 16711590041) (lf 15638257893) (lf 13423149128) (lf 16711590041))) (node (node (lf 927837191354310790) (lf 56630687948871) (lf 16712130775) (lf 927837191354310790)) (node (lf 8191075032088930599054) (lf 14698586323) (lf 3408193) (lf 8191075032088930599054)) (node (lf 3154436111) (lf 52232909938719) (lf 12886147136) (lf 3154436111)) (node (lf 33538661785629) (lf 876643) (lf 12080472116) (lf 33538661785629))) (node (node (lf 86321931657349) (lf 8560262142083443769540) (lf 16980590828) (lf 86321931657349)) (node (lf 319523) (lf 118761551593620) (lf 3473749) (lf 319523)) (node (lf 12953460909) (lf 123709957996704) (lf 123155772080156) (lf 12953460909)) (node (lf 4362592287) (lf 7449927759) (lf 116561118134336) (lf 4362592287)))) (node (node (node (lf 1409359877) (lf 1614019) (lf 811059) (lf 15772221512)) (node (lf 6715326495144419672198) (lf 13758931085) (lf 3227907) (lf 6715326495144419672198)) (node (lf 100617059377319) (lf 119311441764553) (lf 3285391) (lf 100617059377319)) (node (lf 11437512780695877238806) (lf 108203214782563847118798886) (lf 14362632278) (lf 11437512780695877238806))) (node (node (lf 1188989884648439812) (lf 125907840311429) (lf 7852433461) (lf 16643981419)) (node (lf 103914654638235) (lf 15101206735) (lf 3309867) (lf 103914654638235)) (node (lf 1053944579064430754) (lf 136903761928345) (lf 3506559) (lf 1053944579064430754)) (node (lf 16711491737) (lf 15638257833) (lf 15302197348) (lf 16711491737))) (node (node (lf 10403094675) (lf 127008023060679) (lf 1117028512710705334) (lf 10403094675)) (node (lf 35736342749213) (lf 1744981) (lf 3342663) (lf 35736342749213)) (node (lf 16040468655) (lf 123710025195735) (lf 14228324436) (lf 16040468655)) (node (lf 139101174472885) (lf 1925347) (lf 13087719478) (lf 139101174472885))) (node (node (lf 117110136348821) (lf 647245) (lf 1007711) (lf 117110136348821)) (node (lf 1466531) (lf 103367511432038939215151126) (lf 3408215) (lf 1466531)) (node (lf 3691421747) (lf 6913040483) (lf 100066161770526) (lf 3691421747)) (node (lf 4228243487) (lf 16040714415) (lf 126456722931776) (lf 4228243487))))) (node (node (node (node (lf 9518817198302440767492) (lf 864796144299262110) (lf 15906709681) (lf 13423370312)) (node (lf 47830836371475) (lf 1695939) (lf 1024065) (lf 47830836371475)) (node (lf 10773348923200854310916) (lf 8191327264458147414166) (lf 3277149) (lf 10773348923200854310916)) (node (lf 1482805) (lf 57731139018789) (lf 136350046027806) (lf 1482805))) (node (node (lf 13221666949) (lf 46734412161093) (lf 2023635) (lf 15772319828)) (node (lf 10805780629) (lf 14027448519) (lf 3547567) (lf 10805780629)) (node (lf 11879653541) (lf 123709622509721) (lf 3375481) (lf 11879653541)) (node (lf 16711606441) (lf 9076843046387410583718) (lf 16644333688) (lf 16711606441))) (node (node (lf 110512261243017) (lf 8412670170696942895236) (lf 974951) (lf 110512261243017)) (node (lf 846763051944411276) (lf 123709085524113) (lf 3522869) (lf 846763051944411276)) (node (lf 15906218149) (lf 1126021967331868826) (lf 10470227996) (lf 15906218149)) (node (lf 12685107355) (lf 136904835899593) (lf 16912810108) (lf 12685107355))) (node (node (lf 46732801122323) (lf 8486430125394151096454) (lf 2056315) (lf 46732801122323)) (node (lf 123708011454623) (lf 102762974708232082422267924) (lf 3244363) (lf 123708011454623)) (node (lf 1450033) (lf 1004422578034032798) (lf 1245291) (lf 1450033)) (node (lf 139100905906333) (lf 15906676941) (lf 126456051843126) (lf 139100905906333)))) (node (node (node (lf 1597573) (lf 12953559201) (lf 130857723101360) (lf 15436636262)) (node (lf 47832446984199) (lf 1679437) (lf 8389599329) (lf 47832446984199)) (node (lf 125906229436549) (lf 1777753) (lf 3342691) (lf 125906229436549)) (node (lf 93091568025196665124454420) (lf 130307497435301) (lf 12080930868) (lf 93091568025196665124454420))) (node (node (lf 4764917767) (lf 55531042021381) (lf 1859795) (lf 15772336214)) (node (lf 120407194837147) (lf 16040714439) (lf 3440925) (lf 120407194837147)) (node (lf 8560081976655523119240) (lf 123709622493337) (lf 3506553) (lf 8560081976655523119240)) (node (lf 16711688373) (lf 57731273498697) (lf 12886278208) (lf 16711688373))) (node (node (lf 918828892453707908) (lf 56630151028807) (lf 7986798647) (lf 918828892453707908)) (node (lf 88521357615247) (lf 6107603027) (lf 3522871) (lf 88521357615247)) (node (lf 1433647) (lf 1826911) (lf 1376408) (lf 1433647)) (node (lf 33539064504349) (lf 15638012073) (lf 117659824472116) (lf 33539064504349))) (node (node (lf 117108257235091) (lf 99135754527523827993837576) (lf 16980598971) (lf 117108257235091)) (node (lf 123708011454617) (lf 118761551708308) (lf 3375445) (lf 123708011454617)) (node (lf 12953460911) (lf 123709958062288) (lf 86871887822876) (lf 12953460911)) (node (lf 35738356211743) (lf 139104127590573) (lf 12885450816) (lf 35738356211743)))) (node (node (node (lf 1335443) (lf 581699) (lf 974899) (lf 116561655005256)) (node (lf 118209782145171) (lf 14027432133) (lf 3162371) (lf 118209782145171)) (node (lf 56628540203047) (lf 66526426882121) (lf 3359079) (lf 56628540203047)) (node (lf 1499191) (lf 1892455) (lf 1597603) (lf 1499191))) (node (node (lf 13355901063) (lf 125908377215173) (lf 8121131061) (lf 138553498501216)) (node (lf 51131384569869) (lf 44535388905489) (lf 3309863) (lf 51131384569869)) (node (lf 1433763) (lf 136904298930377) (lf 3416479) (lf 1433763)) (node (lf 12953395353) (lf 128108608659625) (lf 14228455508) (lf 12953395353))) (node (node (lf 82209907356971112272592904) (lf 56630687883271) (lf 16712130743) (lf 82209907356971112272592904)) (node (lf 8191210140627843104918) (lf 14295916691) (lf 3547567) (lf 8191210140627843104918)) (node (lf 7449468967) (lf 6376054863) (lf 1245251) (lf 7449468967)) (node (lf 139101174472891) (lf 1007723) (lf 136351522422836) (lf 139101174472891))) (node (node (lf 117108257235077) (lf 7969930299079227113608) (lf 139105000063164) (lf 117108257235077)) (node (lf 811043) (lf 1761367) (lf 3490133) (lf 811043)) (node (lf 12953460905) (lf 1013431976446263456) (lf 136349911810076) (lf 12953460905)) (node (lf 4228341815) (lf 7449927727) (lf 117660629778496) (lf 4228341815)))) (node (node (node (lf 2483101701) (lf 1630403) (lf 679987) (lf 136352864600136)) (node (lf 88520954929301) (lf 15906480269) (lf 3252619) (lf 88520954929301)) (node (lf 127005338443943) (lf 136903762043093) (lf 3482023) (lf 127005338443943)) (node (lf 9076653868811560468630) (lf 108203214755541699262988326) (lf 15033720928) (lf 9076653868811560468630))) (node (node (lf 110510650499207) (lf 125908377182341) (lf 2023543) (lf 16644923512)) (node (lf 103914654638229) (lf 123709085556937) (lf 3457327) (lf 103914654638229)) (node (lf 4094009381) (lf 9150562459341049888920) (lf 10201726992) (lf 4094009381)) (node (lf 864791196094234776) (lf 136904835915977) (lf 15436415078) (lf 864791196094234776))) (node (node (lf 12013707411) (lf 118210990497927) (lf 2039929) (lf 12013707411)) (node (lf 88521357631641) (lf 51132995510293) (lf 3408201) (lf 88521357631641)) (node (lf 16040452263) (lf 123710025195679) (lf 14362542166) (lf 16040452263)) (node (lf 139101174472877) (lf 2056427) (lf 109963377180726) (lf 139101174472877))) (node (node (lf 117110136283269) (lf 12175328519692063703106) (lf 1007679) (lf 117110136283269)) (node (lf 1859747) (lf 103367511405016791359471638) (lf 3473751) (lf 1859747)) (node (lf 3959873587) (lf 106993846205060452603936802) (lf 105563719991326) (lf 3959873587)) (node (lf 106115691405471) (lf 131407143362735) (lf 12885778496) (lf 106115691405471))))) (node (node (node (node (lf 1106053) (lf 1581121) (lf 15906513073) (lf 14228676692)) (node (lf 47832446984211) (lf 1794255) (lf 991329) (lf 47832446984211)) (node (lf 125905692598437) (lf 9076798002144061571222) (lf 3342685) (lf 125905692598437)) (node (lf 29140480991253) (lf 107598678076773038304280644) (lf 138549069316126) (lf 29140480991253))) (node (node (lf 13221798021) (lf 55531042054213) (lf 2056419) (lf 136353669906516)) (node (lf 7969714099905612644488) (lf 14966989007) (lf 3383707) (lf 7969714099905612644488)) (node (lf 11342749833) (lf 136903762043033) (lf 3408249) (lf 11342749833)) (node (lf 16711606425) (lf 9076870068535266164902) (lf 16912769148) (lf 16711606425))) (node (node (lf 42333143965709) (lf 8412670172895966150788) (lf 974935) (lf 42333143965709)) (node (lf 846764701413179532) (lf 15101206673) (lf 3359031) (lf 846764701413179532)) (node (lf 12684992653) (lf 51133398294557) (lf 10604445726) (lf 12684992653)) (node (lf 16845873339) (lf 136904835899561) (lf 100067638165556) (lf 16845873339))) (node (node (lf 46731190509573) (lf 8486466157489704943750) (lf 1007707) (lf 46731190509573)) (node (lf 123705863938201) (lf 102762974726246480931749908) (lf 3260747) (lf 123705863938201)) (node (lf 35737416622097) (lf 1843297) (lf 1925272) (lf 35737416622097)) (node (lf 7084401006900703232156) (lf 16980484301) (lf 12214689846) (lf 7084401006900703232156)))) (node (node (node (lf 1204359) (lf 106115557105825) (lf 130857454665904) (lf 16643981379)) (node (lf 118207768879251) (lf 6241787981) (lf 8389599297) (lf 118207768879251)) (node (lf 6641602578041397330052) (lf 53332287348821) (lf 3391845) (lf 6641602578041397330052)) (node (lf 12148170901) (lf 1062977070778040516) (lf 12215148598) (lf 12148170901))) (node (node (lf 4765048839) (lf 97926681079912863791333380) (lf 1126035161941164210) (lf 136353804124246)) (node (lf 120409073901723) (lf 16040845519) (lf 3178789) (lf 120409073901723)) (node (lf 10994736881380318609442) (lf 136903762026697) (lf 3539321) (lf 10994736881380318609442)) (node (lf 12148088985) (lf 66527500755017) (lf 1376323) (lf 12148088985))) (node (node (lf 96216999387271) (lf 56630687899719) (lf 7986667575) (lf 96216999387271)) (node (lf 105014166282395) (lf 5704933395) (lf 3359035) (lf 105014166282395)) (node (lf 4228259887) (lf 6510338135) (lf 12080840756) (lf 4228259887)) (node (lf 35738221977645) (lf 136904835670185) (lf 123157382692916) (lf 35738221977645))) (node (node (lf 117108525670547) (lf 119311039013061) (lf 1135045110511911098) (lf 117108525670547)) (node (lf 7084274890716363292816) (lf 972894631594852500) (lf 3391829) (lf 7084274890716363292816)) (node (lf 11879702673) (lf 1013431976446263456) (lf 11275567132) (lf 11879702673)) (node (lf 4362592311) (lf 139104127393965) (lf 13087801408) (lf 4362592311)))) (node (node (node (lf 1597587) (lf 680003) (lf 1007715) (lf 117661166649416)) (node (lf 118209782210711) (lf 15906513101) (lf 3187075) (lf 118209782210711)) (node (lf 56628540137479) (lf 66526426865737) (lf 3457383) (lf 56628540137479)) (node (lf 11437512784544503578662) (lf 61029808365607) (lf 13423108168) (lf 11437512784544503578662))) (node (node (lf 13356032135) (lf 117111478853765) (lf 7852564565) (lf 136354743648356)) (node (lf 85837127663781805736230924) (lf 123709085573321) (lf 3162411) (lf 85837127663781805736230924)) (node (lf 1532079) (lf 123709622395033) (lf 3359103) (lf 1532079)) (node (lf 16711688361) (lf 16712016103) (lf 14362673238) (lf 16711688361))) (node (node (lf 7674638247921714299016) (lf 98531217785703672605851654) (lf 16577781975) (lf 7674638247921714299016)) (node (lf 8191210140627843072142) (lf 14698602707) (lf 3178821) (lf 8191210140627843072142)) (node (lf 4228243471) (lf 52232641437727) (lf 1597592) (lf 4228243471)) (node (lf 139100906021045) (lf 1941739) (lf 138550545711156) (lf 139100906021045))) (node (node (lf 117110136316053) (lf 8560262142083443769480) (lf 16980590780) (lf 117110136316053)) (node (lf 1351843) (lf 52232641372183) (lf 3539285) (lf 1351843)) (node (lf 11879653521) (lf 123709555343520) (lf 10940039198) (lf 11879653521)) (node (lf 4228309039) (lf 16040911055) (lf 123158187999296) (lf 4228309039)))) (node (node (node (lf 4630814725) (lf 1728707) (lf 111830139851395718072385586) (lf 138551887888456)) (node (lf 88520954929289) (lf 1695823) (lf 3293443) (lf 88520954929289)) (node (lf 127005875314855) (lf 119311441764505) (lf 3359091) (lf 127005875314855)) (node (lf 12953510057) (lf 9076870068535266394310) (lf 15436374118) (lf 12953510057))) (node (node (lf 110512261111943) (lf 8412670172896167502018) (lf 991351) (lf 16913358972)) (node (lf 720662262378037388) (lf 14027432137) (lf 3375413) (lf 720662262378037388)) (node (lf 7315234853) (lf 1794139) (lf 11275468816) (lf 7315234853)) (node (lf 8254890043) (lf 136904835915945) (lf 1376363) (lf 8254890043))) (node (node (lf 10403111059) (lf 127008023109831) (lf 13872496543863466164312) (lf 10403111059)) (node (lf 123705863954589) (lf 102762974726248130400632900) (lf 3457353) (lf 123705863954589)) (node (lf 12819226767) (lf 123710025162959) (lf 15033630816) (lf 12819226767)) (node (lf 139101174472861) (lf 1941613) (lf 116560447045686) (lf 139101174472861))) (node (node (lf 6641530511650192507012) (lf 1695949) (lf 778303) (lf 6641530511650192507012)) (node (lf 1351717) (lf 103367511432038389123694614) (lf 3490135) (lf 1351717)) (node (lf 3691405331) (lf 15504023779) (lf 13087522846) (lf 3691405331)) (node (lf 106115691307167) (lf 1076488969238724782) (lf 15772155968) (lf 106115691307167))))) (node (node (node (node (lf 1204357) (lf 11806208975238779502624) (lf 130857723298000) (lf 14362894422)) (node (lf 47830836371463) (lf 1794243) (lf 991297) (lf 47830836371463)) (node (lf 125906229469349) (lf 9076770979996205891734) (lf 3318163) (lf 125906229469349)) (node (lf 11363716799950764785684) (lf 107598678058756990325784612) (lf 1376291) (lf 11363716799950764785684))) (node (node (lf 7231862348606289805445) (lf 46734143692805) (lf 2056403) (lf 138552693194836)) (node (lf 32437673631771) (lf 16040730831) (lf 3178761) (lf 32437673631771)) (node (lf 15637749925) (lf 123709622493385) (lf 3449251) (lf 15637749925)) (node (lf 12953493673) (lf 1908841) (lf 12080971828) (lf 12953493673))) (node (node (lf 918828891648401540) (lf 1630279) (lf 974903) (lf 918828891648401540)) (node (lf 1302559) (lf 1728595) (lf 3408183) (lf 1302559)) (node (lf 15906349229) (lf 51132995575837) (lf 1245219) (lf 15906349229)) (node (lf 1548349) (lf 16712016073) (lf 105565196386356) (lf 1548349))) (node (node (lf 46732801187861) (lf 1646665) (lf 1007675) (lf 46732801187861)) (node (lf 123708011454621) (lf 102762974726248130400518164) (lf 3293515) (lf 123708011454621)) (node (lf 35737416605713) (lf 123710025179345) (lf 16644243576) (lf 35737416605713)) (node (lf 1564735) (lf 16980484269) (lf 136351656640566) (lf 1564735)))) (node (node (node (lf 1335431) (lf 869299194305052832) (lf 129757943038128) (lf 16644595832)) (node (lf 118207768879239) (lf 6241755205) (lf 8389402689) (lf 118207768879239)) (node (lf 8412490009117514285188) (lf 48934106603593) (lf 3457381) (lf 8412490009117514285188)) (node (lf 12685058197) (lf 1062977070778040484) (lf 12885426211) (lf 12685058197))) (node (node (lf 10134560903) (lf 117111747322053) (lf 8121131109) (lf 138552827412566)) (node (lf 837756402579759250) (lf 14966972559) (lf 3309861) (lf 837756402579759250)) (node (lf 1433773) (lf 119311307448473) (lf 3187075) (lf 1433773)) (node (lf 16711590057) (lf 66527500738633) (lf 1597608) (lf 16711590057))) (node (node (lf 927837190414786694) (lf 47833655336967) (lf 16712130791) (lf 927837190414786694)) (node (lf 122606352326811) (lf 14430150867) (lf 3375425) (lf 122606352326811)) (node (lf 7449485359) (lf 6376087639) (lf 12215058486) (lf 7449485359)) (node (lf 35738221977629) (lf 893035) (lf 125356405981236) (lf 35738221977629))) (node (node (lf 117110136283283) (lf 114912455598217) (lf 2072701) (lf 117110136283283)) (node (lf 303139) (lf 117112082825364) (lf 3424597) (lf 303139)) (node (lf 11879686313) (lf 123709958062240) (lf 105563585773596) (lf 11879686313)) (node (lf 4362592303) (lf 1957999) (lf 109964048269376) (lf 4362592303)))) (node (node (node (lf 873787397950718084) (lf 811075) (lf 811091) (lf 123158724870216)) (node (lf 118209782145159) (lf 15906480325) (lf 3195139) (lf 118209782145159)) (node (lf 10847144907794593103878) (lf 123709622509781) (lf 3178861) (lf 10847144907794593103878)) (node (lf 11437512784544503578646) (lf 108203214782563847118798918) (lf 14228414548) (lf 11437512784544503578646))) (node (node (lf 1188959098322862084) (lf 125908377247941) (lf 7852564533) (lf 136354877866086)) (node (lf 88521223397525) (lf 14027448521) (lf 3244331) (lf 88521223397525)) (node (lf 1532067) (lf 136904298930329) (lf 3383707) (lf 1532067)) (node (lf 16711688345) (lf 15638257865) (lf 15033761888) (lf 16711688345))) (node (node (lf 10134659219) (lf 118211393167559) (lf 16577650871) (lf 10134659219)) (node (lf 1318945) (lf 14430134419) (lf 3260741) (lf 1318945)) (node (lf 91277957943850287122137102) (lf 6376054815) (lf 13423018056) (lf 91277957943850287122137102)) (node (lf 139100906021021) (lf 1958123) (lf 105565330604086) (lf 139100906021021))) (node (node (lf 117108525670533) (lf 8560262142083443753096) (lf 16980476092) (lf 117108525670533)) (node (lf 1368227) (lf 103367511432038939215151174) (lf 3359063) (lf 1368227)) (node (lf 12953460881) (lf 1859683) (lf 11275583518) (lf 12953460881)) (node (lf 4228309023) (lf 16040911023) (lf 125357211287616) (lf 4228309023)))) (node (node (node (lf 13221568645) (lf 1859779) (lf 2056439) (lf 117661971955796)) (node (lf 10805780631) (lf 5436465223) (lf 3326211) (lf 10805780631)) (node (lf 11879653543) (lf 123709622509769) (lf 3391859) (lf 11879653543)) (node (lf 12953510041) (lf 9076870068535266394278) (lf 1925283) (lf 12953510041))) (node (node (lf 110512261111941) (lf 7822338331541218279556) (lf 8121147479) (lf 138555109113976)) (node (lf 846764701413228692) (lf 15101206733) (lf 3391797) (lf 846764701413228692)) (node (lf 15906250925) (lf 6376104027) (lf 109960827043856) (lf 15906250925)) (node (lf 94905178124558541550665754) (lf 16712016101) (lf 1925288) (lf 94905178124558541550665754))) (node (node (lf 1220629) (lf 127008023044231) (lf 16712130777) (lf 1220629)) (node (lf 106113677910169) (lf 102762089264516544363790356) (lf 3490121) (lf 106113677910169)) (node (lf 16040452239) (lf 123710025162911) (lf 15302066276) (lf 16040452239)) (node (lf 139100905971885) (lf 13429788191944845393964) (lf 117659958689846) (lf 139100905971885))) (node (node (lf 1237015) (lf 1679555) (lf 14093861976347205419070) (lf 1237015)) (node (lf 55528894341157) (lf 135804653068439) (lf 3539287) (lf 55528894341157)) (node (lf 12550856883) (lf 8634112179769926238370) (lf 109961766567966) (lf 12550856883)) (node (lf 105015911309471) (lf 16040960209) (lf 136352327729216) (lf 105015911309471))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1432320c2c905f1 0x14dc27b450d8a66 0x131629b84c489ef 0x124c24a84ad0205) (w 0x8c12046438006 0x11c417482eb07c2 0x2ba322c2d108d2 0xbe205bc0b700b2)) (q (w 0xbaa17cc4130836 0x65a209c471084e 0x14d2323c08902f2 0x22417d45358a6e) (w 0x1926164844d061e 0xc0e18184230611 0x16aa184c35d04ae 0x11c2325c5ff0372))) (q (q (w 0x6a42d5464d883e 0x7f409c464f835a 0xcdc30b41fb83f6 0xcd430d41fd8672) (w 0x15720fec1fd0c62 0x7f42b385570666 0xce603a82ea83fb 0x185e2e981b90b4d)) (q (w 0x192a268c53309a1 0x6cc2e04651836e 0x192e32586510ca7 0x194607580df0b01) (w 0x107232ac2c106d5 0x1702252c4a50a3a 0x12f228ec1ad0362 0x19660ca8657898a)))) (q (q (q (w 0x175a276c53309d9 0x16a232dc5ab0342 0x196e32d819f0366 0x153c2a5819d0aa1) (w 0x134425f465d8cb6 0x6d42b344d1840e 0x197e325854b0aa2 0xb94255852709dd)) (q (w 0x69c2a840b5816a 0xba2172c64f0a96 0xcd42fa422f845e 0x147430b44ab8bde) (w 0x133e26284ce89df 0x149e2b981b90ad9 0x5460aa81510329 0xdd20aac0db01a1))) (q (q (w 0x5e40c446618582 0x19961f084768cc7 0x193c2e381b30b4d 0x12e428384e68c9f) (w 0xb9a273c12d04f6 0x198a16fc2df0822 0x14cc29242e78cb2 0xb3c1754411897e)) (q (w 0x5e422082e68cb3 0x199e0f0847485cf 0x15da334c46b0271 0x14cc25f466b81b6) (w 0x168c3078016897f 0x6840dc85e68c1f 0x19be1f284768cdb 0x19c627985090981))))) (q (q (q (q (w 0x10e40bc82e30312 0x143c28d84f08ce7 0x19d61c382e30a1f 0x13ca33bc4890cbd) (w 0x3ac2e344f38a12 0x36c2c046798b9a 0xf7423b40db81ca 0x144e29b85128b03)) (q (w 0xb8a33dc4690685 0x12e4096441b8836 0x19f615583fc8973 0x19fe1f3816f081d) (w 0x15d62ba857d002d 0x16d22bec44f08c1 0x128c27f46818372 0x1182341c4cb05fa))) (q (q (w 0x116c33b432d865a 0x148629084988d0b 0x1a1e0ea81df0271 0x9ec001852109c5) (w 0x1486055834289c7 0x111c344c1790329 0x75c0f181388d17 0x127e250849e8d1b)) (q (w 0x1324250c50909f9 0x1a2e0f6868a89fb 0x1a3e2fb82250bdd 0x16d2348c44d05ed) (w 0xb243484693836a 0x1a5618d84608d23 0x662323c44d0c8d 0x142426f469789fa)))) (q (q (q (w 0x126c24c800289bf 0x126e25184ca8933 0x130a265c11b0271 0x6d42d344a38946) (w 0x12de25b812c8987 0x136a284c4190329 0x146c26e46998a1a 0x1a6e1f5838e89bb)) (q (w 0xa34ec4890b55 0xbea249c4950926 0x4742d544958d2e 0x1a5e0d785aa823b) (w 0x175a34fc23b05e1 0x113424a411d823a 0x1a861678304892b 0x102232bc657030d))) (q (q (w 0x11fa351c40d052a 0x80a352c397082a 0xc02098c12f0262 0xc1a101c2d506b2) (w 0xb5e22b809305ae 0xdd2353c43505c5 0x143c1c246a98576 0x145628d85148a1f)) (q (w 0x1aae15c835d06e5 0x148a356c35906dd 0xc5c35046af89ee 0x1ac61f084728d43) (w 0xa359c29506e9 0xd64181449f893e 0x1ade18786408d6b 0x74e0ed81d30271)))))) (q (q (q (q (q (w 0x60235cc37d0739 0xf6c236418181f2 0xff61eb83fc88db 0x98a132c21b04c9) (w 0x87c1bf42638436 0x98610d826086ff 0x91211ec2190479 0x86411f42458432)) (q (w 0x90610c8240847f 0xc22121c2190485 0x3d40874309863e 0x43607a810c821f) (w 0x1a5233ec3d70cf9 0xf3c1ef469588a2 0x3c6078811687bf 0x95208bc2110459))) (q (q (w 0xf441bd42138426 0x40e0778102845b 0xb9a12ac4330cc5 0xa1c32242e78866) (w 0x110e22186a486f7 0xa077c0ef0c85 0x125c001449d893a 0x4b625a812c8007)) (q (w 0x6fa0abc4bb02ad 0x138413d41bf899a 0x12d6272827a892f 0x8b213dc4e904f5) (w 0x147c20e422d8a16 0x6fe29b81be883b 0x55a20ec5330839 0x134c25441578a36)))) (q (q (q (w 0x4b6297812c8953 0xa24bc52f092d 0x146426b40038a62 0x12d628c84b48977) (w 0x5a24ec5070939 0x87400b42838506 0x86610c8016843b 0x5a10dc21b002d)) (q (w 0x9fc00b421f843e 0xa1e143801684ff 0x5a266c5af002d 0x181400b44d38c06) (w 0x13862f6801689af 0x5a272c611002d 0x176400b44e98c0e 0x142e30580168a0f))) (q (q (w 0x5a28cc555002d 0x172400b451b8c12 0x5600a8288802f 0xa2228fc5930511) (w 0x44144400b8016 0xa262cf851e8023 0x87a1bfc0fb06fd 0x3cc116421f81f6)) (q (w 0x8b62c484cc81e7 0x135a266c59509a5 0x164427044d38b2e 0x13862d284e489af) (w 0x141a272c59909d1 0x167428544e98b1a 0x142e2a485188a0f 0x5a28cc59b0a35))))) (q (q (q (q (w 0xa041bd40178b16 0x191c267820686f7 0x8d410e420783d6 0x133e17582f105a6) (w 0x2c00880150c1d 0x2240cb451b8c76 0x126c0cb451f83d6 0x11ac0b781e48a5f)) (q (w 0xf8423b8471081e 0x7dc32345318782 0xb041e582748a67 0x10fc18886408a6f) (w 0x162e15c836a8aab 0x164e21784330b9d 0x191a103c1cf040d 0x165e0f581790cae))) (q (q (w 0x138e16682cb09c5 0x12fc276841b030d 0x11d409f86688b3b 0x109c183413f88ee) (w 0x5f60be81968b3f 0x12a2d7c46b08e9 0x5426b45c98532 0xf7a2e7c00b0022)) (q (w 0xf3e1e784970a2e 0xf7e1f381fb041d 0x3dc1eb815b0d0d 0xa4015839a87af) (w 0xae1bc83848053 0x11d21cdc3df08ed 0x11c20c8c1910852 0x9410c43df87ba)))) (q (q (q (w 0x15fc0bb839a8a2f 0x18742ca86190a7e 0xe6e07a851682ef 0x86a28bc5fd0b9d) (w 0x44272453f802a 0x15fe31580150016 0xc1a028c05100a9 0x25e22b825b012e)) (q (w 0x146a2cac2cb05b9 0x56c09c45cf88d2 0x109423583a3073a 0x56e23b847507ce) (w 0xbaa2ecc25904e9 0x11ac23945ed80de 0x180e1fb83a488e7 0x902302c0110735))) (q (q (w 0x5ac09c46078016 0x96c29f417182e2 0xf641bf453f84ae 0x9d400f827086ff) (w 0x11d40c782ea84eb 0x182614b824087b3 0x112c0f481130329 0x182e08a819883d3)) (q (w 0xa86150829f072d 0xd84308c2b506e5 0x3440ae804e8c33 0x346142835b01a6) (w 0x11c230ec2a904c9 0x12042e1462b87c2 0x190e033856c8c77 0x19162d883ad0b75))))))) (q (q (q (q (q (q (w 0x135624984d5022d 0xc1a32bc37d071d 0x4f41e74663859e 0xc9c11982e8827b) (w 0xf3e18b86588467 0xb8a334c2c1081d 0xad41b5450f8a1e 0xd0417046a586ba)) (q (w 0x6e42d6433f867e 0x1aee0f681968683 0xbaa1a0c3410aa5 0xdba35ec2e90046) (w 0xca417546bf81d6 0x1b0e19986548d83 0x16b2362c671030d 0xcac19c46c78366))) (q (q (w 0xb0418f836a8673 0x154e36385528d93 0x1b1e03b823505e1 0x1832365c2c506e1) (w 0x154c2f58341090e 0x154e1ae86108683 0xc1a2f5c067030d 0x77423b461188aa)) (q (w 0x1b3e0ee84748d9b 0x13fa1c5c38b05dd 0x128c288452f8a5e 0x129425e81868a23) (w 0x113c1da84608da3 0xc0401983048da7 0x1144167831b0067 0x1b5e22884608dab)))) (q (q (q (w 0x1b66228832108c1 0xdba36dc3e1071d 0xf9412046dd81ba 0xc6411746df87c2) (w 0x1acc23b4319859e 0x1b860bc81868d67 0xbaa371c44108b9 0xf8423946e585a6)) (q (w 0x10c4188845c88e7 0x19ee1ac867a8dcf 0xdd2362c6c505c5 0x109c23846e9857e) (w 0xa4c14a86eb85d2 0x11441e48460852b 0x1aee0bc86ba8ddb 0xa9e20782a70811))) (q (q (w 0xc02377c3f90811 0xc7432c46f184c6 0xb54182407580ea 0x1bce1608276860b) (w 0xe120cdc4570335 0x5426943df87be 0x134e31180110016 0x1a341fb81690811)) (q (w 0xc4132462388ee 0xaae13882770556 0xe7c1d0845504c1 0x1bde19484608deb) (w 0x504086c0250219 0x11c4212838f071a 0x127a0a0c3e10cca 0x142a37cc06300d2))))) (q (q (q (q (w 0x15940058011002a 0x19ee16a867a8df7 0x4e217cc2f9032d 0x6340c046fd8382) (w 0xb417d418d80b6 0x148c24d84f70332 0x84a016c08b0a5a 0x128435b4199853e)) (q (w 0x113432380890992 0xa7e0dc85868427 0x1bd2301c11b0c05 0x161a151c3a10546) (w 0xdd22c3c58f0366 0x163e160832701ce 0x1982323c33308c1 0x121c2c346b7866a))) (q (q (w 0x151a2c3c5a10a8e 0x29214fc587053e 0xa941ba40a58086 0x151e232841c854b) (w 0x161e160832706e9 0x8fa2d0c3c90d29 0xafc20746f5804a 0x77433746ff87ca)) (q (w 0x3ce10b80f28e03 0x180a10bc43f0dcd 0xc9c26746038772 0x147e226851e899f) (w 0x1a9206cc0d9040d 0x10e42ce4207863e 0xb6226802c8b3b 0xe92311c3b90c45)))) (q (q (q (w 0x17b21d0c3a10842 0xefc0a043a585a6 0x644213838a8283 0x1e40f0847508ee) (w 0x17b600a86048717 0x48c136840d07f2 0xa5c0878241024e 0xbac1778139004a)) (q (w 0x11ac23480f50286 0x64423b83db084e 0x1e603c81e10cce 0x622087c59d0a49) (w 0xa7c26a41238202 0x50e14b8476824f 0x10dc0c48511070d 0xdc4160833a8323))) (q (q (w 0x14241cc41e186de 0xe5a0a6c14f029a 0x11da0a7c379049a 0xdaa0efc3e703be) (w 0xbea136c2c1064e 0x85a19dc449049a 0x177a10bc5550d5e 0x18b21cbc43f0882)) (q (w 0xe5e1cb85e7089a 0xdc2152c2a506dd 0xc5c1744399857e 0x5740a286fc89ab) (w 0x34c0aa80bd017e 0x55614f8492828b 0x138a001c29f0005 0xa7c24f415d853e)))))) (q (q (q (q (q (w 0x126614f84988927 0x12e224ec29f0939 0xa7c25b449f853e 0x4b614f812c896f) (w 0x1be225cc29f09cd 0xc74316429f853e 0xcc42ad431d8ace 0x3c218ec31d0636)) (q (w 0x14ea259c49d0966 0xaf420344e38082 0x124c13d44e787ca 0xb041f0840e8a13) (w 0x120424285690aba 0x30c06780c48a23 0x33e18982f68187 0xdd2214c42908e1))) (q (q (w 0x31229dc0eb0646 0x132a062c149028e 0x92406744cb81ee 0x3ca067c43d06a6) (w 0x1556126824f053e 0x4be097813503c9 0x17aa024c1490091 0x14220a4c439039e)) (q (w 0xcbc178459d8446 0x3c2039c23500e6 0xb3c37840f182a6 0x11c20a9c4510daa) (w 0xe32197c3d507b6 0x86a1eac38f021a 0x1352011c02300b2 0xb3c35e4059859e)))) (q (q (q (w 0x120c197863c8437 0xc9c29b432f8bfa 0xd601a826287b7 0x13561c2869904d1) (w 0xdb61af831706d9 0x159203bc0770d3d 0xcbe19785bf0366 0x12d625a85030691)) (q (w 0x16aa2b2c0e703c1 0xb0413845bf890e 0x92428445fd876e 0x6f42524605844e) (w 0xd141a38508837b 0xf44252406580ca 0x119425243d187a6 0x89411186050aaa))) (q (q (w 0x1802031c0630592 0x13a1e9c4870902 0xae416282bf0022 0x13e197837101aa) (w 0x125c25d8249022d 0xa3c1a485010a06 0x45e07286b681ab 0x17bc2fc84ab0bf9)) (q (w 0x49a24bc5f50aa2 0x129617082e3051e 0x181225dc005008d 0x15aa111c223049e) (w 0x7842ae450381c2 0x1426212838c83c3 0xe32030c06100c9 0x2140be40658762))))) (q (q (q (q (w 0x1961be806482fb 0x7ea09cc32f0271 0xcbc34641fb865e 0x74e19781d28aab) (w 0x2a2b5c32f0d0d 0xcbc09f400b865e 0x461978010827f 0x56a00ac32f0029)) (q (w 0xcbc303415b865e 0x5c619781708c0b 0x188a29fc32f0a7d 0xcbc0a24607865e) (w 0x17b619785ec828b 0x6f2197c32f0995 0x38c2a2417b82f6 0x5a0dec6510aba))) (q (q (w 0x18417140178016 0x54008850680c3 0x5e401644cb8016 0x10c1e586f2805b) (w 0x5400880168a0f 0x2c00a822c802f 0x29619a80a48c47 0x10e19a80430a6d)) (q (w 0xe461e083e10721 0x141a127c24f05f5 0xde41c34335866a 0x150c033854c8a0f) (w 0x93e045824e8c7b 0x36e06d85030ae1 0x4e2281c66b0ad9 0x4ac2b8c16902de)))) (q (q (q (w 0x6cc2fa46518796 0x19ae07185788ccf 0x1a1e07580e50add 0x4e2346c1b30bdd) (w 0x10320ffc20103fe 0x182100c2c10796 0x10c416482490446 0x188a030c3450622)) (q (w 0x188e35482238022 0x178234cc64f0a95 0xb942a6466b8cd6 0x1abe24085d48d3f) (w 0x173236ac4850be9 0x193c34f46e7890a 0xb8c00c826a8c9f 0x89c2ce4019844e))) (q (q (w 0x149427680188b3b 0x151a00cc52b09be 0x121c327469f81e6 0x151406e81e08c9f) (w 0x60c16c863d0aba 0x1bc615c837083c3 0x17e237cc4870cb9 0xf4c2b785910c0e)) (q (w 0xf8428446fd890e 0x157c284c62b0782 0x39405247038ad2 0x1674249869e8e0b) (w 0x18f234fc227044a 0x1bea2b2c2d90aca 0x294346470786b6 0x1bea052c0db0cce)))))))) (q (q (q (q (q (q (q (w 0xd841ad80c30536 0x15a42b286cd03ba 0x15742a285510c7a 0x151a052c05f014a) (w 0xa3413d40c386f2 0x167400c82690926 0x49a00cc52b09be 0x624147801d0702)) (q (w 0x1adc2db412785c6 0x2942d885030703 0x49c281c06703c2 0x60c22d82f30032) (w 0x13b42518341005a 0x121424084870a66 0x10741a9834f0696 0x5f429282c908f2))) (q (q (w 0x11f40cb82f500fe 0x14b424d843f02f2 0x10c418886f90dc6 0x167428140198c9e) (w 0x1fc00c82dd05c2 0xd4c23e817d032e 0x116c179834b069e 0xb40bc8183087e)) (q (w 0x149427683410592 0x1b8c296849b0a66 0x1be432784310622 0x662428481090e) (w 0x3c634480f108fd 0x3c40fa81f3096d 0xe141c4841501fe 0x1bf41ee83e10bee)))) (q (q (q (w 0x12c40d9848707a6 0x1a416d84990006 0x93429a850d087e 0x1a4429284ed00c2) (w 0xb24016852309ee 0xd0400c8217010a 0xc44371852d0936 0x5f637c864f0862)) (q (w 0xd841ad87010df5 0x154431e856903c2 0x7860c1855d0a8a 0x2a40f9c171041d) (w 0x1b341f380bf03f6 0x16ac2e1856d03ba 0x36c0be85890aee 0x1a7c171805f03c2))) (q (q (w 0xbcc067824d00c2 0xb40bc843f08b6 0x149427683410592 0x121c296849b0a66) (w 0x13dc34884850902 0xc4421886e30a46 0x193c00c8217010a 0x19c05240618df2)) (q (w 0x6cc27140a58306 0x5dc0b983cb0256 0x2c405981bd00a6 0xd2401c8111092e) (w 0x1a2408981510332 0x12dc26c8505094e 0x12640aa846508f6 0x4ec20e817b0926))))) (q (q (q (q (w 0xa3c07e801d038e 0x6240c381270442 0xb2417980a505c6 0x91c276834102f2) (w 0x16c406f86b68073 0x152c2bb85ab0b6e 0x10fc22d80610072 0x128c29282c9005a)) (q (w 0x14b424d85330952 0x1a442428481090e 0x10c4371852309ee 0x85c042807f0622) (w 0xe637c864f0032 0x16dc029c1170b61 0x18c052856d0a96 0xe416e82e100ce))) (q (q (w 0x64348821700fe 0x14cc2438481090a 0x148c24d84ed09ee 0xb41a0852d0a4a) (w 0x193c37c81790dc6 0x10c422d82c905e6 0x17ea00cc311087e 0x16f40d3802d890e)) (q (w 0x148a01cc0190ba2 0x1860bc86e307a2 0x1842f2819d0059 0xc4400c85bd0072) (w 0x661648431087e 0xd1c11480450169 0xe6082869a805b 0x146a022c3f7073d)))) (q (q (q (w 0x8a425a406186c2 0x2961b086f080c7 0x2a61f083c1071d 0xbf2058c3eb0271) (w 0x10d428740b3848e 0x2fe2638196816b 0x802067c43507bd 0x15c409c851b07f2)) (q (w 0x11dc235846907ca 0xb0433f85a308ea 0x42411f40db8796 0xe341c7829301bf) (w 0x4161e28471084a 0x128428a85390885 0xd4c1f882f709f6 0x13bc2b3412784a2))) (q (q (w 0x171a095c1af0032 0xd2c1b5413b836a 0xac41bb84d482ef 0x180c2068045048e) (w 0x15542b8832f07ee 0x5ee22783c903ae 0x11ac09c832f0089 0x13bc2a6417d884a)) (q (w 0xe1a095c12b0032 0x143420e82e3030a 0x19ca0c2c43909da 0xaec28d41998202) (w 0xd4c2ce41e1856a 0x19c3828572842f 0x120c31f422980be 0x159a147c01904a3)))))) (q (q (q (q (q (w 0x17fa16dc0190342 0x1b12147c019051e 0xae428d42fd8872 0x168c0a283710156) (w 0x197a0a2c0e50732 0x64147832f840a 0xd84374851a851f 0x103a1c3c36f06b6)) (q (w 0x3843304389857a 0xe7e2cb866c8733 0x19821e2c4830aa1 0x6e41e243d18666) (w 0xf7e0dc8568878b 0x12fc0a4428f851e 0x192427e851e87d7 0x120c00c865e87e3))) (q (q (w 0xae41fe428f851e 0x11ee0dc855e88f3 0x1374077801b04d5 0xb8c17e84f1039a) (w 0x6e0bc84390ce6 0xb8a077c3eb098d 0x13b40c484a5003a 0x40a1f5c439097e)) (q (w 0x7360c38189039a 0x524171806305c1 0x18e21c84bf09da 0xb8417d801d01a9) (w 0x12840a4818905c6 0x131c26484bf09da 0x5e421c82c9032e 0x666115819881ab)))) (q (q (q (w 0x62a23ec52f0c81 0x62e21c86750832 0xd3c0f68063017d 0x2fe0bc82c906a6) (w 0x38420cc1fd06dd 0x160c0508144892f 0x15cc072836f06ae 0x159c095805f00ce)) (q (w 0x129600c86310696 0xb6c2f38397017d 0x11bc09582f3094a 0xe5e00c860d051e) (w 0x179c04481450b05 0x17c03385730342 0x12a603f834b0032 0x40417186710315))) (q (q (w 0x20c13d84930456 0xb41a88355010e 0x15cc2a08583039e 0x35c07280e901c2) (w 0x6430684390592 0x7f41588268805b 0x13742b986dd06e2 0xb8c17e84f1039e)) (q (w 0x1062041c6310872 0x2242c18083044a 0xb416d85e702f2 0x197c1cb82f50952) (w 0x159c09582c90c62 0x1252016c34b0032 0xb2043c11504a6 0x6842f3402d869a))))) (q (q (q (q (w 0x190427f849b0d76 0x159c095802d088a 0xcd430d41158032 0x1aa20c5c221044a) (w 0x94e318861b03fa 0x45600c81150cbd 0x1a4413d854709f1 0x18dc1bc824d024e)) (q (w 0x146c14583e50c0e 0xa7c052814506b6 0x2240f6808b0b06 0x11140d085e702f2) (w 0x168c30684390592 0x394147805f005a 0x8a430d80670ae6 0x159c318811500fe))) (q (q (w 0x6432f80190256 0x2d420a80f08453 0x127c25883dd03d2 0x14d4001849d08ee) (w 0x4040e381c90936 0xbf427a84eb01fe 0x5e421c82e30ce6 0xd6c28d400383da)) (q (w 0x94c36e80b58c32 0xc112861b03fa 0x18c42b380e10c1a 0x73c0c582fc8007) (w 0x2142c180030ae6 0x179c0bc80890116 0x4ac16484450342 0x18c40168567051e)))) (q (q (q (w 0x197c11481150032 0x6433b40038032 0x6433640038006 0xd3c0f680d4805b) (w 0x19b42b340d5889a 0x129406a80f18032 0xc306846f0256 0x173a07fc019051e)) (q (w 0x456052862b057e 0x17c03381450ae5 0x2242c1807f0696 0x4ac2b38631005a) (w 0x159a0c5c01901fe 0x85a0e4c631092e 0x73426084f3067e 0x724113849d095e))) (q (q (w 0x160c070818b0106 0x5e4044808b010a 0xd2c07f82f5005a 0x183409584390592) (w 0x6431880030ace 0x11340f6847c805b 0x11ac2b8408382f2 0xf8408a862b081e)) (q (w 0x2d207fc5a30782 0x186c0fe81c904a6 0x2d6318856701c2 0x2242c180e101fd) (w 0x3c42b386310106 0x4ac0018635005a 0x6432f8019051e 0x15c437740038912))))))) (q (q (q (q (q (q (w 0xa9a016c1d70aaa 0xf8401684730ae2 0xc32f402d8782 0x2fc06a40038032) (w 0x2fe0dc854e8107 0x113c301855502b5 0x6e42a485430ac2 0xbec19d82470792)) (q (w 0xb2435d84c90942 0x68c05f8067088a 0x2f40f184ba81ab 0x11a4055847501a2) (w 0x37405286cb0df6 0x6e42ae85430a8a 0x22c14f827b0516 0x19c02f80d500fe))) (q (q (w 0xd4c1ab834b0682 0xa3c0d180bf069e 0x2f6001812b069a 0x15742a186dd0a89) (w 0x6405e81fd0372 0xd2c09580670006 0xdca05ec357069a 0x11a423a40d1866e)) (q (w 0xf9423d86fb02f6 0x181c1ee80c507c2 0x151c25a40c58a92 0x9a4221828d072a) (w 0x145429c868b05ba 0x128424d84ed09ba 0x1a4427f84f909f6 0x3142b0824d024e)))) (q (q (q (w 0x17c23784390592 0x151406e80a50682 0x2240dc85430aba 0x5e405e81ed08fa) (w 0xc0d180bf088a 0x3160958067051e 0x31411082250e05 0xa3c00181b908de)) (q (w 0x3141e88556818b 0x15742a1854501ba 0x7b423e80890372 0xc0d180bf02f2) (w 0x2f40958067088a 0x3160d185e2817b 0xda05ec4890179 0x9ec13582690566))) (q (q (w 0x55424984db094e 0x167400d819900c6 0xbd400dc1790682 0xd3c041808b010a) (w 0x11bc09582c906a6 0xd0405e8445051e 0x11fc1ca868a806f 0x119424d8539083a)) (q (w 0x6c27f84f90942 0x20e12681270d22 0x2fa06ac1b90005 0xde00181a3006e) (w 0x91c17e81c702b5 0x1524237801b0b3a 0x124c079401b82f2 0xbf43688227044a))))) (q (q (q (q (w 0x29437d40f18872 0x73c2a180dd0cde 0xcf423280f1038e 0x740aa850081e3) (w 0x62417182e10692 0x13e425184ed0292 0x9e4124869109fe 0x158422780f10036)) (q (w 0xa3c23784390592 0xc1e4855d017a 0x5e423e80850116 0x7b41098545088a) (w 0x22c04280830256 0x2fc0bc81ed08fa 0x4ac21c82c90346 0xd0405e844508de))) (q (q (w 0xdc06a828f0006 0x7616081768037 0x4a405486ff0489 0x14dc13a8271024a) (w 0x30c03140378582 0x91c34884f907d6 0x11f40458085006e 0x113c2b08127003a)) (q (w 0x11840bc81ed0842 0x7f42ab80bf0792 0xb2416c81a30aba 0x11bc09584390032) (w 0xc1a080bd088a 0x6e00d80d5051e 0x113c2f086470bb5 0x18e1e480c50346)))) (q (q (q (w 0x1032041c3330039 0x88413b82ab0252 0xbdc27c84ed05c6 0x108401b82470106) (w 0xf24160833308c2 0x18c1c985e10bb6 0x10e416482f305b2 0x6a031c1a3088a)) (q (w 0x68c05f401b8912 0x2f60dc85608107 0x14340c28463019d 0x6e41e68556817f) (w 0x2fa061c1fd08c2 0x2a205fc379044a 0x116c32f40c581ea 0x21e0458086819f))) (q (q (w 0x16a2045c1b70a95 0x3c62a580d5834a 0x1672079c3bb0c8d 0x7dc23e40f58422) (w 0xf0c323411586ae 0x6dc0da854a824b 0x4ae1c182e2824f 0x4520aac3f50819)) (q (w 0x76c0a141158112 0xe3c012810d047e 0xdf41f083b1071a 0x4360bc8114804b) (w 0x33c00c80030b81 0x56e0a1823e822b 0x74c10741778216 0x80433f83f703f6)))))) (q (q (q (q (q (w 0x12142ae81bd0582 0x10fc32e810d0a8a 0x4320bdc1730a92 0xe9c0bd4185887e) (w 0x197c2b085570a96 0xadc207417b822a 0x11a40b882310bda 0xe020c5c38f071a)) (q (w 0x197421f810d037a 0x197c2d8817b090a 0x62a0bdc17b0366 0xf843588473084a) (w 0x7260bd86988317 0x5ec17281b30a99 0x6cc2a4417b8392 0xe340ec81768393))) (q (q (w 0xdf41f08025071e 0x5de1d386450b72 0xf84084815b0719 0x157a0adc37d0152) (w 0xb640ad81cd8366 0x6cc2b0415b874e 0xebc0bb815b03af 0x7320adc2d904ce)) (q (w 0x74c1fb840907c2 0x56c0eb81730392 0x5ec13383af02ee 0x197c08a83a705b2) (w 0x158c0d985bc822b 0x62c2af4115822a 0x16e20adc5490aae 0x6cc2d885890316)))) (q (q (q (w 0xea400c83a702b6 0x56e08a865f0032 0x5de2ab85110abd 0x5dc0d983810b61) (w 0x56c1058209090a 0x197c00c83a9074e 0xeb400c415b822a 0x45608a815b0cbe)) (q (w 0x13320adc1fb03e5 0x5de00a800b0022 0x5c20bdc3f70401 0x12ac1cc417188e6) (w 0x154424285ef0bea 0x17fc2e381850af6 0x61632e8115019e 0x8fc14986070a61))) (q (q (w 0xdf4054838d0212 0xeb42fb85f907c2 0xe9c2c88267075e 0x6416c81850b56) (w 0x2a606781150bfe 0x103a084c2b702a9 0x42428b82bd07ca 0x1644234846b0ae2)) (q (w 0x16ac1d485f908ea 0x641d785ef074e 0x42608a80cf0bfe 0xfdc0b482010da9) (w 0x2a42c881090ad6 0x17e41d785ef0b56 0x33c2ff80190752 0x9bc3284109822a))))) (q (q (q (q (w 0x17bc204840f07ae 0x15ac0ea83ad02d2 0x10941be86b10bf2 0x16ac0838391071e) (w 0x164408485f707c2 0x4542ff8019074e 0x4e200cc0a9019e 0x122400c40a987ce)) (q (w 0x41e07086b6819f 0x16a40dd810d0aee 0xccc230843b08a6 0xf1c2d38019040a) (w 0x42406785b68213 0x6ea084c5c10b62 0x4561da857d066e 0xe341c781430de9))) (q (q (w 0xefc1f086b1084a 0x6160d2854a82ab 0x384158834b01a1 0x13e42bb826905ee) (w 0x93405f83f109b6 0x16dc08a85bb0756 0x11340bc854b019e 0xb2411281850b52)) (q (w 0x2fe2d38019040a 0x42405f81410b71 0x3461d88656817f 0x3ca05fc0bf0b81) (w 0xd841b540f3889e 0x2c208ac2b50213 0xfa423840b188d6 0x49422981ba8283)))) (q (q (q (w 0x11d40588476830b 0x7040f240b18aaa 0x8601085c88317 0x86a024c29b0091) (w 0x10cc37141c1862e 0x75606e836c839b 0x3120ebc4470d75 0x10cc37040c581f6)) (q (w 0x57610a815c83c7 0x53a091c4370245 0xc6c0a9414f8892 0x796226824e82a7) (w 0x432061c45b0185 0x44c0a6410d888a 0x7a6226847c829b 0x53a03cc38b00f1))) (q (q (w 0x112c0a6414f8756 0xde1e58036829b 0x152a0f9c2250d4d 0xd6c1b541fb8362) (w 0x8460fd80be8413 0x11d423b846b0151 0x18a109c5550153 0x8440d185c5019e)) (q (w 0xfac095818880c7 0x13fc27c84a309da 0x91c01b412b8872 0x7a4042812b0d22) (w 0x6c2ab834105b2 0x640bc80870ac6 0x30c210801d0592 0x155c2ae80f3017a))))))))) (q (q (q (q (q (q (q (q (w 0x33c00c81ed0372 0x84403180cf03fa 0x740dc854c803b 0x7610881af0422) (w 0x18e0828169081d 0x84a043c4890ab9 0x52425985430296 0x7940bc8199010a)) (q (w 0x15342a481d70d16 0x6e424d84a309ee 0x7cc1d584f509d6 0x20c1a080190592) (w 0xbf41108508810b 0x157c0bc8155038e 0x99c16482d90a9a 0x6e42b1801b010a))) (q (q (w 0x64108801d0106 0x16da00ec211035e 0x1aa43834085861a 0x2f606e86dd054a) (w 0x38410486190c45 0x149c0e785970aee 0x354061c1170582 0x169c00e830b086a)) (q (w 0x16c400e80850a96 0x157a06ac01d061e 0x16a2082c557030a 0x4140d284390186) (w 0x214187820501aa 0x16c42d3801d0616 0x16aa061c01d061e 0x7ec061854b036e)))) (q (q (q (w 0x139c08a86fa8187 0x2f4104812f0cfa 0x11d40e385970a8a 0x10e416c82c1006e) (w 0x108420f81b501e6 0x197c04183cd08c2 0xc2c2a685570aba 0x30c00e830d061e)) (q (w 0x30c0d780c30372 0x1861ad8060803b 0x64061c4890c61 0x3ce00e856681ab) (w 0x30a082c0bf0342 0x3ca061c019003a 0x302083c0c3020e 0x1b2c0558071008e))) (q (q (w 0x18428d83e7028a 0x75c337847700fe 0x73c24d80a50ae6 0x7cc17e84f5038e) (w 0x384083861b044a 0x5e400c80c301e6 0x742e981050bce 0x3fc31a40478592)) (q (w 0x30c07980e1008e 0x3ca023c01d017e 0x160c08680bf0cda 0x11e00e85d3008e) (w 0x6b4038c01d0b81 0x15aa023c0f3008e 0xafc0a1840707ee 0x3441c6810b047e))))) (q (q (q (q (w 0x2ae1f083b106fa 0x159c30d86b70c61 0x74023830f061a 0x17fc0e7839e8183) (w 0x30407280eb0ae6 0xc3431880b50b06 0x11c2b3830f00e2 0x6b400e85d30872)) (q (w 0x7600e80710ace 0x33c023c30d0ab9 0x6c405f40718b6e 0x1c62e0808500e2) (w 0x14e18780530a95 0x2162e380670add 0x14c2b680670c2d 0x844038801d0a96))) (q (q (w 0x3841c3405383f6 0x14e02985c080e3 0x151205ac0870031 0x18f419980bd021a) (w 0x148437d40bf8a9a 0x294212842b06ce 0x1514022840d01ba 0x113c369811b07ee)) (q (w 0x84c30383e502d2 0x18f41d58561021a 0x2fc2ab854d0a92 0x6c1d381a30a9e) (w 0x2d402980190ac6 0xf8403140c1803a 0x2fc060855f0162 0x6c1d381a30a9e)))) (q (q (q (w 0x6405a85490ac6 0x7431e805305b2 0x128405980368037 0xd5c044851f0992) (w 0x11340bc85450842 0x197c1e680bd08c2 0x11c2a685570106 0x18f400d830b061e)) (q (w 0x14c00e82c905b2 0x14c0d780530372 0x186a023c0d50037 0x11c0338573022e) (w 0x18e00d801d0ace 0x18431b83e50c0d 0x28431a81450756 0x3942d1807101fe))) (q (q (w 0xc02f810d0b06 0x11c03385730c72 0x742b380530cda 0x6c2e980630036) (w 0x6c28e85668007 0x45c2b940038006 0x18c400e84ef00ce 0x159c187861b061a)) (q (w 0x62001c01b0006 0xe0018311090e 0x662d883af0b71 0x158200dc35b06dd) (w 0x4e200ec55f0752 0x11d2023c56b0b5e 0xc2d94053884a 0x20e03686e480c7)))))) (q (q (q (q (q (w 0x146a050c07d05d5 0x2ce2138469045e 0x1af413b82d103c1 0x90201fc235007e) (w 0xa5437d40b58526 0x6f400d82a506ea 0x86200dc3650a8a 0x8dc1448011002a)) (q (w 0x87417740bd8476 0x440058605002a 0x86417440bf8512 0x2c00a8289043a) (w 0xa941bd82bf0022 0x30619586b706ea 0x11dc23583e702b5 0x90417440c388ea))) (q (q (w 0x28c16882ea819f 0x179c0d085c081ab 0x3ce0e4858881bb 0x3fe24286530acd) (w 0x3fc24284890bfd 0x126c27b82f881ff 0x10fc22e852d0a46 0xbbc0038608820b)) (q (w 0xbba083c18d0302 0x2c008821d00fa 0xfa405e8289002a 0x1af430482e88217) (w 0xf1c196410d88e2 0x108c22f810c822f 0x1a1407f410d883e 0x142423480bc81ff)))) (q (q (q (w 0x6ac34b412b8c56 0x82c2c38608828b 0x11c423a82e90d7a 0x1f20aac41f0846) (w 0x3ac060415b802a 0x62607f85b6830b 0x56a0c6c1850a95 0xdec15f80bf0016)) (q (w 0x82c2c38375054a 0x6220adc18503ba 0x109c174418d831a 0x17040c685be8333) (w 0xd5c0fb8104831b 0x6f405241058112 0x38c06140a58a8a 0x2c00a82890aea))) (q (q (w 0x13402a40c38022 0x184076816d0076 0xb041748021045e 0xee193858704da) (w 0x1572026c1d30151 0x2a607f818d0366 0x2a40b6c4870be9 0x4e2054c0ff0c62)) (q (w 0x11ac01c85710dde 0xe61e083e1084a 0x11641dc811b0741 0xddc0c08261085a) (w 0x9041c28007000a 0x61c02f82ef0442 0x11c423a83dd038e 0x4d4140846905a2))))) (q (q (q (q (w 0x30c0ee807c800f 0x61405f800b002a 0xf9415f840a80bf 0x5cc100800700be) (w 0x16c2678106800f 0x11c42168181001a 0x1bea02dc46905a2 0x53c2ab405f830a)) (q (w 0x17c37f83cb0ac2 0xfdc1bf845900b6 0x1434289800707de 0x14b429285230946) (w 0xbcc0828179039a 0x13409a818502e6 0x1532003c1930b26 0x1c2af405f830a))) (q (q (w 0x16a003c18500be 0xd8c1fb837f08b2 0x155c063826d0402 0x1c18583130036) (w 0x6140b982f30326 0x6742a7804d026a 0x5ec2ab4007830a 0x5cc0c283af003a)) (q (w 0x13400381850abe 0x6340d3818d0152 0x3fc08280a4800f 0xae420683a7030a) (w 0x6e02683f902e6 0x153a00ec3130aad 0x742c9819d0036 0x5cc02683f90402)))) (q (q (q (w 0x63400381a7030a 0x2a40c285490152 0x1c0c28566800f 0xf9405f40078152) (w 0xdaa00dc37b0826 0x145c1b1801d857e 0xcac06080e106f6 0xd8a02dc2f30aa2)) (q (w 0x17e19380e101aa 0x16c2c3826d0aa2 0x3b202dc48705e6 0x5d409f80a58aaa) (w 0x2fe100804302d2 0x1972061c6bd019d 0x304070857b020a 0x17bc1d78313085e))) (q (q (w 0x31e24385510bee 0x45415682a9017d 0x31c193858704da 0x16e02d84870b22) (w 0xdec1b1801d0a35 0xbcc2b3832b00e2 0x1c0c680a900b6 0x5d4020805080e3)) (q (w 0x4bc03e80ed001a 0x14605d82c100be 0xce4037803b0c1d 0x2ec0258051008e) (w 0x146c03082d105d6 0xfc33f847107ca 0x36c1e5826d0166 0x1c419382c10b0e))))))) (q (q (q (q (q (q (w 0x1c02d85a305e6 0x19b201dc18d0152 0xfe206816301b2 0x17e044868303ad) (w 0xee431b824d0cda 0x30c2b982c7007e 0x17fc19580c101ca 0x160c2b385d30c36)) (q (w 0x9f41a58361055a 0x159a01fc4450572 0xae401f836b0656 0x2a4003805b0076) (w 0x6b42b3403f831a 0x1c0c6805b007e 0x5d4052403f8152 0xaa4100804302d2))) (q (q (w 0x36c1368115055a 0xec01f83270b0e 0x634003805b0b46 0xe409540078152) (w 0x1c01cc0c50c56 0x15c03e4007831a 0x6e407f855c8077 0x30a01fc0070312)) (q (w 0x11dc23a83e5084e 0xca42d5815b0087 0x66202dc007007e 0x1ec23b84750c12) (w 0x51402d4061831e 0x17c2bb405b800e 0x16c412685a7089a 0xae41b5834b0b76)))) (q (q (q (w 0x28c360801b058e 0x64c0dd80c101c2 0x3c419486d3040a 0x17e02d8007007e) (w 0x152037c2b90211 0x3b400f8071855e 0x100c304802106d6 0xbc415c82a500de)) (q (w 0x1840ef801b0826 0x81402f80790362 0xca4086846100b6 0x11841e48007007e) (w 0x1c01f8329021a 0x18ac20f86f68037 0x42c375401f877e 0xa2410e4021817a))) (q (q (w 0x109c0a0801100b7 0x84174808300ee 0x7c00d4021817a 0x6ea00dc007007e) (w 0xf642c381550146 0x107c21184530d82 0xfc00d81170652 0x104038401f800e)) (q (w 0xb04076805102ea 0xd6c00a40518176 0x1f40258051022a 0x51c2c3826d0176) (w 0x11c4360822f0d7a 0x1bdc20f842308ea 0x6e41e681af036a 0xfc19482f3003e))))) (q (q (q (q (w 0x49200fc01b000e 0x6c00f82330846 0x18c003c007007e 0x17c40d985588037) (w 0x6c0018007090e 0x7e00380030c4a 0x156201fc1df008d 0x6c00180070372)) (q (w 0x2ac0124007803e 0x76c0ec83d48037 0xf843158665084a 0x4dc09a803e803f) (w 0x11e1058476804b 0x2ba025c3f50d71 0x32402e81c30172 0x156a02fc47500a3))) (q (q (w 0x11a423884010dae 0x584007813880c3 0xc0c22a803504c6 0xffc2ad8285060a) (w 0x3340658655080a 0x38400380ad0192 0x11d40a3836b06de 0x156a01ac46908e2)) (q (w 0x38400380350cf6 0x4dc057403586de 0x1be05c847480c7 0x2bc181800d04c5) (w 0x1c623a81c300a2 0x175c2e381f705cd 0x3f4243857b010a 0xa1c15180270222)))) (q (q (q (w 0x94024840107fe 0x2bc0298477026e 0x144048809b013a 0x1154182803300ba) (w 0xd416a867b00e2 0x18ac11e80e50d7e 0xa141b5836f01d2 0x195416c828108d2)) (q (w 0x9e24385f2804b 0x9600186bf004a 0x11a41b7806f0cf5 0x146001855a8093) (w 0xd41b780ed0092 0x14e1b582c5004a 0x152a037c3150aad 0x17404c8077833a))) (q (q (w 0x1c422a83050066 0xa142ad82d50cf6 0x11a432a8003006a 0x941b7805301ce) (w 0x115402f8304804b 0xdbc234828500e2 0x126024867b006a 0xdac02480610c59)) (q (w 0x11d2029c0250006 0xb04029405d8416 0x1a04316405386d6 0x5e407781d680bf) (w 0x27c18240618bce 0x17c33d807108aa 0x9402980e50caa 0xdbc23482850006)))))) (q (q (q (q (q (w 0x1c30f4025806a 0x1c600385f280a7 0xbac1a181c3016d 0x11d4029846905a2) (w 0xd41b784690092 0x961b582c1004a 0xd607c80fb0859 0x11da024c01300c5)) (q (w 0x1c2cc405383b6 0x1e612b830080c7 0xb3c18b81c10141 0xae112802a80f7) (w 0x1e2041c0030b69 0x191203cc35d063e 0x154a00dc5890036 0x20c2d94085863e))) (q (q (w 0x15fc00184d28107 0x1de0cf80768113 0x5da04dc64303c5 0x2760e68315057e) (w 0x26e0e381dd0135 0x128c04d86b30445 0x26e152809d0a5a 0x170404d801b0031)) (q (w 0xdbc1ac853b036e 0x16a42d980eb0646 0x6e16c85a700ee 0x3ac00d80c10b65) (w 0xd64012401b8352 0x6e0d9801a804b 0x9435481b30445 0x3ac00d80850646)))) (q (q (q (w 0x4204dc50b0037 0xc7c012809b0d4a 0x9cc10581428137 0xc7c35482bb005e) (w 0x107c2cf409d84b6 0xc7c1f2809f88e2 0x26c285809d04b6 0x9400a800b0036)) (q (w 0x276103809b863e 0x7fc04a811f0335 0x29605e82e88143 0x8b2054c3b902f9) (w 0x3ec1d140ab8372 0x166422a825901ee 0x2ce00385ca815f 0x3c00480130155))) (q (q (w 0x3c05585a2816f 0x1522055c0130012 0x34205bc5a3016e 0x2f412040b987c2) (w 0x30624384d6817f 0x31e150824b04d1 0x3c00480130181 0x2406080b68193)) (q (w 0x183a05bc013001e 0x3cc05b40cb890a 0x33600385a4816f 0x54c01a828508d9) (w 0x33e167813708a2 0x4dc067835908d9 0xd622882cf006a 0x71c20b85810709))))) (q (q (q (q (w 0xd7401940cf83e6 0xce1ac803281a3 0x12a06ac0070c7d 0x37c032404b84ba) (w 0xd6418240658172 0x36612c85fc8173 0x36e1f183c1081d 0x37e29f82570015)) (q (w 0x1f2077c4890275 0x3bc2d340f1800a 0x1aac374801681df 0xc843764017804a) (w 0x169c07785cd01e7 0x1a82077c5d50166 0x174a07bc457012a 0x74c0b840f98986))) (q (q (w 0x115402540fb82d6 0xa6014860a8097 0x12a07ec4870b8d 0x97c308404b8762) (w 0x41637385d281ff 0xd0a078c00d01e1 0x170a011c2e90046 0x120c2d5410787be)) (q (w 0x14602885588213 0x2aa029c3ed00a5 0xd7c07b40ab8192 0x3de193822e8193) (w 0xba2019c2d50065 0xc7c06c410b8652 0xb6062802c81b3 0x2a2015c4350055)))) (q (q (q (w 0xf8403240a9883e 0xa6225802880cb 0x15a2062c4810ad1 0xc24083d30366) (w 0x62086c0030c76 0xc5422e401982e6 0xefc36c41158862 0x4961ae858a822f)) (q (w 0x18fa095c0070b85 0x170a086c107021a 0x3d209ac5e9033a 0xb7c17082cb059a) (w 0x7cc148815c81eb 0x3ba09bc22505be 0x116c07c85c70906 0x5a07cc10501df))) (q (q (w 0x5e07c80b30646 0x2ce07780fd0ba5 0x1aba06dc2bf01b5 0x8142a68679002e) (w 0xd9407785d30166 0xa2406f401781f2 0x9c0d985b48167 0x69c00b40278ab6)) (q (w 0x73c268818681df 0x4207cc06702f2 0x1ab2068c03301a2 0x23c07f40fd862e) (w 0x18bc086862681ff 0x11e420440838106 0x44c0a68156820b 0x4360fa815107e6)))))))) (q (q (q (q (q (q (q (w 0x44e1db825904e9 0x24c16b80b901bd 0x1b22049c457063e 0xb3c03c828906b2) (w 0x2be1db80ae81bf 0x9a09dc4850b6d 0x1c314413f800e 0x51619080248283)) (q (w 0x41a0a3c2390015 0x6bc00b414d8906 0xb3c18d82e8829f 0x116c247865e82a3) (w 0x1b4c003831c82a7 0x156422d8153020e 0x1bdc2ae41538372 0x113c0dc855902a6))) (q (q (w 0x6d41e24153877a 0x41c0dc805082ab 0x54e0a982d902aa 0x54c04383210af9) (w 0x116c32f81b9077a 0x152a0a9c5b7010f 0xcdc3694155810e 0x16aa0a9c15502a6)) (q (w 0x21c2a581b7010e 0x20a0a9c153091e 0x21c36983250662 0x20e043854b02a6) (w 0x17ca02dc00b00b5 0x16a043c5f10006 0xd841fe405b8022 0x10409480ed0402)))) (q (q (q (w 0x3c4097861d07b6 0xbac23a85870176 0x1bcc1f282448083 0x1401e84710c56) (w 0x10401b82a904ca 0x118420f84210846 0xf240dc80830dae 0x41a002c333035e)) (q (w 0x160938005078a 0x1401bc1b90aad 0x80a002c0370d86 0x1ba4111403788a2) (w 0x4040c8403d8d56 0x22c08440418456 0x1c24185c281e3 0x40604585ab0b6a))) (q (q (w 0x12dc23380a7037d 0x65c01480810932 0x5940b384c50a26 0x52407c8041097a) (w 0x15b40f58067039e 0x3941bc85770a7a 0x16e406b80e101d2 0x16f42d68117007a)) (q (w 0xe9c0a2808b0b56 0x20c2dd844b08c2 0x170c0d285a902f2 0x6c400b843901e2) (w 0x40419084510a96 0x28c32c85b28083 0x170c0a2803d0082 0x404190854b01e2))))) (q (q (q (q (w 0x170400d863a807b 0x121c2e04041807a 0x1042a54081807a 0x1c2da80810b56) (w 0xf42e084810b86 0x1a72020c13b007b 0x170401e85b70116 0x60c03e403d8082)) (q (w 0x1f60c780168083 0x5a040c1ad002d 0x1d400b408b874a 0x28e0c1812e80eb) (w 0x62a053c1830c79 0x60c01040e98306 0x5e01f80168043 0x1ea01dc1830075))) (q (q (w 0x106c091403f8306 0x20c310407b8456 0x5e42f540f18c4a 0x41e18f85d88203) (w 0x24e00983190125 0xdac16180ed06dd 0x1b1c039800b06b2 0x115c03c831f0192)) (q (w 0x42618c8077059e 0x42402c80df0431 0xc7c167809708ae 0x3da049c3190126) (w 0x8c00a4097859e 0x10418483030026 0xc7c20f86bd0076 0xc1a011c097059e)))) (q (q (q (w 0x34404c80b90166 0xd0a01dc31f00f2 0xc24024828906b2 0xec20f80990432) (w 0xc2435a80108093 0x9b203cc25b063e 0x12404cc07905fe 0xc7c01d86bd05d2)) (q (w 0x12604b8093059e 0x541ac80230609 0x3404580570612 0x9b2006c097063e) (w 0x36006804906be 0xba410c808f00f1 0xc7c039806b016e 0x262011c097059e))) (q (q (w 0x163c0604049812e 0x1b1c22880490c1e 0x8c006806d063e 0xec16081d48093) (w 0x8c006806d0092 0xbac04b8093059e 0x3c2006c2cf063e 0x1b7c02c4023827e)) (q (w 0xee00684770382 0x161431780c90bd1 0x1c2024c6270c66 0x1dc2f8857b0192) (w 0xa940a180be80af 0x70407181d3004a 0x175c18b8059001a 0x17742ef85790b1a)))))) (q (q (q (q (q (w 0x1342fa405780ae 0x12602480570b36 0x17a4300819d0255 0x1802024c049000e) (w 0x1dc2d4404d826a 0x74c0b9820e80af 0x15c03b858d0cd6 0x5fc0504057809a)) (q (w 0x13a036c16f0ae2 0x2540698139015a 0x13e2c8808706be 0x47409081050cfd) (w 0x10a41f385d70336 0x1644036804f07ce 0x17d42eb8087012a 0x1362bd82d9009a))) (q (q (w 0x17d402680e10aa1 0x12402b85ab0af6 0x52c0f781f903ea 0x5cc06d404983ce) (w 0x13e349862c809b 0x15e16982d100b5 0x7a02dc0070c59 0xcc131401f8a12)) (q (w 0xa142288321006e 0x1a403d40338106 0x7342088254806f 0x1b6001802680d3) (w 0xf94334820d0285 0x272038c3b701b2 0x11c042407387ca 0x11c354407980e6)))) (q (q (q (w 0xc7c03980790136 0x1409f805a808f 0x1601e8267008e 0x11e152820b0cc9) (w 0x11c061842700b9 0x11e152827d000a 0x11c194831700b5 0x11e0238317027e)) (q (w 0xa94075812500a1 0x6cc01e405d808e 0x1e600d813e80e7 0xf7409b86cd014d) (w 0xde401b802b0052 0xd1c25c402982f2 0x40c00080f5068a 0x72c0e8812d095a))) (q (q (w 0x150c053810100d2 0x128c2b184330682 0x45429284ed0a5a 0x157c01680018882) (w 0xa740bc810d0052 0x128c24d85630866 0x149428684ed0a5a 0xf429485230a26)) (q (w 0x155c0238559022a 0xc2c03c8441000a 0x124000402980ba 0xfec08880b1032a) (w 0xdf41d9839d0746 0x5e423783650abe 0x14b424d8549053a 0x402000c441022a))))) (q (q (q (q (w 0x8942a180a7019e 0xb407386f0805b 0x158422a825d0002 0x13b4286803d0052) (w 0x45429685250946 0x142ab84330882 0x1e4028835d0ab2 0x6023805d0616)) (q (w 0xeb42af804b0ac1 0x155c0288001075e 0xcbc023800500f2 0x6600c86fe8003) (w 0xc5c01280a502ee 0xe9c0038615059e 0xa4093861a8053 0x185400d85568053))) (q (q (w 0x1401486130006 0x13403240038002 0x1400d85610abe 0xc01e83af075a) (w 0xa403680228053 0x502011c003075a 0x6430240298072 0x16418b80250042)) (q (w 0xf401180290036 0xe9c0008005075e 0x2a401e40198006 0x14c1d584710c6e) (w 0x8428d86350c12 0xc5c34a80250b46 0x6c1d380590382 0x146c04184ca8043)))) (q (q (q (w 0x8c01985668047 0xc00c801b0756 0x5cc37f80050002 0x1b6431a4023874e) (w 0xa4011803c8053 0x8fa011c019074e 0x7c23486ff028e 0xf842d1847101f6)) (q (w 0x841d38023022e 0x1400080030032 0xc0da805a8007 0x13a001c03d0032) (w 0xd6428d4019800e 0x6400d8566803f 0x8e079803c8043 0x156200cc0190042))) (q (q (w 0x1bc3094021862a 0x29c2ac40218042 0x1c0423b81c703c6 0x117429684a307ca) (w 0x10cc22080050042 0xb2014c0190006 0x11a4315855f0d9e 0x400285570df6)) (q (w 0x1434276852d0946 0x10cc220845d0a4a 0xa42ac80190006 0x1e400c80050042) (w 0x5402040038032 0x3f417586e903ba 0x70416783170076 0x9c01d820b030a))))))) (q (q (q (q (q (q (w 0x400c8003000e 0x4077803c8003 0xe1e0803c8003 0x156a002c3ab0055) (w 0xf200cc45b00be 0xee401e4021829e 0xae1e5803c8053 0xf2016c11b0079)) (q (w 0x1cc2ae40338372 0x103c0b483fc806f 0xd741444039880e 0xd4121404786b2) (w 0xe201ac083022e 0xa5c16083cb04fa 0xbcc057800d048a 0x1b2201cc03d0432))) (q (q (w 0x86401c8231008e 0x11e240860e8073 0x87c36d84e1022e 0x427440498736) (w 0xc024404b80ee 0x11bc01a80468093 0x1f201ac0390432 0x1ba405d80ab007e)) (q (w 0x169402183cf0096 0x90c1208317006a 0xd610c80390092 0x138401e81b5008d) (w 0x120c2c840398096 0x139406682190072 0x101a01ac219006a 0x20c1e3813307fa)))) (q (q (q (w 0x9f412182bd0432 0x14640658245052e 0x121428c4039806a 0xf2021c035007f) (w 0x168c01c80498b42 0xe610c84e50086 0x1b5c026c3c90079 0x1c24584e0809f)) (q (w 0xe601c80350a32 0x6d4028c4890b21 0x168c01e80350a32 0x135a01cc2190072) (w 0x14642478053824e 0xefc36d84e1006a 0xd610f839b0072 0xd601a80430c1d))) (q (q (w 0x168c07980510a31 0x1384031803d0182 0x14640da80ca8073 0xf427080390096) (w 0x1384025803e8073 0x54400384e4807f 0xa1c01f851b006a 0x138401c827f0506)) (q (w 0x10e248860e807f 0x10a028c00709c1 0x135c02c85190092 0x1442728035007e) (w 0x10e03984d6807f 0x121428c804b0181 0x122428c404989c2 0x12428d803d01e6))))) (q (q (q (q (w 0x9fc27082870112 0x14c01f80390506 0x9fc14380490a36 0x6201fc0390506) (w 0x4c01c4019800e 0xe60b7803c8027 0xf2024c1690079 0x48401e404b823e)) (q (w 0x14e08c803c80a3 0xfa01ec0810079 0x1234307405b8902 0xfc246804280bb) (w 0x10c019860e8087 0x16e02d860e8087 0xa9402b810b008d 0xfc01a80e70dd2))) (q (q (w 0x108c0268460808f 0x16c01a82ed009b 0x10602180470082 0x17401a804d0215) (w 0xd601f804109ae 0xd601a832900b5 0x41a01fc0430a15 0x12409c40418582)) (q (w 0xd7400f40398072 0xbc0188662803f 0xde01b816c8063 0x26004800f0025) (w 0x1428380c70279 0xb4022400586f2 0xac1c4400f8052 0xb624280368027)))) (q (q (q (w 0x2c0088015007d 0x1b6c37f86f48017 0x7142128039071a 0x11bc00486650c56) (w 0x1652001c00307c2 0x144c26f8005068a 0x148c29584ed0a1a 0xff2002c1150a4a)) (q (w 0xac00984070092 0x1772009c3e50023 0x562f8800100ee 0x145a015c0030059) (w 0xde3558375057e 0x49428b828b0009 0x17dc34780370d0e 0x17e418a83ad0056))) (q (q (w 0x6c1a080250bde 0x1c013846f0646 0xb424380150862 0xe42054005887a) (w 0x1424385508057 0x10e03b854e8073 0xb400280390002 0x196c08781cc800b)) (q (w 0xc2fb868f075e 0x542f7831500ce 0x19bc0e380370d0e 0x9424381250a2e) (w 0xb400380270646 0x11c4212800e8007 0x145c1f28003002e 0x241918025024a)))))) (q (q (w 0x9c002845508de 0x15440168487000e 0x6c0214003890e 0xb400180018002) (w 0x1542001c007004e 0x27c01784d7011a 0xedc12c80410226 0x81c28b83e50582)) (w 0xf94008831f004a 0x81c01284870a2e 0xb040038027063e 0x2c02d0006))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139103322169537),(1,139102449631353),(2,139102449565817),(3,2072663),(4,1335420),(5,14631420108),(6,123709488275657),(9,9335088443574363726025),(12,16980582614),(14,123709958062285),(15,9150598493086072537208),(16,2039860),(17,16711950551),(18,1139534415481471191),(19,14362288214),(20,1908967),(21,1071986467646423202),(22,1835129),(24,9076770979996406718599),(25,2039961),(26,8301994180163270639669),(29,1139534415213011132),(30,1253428),(31,9798992004),(37,1450151),(39,16711876823),(40,1908903),(41,12282355879),(44,123709488275652),(48,614073270037942501373718536214),(56,626467483646488383736411332769),(57,1581209),(58,118211795427380),(69,118761551192116),(77,76472860093845647872565441),(81,864795044049289269),(90,1026935627428962436),(91,163),(94,1031444175731146949),(97,8412688192243150454984),(98,16912679033),(106,136347764326487),(110,136349710483510),(116,7084410015748688412725),(124,2352969983477604496554597858672669),(127,8523368657784918974599),(146,123709555400911),(147,2040001),(152,105565935476894),(166,16913473601),(205,7932955736241568268438),(224,123709488275589),(259,123709488226505),(296,138555109081153),(487,123709488275604),(489,16913006713),(510,131407076245678),(532,16980476083),(772,1067478469435760772),(805,10268639296),(806,16980566252),(823,16980222140),(849,130857454641328),(884,123709555318944)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2675390,get4 s2675390 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2675390 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x1404d80710025 0x9c18f820706ea 0xb400182c1000e 0xfc01880548007) (w 0x56403a808b01da 0xac1fe815f0146 0x11c41af80bb08d6 0x7437482990c9a)) (q (w 0x2f40618609016a 0x11bc004803b024a 0x70400683cf059e 0xc18b802500b2) (w 0x160168007004e 0x1d407f806b0069 0xb3c00284870aa2 0xc0e08317079e))) (q (q (w 0x40168007004e 0x60168007004e 0x312001c07307a6 0xfa000c0030002) (w 0xe167806b01fe 0x14402583fd0d45 0x13a002c19b00a6 0x1224011855d064a)) (q (w 0x7a004c567000f 0x361ba836f057e 0x18c400480e50646 0x3a2007c0070912) (w 0x49400540118262 0xaa005c01d004a 0x11c4001846b07fa 0xd7431283cf0382)))) (q (q (q (w 0x7c1f2800d06d2 0xe05b83230016 0x179c205816301f1 0x1621c800507fa) (w 0x103c0b180f901b9 0xf9421480050052 0x24403040058872 0x44001800500fe)) (q (w 0x160c33781f10146 0xd7c00f80d706d2 0x814005800d06ba 0x2400783230ae6) (w 0x94424480070c62 0x49c2a84003800e 0x192a002c5670006 0x159a001c0050006))) (q (q (w 0x35431640058c96 0x1600284830006 0x53400280030031 0x1409380330aa2) (w 0x1601e80038002 0x159a001c0030041 0x180050002 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h20 h63 h64 h92 h110 h120 h122 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675390 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1596,(R u120 Z2897 120),Z4077⟩,⟨Z524,(R u101 Z1891 101),(R u64 (R u63 Z3265 63) 64),Z524⟩,⟨Z903,Z2217,Z3742,Z903⟩,⟨Z1282,Z2551,Z3972,Z1282⟩⟩,⟨⟨(R u65 Z68 65),Z1712,(R u121 Z2936 121),Z4117⟩,⟨(R u92 Z601 92),(R u37 Z1961 37),Z3328,(R u92 Z601 92)⟩,⟨(R u92 Z1024 92),Z2255,Z3854,(R u92 Z1024 92)⟩,⟨(R u92 Z1428 92),Z2643,Z4011,(R u92 Z1428 92)⟩⟩,⟨⟨Z186,Z1761,(R u57 Z3003 57),Z186⟩,⟨(R Z721 u110 110),(R u120 Z2054 120),Z3569,(R Z721 u110 110)⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),Z3915,(R u85 Z1107 85)⟩,⟨(R u85 Z1475 85),(R u120 Z2686 120),(R Z4031 u20 20),(R u85 Z1475 85)⟩⟩,⟨⟨Z466,Z1813,(R (R Z3099 u122 122) u128 128),Z466⟩,⟨Z810,Z2140,Z3661,Z810⟩,⟨Z1180,Z2417,(R Z3933 u12 12),Z1180⟩,⟨Z1545,(R u120 Z2790 120),Z4056,Z1545⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1643 92),(R (R u120 Z2907 120) u128 128),Z4086⟩,⟨Z531,(R u101 (R Z1904 u69 69) 101),(R u64 (R u63 Z3274 63) 64),Z531⟩,⟨Z925,Z2221,Z3763,Z925⟩,⟨(R Z1312 u28 28),Z2567,(R Z3982 u20 20),(R Z1312 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),Z1729,(R u121 Z2941 121),Z4125⟩,⟨Z647,(R u101 Z1995 101),Z3399,Z647⟩,⟨(R u92 Z1032 92),Z2261,Z3862,(R u92 Z1032 92)⟩,⟨(R u92 Z1432 92),Z2649,(R Z4018 u20 20),(R u92 Z1432 92)⟩⟩,⟨⟨(R Z297 u69 69),Z1770,(R u57 Z3013 57),(R Z297 u69 69)⟩,⟨Z751,(R u57 Z2067 57),Z3578,Z751⟩,⟨(R u85 Z1112 85),Z2353,(R Z3921 u12 12),(R u85 Z1112 85)⟩,⟨Z1501,(R u120 Z2691 120),Z4037,Z1501⟩⟩,⟨⟨Z479,Z1839,(R u121 Z3137 121),Z479⟩,⟨Z821,(R (R Z2164 u110 110) u122 122),Z3670,Z821⟩,⟨(R u120 Z1215 120),Z2470,(R Z3938 u12 12),(R u120 Z1215 120)⟩,⟨Z1558,Z2796,Z4063,Z1558⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z2917 57),Z4100⟩,⟨Z548,(R u37 Z1913 37),(R u64 Z3283 64),Z548⟩,⟨Z936,Z2226,Z3783,Z936⟩,⟨(R Z1339 u122 122),(R Z2593 u122 122),Z3988,(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z118 65),Z1750,(R u57 Z2949 57),Z4138⟩,⟨Z687,Z2011,Z3500,Z687⟩,⟨(R u85 Z1062 85),Z2265,Z3868,(R u85 Z1062 85)⟩,⟨(R u92 Z1436 92),(R u120 Z2674 120),(R Z4022 u20 20),(R u92 Z1436 92)⟩⟩,⟨⟨(R Z352 u69 69),Z1782,(R u121 Z3028 121),(R Z352 u69 69)⟩,⟨Z772,(R u121 Z2096 121),Z3615,Z772⟩,⟨(R u21 Z1141 21),Z2395,(R Z3925 u12 12),(R u21 Z1141 21)⟩,⟨Z1517,(R u37 (R u21 Z2719 21) 37),Z4044,Z1517⟩⟩,⟨⟨Z496,Z1865,(R (R (R Z3205 u110 110) u122 122) u128 128),Z496⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2169 u110 110) u122 122),Z3712,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u120 Z1223 120),(R (R Z2485 u110 110) u128 128),Z3952,(R u120 Z1223 120)⟩,⟨(R u63 Z1563 63),(R u63 Z2823 63),Z4068,(R u63 Z1563 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R u65 Z1692 65) 101),(R u57 Z2927 57),Z4109⟩,⟨Z559,(R u101 Z1938 101),Z3321,Z559⟩,⟨Z967,Z2251,Z3823,Z967⟩,⟨(R Z1365 u28 28),Z2616,Z3998,(R Z1365 u28 28)⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z1757,(R u57 Z2956 57),Z4156⟩,⟨Z700,(R u120 Z2045 120),Z3524,Z700⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2269,Z3885,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u92 Z1440 92),(R u120 Z2680 120),(R Z4026 u20 20),(R u92 Z1440 92)⟩⟩,⟨⟨(R u65 Z437 65),Z1799,(R Z3050 u127 127),(R u65 Z437 65)⟩,⟨Z780,Z2117,Z3651,Z780⟩,⟨(R u85 Z1159 85),Z2409,(R Z3929 u12 12),(R u85 Z1159 85)⟩,⟨Z1539,(R u101 (R u85 Z2745 85) 101),Z4052,Z1539⟩⟩,⟨⟨Z504,(R u37 Z1873 37),(R u64 (R u63 Z3214 63) 64),Z504⟩,⟨(R u85 (R u65 Z873 65) 85),Z2193,Z3718,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u57 Z1239 57),(R u57 Z2490 57),Z3965,(R u57 Z1239 57)⟩,⟨(R u63 Z1573 63),(R u120 Z2842 120),Z4072,(R u63 Z1573 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1603 u127 127),(R u120 Z2898 120),Z4080⟩,⟨Z525,(R u101 Z1894 101),(R u64 (R u63 Z3268 63) 64),Z525⟩,⟨(R Z906 u20 20),Z2218,Z3746,(R Z906 u20 20)⟩,⟨Z1288,Z2557,Z3978,Z1288⟩⟩,⟨⟨(R u65 Z70 65),Z1723,(R u121 Z2937 121),Z4119⟩,⟨(R u92 Z603 92),(R u101 Z1985 101),Z3339,(R u92 Z603 92)⟩,⟨(R u92 Z1026 92),Z2256,Z3858,(R u92 Z1026 92)⟩,⟨(R u92 Z1429 92),Z2644,Z4012,(R u92 Z1429 92)⟩⟩,⟨⟨Z187,Z1762,(R u63 (R u57 Z3010 57) 63),Z187⟩,⟨(R Z722 u110 110),Z2055,Z3570,(R Z722 u110 110)⟩,⟨(R u85 Z1109 85),(R Z2325 u110 110),(R Z3918 u12 12),(R u85 Z1109 85)⟩,⟨(R u85 Z1481 85),Z2687,(R Z4032 u20 20),(R u85 Z1481 85)⟩⟩,⟨⟨Z469,Z1814,Z3105,Z469⟩,⟨Z813,Z2141,Z3665,Z813⟩,⟨Z1182,(R Z2434 u127 127),(R Z3934 u12 12),Z1182⟩,⟨Z1546,(R u120 Z2791 120),Z4058,Z1546⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1644 92),(R (R u120 Z2909 120) u128 128),Z4090⟩,⟨Z532,Z1905,(R u64 Z3276 64),Z532⟩,⟨Z929,Z2223,Z3774,Z929⟩,⟨Z1313,Z2586,Z3984,Z1313⟩⟩,⟨⟨(R u1 Z103 1),Z1732,(R u121 Z2942 121),Z4128⟩,⟨Z648,(R u101 Z1996 101),Z3454,Z648⟩,⟨Z1038,Z2262,Z3863,Z1038⟩,⟨(R u92 Z1433 92),Z2650,(R Z4019 u20 20),(R u92 Z1433 92)⟩⟩,⟨⟨(R Z298 u69 69),Z1771,(R u57 Z3014 57),(R Z298 u69 69)⟩,⟨Z752,(R u57 Z2070 57),Z3579,Z752⟩,⟨Z1129,Z2382,(R (R Z3922 u12 12) u20 20),Z1129⟩,⟨Z1506,(R u120 Z2692 120),Z4040,Z1506⟩⟩,⟨⟨Z489,Z1842,(R u121 Z3138 121),Z489⟩,⟨Z822,(R (R Z2166 u110 110) u122 122),Z3707,Z822⟩,⟨(R u120 Z1217 120),(R (R Z2482 u110 110) u128 128),Z3940,(R u120 Z1217 120)⟩,⟨Z1559,Z2797,Z4065,Z1559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 (R u1 Z1672 1) 37),(R u57 Z2922 57),Z4103⟩,⟨Z554,(R u101 Z1932 101),Z3317,Z554⟩,⟨Z954,Z2231,Z3784,Z954⟩,⟨Z1341,Z2594,Z3992,Z1341⟩⟩,⟨⟨(R u65 Z129 65),Z1752,(R u57 Z2950 57),Z4139⟩,⟨Z691,Z2024,Z3505,Z691⟩,⟨(R u85 Z1065 85),Z2266,Z3875,(R u85 Z1065 85)⟩,⟨(R u92 Z1437 92),Z2677,(R Z4023 u20 20),(R u92 Z1437 92)⟩⟩,⟨⟨Z375,Z1785,(R u121 Z3029 121),Z375⟩,⟨Z773,(R u121 Z2100 121),Z3620,Z773⟩,⟨(R u21 Z1142 21),(R u63 Z2399 63),(R Z3926 u12 12),(R u21 Z1142 21)⟩,⟨Z1530,(R u37 (R u21 Z2720 21) 37),Z4047,Z1530⟩⟩,⟨⟨Z500,Z1866,(R (R Z3206 u122 122) u128 128),Z500⟩,⟨(R u21 (R u1 Z849 1) 21),Z2170,Z3713,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u120 Z1226 120),(R Z2486 u128 128),Z3958,(R u120 Z1226 120)⟩,⟨(R u63 Z1566 63),(R u63 Z2824 63),Z4069,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 (R u65 Z1698 65) 101),(R u57 Z2928 57),Z4111⟩,⟨Z592,(R u101 Z1941 101),Z3322,Z592⟩,⟨Z969,Z2252,Z3830,Z969⟩,⟨Z1393,Z2618,Z4000,Z1393⟩⟩,⟨⟨Z174,Z1758,Z2999,Z4157⟩,⟨Z709,Z2048,Z3540,Z709⟩,⟨(R u21 Z1081 21),Z2273,(R Z3895 u12 12),(R u21 Z1081 21)⟩,⟨(R u92 Z1441 92),Z2681,(R Z4027 u20 20),(R u92 Z1441 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1800,Z3052,(R u65 Z440 65)⟩,⟨Z804,Z2135,Z3653,Z804⟩,⟨(R u85 Z1168 85),Z2412,(R Z3930 u12 12),(R u85 Z1168 85)⟩,⟨Z1541,(R u101 (R u85 Z2746 85) 101),Z4053,Z1541⟩⟩,⟨⟨Z505,(R u37 (R Z1888 u5 5) 37),(R u64 (R u63 Z3215 63) 64),Z505⟩,⟨(R u85 (R u65 Z875 65) 85),Z2194,Z3721,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u57 Z1248 57),Z2511,Z3966,(R u57 Z1248 57)⟩,⟨Z1582,Z2851,Z4073,Z1582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1606,(R u120 Z2901 120),Z4082⟩,⟨Z528,(R u101 Z1895 101),(R u64 (R u63 Z3270 63) 64),Z528⟩,⟨Z922,Z2219,Z3749,Z922⟩,⟨Z1296,Z2562,Z3979,Z1296⟩⟩,⟨⟨(R u65 Z71 65),Z1726,(R u121 Z2939 121),Z4121⟩,⟨Z613,(R u101 Z1986 101),Z3341,Z613⟩,⟨(R u92 Z1029 92),Z2259,Z3859,(R u92 Z1029 92)⟩,⟨(R u92 Z1430 92),Z2645,Z4014,(R u92 Z1430 92)⟩⟩,⟨⟨Z262,Z1763,(R u63 (R u57 Z3011 57) 63),Z262⟩,⟨(R Z723 u110 110),(R u120 Z2057 120),Z3572,(R Z723 u110 110)⟩,⟨(R u85 Z1110 85),Z2336,(R Z3919 u12 12),(R u85 Z1110 85)⟩,⟨(R u85 Z1482 85),Z2688,Z4034,(R u85 Z1482 85)⟩⟩,⟨⟨Z477,Z1817,(R u63 (R u57 Z3117 57) 63),Z477⟩,⟨Z816,Z2142,Z3666,Z816⟩,⟨Z1190,Z2435,(R Z3935 u12 12),Z1190⟩,⟨Z1547,(R u120 Z2793 120),Z4059,Z1547⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1646,(R (R u120 Z2910 120) u128 128),Z4097⟩,⟨Z542,(R u37 Z1907 37),(R u64 Z3277 64),Z542⟩,⟨Z930,Z2224,Z3776,Z930⟩,⟨(R u92 Z1317 92),(R Z2588 u122 122),Z3986,(R u92 Z1317 92)⟩⟩,⟨⟨(R u1 Z104 1),Z1735,(R (R u121 Z2945 121) u122 122),Z4130⟩,⟨Z660,(R u101 Z1998 101),Z3488,Z660⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2263,Z3864,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1434 92),Z2655,(R Z4020 u20 20),(R u92 Z1434 92)⟩⟩,⟨⟨Z332,Z1773,(R u57 Z3015 57),Z332⟩,⟨Z753,(R u57 Z2074 57),Z3589,Z753⟩,⟨(R u21 Z1131 21),(R u63 Z2388 63),(R Z3923 u12 12),(R u21 Z1131 21)⟩,⟨Z1511,Z2693,Z4041,Z1511⟩⟩,⟨⟨Z492,Z1855,(R Z3155 u127 127),Z492⟩,⟨Z824,(R Z2167 u122 122),Z3708,Z824⟩,⟨(R u120 Z1218 120),(R Z2483 u110 110),(R Z3943 u20 20),(R u120 Z1218 120)⟩,⟨(R u63 Z1560 63),Z2799,Z4066,(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R u1 Z1677 1) 37),(R u57 Z2923 57),Z4104⟩,⟨Z557,(R u101 Z1934 101),Z3318,Z557⟩,⟨Z956,Z2237,Z3789,Z956⟩,⟨(R Z1363 u28 28),Z2607,Z3994,(R Z1363 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),Z1753,(R u57 Z2954 57),Z4145⟩,⟨Z697,Z2042,Z3517,Z697⟩,⟨(R u85 Z1066 85),Z2267,Z3880,(R u85 Z1066 85)⟩,⟨(R u92 Z1438 92),(R u120 Z2678 120),(R Z4024 u20 20),(R u92 Z1438 92)⟩⟩,⟨⟨Z402,Z1788,(R u121 Z3039 121),Z402⟩,⟨Z775,(R u121 Z2102 121),Z3632,Z775⟩,⟨(R u21 Z1143 21),Z2400,(R Z3927 u12 12),(R u21 Z1143 21)⟩,⟨Z1533,(R u101 (R u85 Z2736 85) 101),Z4048,Z1533⟩⟩,⟨⟨Z501,Z1869,(R (R (R Z3207 u110 110) u122 122) u128 128),Z501⟩,⟨(R u85 (R u65 Z862 65) 85),Z2188,Z3715,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u120 Z1227 120),(R (R Z2487 u110 110) u128 128),Z3962,(R u120 Z1227 120)⟩,⟨(R u63 Z1571 63),(R u120 Z2838 120),Z4070,(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 (R u65 Z1703 65) 101),(R u57 Z2929 57),Z4112⟩,⟨Z596,Z1958,Z3325,Z596⟩,⟨Z971,Z2253,Z3833,Z971⟩,⟨(R u92 Z1425 92),Z2641,Z4004,(R u92 Z1425 92)⟩⟩,⟨⟨Z177,Z1759,(R u63 (R u57 Z3000 57) 63),Z4159⟩,⟨(R Z719 u110 110),(R u120 Z2049 120),Z3563,(R Z719 u110 110)⟩,⟨(R u21 Z1083 21),Z2276,(R Z3900 u20 20),(R u21 Z1083 21)⟩,⟨(R u21 Z1456 21),Z2682,(R Z4028 u20 20),(R u21 Z1456 21)⟩⟩,⟨⟨(R u65 Z443 65),Z1808,(R Z3076 u28 28),(R u65 Z443 65)⟩,⟨Z807,Z2138,Z3656,Z807⟩,⟨(R u85 Z1169 85),Z2413,(R Z3931 u12 12),(R u85 Z1169 85)⟩,⟨Z1542,Z2753,Z4054,Z1542⟩⟩,⟨⟨Z506,(R u101 Z1889 101),(R u64 (R u63 Z3221 63) 64),Z506⟩,⟨Z883,Z2196,Z3722,Z883⟩,⟨(R u57 Z1251 57),(R u121 Z2516 121),Z3968,(R u57 Z1251 57)⟩,⟨Z1587,(R Z2858 u127 127),Z4074,Z1587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1627 u28 28),(R (R u120 Z2906 120) u128 128),Z4084⟩,⟨Z530,(R u101 Z1898 101),(R u64 (R u63 Z3271 63) 64),Z530⟩,⟨Z924,Z2220,Z3756,Z924⟩,⟨(R Z1311 u28 28),Z2565,(R Z3981 u20 20),(R Z1311 u28 28)⟩⟩,⟨⟨Z87,Z1727,(R u121 Z2940 121),Z4122⟩,⟨Z621,(R u101 Z1987 101),Z3351,Z621⟩,⟨(R u92 Z1030 92),Z2260,Z3861,(R u92 Z1030 92)⟩,⟨(R u92 Z1431 92),Z2647,(R Z4017 u20 20),(R u92 Z1431 92)⟩⟩,⟨⟨(R Z296 u69 69),Z1765,(R u63 (R u57 Z3012 57) 63),(R Z296 u69 69)⟩,⟨Z724,Z2064,Z3574,Z724⟩,⟨(R u85 Z1111 85),Z2347,(R Z3920 u12 12),(R u85 Z1111 85)⟩,⟨Z1500,(R u120 Z2690 120),Z4035,Z1500⟩⟩,⟨⟨Z478,Z1818,(R u63 (R u57 Z3118 57) 63),Z478⟩,⟨Z819,Z2143,Z3668,Z819⟩,⟨Z1196,Z2466,(R Z3937 u12 12),Z1196⟩,⟨Z1553,(R u120 Z2794 120),Z4062,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1656 u128 128),(R (R u120 Z2911 120) u128 128),Z4098⟩,⟨Z547,(R u37 Z1910 37),(R u64 Z3280 64),Z547⟩,⟨Z932,Z2225,Z3780,Z932⟩,⟨(R u92 Z1326 92),(R Z2589 u122 122),Z3987,(R u92 Z1326 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1749,(R u57 Z2948 57),Z4131⟩,⟨(R Z665 u69 69),(R u101 Z1999 101),Z3495,(R Z665 u69 69)⟩,⟨(R u85 Z1060 85),Z2264,Z3866,(R u85 Z1060 85)⟩,⟨(R u92 Z1435 92),Z2661,(R Z4021 u20 20),(R u92 Z1435 92)⟩⟩,⟨⟨(R Z349 u69 69),Z1774,(R u121 Z3027 121),(R Z349 u69 69)⟩,⟨Z754,(R u121 Z2093 121),Z3614,Z754⟩,⟨(R u21 Z1133 21),(R u63 Z2394 63),(R Z3924 u12 12),(R u21 Z1133 21)⟩,⟨Z1512,(R u37 (R u21 Z2710 21) 37),Z4042,Z1512⟩⟩,⟨⟨Z495,Z1857,Z3158,Z495⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2168 u110 110) u122 122),Z3710,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u120 Z1221 120),(R (R Z2484 u110 110) u128 128),Z3946,(R u120 Z1221 120)⟩,⟨(R u63 Z1562 63),Z2806,Z4067,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 (R u1 Z1678 1) 37),(R u57 Z2926 57),Z4105⟩,⟨Z558,(R u101 Z1937 101),Z3319,Z558⟩,⟨(R Z959 u20 20),Z2250,Z3810,(R Z959 u20 20)⟩,⟨(R Z1364 u28 28),Z2615,Z3996,(R Z1364 u28 28)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z1755,(R u57 Z2955 57),Z4151⟩,⟨Z698,(R u120 Z2043 120),Z3521,Z698⟩,⟨(R u85 Z1069 85),Z2268,Z3881,(R u85 Z1069 85)⟩,⟨(R u92 Z1439 92),(R u120 Z2679 120),(R Z4025 u20 20),(R u92 Z1439 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1796,(R u121 Z3041 121),(R u65 Z434 65)⟩,⟨Z777,(R u121 Z2106 121),Z3637,Z777⟩,⟨Z1154,(R u63 Z2401 63),(R Z3928 u12 12),Z1154⟩,⟨Z1536,(R u101 (R u85 Z2742 85) 101),Z4050,Z1536⟩⟩,⟨⟨Z503,Z1870,(R (R (R Z3210 u110 110) u122 122) u128 128),Z503⟩,⟨(R u85 (R u65 Z868 65) 85),Z2191,Z3716,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u120 Z1228 120),Z2488,(R Z3963 u20 20),(R u120 Z1228 120)⟩,⟨(R u63 Z1572 63),(R u120 Z2839 120),Z4071,(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z2935 121),Z4114⟩,⟨(R u92 Z597 92),(R u37 Z1959 37),Z3327,(R u92 Z597 92)⟩,⟨(R u92 Z1020 92),Z2254,Z3835,(R u92 Z1020 92)⟩,⟨(R u92 Z1426 92),Z2642,Z4008,(R u92 Z1426 92)⟩⟩,⟨⟨Z183,Z1760,(R u57 Z3002 57),Z4165⟩,⟨(R Z720 u110 110),(R u120 Z2051 120),Z3564,(R Z720 u110 110)⟩,⟨(R u85 Z1106 85),(R u37 Z2278 37),Z3906,(R u85 Z1106 85)⟩,⟨Z1470,(R u120 Z2684 120),(R Z4029 u20 20),Z1470⟩⟩,⟨⟨Z459,Z1811,(R u92 Z3088 92),Z459⟩,⟨Z809,Z2139,Z3658,Z809⟩,⟨(R u85 Z1171 85),Z2415,(R Z3932 u12 12),(R u85 Z1171 85)⟩,⟨Z1544,(R Z2777 u56 56),Z4055,Z1544⟩⟩,⟨⟨Z512,(R u101 Z1890 101),(R u63 Z3237 63),Z512⟩,⟨Z901,Z2215,Z3724,Z901⟩,⟨(R u121 Z1274 121),Z2537,Z3969,(R u121 Z1274 121)⟩,⟨Z1591,(R u120 Z2888 120),Z4076,Z1591⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)

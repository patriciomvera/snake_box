import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1562890 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (lf 123705863954585) (lf 14430101703) (lf 68727060930605)) (node (node (lf 92918464454789) (lf 117658348077086) (lf 92918464454789) (lf 92918464454789)) (lf 1433773) (lf 14966972615) (lf 8523833435)) (node (node (lf 47830836387863) (lf 1597547) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607917) (lf 118761685827734) (lf 3522847)) (node (lf 10478020865789331144716) (lf 8523341871) (lf 193520556703776) (lf 3359055))) (node (node (node (lf 2483200005) (lf 109960827043856) (lf 2483200005) (lf 2483200005)) (lf 319523) (lf 12101532530700077023240) (lf 17114718415)) (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (lf 7315234829) (lf 62128917192777) (lf 140754603065566)) (node (node (lf 118208171532435) (lf 123159664394326) (lf 118208171532435) (lf 118208171532435)) (lf 4228177943) (lf 6376087579) (lf 3162411)) (node (lf 52231030431767) (lf 35738356260897) (lf 13060772240729089523746) (lf 3318163))) (node (node (node (lf 2617434119) (lf 109961363914776) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 1925327) (lf 13577312604388730732592)) (node (node (lf 6493974569610265067656) (lf 11274838056) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449600047) (lf 132505178546321) (lf 3187075)) (node (node (lf 101715094462601) (lf 1015908) (lf 101715094462601) (lf 101715094462601)) (lf 11585104751533025091610) (lf 53332690001951) (lf 3408183)) (node (lf 8191210140627843104918) (lf 9445602264933595545776) (lf 16040648871) (lf 3539301))) (node (node (node (lf 40134925950983) (lf 109961632350236) (lf 40134925950983) (lf 40134925950983)) (lf 10920940892388331929608) (lf 15906480269) (lf 811091)) (node (node (lf 172051) (lf 12885721152) (lf 172051) (lf 172051)) (lf 35737416605737) (lf 22817570836) (lf 3244301)) (node (lf 10404369013426501148690) (lf 95509714830349899919622172) (lf 123710025097375) (lf 3227973)) (node (lf 35736342732817) (lf 4899512325) (lf 15638012073) (lf 3539313)))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (lf 88521223381137) (lf 44535120453701) (lf 132507057627309)) (node (node (lf 110512261111941) (lf 131951999451166) (lf 110512261111941) (lf 110512261111941)) (lf 1532079) (lf 14966972559) (lf 1711436586065690684)) (node (node (lf 2080563219) (lf 1015875) (lf 2080563219) (lf 2080563219)) (lf 132503030800529) (lf 15101272279) (lf 3178789)) (node (lf 121506572181645) (lf 140200686117051) (lf 141302345490641) (lf 3473749))) (node (node (node (lf 10000343173) (lf 15771762704) (lf 10000343173) (lf 10000343173)) (lf 1351717) (lf 119311039013001) (lf 1974385)) (node (node (lf 113810124972175) (lf 819235) (lf 113810124972175) (lf 113810124972175)) (lf 15906250925) (lf 123709085573321) (lf 140203706269886)) (node (node (lf 963857191877664902) (lf 131955757547606) (lf 963857191877664902) (lf 963857191877664902)) (lf 170432221462550) (lf 14832853147) (lf 3309867)) (node (lf 122606352326811) (lf 1441187619047702560) (lf 59930162520101) (lf 3473761))) (node (node (node (lf 10134560903) (lf 10201423896) (lf 10134560903) (lf 10134560903)) (lf 10846892702916925472774) (lf 1679437) (lf 132507191877809)) (node (node (lf 7674638256168252850312) (lf 123156577386536) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 8855378520966094717072) (lf 3260675)) (node (node (lf 101715631349897) (lf 1015915) (lf 101715631349897) (lf 101715631349897)) (lf 104466222637210) (lf 69825364451359) (lf 3522871)) (node (lf 18144022470681) (lf 9445602263833815416992) (lf 130857454583974) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 10469859356) (lf 40133852274697) (lf 40133852274697)) (lf 101716168335497) (lf 6376005711) (lf 974935)) (node (node (lf 1677893637) (lf 12885917760) (lf 1677893637) (lf 1677893637)) (lf 62126769446953) (lf 12618104422856248672326) (lf 3408153)) (node (lf 120407060603027) (lf 103916332482716) (lf 140202699579599) (lf 3342663)) (node (lf 53328528744465) (lf 97926681079912863791333380) (lf 15638012073) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 85771570872336) (lf 1597575) (lf 1597575)) (lf 123705863938193) (lf 57729259986953) (lf 1957999)) (node (node (lf 110512261243017) (lf 11275624488) (lf 110512261243017) (lf 110512261243017)) (lf 1053944579064430754) (lf 53331750412361) (lf 2089087)) (node (node (lf 5838725143) (lf 117661166649416) (lf 5838725143) (lf 5838725143)) (lf 8855234388183685070992) (lf 14564384921) (lf 3227943)) (node (lf 8117288054694580748428) (lf 140200551866527) (lf 123709890896033) (lf 3408215))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (lf 6778331173) (lf 8560262142083443753096) (lf 62129856913489)) (node (node (lf 1187857) (lf 1925283) (lf 1187857) (lf 1187857)) (lf 15906218125) (lf 132505178595473) (lf 141304358904033)) (node (node (lf 18143619768329) (lf 15033262176) (lf 18143619768329) (lf 18143619768329)) (lf 12953526425) (lf 123709890863261) (lf 3244337)) (node (lf 122606218076311) (lf 106115691421873) (lf 59930162274341) (lf 3228003))) (node (node (node (lf 11208417415) (lf 139648178307096) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 14027432133) (lf 9445818464107209818288)) (node (node (lf 10109185061857406386195) (lf 131952670539816) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 12819226767) (lf 679955) (lf 3416479)) (node (node (lf 7969822186296669536392) (lf 16107143280) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107771) (lf 105785658223678075989245982) (lf 3277119)) (node (lf 35736342749209) (lf 680003) (lf 62129454227497) (lf 3244399))) (node (node (node (lf 79791760533807327459983364) (lf 139648446742556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560118005452542083208) (lf 5302181903) (lf 1908921)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 91882494649641645491191824) (lf 12618104422856248573974) (lf 3522841)) (node (lf 837756402579759250) (lf 4362592303) (lf 9371954918371161194702) (lf 3457353)) (node (lf 87046200935750735069642768) (lf 1630279) (lf 1007723) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 92368640737296) (lf 1089541) (lf 1089541)) (lf 123708011454617) (lf 12101532530700077023300) (lf 13503584176538449985582)) (node (node (lf 86321394720901) (lf 1597475) (lf 86321394720901) (lf 86321394720901)) (lf 3288702989) (lf 53331750395977) (lf 14093884496544365527102)) (node (node (lf 118207768879251) (lf 15772221512) (lf 118207768879251) (lf 118207768879251)) (lf 20670021652) (lf 14564270233) (lf 3424553)) (node (lf 8117414157133615890572) (lf 1144019871287689374) (lf 9445746397716005191840) (lf 3539287))) (node (node (node (lf 1105927) (lf 92369177608216) (lf 1105927) (lf 1105927)) (lf 88255274378863047984037892) (lf 1794253) (lf 13577312605488510992432)) (node (node (lf 97316510998665) (lf 1335420) (lf 97316510998665) (lf 97316510998665)) (lf 4228259887) (lf 123709085556881) (lf 17248952513)) (node (node (lf 1261021641035644936) (lf 139653010145376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4228358203) (lf 53332690034775) (lf 3473717)) (node (lf 122608365592727) (lf 106115557171377) (lf 13134568224772871192612) (lf 3391845))) (node (node (node (lf 1122313) (lf 92369446043676) (lf 1122313) (lf 1122313)) (lf 26940786647049) (lf 14832738501) (lf 974947)) (node (node (lf 84672462880915) (lf 13087801408) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 186922480205844) (lf 3547567)) (node (lf 17044376608787) (lf 68723839311917) (lf 123710025162959) (lf 3506497)) (node (lf 53330676293663) (lf 1613893) (lf 1974505) (lf 3408241))) (node (node (node (lf 92919001325703) (lf 105563719991326) (lf 92919001325703) (lf 92919001325703)) (lf 483373) (lf 14027448519) (lf 140753059381432)) (node (node (lf 1237015) (lf 819267) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 119311441649815) (lf 3440925)) (node (lf 981886983952621714) (lf 69823350956063) (lf 193520556818512) (lf 3195211)) (node (lf 106113677910173) (lf 118211393167559) (lf 68727060930661) (lf 3416479))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359103) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 106113677910161) (lf 14430036103) (lf 68726792429645)) (node (node (lf 110510650499205) (lf 123155906297886) (lf 110510650499205) (lf 110510650499205)) (lf 1532077) (lf 16040714439) (lf 8523833403)) (node (node (lf 1677910023) (lf 1925315) (lf 1677910023) (lf 1677910023)) (lf 132503030833297) (lf 999917878962077846) (lf 3211553)) (node (lf 10478020867438799912972) (lf 8523341855) (lf 123710025212113) (lf 3375445))) (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (lf 811043) (lf 12101532530700077006856) (lf 17114718383)) (node (node (lf 918828891648401540) (lf 14362632278) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686309) (lf 53331750363153) (lf 140754603065534)) (node (node (lf 118208171532423) (lf 14362116182) (lf 118208171532423) (lf 118208171532423)) (lf 170428463366166) (lf 8255135771) (lf 3195179)) (node (lf 86441664369572614550798358) (lf 35738356162593) (lf 59930430972003) (lf 3375457))) (node (node (node (lf 4764917767) (lf 117657945423896) (lf 4764917767) (lf 4764917767)) (lf 3154452519) (lf 1794243) (lf 132507192074417)) (node (node (lf 7674566190327676371080) (lf 13087604776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702695) (lf 132506252353681) (lf 3195139)) (node (node (lf 119307280507017) (lf 17046683748) (lf 119307280507017) (lf 119307280507017)) (lf 12819341499) (lf 69825498701903) (lf 3424567)) (node (lf 8191210140627843104910) (lf 9445602264933595545760) (lf 15973810374) (lf 3211625))) (node (node (node (lf 22541666164741) (lf 117658213859356) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 8707854109071898083468) (lf 1666398940256026706)) (node (node (lf 1946361877) (lf 12885778496) (lf 1946361877) (lf 1946361877)) (lf 62125695672361) (lf 1761367) (lf 3358995)) (node (lf 87421711769747) (lf 106115557187741) (lf 140202833862815) (lf 3211591)) (node (lf 53328528777233) (lf 55530236715013) (lf 16175145161) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (lf 106113677893785) (lf 57729259987013) (lf 131957302050988)) (node (node (lf 92919001391241) (lf 10604216350) (lf 92919001391241) (lf 92919001391241)) (lf 1925295) (lf 16040714383) (lf 208915598884924)) (node (node (lf 5838659603) (lf 1597564) (lf 5838659603) (lf 5838659603)) (lf 132504104607889) (lf 123709622509721) (lf 3227941)) (node (lf 121508719730837) (lf 106115691307167) (lf 123710025113761) (lf 3490133))) (node (node (node (lf 11074084997) (lf 131951059927056) (lf 11074084997) (lf 11074084997)) (lf 3020234789) (lf 8560262142083443769540) (lf 62129856946281)) (node (node (lf 96217938911367) (lf 1335396) (lf 96217938911367) (lf 96217938911367)) (lf 12684992677) (lf 132505178595529) (lf 17249067249)) (node (node (lf 963857191810515078) (lf 14362312790) (lf 963857191810515078) (lf 963857191810515078)) (lf 1396180759831953430) (lf 14967070875) (lf 3326251)) (node (lf 122606352326807) (lf 11806208975238779502624) (lf 55531981545509) (lf 3490145))) (node (node (node (lf 11208302727) (lf 15771828248) (lf 11208302727) (lf 11208302727)) (lf 11745435815) (lf 7315529805) (lf 9445818464107210014928)) (node (node (lf 7674638256168252833928) (lf 11275108392) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 8855446076609906966672) (lf 3293443)) (node (node (lf 6789122479188201341064) (lf 1925244) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548349) (lf 69825364418639) (lf 3359035)) (node (lf 35736342749213) (lf 1597507) (lf 15973531814) (lf 3244397))) (node (node (node (lf 40134926016521) (lf 15771861020) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 7449747535) (lf 2105561)) (node (node (lf 204821) (lf 139650862661696) (lf 204821) (lf 204821)) (lf 62125695639569) (lf 12617996332616565440534) (lf 3424537)) (node (lf 102815008776339) (lf 1564735) (lf 122609976598687) (lf 3375433)) (node (lf 53330676293657) (lf 112713432342661) (lf 893035) (lf 3539315)))) (node (node (node (node (lf 1335443) (lf 86871082516496) (lf 1335443) (lf 1335443)) (lf 123708011454621) (lf 57729796874309) (lf 69826572574799)) (node (node (lf 7379454313395251101828) (lf 12885426211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 62127843434569) (lf 14093884496544902529118)) (node (node (lf 5838659591) (lf 123158724870216) (lf 5838659591) (lf 5838659591)) (lf 8855301943827497320592) (lf 15101272265) (lf 3309863)) (node (lf 8117414157133615939732) (lf 140200551768223) (lf 141302345375905) (lf 3424599))) (node (node (node (lf 13221666949) (lf 86871619387416) (lf 13221666949) (lf 13221666949)) (lf 55528088969221) (lf 12175328519692063703106) (lf 62129722695761)) (node (node (lf 44533509398537) (lf 16107044899) (lf 44533509398537) (lf 44533509398537)) (lf 8707709976289488437388) (lf 123709085556937) (lf 141304358904001)) (node (node (lf 10330320810210796666888) (lf 15772418144) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12416524441) (lf 123160135155916) (lf 3375413)) (node (lf 105014032031887) (lf 106115691389105) (lf 13134568226422340206660) (lf 3309923))) (node (node (node (lf 13355901063) (lf 86871887822876) (lf 13355901063) (lf 13355901063)) (lf 26940786663461) (lf 14832771277) (lf 9445818464106941382832)) (node (node (lf 10134659219) (lf 11275305000) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 5839151123) (lf 3449251)) (node (node (lf 7969822190145161576584) (lf 139654083887216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4362575917) (lf 123710025195735) (lf 3375425)) (node (lf 53328528793625) (lf 811075) (lf 57731139051561) (lf 3285391))) (node (node (node (lf 84122371432583) (lf 10603487262) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 7449862223) (lf 1777849)) (node (node (lf 86321931657349) (lf 14362894422) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783081) (lf 103367511432038389123694614) (lf 3244315)) (node (lf 981871590655615122) (lf 4362592287) (lf 9371954918371161129118) (lf 3490121)) (node (lf 87046201075363972919820304) (lf 47834058006599) (lf 1941739) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 105562780467216) (lf 872488965) (lf 872488965)) (lf 123708011454609) (lf 12101424440460528091144) (lf 17114734831)) (node (node (lf 95118293082253) (lf 1335363) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 62127843418185) (lf 14093884494345342271550)) (node (node (lf 87421443301511) (lf 131954818023496) (lf 87421443301511) (lf 87421443301511)) (lf 20669825044) (lf 1008925627905540248) (lf 3457321)) (node (lf 1302559) (lf 1144019871287591070) (lf 9445746397716005126304) (lf 3440987))) (node (node (node (lf 1543577607) (lf 105563317338136) (lf 1543577607) (lf 1543577607)) (lf 95119098552453) (lf 1925325) (lf 111225344864161882050265136)) (node (node (lf 114908697043081) (lf 17046683683) (lf 114908697043081) (lf 114908697043081)) (lf 7449485359) (lf 132505178579089) (lf 17248821441)) (node (node (lf 1261025489527685128) (lf 876644) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 8254890043) (lf 69825498701915) (lf 3506485)) (node (lf 122608365592719) (lf 106115288670369) (lf 13134568226422339960868) (lf 3424613))) (node (node (node (lf 13745036271623) (lf 105563585773596) (lf 13745036271623) (lf 13745036271623)) (lf 10920688686960707141640) (lf 13758931085) (lf 974931)) (node (node (lf 1220629) (lf 109964048269376) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 22817685524) (lf 3383707)) (node (lf 10404224882845128286226) (lf 68723839311901) (lf 140202833862871) (lf 3522881)) (node (lf 18143888220177) (lf 5167980613) (lf 16175145161) (lf 3441009))) (node (node (node (lf 110511187370119) (lf 10603749406) (lf 110511187370119) (lf 110511187370119)) (lf 483375) (lf 14966989007) (lf 8523849851)) (node (node (lf 1677910035) (lf 1597540) (lf 1677910035) (lf 1677910035)) (lf 106114751766697) (lf 122609976533143) (lf 3490077)) (node (lf 1286173) (lf 4228341791) (lf 1585320401457250336) (lf 3244363)) (node (lf 123705863954589) (lf 13893181639) (lf 62129722662989) (lf 3441021))))) (node (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (lf 123705863954577) (lf 7896134315035445444742) (lf 68726792429613)) (node (node (lf 92919001325701) (lf 10604019742) (lf 92919001325701) (lf 92919001325701)) (lf 1925293) (lf 13893165199) (lf 68727732019261)) (node (node (lf 47830433718279) (lf 16107044931) (lf 47830433718279) (lf 47830433718279)) (lf 106114751733905) (lf 122060220711062) (lf 3244321)) (node (lf 121506840682651) (lf 96114251527134608856825886) (lf 141302345490653) (lf 3391829))) (node (node (node (lf 4630814725) (lf 123154966773776) (lf 4630814725) (lf 4630814725)) (lf 1351843) (lf 119310502125705) (lf 140203773255855)) (node (node (lf 87420906365063) (lf 15033172003) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 62127843385361) (lf 140754602934462)) (node (node (lf 711652314142883974) (lf 14362173526) (lf 711652314142883974) (lf 711652314142883974)) (lf 170432221659174) (lf 12765696389844703002650) (lf 3244331)) (node (lf 88521357615255) (lf 11806208975238779502624) (lf 57731139264549) (lf 3408225))) (node (node (node (lf 4765048839) (lf 123155503644696) (lf 4765048839) (lf 4765048839)) (lf 2751782919) (lf 1925339) (lf 141303419363537)) (node (node (lf 7674638247921714299016) (lf 109962437656616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819243183) (lf 8855446076609906966728) (lf 3227907)) (node (node (lf 119309428007063) (lf 16107044971) (lf 119309428007063) (lf 119309428007063)) (lf 12685107355) (lf 69825498701855) (lf 3473719)) (node (lf 8191210140627843072142) (lf 9445602264933595480224) (lf 15973810342) (lf 3228009))) (node (node (node (lf 40133852209157) (lf 123155772080156) (lf 40133852209157) (lf 40133852209157)) (lf 101716705222823) (lf 1695823) (lf 8523800663)) (node (node (lf 1946361877) (lf 15772155968) (lf 1946361877) (lf 1946361877)) (lf 62126769446957) (lf 65427317907527) (lf 3277079)) (node (lf 102815008792731) (lf 106115557073053) (lf 122610245099679) (lf 3227975)) (node (lf 53330676293661) (lf 6778626117) (lf 16175145129) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 40136939708425) (lf 1080994218401956012)) (node (node (lf 110511187435657) (lf 139648580960286) (lf 110511187435657) (lf 110511187435657)) (lf 1532067) (lf 8781650092566125265038) (lf 1711436586065690684)) (node (node (lf 2080563207) (lf 17046683715) (lf 2080563207) (lf 2080563207)) (lf 7084346957107568115856) (lf 14564384969) (lf 3309861)) (node (lf 121508719730829) (lf 140200686117039) (lf 141302345490593) (lf 3539285))) (node (node (node (lf 13221568645) (lf 9664692240) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 8560262138234951729288) (lf 62129856946257)) (node (node (lf 927837190414786694) (lf 1925155) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218149) (lf 132506252353743) (lf 17249067233)) (node (node (lf 1253401) (lf 139652339056726) (lf 1253401) (lf 1253401)) (lf 106115288604825) (lf 122060556427418) (lf 3178801)) (node (lf 122606352326799) (lf 1441187619047604256) (lf 59930430971941) (lf 3514795))) (node (node (node (lf 13355786375) (lf 131951596797976) (lf 13355786375) (lf 13355786375)) (lf 11342766215) (lf 7315497029) (lf 9445818464107210014896)) (node (node (lf 1204243) (lf 11275165736) (lf 1204243) (lf 1204243)) (lf 11745419407) (lf 712787) (lf 3326211)) (node (node (lf 7969714099905612644488) (lf 17046683755) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4362575931) (lf 69825364418591) (lf 3440955)) (node (lf 53328528793629) (lf 565315) (lf 1908841) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 131951865233436) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 6375989319) (lf 2105529)) (node (node (lf 237589) (lf 13422362691) (lf 237589) (lf 237589)) (lf 62126769446929) (lf 12618104422856248672278) (lf 3473689)) (node (lf 120407194820755) (lf 4362592315) (lf 140202699579551) (lf 3408201)) (node (lf 53330676293649) (lf 109964384813188) (lf 909419) (lf 3252619)))) (node (node (node (node (lf 1597587) (lf 9663963152) (lf 1597587) (lf 1597587)) (lf 106113677861009) (lf 44535120437257) (lf 69826572574767)) (node (node (lf 7379454317793297612932) (lf 12886237248) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288703013) (lf 62128917192783) (lf 14093884496544902529086)) (node (node (lf 84023517438318590189256710) (lf 13422592072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4093943829) (lf 123709622395033) (lf 3375401)) (node (lf 8117414157133615939724) (lf 864796144299262110) (lf 9445746397716005191888) (lf 3473751))) (node (node (node (lf 13221798021) (lf 10200834072) (lf 13221798021) (lf 13221798021)) (lf 6778363941) (lf 1695949) (lf 62129722695729)) (node (node (lf 97316511015049) (lf 16107462768) (lf 97316511015049) (lf 97316511015049)) (lf 1433647) (lf 114912724066449) (lf 141304358772929)) (node (node (lf 10330320810210796666888) (lf 131956428636256) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 105565532782744) (lf 121510666272924) (lf 3391797)) (node (lf 122606218076303) (lf 106115691323553) (lf 13134568226422340206628) (lf 3342691))) (node (node (node (lf 13356032135) (lf 10469269532) (lf 13356032135) (lf 13356032135)) (lf 22542605918217) (lf 15906513101) (lf 9445818463007429755056)) (node (node (lf 10403094675) (lf 139649252048936) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 5570600981) (lf 3482023)) (node (node (lf 7969822190145161560200) (lf 17046683772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4362575901) (lf 140202833862875) (lf 3408193)) (node (lf 35736342749201) (lf 1614019) (lf 62129453998121) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 10940039198) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034107016) (lf 7449731087) (lf 17248755897)) (node (node (lf 83572884127876) (lf 15033172035) (lf 83572884127876) (lf 83572884127876)) (lf 106114751783057) (lf 122610110881991) (lf 3277083)) (node (lf 981886983952629915) (lf 8523358271) (lf 1843297) (lf 3539273)) (node (lf 88521357631641) (lf 47833655336967) (lf 1958123) (lf 3375485)))) (node (node (node (node (lf 2483101701) (lf 9664225296) (lf 2483101701) (lf 2483101701)) (lf 1335331) (lf 99135754491495030974873608) (lf 16175194319)) (node (node (lf 112710479126669) (lf 13422362659) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 62128917192781) (lf 115457101795695841518534718)) (node (node (lf 118208171548823) (lf 13422788680) (lf 118208171548823) (lf 118208171548823)) (lf 169328817504276) (lf 1794139) (lf 3506473)) (node (lf 52231030448159) (lf 1144019321196232862) (lf 9445746397715736690848) (lf 3211615))) (node (node (node (lf 2617319431) (lf 10201096216) (lf 2617319431) (lf 2617319431)) (lf 92370051022980) (lf 1695939) (lf 13577312605488510795824)) (node (node (lf 114910844559501) (lf 17046986878) (lf 114910844559501) (lf 114910844559501)) (lf 4228243495) (lf 132506252353737) (lf 1157564758318907584)) (node (node (lf 1261025489527668744) (lf 1925220) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4228341787) (lf 53332690001999) (lf 3522869)) (node (lf 7010483411371519295630) (lf 141300197630113) (lf 16040927431) (lf 3457381))) (node (node (node (lf 22541666164743) (lf 10469531676) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929636) (lf 15906611405) (lf 1007715)) (node (node (lf 1677893651) (lf 117660629778496) (lf 1677893651) (lf 1677893651)) (lf 62125695688745) (lf 186922480205844) (lf 3178761)) (node (lf 10404368998033204142098) (lf 8389107757) (lf 123710025162911) (lf 3547567)) (node (lf 35736342732825) (lf 55530505183301) (lf 1908937) (lf 3457393))) (node (node (node (lf 110512261111943) (lf 13087522846) (lf 110512261111943) (lf 110512261111943)) (lf 876591) (lf 16040730831) (lf 8389615707)) (node (node (lf 47830433718291) (lf 876611) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833321) (lf 122060287959238) (lf 3522845)) (node (lf 33537051025429) (lf 8523341883) (lf 193520556818464) (lf 3293515)) (node (lf 88521357598865) (lf 14430052551) (lf 62129722662957) (lf 3473789))))) (node (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (lf 123708011454623) (lf 1646665) (lf 110016382146554406048989228)) (node (node (lf 110511187370117) (lf 10604077086) (lf 110511187370117) (lf 110511187370117)) (lf 1433763) (lf 16040845519) (lf 208915598884972)) (node (node (lf 5838675991) (lf 16107724912) (lf 5838675991) (lf 5838675991)) (lf 132504104607913) (lf 123709622509769) (lf 3293473)) (node (lf 103914386186389) (lf 106115691405471) (lf 123710025212065) (lf 3424597))) (node (node (node (lf 9463472261) (lf 9664495632) (lf 9463472261) (lf 9463472261)) (lf 1368227) (lf 119310502109321) (lf 9372026984762365821102)) (node (node (lf 96217938927759) (lf 15033720928) (lf 96217938927759) (lf 96217938927759)) (lf 11879686285) (lf 62128917192721) (lf 1153061708313116862)) (node (node (lf 963853893275631750) (lf 15772336214) (lf 963853893275631750) (lf 963853893275631750)) (lf 170432221659158) (lf 14967087323) (lf 3260715)) (node (lf 105014166282395) (lf 1441187619047702576) (lf 59930162520133) (lf 3440993))) (node (node (node (lf 9597689991) (lf 10201366552) (lf 9597689991) (lf 9597689991)) (lf 3154436103) (lf 1053962173398220994) (lf 141303419363505)) (node (node (lf 7674638256168252850316) (lf 117659019165736) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702671) (lf 8265082710607389065360) (lf 3252619)) (node (node (lf 119307280490633) (lf 16108052592) (lf 119307280490633) (lf 119307280490633)) (lf 12819325083) (lf 69825364451415) (lf 3506487)) (node (lf 1318945) (lf 9445602264933327044768) (lf 15570878630) (lf 3342697))) (node (node (node (lf 22541666230281) (lf 10469802012) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289447) (lf 5436465223) (lf 1040503)) (node (node (lf 1677893637) (lf 131954281152576) (lf 1677893637) (lf 1677893637)) (lf 35737416572945) (lf 52232641372183) (lf 3375385)) (node (lf 120407194837147) (lf 105565801365676) (lf 140202699612319) (lf 3293511)) (node (lf 35736342700049) (lf 6778560517) (lf 132506789159081) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 83572547584016) (lf 1335431) (lf 1335431)) (lf 106113677893777) (lf 57729796874311) (lf 130307833036972)) (node (node (lf 110512261177481) (lf 11274616867) (lf 110512261177481) (lf 110512261177481)) (lf 1925307) (lf 1712209) (lf 208915598770236)) (node (node (lf 47830836371463) (lf 17047249022) (lf 47830836371463) (lf 47830836371463)) (lf 8855301943827497320616) (lf 119311441666201) (lf 3211559)) (node (lf 6936696433977169445004) (lf 140200686117023) (lf 141302345474257) (lf 3359063))) (node (node (node (lf 11074117765) (lf 139647641436176) (lf 11074117765) (lf 11074117765)) (lf 2751766533) (lf 8560262142083443769480) (lf 62129856946225)) (node (node (lf 927837191354310790) (lf 1335403) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906349229) (lf 123709085573265) (lf 17249067201)) (node (node (lf 18143619768341) (lf 15033204832) (lf 18143619768341) (lf 18143619768341)) (lf 12953526441) (lf 123709890977949) (lf 3211569)) (node (lf 105014032031895) (lf 1441187618913386528) (lf 57731139018789) (lf 3539297))) (node (node (node (lf 13355835527) (lf 10201563160) (lf 13355835527) (lf 13355835527)) (lf 783718705347707014) (lf 7315496973) (lf 8892402629997261095088)) (node (node (lf 1543675923) (lf 15771959336) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 745555) (lf 3350935)) (node (node (lf 7969822190145161576596) (lf 17047576702) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311931) (lf 105785658228184424664121374) (lf 3277117)) (node (lf 18144022437905) (lf 581699) (lf 62129454227529) (lf 3211631))) (node (node (node (lf 79790579942186610048679940) (lf 10469998620) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 8560081976655523119240) (lf 7449731143) (lf 1908953)) (node (node (lf 172037) (lf 13423370312) (lf 172037) (lf 172037)) (lf 91882494582086001678942224) (lf 12618104419007622332438) (lf 3490073)) (node (lf 120409073901723) (lf 69823350956091) (lf 140202699514015) (lf 3424585)) (node (lf 87045020344130017658339344) (lf 112163408068740) (lf 876643) (lf 3449251)))) (node (node (node (node (lf 873787397950718084) (lf 10939924496) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863905425) (lf 57729796874249) (lf 13503521126143666798638)) (node (node (lf 9887797121270329483268) (lf 548899) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094042157) (lf 53331750412305) (lf 14093884496544902398014)) (node (node (lf 87421443301523) (lf 13422649416) (lf 87421443301523) (lf 87421443301523)) (lf 20670021668) (lf 15101272217) (lf 3408169)) (node (lf 8117414155484147122316) (lf 1144019871287689390) (lf 8302034753247350751392) (lf 3490135))) (node (node (node (lf 7231862348606289805445) (lf 10939990040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6778298373) (lf 1679555) (lf 13577312605488510992464)) (node (node (lf 114908697059465) (lf 1015843) (lf 114908697059465) (lf 114908697059465)) (lf 3288719399) (lf 132506252353741) (lf 17248952545)) (node (node (lf 1261025489527685140) (lf 15033401440) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1531963) (lf 1826911) (lf 3424565)) (node (lf 105014031999119) (lf 141300197744817) (lf 13134550210374361710628) (lf 3375461))) (node (node (node (lf 7305658333200028598407) (lf 10940022812) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786663433) (lf 14027432077) (lf 1007735)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 22817685572) (lf 3514795)) (node (lf 1269787) (lf 8389140541) (lf 123710025195679) (lf 3440961)) (node (lf 53328528793617) (lf 1630403) (lf 1621353596925313064) (lf 3375473))) (node (node (node (lf 110510650499207) (lf 92369580261406) (lf 110510650499207) (lf 110510650499207)) (lf 385069) (lf 100949364644900102929432590) (lf 15638143161)) (node (node (lf 85771907383428) (lf 15033983072) (lf 85771907383428) (lf 85771907383428)) (lf 132504104607919) (lf 122610110881943) (lf 3293467)) (node (lf 981886983818403986) (lf 69823350956079) (lf 53332689952801) (lf 3162443)) (node (lf 88521357631633) (lf 12027628456416746422278) (lf 1941613) (lf 3391869)))) (node (node (node (node (lf 4630585349) (lf 13087408144) (lf 4630585349) (lf 4630585349)) (lf 303139) (lf 12101532526851584983048) (lf 16175194287)) (node (node (lf 112710479093893) (lf 13423108168) (lf 112710479093893) (lf 112710479093893)) (lf 7315365933) (lf 53331750395921) (lf 141304358887647)) (node (node (lf 118207768879239) (lf 139651399532616) (lf 118207768879239) (lf 118207768879239)) (lf 169328817504276) (lf 6376087635) (lf 3522857)) (node (lf 52231030431771) (lf 1581121) (lf 9445746396616225063072) (lf 3293535))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (lf 94569074278532) (lf 1794255) (lf 13577312605488242360368)) (node (node (lf 114910844559497) (lf 105564391079976) (lf 114910844559497) (lf 114910844559497)) (lf 7449468967) (lf 123709085524113) (lf 3162371)) (node (node (lf 101715631349911) (lf 16107044964) (lf 101715631349911) (lf 101715631349911)) (lf 8254873627) (lf 69825498701911) (lf 3359031)) (node (lf 8191075032088930599054) (lf 7121298999747529801888) (lf 15637995687) (lf 3506533))) (node (node (node (lf 40133852209159) (lf 13087506460) (lf 40133852209159) (lf 40133852209159)) (lf 10920940888539839889416) (lf 14832738445) (lf 1007699)) (node (node (lf 1677893651) (lf 123158187999296) (lf 1677893651) (lf 1677893651)) (lf 62126769446959) (lf 186922480205844) (lf 3227913)) (node (lf 10404369013426501156891) (lf 8389107741) (lf 140202833862863) (lf 3178821)) (node (lf 53328528777241) (lf 6778593349) (lf 1908905) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 109961766567966) (lf 84122371432581) (lf 84122371432581)) (lf 10994736881380318609442) (lf 14027448463) (lf 8389615675)) (node (node (lf 2080579607) (lf 1925187) (lf 2080579607) (lf 2080579607)) (lf 106114751766673) (lf 122060287959190) (lf 3440927)) (node (lf 10478020867438799962132) (lf 4228243487) (lf 1585320401457250336) (lf 3342667)) (node (lf 106113677910169) (lf 13490512007) (lf 68727060930637) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x255e0e583730751 0x256608581130005 0x256e039807f002d 0x257637587ef0f4d) (w 0x3ac09b895f8afa 0x258e33d869692c3 0x13b24b2c6670706 0x197c26b4967899a)) (q (w 0x1fec3c489698d0e 0x1eec3de86d30daa 0x17e41ef85cf0b76 0xe241c6829092d7) (w 0x196c32f86968713 0x714029848c92db 0xb1416481790ac2 0x21c00b496f8512))) (q (q (w 0x1fe43dc497180f6 0x13c432d84ea92e7 0x13c6075831889d7 0x1e3a4bac56909f9) (w 0x25e63b58977900a 0x1b9c4bdc8050e7d 0x25fe09b832712fb 0x15144b2498181d6)) (q (w 0x26163fc87f69307 0x262634389878f4a 0x90c192498b8afa 0x8e413f898d8702) (w 0x1b0436387090e4a 0x199c00186bf0d8a 0x264616a80ac931f 0x64c22f8527088d)))) (q (q (q (w 0x41c09b445f831e 0x6641a281789327 0x25dc37349958322 0x1b5c3a38326932f) (w 0x155422349998f2e 0x444193499b8abe 0x267e26684da933b 0x200a4d0c11d09fd)) (q (w 0x26963fa89a3900a 0x269e08b811b002d 0x44427749a98132 0x26b626686691357) (w 0x4442a6899909d9 0x26c633389af899a 0x1a1c4d9c9850fb1 0x38c18c49b58c6e))) (q (q (w 0x26e619988be936f 0x26ee49b86bb11d1 0x24dc47482071115 0x26fe1008152937b) (w 0x27061c3838b0521 0x244a4e1c1ff02a5 0x21124e2c5190a2e 0x27164e288410a26)) (q (w 0x1e3c4e3c8050f05 0x1cdc3f786f89393 0x272e3fc87548df3 0x23a24dcc3311371) (w 0x273e4aa89cd8d5e 0x1de24e8c9b90cf1 0x7fc44149d38fe6 0xcb40a989d58432))))) (q (q (q (q (w 0x27661c781bc93af 0x200c4edc8050f45 0x277e4e484dc93bb 0x278636d87e30cc5) (w 0xa424f1c6b50b31 0x1fbc39b49e58726 0x23244eb88de93cf 0x864100887893af)) (q (w 0x1a924ebc15313ae 0x25ec39949e9871e 0x27b62f4867893d7 0x1e124f7c6610b6d) (w 0x27ce3d289f18ff2 0x1366266857b09b2 0x15ec4edc9db0f1d 0x60c37c831c93eb))) (q (q (w 0x27e64ed84e893ef 0x1eaa4fdc6db0e65 0x27fe3ac89fd8f5a 0x582500c9cb0e69) (w 0xc6a19fc523067e 0xff428045238e6a 0x20e4197883a9407 0x1fbc3c34a059372)) (q (w 0x28262ae84fe940f 0x13a4505c65f0d25 0x27660ff89d8941b 0x283e48f85151271) (w 0x15a508c3750d2d 0x20143a94a13849a 0x270c0fa885a942b 0x82c4294a1782a6)))) (q (q (q (w 0x286e4bd87529433 0xc7a50ec1f50379 0x287e1d2875713ce 0xa42510c5e30cf1) (w 0x7d40df4a2385f6 0x289e39f8324944b 0x1bea514ca1b0759 0xc1c32646fb8dae)) (q (w 0x28b63d1857e9457 0x10cc39487a10ef9 0x11d45064a2f84fe 0xe3c1e3447188e2) (w 0x1b3c395447583fe 0x25b4274472b84fe 0x28c63d28580941b 0x21da519c56d1341))) (q (q (w 0x11442174a3583ea 0x1fe439a4451885a 0x1e2c3d6873a946f 0x137451dc31b1473) (w 0x14642888910947b 0x1ef43ef8788947f 0x1602521c4dd1483 0x28544014a4593e6)) (q (w 0x291e50083ae942b 0x1e2a524ca4509c1 0xc1c13a4a4b8f5a 0x83410588de949b) (w 0x8340fa8882949f 0x894113827094a3 0x29562ae850294a7 0x9fa52bc6810d2d)))))) (q (q (q (q (q (w 0x158c2ce47298e52 0x14a42cc4a598402 0x2976126827294b7 0xfec2234a5f8bc2) (w 0x1784218842f08b2 0x149c22c844694c3 0x298e2ce859f0902 0x5a532c1690a59)) (q (w 0x5a533c11f0232 0x46443ac87510fa 0x220243ec11d023e 0x21f445188f3134e) (w 0x9d4156864c90fb 0xc1c1394a698bce 0xfec4884a6b8bce 0x286c1d44a6d8802))) (q (q (w 0x29c64f387fa94df 0xd7c3458a738632 0x1fbc3fd4a7581c6 0x29e6538868a94ef) (w 0x53253dc35f1255 0x208c43e8a7d811a 0x29fe0e381ed03b2 0x2a0649486ab1259)) (q (w 0x1b4c33d87fb0d15 0xc5c3518737125a 0x237411882cb06ae 0xcc433688c7049e) (w 0x24ac49182270666 0x19ec2fc8a809507 0x552540c68b0d1e 0x712542c1c700b2)))) (q (q (q (w 0x26943444a87823a 0x256e0b1895a9513 0x1a2c192897b0fe9 0x2a2e33d83750cce) (w 0x2a3642886ab1099 0xea2547c3750649 0x71c36d8a918ea6 0xb2c16183be9527)) (q (w 0x3cc0788016952b 0xdd45378324952f 0x272c3fb4a998cce 0x2a2a54dc3a91397) (w 0x1fe438b4a9d86ae 0x974550c735153f 0x8c417485d1062e 0x2a9607981549547))) (q (q (w 0x1204553c52b0ae1 0x1e62554c1c5037a 0x2aae3a484f30db2 0xc5a556c6d91001) (w 0x2a6253cc35f14f2 0x20ca557c35503ca 0x274c3e74ab183b2 0x2832559c6170866)) (q (w 0x1b4c36b88090f2e 0x14fc19287430e8e 0x1e4a506c66906ea 0x2ade4048ab58fde) (w 0x2ae63d387ef0edd 0x2af62bf8abb8842 0x2ab63a48aad0d11 0x202455fc7ef0e85))))) (q (q (q (q (w 0x2b0e34b83251583 0x1b12562c06b101d 0xc3928ac78fda 0x1c663f787189593) (w 0xc563cac70ef5 0x26242bc4acb8866 0x20f441a89589313 0x2b364c3868a92b3)) (q (w 0x1fb43bd4acf8b02 0x2564563843295a3 0x212427484ef0a72 0x16d24acc669107a) (w 0x17e45464ac78cba 0x2a36345868f0cf6 0x1994569c53f09d1 0x1e143fc876c95ab))) (q (q (w 0x9d256cc41915af 0x199c19240818102 0x2b7611885b695b7 0xe5a56fc9dd0d2d) (w 0x2b860e281bf068e 0x1b32571c97b0ed5 0x2a7442846cd8d9e 0x1b3e35c86ab1076)) (q (w 0x211c36785cf1099 0x16ca572c84f0482 0x1ee426b8ae78cc2 0x1db43dcc6d10f0a) (w 0xf7c42684190bf2 0xfc457288470d9e 0x2132572c84f0482 0x90457284a10d9e)))) (q (q (q (w 0x27f42bc46cf909e 0x2b964c185451016 0x13a4574c9770fe9 0xd5c332853f151a) (w 0x1ae4355883b10a2 0x2bb633484e895d7 0xf9c576853d12b1 0x1e3c3c384d707ca)) (q (w 0x1fd43fd86db0da6 0x211c41d8357151a 0x1a1a4acc4cd109e 0x14fc33d84e915d2) (w 0x256435788510cca 0x211c575884d0bf2 0x1e5a4acc4cd109e 0x2bae3a38a8d8f5a))) (q (q (w 0x8c412e4aef89d2 0x210a579c5d115e3 0x1b3c42083fd12b2 0xe844b146cf87e2) (w 0x1fd4404857d0d16 0x1b6c36989598f46 0x1994274878f0f26 0x25aa57ac67b099a)) (q (w 0xdd456d4af78462 0x2be61ba8ac295b7 0x213257dc0ed09b5 0x169c3314afd8c96) (w 0x211c33d868709ae 0x1b6c3fa8783109e 0x1e4436887e50f1e 0xfc429f866509d2))))))) (q (q (q (q (q (q (w 0xe0c5614aff899a 0x2c0633d86670a8a 0x1602581c4a10afd 0x9045454987930e) (w 0x174c2db4b0586ae 0xc140564b078462 0xc941b583c7038a 0x13e427a89831066)) (q (w 0x20e4502824b0cf2 0x135c32d8661160e 0x1cfc40187870f76 0x1fd43fd86db0da6) (w 0x1b3c2df80550482 0xf7c582883b0802 0x2bfc42183fd1082 0x13e6428884f108e))) (q (q (w 0x19341618307049d 0x1a1c2fb85f9109a 0x16fc02a84f9044e 0x20ec33d86cf0b82) (w 0x21444278847160a 0x12842fb8afc89f3 0x1fec2c08687091e 0x1e1c36886d30f4a)) (q (w 0x128c5724afd8f0a 0x7e41078833101e 0x2bf427080ed1062 0x2c1441d84f9038e) (w 0x213c423867b07be 0x2bfc42183fd1082 0x1b3c2e085bf10a2 0xd5c0ec8a9089f3)))) (q (q (q (w 0x94439f8a050db6 0x19e4419824f064a 0x13d42b6836b0596 0x90411386a10d46) (w 0x1fd43454a9180aa 0x1334548884295ff 0x1d1c1924b098cb6 0x13a43cb8b0b8dae)) (q (w 0x135a586c36b0cd2 0xf7c50281d915fa 0x210432b86791066 0xff454884f50ada) (w 0xfc41288b0d1086 0x14dc4238b090482 0x1b3c27c86a10d46 0xea2548c5bf0b82))) (q (q (w 0x93a57ec57d13fe 0x89c35182cb1522 0x13e436785c100aa 0x27e42be44f9909e) (w 0x23841ef88da8d9f 0x13c427083571523 0x1cfc36d87330f06 0x2c2632d80eb064a)) (q (w 0x21e2587c9f30af9 0xc8c27880ff06ae 0x1b6c36b873f0e76 0x2c2426d87830f16) (w 0x13d42b68679065e 0xdac2df824107fa 0x15411382cb049e 0xe3c4404b0981d6))))) (q (q (q (q (w 0x19a41ab80ff11ba 0xdac19284f10646 0x1cec3c186db0e7e 0x9d2588c78b0dae) (w 0xcbc17d8679084a 0xd5c11488dd0712 0x1b6c39984f10636 0x133449383250e7e)) (q (w 0x101458884db0cb6 0x3ac1b5848107ae 0x89c165824f1612 0x2c262df80550482) (w 0x1a8a576c4cd15d9 0x2c2627c85c11612 0xea2589ca9b0d15 0x2c5e18c8b159402))) (q (q (w 0x3ac26d865b0649 0x1e1c3fa86db0e7e 0x160258cc7fb0da6 0x2c243504b1b8942) (w 0x2b342be4b098b82 0x194c154864a963b 0x2c7e4ed857c8553 0x13d633c84f50d41)) (q (w 0x183a590c6691339 0x93a154c64b0552 0x2c961618b2384ca 0xebc593c9cb0d11) (w 0x89c5914b2986ae 0x7ac1ab8a989647 0x93c19788dd1657 0xca2596c241044e)))) (q (q (q (w 0x41c2758b2f95d6 0x2cce3d687729663 0x9842108b358e3a 0x98617485d50942) (w 0x1bc259bc62f0d11 0x200409e86f18db2 0xf1c1b289c09673 0xf0a59dc1f90792)) (q (w 0xbec14889c106c6 0x2cfe0fc8b3b167b 0x135a59ec1f91679 0x123c2c04b4187be) (w 0x2d1650387fa9687 0x2d263438b4789c2 0x1e2c345865f09b5 0x1cec36986d70ff6))) (q (q (w 0xd5c2788b4b8e6e 0xff448b4b4d91d6 0x8e413f83df124a 0x1b0436387090e4a) (w 0x40c00186bf0d8a 0x9458c83290702 0xc6c1ae8351043e 0x196c26684d10632)) (q (w 0x1e1c27084db079a 0x1b6c369873f0e6e 0x2d3e07587f50ff6 0x218c44081f90785) (w 0x246a596cb2d11ba 0x2cb41fe88db1456 0x1b6c39f832506d6 0x16c42fc831b0e66)))))) (q (q (q (q (q (w 0x17042df805507be 0x2c0433385f70496 0x136c26684e10482 0xcbc59f4b2d81d6) (w 0x2384442893d10ce 0x1b1c362800296a3 0x198c39283d116a7 0x87c2d4823704fe)) (q (w 0xc6c1c080fb0206 0x1f8c39d83250652 0x1e2c36d86d70e7e 0x2c045a88b2d0f06) (w 0x3ac12582270cce 0xd441ae834b1656 0x1a1c2f5868b06be 0x19ec1208251169e))) (q (q (w 0x17e451589529657 0xd2c2784a2b8bee 0x1b4c1b587370782 0x289a58cc7fb1632) (w 0x1e0c1b58b2d8db6 0x197c1a584db0782 0x2c64343868f0cae 0x28ae4a18a2b01d6)) (q (w 0x1bac1fe89931259 0x1e9c1ef86d3123e 0x7a425385811492 0xc14183882f12a6) (w 0x1704120832f1456 0x16fc595894301d6 0x28ae0758b2b169a 0xc6258cc2311285)))) (q (q (q (w 0xf7c4a14b2b9696 0x24b41fe8b4d923e 0x1e2c27084db099a 0x2c6418d873b0dae) (w 0x2c6418d4b5181d6 0x138456b841a9633 0x28ac5a888d496ab 0x93a5a8c4f91612)) (q (w 0x154113864d0586 0x2d662fc892296af 0x1a1c2fc8ad51245 0x1b6c369878f0ff6) (w 0x19ec26d87830f0e 0x2d76118892296b7 0x1fec36987370636 0x2d6c2668b590d0e))) (q (q (w 0x27245694b598cf6 0x2b4e266866509b6 0x17dc5ab8b591251 0x1cdc36987fb0d0e) (w 0x16fc1fe8b5d0636 0x19ec1f88ad30b82 0x97c54f878496af 0x2a7e1ef85d309c2)) (q (w 0x90448d806d127e 0x71c59c4b5981d6 0xcd42fb83c50d0e 0x2ce616582c30c9a) (w 0x2d6e1e282cb049d 0x236c430830b041e 0x89c033806d1042 0x238454f88da96bf))))) (q (q (q (q (w 0x89c59c824e953f 0xb2c16183c096c3 0x2a7c5b0824f16c7 0x154120822716be) (w 0xd5c1a585c10b7e 0x2d5c33d8b2b06be 0x2c2451580eb16a2 0x2d6c46d4a9f89f2)) (q (w 0x97c0e382d90baa 0x904113813d04b6 0xb2c16183c496b7 0x2084107824f16bf) (w 0x19c03688db10c2 0x1b44374871716b6 0x89c54f8b590a46 0xd7c1ab834b00aa))) (q (q (w 0x3ac5a88b571656 0x2a7e27c8b091456 0x24fa4afc95f0279 0x1b4c3d385810942) (w 0x1b459c813d0dd6 0x93c5b18b5f038e 0x2a7c118891511c2 0x2cac1a5835716ae)) (q (w 0x17042df8055044e 0x13e40758b091456 0x192a54fcb510cf6 0x16b44688419091e) (w 0x1fec34385f70bf2 0x1e1c36886d30eda 0x232c1ef84e10f0a 0x20640f485809673)))) (q (q (q (w 0x1934325830b091e 0x1a1c1ab85f7117e 0x1b4c3d287fb0d16 0x23443c287870da2) (w 0x3ac1ef896b09c2 0xff44628b391196 0x19ec5698a9f118e 0x16fc1f880eb16a2)) (q (w 0x13e45848a2b0b82 0x194c22a860e9457 0x174c20f460f8c9a 0x2c262478652953f) (w 0x2ce648a85f91235 0x2d4607c853709fd 0x2caa54fc06d153d 0x1f525abc0eb06ae))) (q (q (w 0x17dc3274b598e56 0x1fd42c08687091e 0x11343434b5b8f46 0x2d7e16c83ac889b) (w 0x13825adc75316b6 0x1b6438f4b6181b6 0x1d2636c87488e3f 0x199c1ba8b2d16b5)) (q (w 0x7ac2e085bf0482 0x15d4348839f0d7a 0x2d6e51584f90cf6 0x2d8e48d8b0711a1) (w 0x10825b2c36b0d29 0xc6a5b3c4a10baa 0x1b6439e4b6981d6 0xf441e986628db3)))))))) (q (q (q (q (q (q (q (w 0x942508b5496d7 0x7411b893f122a 0x1b1c3628b6b0006 0x17ac10f827f0e4a) (w 0x2da41c0810301f6 0x1cec19283290d0e 0x1b5c39f87e30ff6 0x1e1c3c586db0da6)) (q (w 0xd441ae86670f06 0x1b1e075867b1656 0x1f8e1f383e11229 0x1a1c1278251169d) (w 0x246c0fc85f9152a 0x89c48a886110fe 0x2cac1a580550482 0xefa5aac0eb0cf6))) (q (q (w 0x7a41b58827060a 0x1ba43a0813d064a 0xe042a18ac296d7 0x1c843bb827f0866) (w 0x4c42c047778cce 0x1d043d28b6b0652 0x1c2411c85230da2 0x93c12887770d82)) (q (w 0x24fc0fc84a1152a 0x22a449d8867110a 0x1f8c5aa83df07b6 0x138426d83cd099e) (w 0x89c1f886b90d8e 0x2c0453a866700aa 0xd441ae834b0482 0x1b1e075867b1656)))) (q (q (q (w 0x3ec11b8ac904fd 0xca45b483810206 0x1b5c39f873b064a 0x13843c1878b0db6) (w 0x224c46b88e31522 0xd741a886c711c2 0x90407586671656 0x28ac27c866d07fa)) (q (w 0x3ac59546c796b6 0x2b2635588ea8eef 0x12841ef8ad909c1 0x247c4a989430b9e) (w 0x2d56250841895b3 0x1b543b888db0b9e 0x2a4447384e10f12 0x1b5656c86af11c2))) (q (q (w 0x1b5636a86b91591 0xfc40758b570d8e 0x1b1e51583fd09f2 0x136a392c72504fd) (w 0x1a1a564c687168a 0x1e0c3fa84db0cbe 0x2dae32e85b296b7 0x4f25b6c5d3127d)) (q (w 0x1dec2194b6f838e 0x1a1c4c2876c96e3 0x12842fc83df0832 0x21b44308b738b9e) (w 0x272c3474b7590ce 0x135c32f868a96ef 0x2de636887850fee 0x1ea43eec7df0fb9))))) (q (q (q (q (w 0x2df62c0864116f7 0x10625bfc2cb0d51 0xf7c2e785811572 0x3ac5244ab98942) (w 0x10625c0c94107be 0x25425c1c3df0b9e 0x2e1e4aa8b858d56 0x25045c38ab91239)) (q (w 0x25425c4c9cf03d6 0x7ac55c8b811612 0xcbc13288e91282 0x13d435182cb049e) (w 0x255402a822707e2 0x2c261f88b89123a 0x1e14192865b09b9 0x1db436d86d10e7e))) (q (q (w 0x12845c14b818ed6 0x17042df8b089713 0x1fe43744b0987fa 0x1db25c6c7351717) (w 0xba45794b8f92e6 0x2e4e4b987169723 0x199c07f83831301 0x19d633a84fe972b)) (q (w 0x1bb43b8c7df0ee1 0x12842538820972f 0x2e6e04c81989733 0x2e76368878509c1) (w 0x2e7e03680691031 0x3ac192897d0279 0x2e8e4f886e89743 0xdd43338241144d)))) (q (q (q (w 0x1b0435f8002944f 0x24741ef89408d7f 0x14dc33a82748d83 0x3e4114896d11a6) (w 0x2da426e805900da 0x1b040758ba11302 0x2a3c3a186d31012 0x199c0f5891d0482)) (q (w 0x1e0c1d682d906ea 0x289c36d87330ea6 0xdd40f583fd0b7e 0x2d0c32946759612) (w 0x1d4c3d183ad05b2 0x19d4596837503d6 0x16fc120866706ea 0x19d658489510b82))) (q (q (w 0x4f4369cb8b0a45 0x25040758a278462 0xcbc1274b2d80da 0xc2c3078b3b0502) (w 0x7a4437888b105a 0x252c11381df03a6 0x80c2634b438d72 0x183c15786090792)) (q (w 0xcbc183864d0ca6 0x2cb45ca88d31116 0x252c48e85751686 0x17042df80550d72) (w 0x23a4584840107fa 0x1db2263c9510cea 0x3ac1ef8b83173a 0x131c25083f11282)))))) (q (q (q (q (q (w 0x2502263c3fd123a 0x1b1c26346758462 0x1e1426d44c789f2 0x2a5412746c78da2) (w 0x2a564bb87328da3 0x41c5b48b0989de 0x1c6a596c4cd0cd2 0x2e2e3768b438fbe)) (q (w 0x1cec36b878b09b5 0x264c4cb84ee9743 0x2e962668669020e 0x41c5d3cb2f09dd) (w 0x24ac5d4c4cd0cd2 0x131c27c824107e2 0x2bd629f8af49757 0x1b425d6c6d916d1))) (q (q (w 0x22045a781f904a2 0x19ec58085f90d0e 0x29ec496892910c6 0x2cac35786b90696) (w 0x248c0758b5711ba 0x19b402a8241044e 0x1b4612083f11752 0x29ee26d8ba3026d)) (q (w 0x2da25a7cba309b5 0x2c044404baf843e 0x2a0654089229763 0x1b4427c4bb38fee) (w 0x131e5d58a2b098e 0x1baa27cc203077d 0x1bae3ab86d18fde 0x28ae29f8b1f15a9)))) (q (q (q (w 0x2b5258fc2271649 0x24a44a98b25899a 0x2ed625089289757 0x1ffa598c6691661) (w 0x39c09e46d78dae 0x8c42e9825e976f 0x1b6c39f83289773 0xdac07c8aa88db7)) (q (w 0x64a5ddc3250652 0x1d541d44bbd82c6 0x10045da8a6c977f 0x2ed64fa84ea94db) (w 0x2ed25e0cb970275 0x2cd45dc4bc38a82 0x3625e2c06d153e 0xe443544bc782c6))) (q (q (w 0xc625e5c2911793 0x2742624bcd8e76 0x2f3e10480c10192 0x25425e8c9ff0b01) (w 0x36c5424bd38d72 0x1c74291857f1772 0x1fbc3d687f90f4e 0x10643b787730eda)) (q (w 0x135a291c5d307be 0x30a5eac7f90f0a 0x18bc2dd4bd780fe 0x1c743df869315e6) (w 0x1dcc3f787ad1012 0x199c2508b830ede 0x236c54888e70ba6 0x199c57c471d8462))))) (q (q (q (q (w 0x131238ec71d15f3 0x209c06480c108ae 0x24fc130805900d6 0x115e2ba891511c2) (w 0x1c6c3ef874515b5 0x1edc5b1471b9722 0x1cfc57c88050cba 0x222456d83df0a8a)) (q (w 0x21b25b1c71b1236 0x2d8c0fa8a9906aa 0x28a25ecc1c70e36 0x24fc1ba8adb05d2) (w 0x1c52514c1c717b2 0x24a25ecc73f100a 0x26a40614bdb941a 0x28324d4cae10116))) (q (q (w 0x208a5eec3f10482 0x7b444088631352 0x26a61cf81d903ca 0xbb4411808b0191) (w 0x26a64d483ad05b2 0xbb443182091045 0x71c54c83ad06aa 0x1cfc40287531352)) (q (w 0x89c5ee837515b6 0x101424284790902 0x2f6c348805507ae 0x26c24d4c24107e2) (w 0xdcc44649b18706 0x24b433483251776 0x3e4570888c9777 0x1eb43cb84ef135a)))) (q (q (q (w 0x19a41f88bbb0e8e 0x5324d6c92d099a 0x256e08e81bd12b6 0x7640f6888b105a) (w 0x15fc23586169777 0x256c44585450d36 0x9fc39187f30f9e 0xb9c170834d105a)) (q (w 0x2a5c5dd83ad1532 0x22dc02a83d7044e 0x24ac1ba86671292 0x1e8c3a983f1141a) (w 0x1fbc404873f100a 0x1d0e1208adb0e86 0x2bea4adc669174d 0x222a506c4cd148a))) (q (q (w 0x256c07c81111552 0x93c16682cb0d46 0x1541f882270482 0x1e0c26b4ba79256) (w 0x2554592878f100a 0x10141ef84810d42 0xccc33c8519123a 0x1541eb83f1174e)) (q (w 0x131c2ba85c10b7e 0x2e9e49584cd1282 0x2b6c437820b11d1 0x1eb43c1874715f6) (w 0x2c943c78797100a 0xccc33c4bbb899a 0xb2c202824f0a32 0x255435086a30902))))))) (q (q (q (q (q (q (w 0x9044958ba71776 0x1541eb83f1044e 0x2e9e26385c10b7e 0x1a8c4a8871b12a9) (w 0x23a414082cb0c1e 0xcc458f824f11a6 0x2e9c28886790666 0x16fc02a82270482)) (q (w 0x25044a584c70b82 0x1064059882c974f 0x71c10483ad1772 0x1d0c3a987150ed6) (w 0x2abc39f886f100a 0x90438d837515b6 0xb3415a83df07e2 0x154113824f0596))) (q (q (w 0x2ce48e88d30ba6 0x151427f811d1115 0x2f4c474471b8a6e 0x19d429180b30942) (w 0x25041f8824104a2 0x2ce48e866b0cda 0xbc43782090195 0x9d455782ad047e)) (q (w 0xc24327808b11d2 0x128c4a8882d0d72 0x89c120848f0942 0x148e0e38154855b) (w 0x1e8c20d8a850afd 0x21bc4028a970ed6 0x90456d8aaf0e7e 0x1541eb83f1044e)))) (q (q (q (w 0x1fbc3d385788c9f 0x1ae44a88b830ede 0x234c156864f11d2 0x19ac33683f10166) (w 0x1c6c4a0891d07be 0x19642db40b38cd6 0x1efc1d48325062a 0x1eb45c087570e8e)) (q (w 0x1dcc1b981d90fde 0x12845c1888b0ede 0x273c5c38a330b9e 0x24741ef80b312aa) (w 0x16fc1f8824107fa 0x19ac4a084c70b82 0xdac58540b3974e 0x120420c86a90ee6))) (q (q (w 0x10141ef85cf0942 0x19a41eb83f1123a 0x2a5c0aa42ad9256 0x234c43781c70122) (w 0x1e8c5c88afb0afe 0x1e3c40287150f06 0xfc4113824115da 0x193e266805507ae)) (q (w 0x1e0c54b8afb10dd 0x1cfc048880502a2 0xdac1658325049e 0x1541eb82270482) (w 0x2340fe81528e37 0x14dc32784a7105a 0x222c156871b0d52 0x2e144ad80f90222))))) (q (q (q (q (w 0x1541f88241139a 0xab649584cd0cd2 0x2a5c0a780f90651 0x1e0c3a38afb10de) (w 0x1e3c3cb88050f5a 0xab44aa8b251776 0x2cc4958669099a 0x25045d3866d0cd6)) (q (w 0xf5c1f882270482 0x2ce26385c100aa 0x254a156c0db029d 0x53a327c8eb0d72) (w 0x2caa38dca9703ea 0x21c23a1c35f01da 0x53a3b9c88d0e36 0x2b4c51580db038e))) (q (q (w 0x3e408887430ee6 0xfc4113824112b6 0x19b4266805507ae 0x1c545dc47738cd6) (w 0x1cfc4638911100a 0x1641948085010e 0x1c6c0aa80f910fa 0x218c4408a9703ea)) (q (w 0x248c33387431602 0x89c1208773125a 0x2cc263805507ae 0x6fa3b9c66b0cda) (w 0x22c1274a8581aa 0xdac0de82cd015a 0x3543fc88070d2e 0x1b5400b87f70cce)))) (q (q (q (w 0xd7c07680290d16 0x7fc4e18b75029e 0x1c6c1f8839f0d72 0xf5c02a866d0cd6) (w 0x2d1c3454aaf844e 0x2a4442d835f01da 0x2c2e3a1887095a7 0x9045578ad315f2)) (q (w 0x154336866b0e36 0x2c2a557c22707ae 0x1c6c29b8aaf0cf6 0xf5c113811d09fe) (w 0x1c6e335866d00aa 0x254a557c3730649 0x2abc47586b91712 0x1e143fc87410eda))) (q (q (w 0x223448f83df09ae 0x195c32f867b1286 0x20bc04588d495a7 0x82c0eb823102aa) (w 0x254c5ba8ab912d6 0x1b5435c80db01da 0x250c446891f11d6 0x2c0257cc66b0cda)) (q (w 0x2dcc4444b0b8482 0x221443f88790d72 0xfc45698af91616 0x7645df4af98482) (w 0x1fdc44687f906e6 0x2be41ab868b1516 0xff4200871b15a6 0x131c1f882410ee6)))))) (q (q (q (q (q (w 0x76458e471b8166 0x2c5418b477386ae 0x2be654884d695a7 0x1fd4585c5f90d0d) (w 0x185c1118b5896e7 0xd4423582c10cc6 0x258c2f5829f0c5a 0x1a1c34585790d26)) (q (w 0x1fd43d188090fd2 0x1e5c40287ef0f5a 0x1334592878f0f26 0x11ae29f867b0cca) (w 0x1e4e300835d0d11 0x36c07c80590295 0x1dbc4cf84eb16ce 0x20143f787850f1e))) (q (q (w 0x1e943d187a70ff2 0x27e23cbc4a10af2 0x7643b9857d0cae 0x195c27447738a82) (w 0x17e43ff878f0d0e 0x1e8c47087ad100a 0x27e6266857d0f56 0x23445f879711b5)) (q (w 0x19b433581550116 0x73440d885b152e 0x239c4fc81c703ae 0x89c26685410ee6) (w 0x131c02a83d707e2 0x2cc38d86af0d56 0x135c32d8aae8ee7 0x2a043fd87ef0f0e)))) (q (q (q (w 0x208c046843107b2 0x12842538a3f1222 0x1d043d28581091e 0xd5c0ec8bb30ff2) (w 0x9043b9892911ba 0x1abc35584c70b7e 0x1e723b9c0b30e36 0x133c2a8843313a6)) (q (w 0x1fbc1ec878709ae 0x2a0404687fb0862 0x129c51f89111046 0x123c234849d0942) (w 0x2494478857d0b02 0x93c16680c08f2f 0x2640aa8333163e 0x28fc4888a7f011a))) (q (q (w 0x79443181c7044e 0x2f5a4e9c1ed1046 0x2e0c4914a7f8132 0x2a5c4e984a11503) (w 0x1e943cb81e510c6 0xd5c5d987f90eda 0xfc4113892911ba 0xd9a3cbc05507ae)) (q (w 0x64415289d3868a 0x2d9e063819916b3 0x2e4591866b02a9 0xa2412740b98586) (w 0x2bdc43b4b23844e 0xd9c0c98163110a 0x2e4064808b1646 0x29fc00b8b670136))))) (q (q (q (q (w 0x2e63578227152e 0x164045826110b1 0xb0c1538bca84c3 0x98613080c90186) (w 0x89c12080b910a6 0x5a153c1e5038e 0x2c8e0a58163010a 0xccc4ad80f9037e)) (q (w 0xfc412082cb049e 0x89c1eb8055152e 0x71407c895a96cf 0x204c4088b6716eb) (w 0x11e42428533054e 0x110421a843f0902 0xfc41208407080a 0x13342ba805507ae))) (q (q (w 0x1a4435586af0f2e 0xa9e0f681e5038e 0x1aa416580ad16cd 0xb340564b6780aa) (w 0x2e2604881549703 0x25c25d3c5190666 0x3e422f814d02c6 0xa04144895b06ce)) (q (w 0x14645b38ba7049e 0x20444108a9707f6 0x89c12088291026 0x170402a83d707e2) (w 0x7b40f281c7098e 0x214c54b819288bf 0x1aa42b385270a56 0xd9c06484b5088e)))) (q (q (q (w 0xa2c16182cd0596 0x23411382810512 0x25c65d3824e86cf 0x1541eb8227152e) (w 0x25c611389709767 0x1fec34785f910cd 0x36c26d87870fde 0xfec1b38bb312e2)) (q (w 0x131c2e0805507ae 0x58c0df49718166 0x121453f8017134e 0x21844d3c48108f2) (w 0x117c4b8840510fe 0x1541eb8227054e 0x1dcc3cb84cd0b82 0x1c6c34886ab0d5e))) (q (q (w 0x2cc1ab85bf098e 0x269a153c1e5038e 0xd9c5d9445f87ae 0x20ac22f8405134f) (w 0x7b4153886d1112 0xf5c11381c703ca 0x1aac26385c100aa 0xa9e3b9871b0d5e)) (q (w 0x25c41b38bb310d9 0x131c2e0805507ae 0x1eb45e6436787f6 0x25c657d80ed0f16) (w 0x22121b3c4cd06ce 0x1fec3478bbb8bf2 0x214c57d87870fde 0xd9c0fe82091112))))))))) (q (q (q (q (q (q (q (q (w 0xd9e26680b3098e 0x21fc42984a11419 0x1e1e0fe82091112 0xd5c5dfc4cd12e1) (w 0x21b422f88889797 0x117c05c887e97a7 0x11e402a83d7044e 0x98443040b9890a)) (q (w 0x2f2c5e980b910a6 0x11e424285330f0e 0x110421a843f0902 0x89c1208367080a) (w 0x170402a83d707e2 0x1abc3b987970aea 0x131c38d86910d56 0xa9c05983570b7e))) (q (q (w 0x209c17683aa8173 0x1eb43ac86a906d6 0x128455c85810f56 0x1eb43ac83ae84c3) (w 0x129c1d5c5810f56 0xfc4130882105da 0x98605983570b82 0x1e1426b83df127d)) (q (w 0x128c2c087a50ff2 0x1204130882b1236 0x98602a83d7080a 0x234422fc2e7075d) (w 0x2a5c0fa8759174e 0x28343d5886d0f5a 0x14dc5bf47878b02 0x21b427481f51766)))) (q (q (q (w 0x1e3c3458afb0cae 0x1fe440287ff0f0a 0x1eac3d287a30f5a 0xc925e5c4cd07e2) (w 0x195c5e9c6a906d6 0xd5c3a387ff0d16 0xc089895a97af 0x135c26d802301c2)) (q (w 0x1b145eb87ad0f16 0x14e4219877b0fda 0x125c5e5857d0a6e 0x24144158787093e) (w 0x9044a288891166 0x1541eb83f1044e 0x2d9a362c357099a 0x129c409881103ea))) (q (q (w 0x2bec2be85810a6e 0x1dee266878b0f56 0x195c367853717a5 0x1eb43a387ff0d16) (w 0x9841fd86c50ef6 0x9041ab82a70172 0x1e5c26685c107e2 0x1a4435586af0ee6)) (q (w 0x16fc26380b30e36 0x1e145d38af88173 0x216c3fc8a9703ea 0x13342c08a0d0f4a) (w 0x2ecc1af885a84c3 0x206c46d81fd06ce 0x93c13084a70942 0x1541eb82270596))))) (q (q (q (q (w 0x239c43c80b3098e 0x216a130c5c10d52 0xf5c1b3835f134e 0x2cc26385c100aa) (w 0xb2c5ba42a787f6 0x78c42d8bb306cf 0xfec153881b1702 0x131c02a83f10482)) (q (w 0x9840e38879099a 0xd9e12083668d8b 0x13ba367c79109dd 0x19a4195877b95d6) (w 0x1e1e54b8b228f0b 0x5dc06a866b029d 0x1e1407c81bf0f0e 0x1aa41b5824f0666))) (q (q (w 0x101421f848506ce 0x2f2413081c70d8a 0xf5c1f882270482 0x1e5c26685c100aa) (w 0x16fc26380b30d22 0x1abc05c877310f2 0x2bb2130c71b0d56 0x1e8c1b3c8050f1e)) (q (w 0xa9c40d84a70af2 0x12044fc8405038e 0x2e447382610a6e 0xf5c1f887730f2e) (w 0x2cc26385bf00aa 0x1c6c35786ab0d22 0x9861ab8aa28173 0x89c1998b7f049d)))) (q (q (q (w 0x1cfc5498154854f 0x299c191824f010a 0x13fc1b582cb01f2 0x2cac06d82a70d52) (w 0xd5c28882270482 0x1a3c5dd8888854f 0x1eb43a387ff155e 0x2c742be86570f56)) (q (w 0x19b41ab814f038e 0x1aac1208b2b01b6 0x13ec2b6853706ae 0x144402a83d7054e) (w 0x36c04285228d8b 0x238436a8a671572 0xb2c127833309fe 0xa9c47388db0d52))) (q (q (w 0x1abc3558691044e 0x2e0c47042a78a22 0x15e43d387ef0ede 0x14dc47388db0942) (w 0x2e41fe82a70d8a 0xfc438d86ab0d5e 0x131c2e0805507ae 0x1ffc58540b98166)) (q (w 0x28940fa8786854f 0x24a44b589228a47 0x26a412746c5947e 0x2ae236ac055044e) (w 0x250c4a989ad038e 0xfc412086d5123e 0x101424284810aea 0x237236ac05507ae)))))) (q (q (q (q (q (w 0xfc436a88eb08d6 0x28fc5368a808dab 0x1db43c88bab164a 0x19ec34587f70ff2) (w 0x3b456c471b87e2 0xd8c38dc71b10e2 0x1c6a3b9c34b07e2 0xa441b2871b87e2)) (q (w 0x1dce220834b0ee6 0xf0c1a38b3d0739 0x2a5c10581930792 0x21c42358862873b) (w 0x1dcc1ce871b06be 0x14cc35082a90daa 0x10d421f848108f2 0x144428c84050882))) (q (q (w 0x89c12783330cf2 0x16fc02a83d707e2 0x2cc26385750b82 0x2d74463439d8172) (w 0xfc423586c50dab 0x2bdc46a46c58a22 0x1b1448f894312a6 0x101423c86530a32)) (q (w 0xf5c362c5110a32 0x236c57b88e68e37 0x14dc543477391c2 0x28a422b871d16c6) (w 0x274222bc67b0ee6 0xff42008457153a 0xcc4307846b1506 0xfc4120871b0cf2)))) (q (q (q (w 0x15416586a3059a 0xa0414582c30496 0x170426380b9073a 0x254a166c0b30b7e) (w 0x23ac307894304c2 0x235436286790662 0xb2c12586a3059a 0xe74140828b0586)) (q (w 0x90426380b30172 0x17042df805507ae 0x2a8c30789528167 0x25544a183570502) (w 0x2c7c12788d511d6 0x145c33c83330662 0x89c1208939129e 0x1a8424084048173))) (q (q (w 0xf5c33c84f50a32 0xb34199824e859b 0x89c05c86a30596 0xb2c35140b980aa) (w 0xb3602a8227049e 0xe764238ba91245 0x115e41d8ba911b9 0x131e4278b311255)) (q (w 0x2ca2362c4cd1619 0x17e417684dd0cbe 0x210c49488231622 0x115c1ce84c70d8a) (w 0x115e4f58318873b 0x131e1d68a1b0645 0x31406c80db0739 0xfac22d81c7002e))))) (q (q (q (q (w 0x2984218859f07b2 0xd1c307899b0966 0xe540578283051e 0x144c2aa85630252) (w 0x1a8c1f882270482 0x1a8424084050a6e 0xb34125832f04d2 0xf5c2e085bf163e)) (q (w 0x2cc449040af80aa 0x14dc05788450253 0x2cc1f882410d42 0x25f409b40af8b82) (w 0x3fc0e880eb0646 0x15b42ad888311be 0x1a8c1b582410d42 0x21142ad86a0873b))) (q (q (w 0xb3419780af073a 0x2712057c0b30b82 0x101420385130252 0x13d435085370902) (w 0xfc412080af0cf2 0x17042df805507ae 0x2ea449640af8166 0xb361f883fd0253)) (q (w 0x24b407c8a091119 0x196c2668329155e 0x1eb43a0878b09ba 0x13c439a873b0ff2) (w 0x235419788eb06ae 0x250c1ef80eb178a 0x247c1f8867912aa 0x142409442cd859a)))) (q (q (q (w 0x214449c83f1059a 0x2cc05c80af0482 0x13c2057c5bf0b82 0xca439f88050e66) (w 0xff44968669020e 0x1aec47583570482 0x2bc059893912aa 0x1a2432f84dc8173)) (q (w 0x1eb43fd878b0253 0xf7c39b873b0fde 0x250c2fc80eb09e2 0x1adc4a980b9123e) (w 0x255435d88eb06ae 0x2e605780b31272 0x1cdc3f787fb0d1d 0x256a1cec357059b))) (q (q (w 0x3e4533892d099a 0x8340aa814f010a 0xc6406d80ed10e2 0x9842fc88d5073a) (w 0x214428b866d1286 0x89c12083570172 0x1aec47583d707e2 0x24e435b895312aa)) (q (w 0x135a05cc0af0166 0xf7c347845b968a 0x904130892e89eb 0x237c3558935126e) (w 0x2e435680b30d5e 0x1d0c43245bf815e 0x3e408888830a46 0x1334113824112b6))))))) (q (q (q (q (q (q (w 0x1b162fb82b28a47 0x1eec55786590b65 0x1fec3fc87ef0e82 0x20143db471b8fee) (w 0xc942d9873f0e3b 0x1c6c34486570cba 0x220c2e783df06e6 0x17e41fe8a331226)) (q (w 0x71c1d4471b86ae 0x1e160fa8ba68ee7 0xc623c3c7f50d1d 0x3e40a880db059a) (w 0x1e1c402873f0652 0x148a166c2410122 0xb342028481090a 0x90438d89210cd2))) (q (q (w 0x232402a83d707e2 0x17e4335866d0b7e 0xd5c3558935125e 0x1ab449b86af11be) (w 0xb3605980af0172 0x41c354856d1241 0xc94194888306d6 0x1fec3448657155e)) (q (w 0x1cdc3fc87ef0e82 0xb3442284f10e6a 0x237c49785f906ae 0x1ab43578935126e) (w 0x90405780b90d56 0x1a5a057c0b30b82 0xc6a05cc54d06f2 0xb36400875d0e7a)))) (q (q (q (w 0x267c242cb450d15 0x1932291c35f01da 0x146a22ac65308aa 0xe222dfc40107f6) (w 0x1c6e1e183c905fe 0xc4238ec71d1005 0xf1c1e182c9054a 0x1cde56b84228e6b)) (q (w 0x13f239eca770f75 0x154c27e473f8ab2 0x259c4e484da8f0f 0x1b403388208f1f) (w 0x1e9e3c184da8f2f 0x1eae1b183650521 0x136a3fbc5630d49 0x2d3c09a4485890a))) (q (q (w 0x269e54884dc9337 0x3944d4c67b0909 0x27e610983c8935b 0x107a514c4830c4d) (w 0x142433c4a61971e 0x25e64bc841e94cf 0x18fa3edc7ef0fb5 0x12c0a947d78fae)) (q (w 0x29de2a6896494db 0x3b4540c35f0639 0x2a1e5a2868c9507 0x1fbc3dd4a9389be) (w 0x290652085b28f77 0x200a4fdc9fb1005 0xc044e04803938e 0x16724e3c3c30792))))) (q (q (q (q (w 0x15642ce4a978aba 0x14bc2cc4aa3895a 0x21c5524aaf8aa6 0x2bae2fc868895b3) (w 0x222a57cc4150b75 0x2c3649589550a9a 0x1ef2541c7391505 0x1f7e54187bd8fbe)) (q (w 0xa60a98029029d 0x1adc588c5d90cf1 0x1dbe3ed876e9647 0x27023edc2c3078d) (w 0x2ca61e183c905fe 0x904598c3f10b8d 0x1eb439d831c967b 0xf7c07684d70f16))) (q (q (w 0x5941a44b4f8462 0x2d8e55b896696bb 0x2d9e1658051049d 0x4442a68b6314ed) (w 0x1342e34a778cd2 0x1a1c4d9864096c7 0x2dd640386949367 0xa5bfc4a50845)) (q (w 0x19ec4d946cd8d9a 0x2e3e03584229703 0x2ea61a5836b0785 0x3225d5c1111111) (w 0x199405c4bb3814a 0x2f1630d86a29777 0x4aa5e4c55b09fd 0x20aa5e5c007000a)))) (q (q (q (w 0x1d6a5e9c2e905ce 0x2adc276475b8eba 0x199433d854d0172 0x2ade151830e8173) (w 0x25425ebc67b0d15 0x13725edc82d05d6 0xa241b44bdd881a 0x13343c743698502)) (q (w 0x2f7e30885ca8f1f 0x1b5e3c586d70d1d 0x19e23c5c35f169d 0x1d743804b4f8bba) (w 0x2f8628b8b228e03 0x1a82544ca8912c5 0x2f9627e8be38b7a 0x144c5104be78ab6))) (q (q (w 0x2fa61b586a49443 0x2b443b04beb864e 0x1a923b0c3e90866 0x44444549e593ca) (w 0xa441c886a495a3 0x122e245899097db 0x10124c8c22716cd 0xf541f7440587ae)) (q (w 0xfb61ea83ec87df 0x189a127c227049d 0x17cc30646278bea 0x182e2f9860a8c1b) (w 0x8fa11ec2250479 0x17d4514423f844a 0x288635b8a209453 0x922303c5eb0c0d)))))) (q (q (q (q (q (w 0xf341f442498442 0xfde1e783f687d3 0x185a30cc5ed0c31 0x17bc2d046178bda) (w 0x8e610f82388b43 0x29fa52fc07d14bd 0x199c5084a7f8412 0x266633389989423)) (q (w 0x298a17ec2fd14d1 0x80c5944a6387aa 0x11c62a5847094d3 0x2faa561c6671585) (w 0xb1c4b74b298cae 0x263e10f898e92df 0xa365c6cb0005 0x1b2400146c38d86))) (q (q (w 0x34637180d08007 0x9fa364c72104fd 0x1c9c13f46e38e46 0x1c863a5834084ff) (w 0x10ca1a0c74d0681 0x1df421947238ef2 0x10ce3bf84328e4f 0x149223bc78108ed)) (q (w 0x1ec42d045258f36 0x1d363da85a08e97 0x198a2d0c7b30b41 0x1f9c33147798fca) (w 0x1dfe3f586628efb 0x342331c7e90cc5 0x201439040d1900a 0x11de40284768e43)))) (q (q (q (w 0x1df23bcc7f90ef1 0x1eb4377477d8fde 0x1bf63ae86fc8ddf 0x1b0a364c7f10d91) (w 0x1fcc37146c38fe6 0x1c8e3f987228dc7 0x1c2a36fc7ed0dbd 0x1fb4388470b8fda)) (q (w 0x1d763f687648e23 0x1d2a3b2c7ed0f89 0x1f4c001474b8fda 0x9fe3e9827e8007) (w 0x1c1a37bc7a10ded 0x1e843b347078f42 0x1e063d0879e8ecf 0x1c9a365c7a10d95))) (q (q (w 0x240c00b47278f42 0x10f621e80168f37 0x5a1eac3d5002d 0x240400b479f9132) (w 0xf2e1e580168f43 0x5a1ebc3d7002d 0x110c00b4437886e 0x1eb646180168887)) (q (w 0x5a3d8c8fb002d 0x236400b47b391de 0x1f1648580168f6b 0x5a3e9c90f002d) (w 0x23cc00b47e5920e 0x1fa641f80168fcf 0x5a3f5c8f7002d 0x217c00b47ed903e))))) (q (q (q (q (w 0x5600a8446802f 0x111a005c00b088d 0x22c43cd40118022 0x1e6e10e879e888f) (w 0xf2a3cfc8af0f41 0x88c3a643cb9136 0x168611185a08e9b 0x1eb23a5c2230e95)) (q (w 0x22ac3d847a19122 0x1ece44f87b28f5b 0x1f123dac8950f69 0x22f43e947c59172) (w 0x1f9645a87e48fa7 0x1fa23f3c8a30fcd 0x229c3f547e9906e 0x1fb640b87ec8fd7))) (q (q (w 0x11c200bc857002d 0x344b744718cca 0x1fc6118831a8fdf 0xdcc5908a1b0749) (w 0x1fe611885ba8fe7 0x21ba402c231062d 0x201240bc35506ae 0x1ac131481f946e)) (q (w 0xc5a41fc675123a 0x1a24400885f8db2 0x267244cc2310bf2 0x1d2419348c386e6) (w 0x42477c80d11b3 0x8fa479c5550abe 0x178452f82710546 0xfd45a948f7849a)))) (q (q (q (w 0x23ee27684eb09a6 0x1fca480c37310fd 0x115c59047f386aa 0x26644b3490386e6) (w 0x242e3de85b4920f 0xc5c487c65d0e72 0x17e411885d11132 0x25be1c683c69133)) (q (w 0xeba4ceca47062d 0x19743434a5f96ee 0x2d9e4b989850b6a 0x2b2e26884cf1595) (w 0x29225bbc4a10845 0x2e8c2704bef81ca 0x3945f9c13d17e3 0x2fde51b831897eb))) (q (q (w 0x2fe617f82f50521 0xefa5fdc0fb16a5 0x14ec52b4bfd86d6 0x125424e843294af) (w 0x127617483ae892b 0x2ffe110821f04b9 0xc9a600c12101b1 0x25b426d4c0381f6)) (q (w 0x1e943d189f11346 0x196c1934c058afa 0x1b9c4f8897b09b6 0x301e07f81370dd2) (w 0x302640d81f710b5 0x1ed2605c3f912e9 0x30360058011002a 0x1f4a607c2450651)))))))) (q (q (q (q (q (q (q (w 0x30464a7800b0022 0x304e04c80830195 0x22a25d9c0771765 0x305610f82230b6a) (w 0x13f25fdc10317f5 0x7e44094c1787fa 0x3fc1934c19841e 0x307638081a29837)) (q (w 0x23e448485f90b65 0x252260fc3cd07a6 0x30862f585f10d12 0x2d9a611c67b15d5) (w 0x22a445b8c258bf2 0x9fc3a84c27843e 0x1a1a1c2c339070a 0x19fc34547518be2))) (q (q (w 0xae415d86949853 0xf441e684d69857 0xae415b8324985b 0x1cb6364872c985f) (w 0x17bc2da42f185e2 0x30ce15c83249863 0x97a3a8c5eb0ea1 0x30a261ac221043e)) (q (w 0xf945654c29869e 0x30de61684db09c2 0x222a398cb530e61 0x194a61cc9550ada) (w 0x17b43494c3b8c36 0xff42e14c3d8be2 0x310630d85db187f 0x1a22618c5eb1861)))) (q (q (q (w 0x1a2214bc605052e 0xd41ea4b6b96d6 0x18145638296806b 0x5400887ac958f) (w 0x186c2e44c438016 0xd61128034988b 0x27a2606c8e51819 0x30e64aa888b1872)) (q (w 0x1a5a3e8c7d10c2d 0x17bc2d94c478a86 0x1a0c34a4c498bd6 0x2d963088b649897) (w 0x181a626c6b313d1 0x185a3e6c7270f9a 0xb843944c4f8faa 0x443f342db85b6))) (q (q (w 0xb8649380150016 0x1602628c6170d31 0x1a0c6284abb9576 0x1c8c51787cf06de) (w 0x314626784d68f9f 0x1a62375c6eb0279 0x285434cc69b0cae 0x25ec193469b875a)) (q (w 0x1acc1c486a498a7 0x1bb43b8842298ab 0xc041c486a298af 0x1cf42d946b38d66) (w 0x316e1c0872898b3 0x31761a5836b0781 0x2f5a62fcac11305 0x31861ba8a9b9536))))) (q (q (q (q (w 0x318e355861b0d41 0x13fc27e80530249 0x319e33d8b1c98cb 0xea2589c35b1625) (w 0x25f41914b27964e 0x14ec5b84c698276 0x2e4c2db4c6b8a86 0x30d610f8223186a)) (q (w 0x30464a780151821 0x31b630e84010b91 0x2a3a637c6670d29 0x15f2547c66712f6) (w 0x15b443d4c7193fe 0x17545b64c73921a 0x2e2e5c5813a96db 0xc0618082f70521))) (q (q (w 0x140263ac20f0791 0x1e942bd4c778806 0x31ee2fc87b898f3 0x1f9263ec9730b65) (w 0x31fe4a380150022 0x1d4a640c4950b01 0x321632b8c8398a6 0x10c2629c66718a5)) (q (w 0x1a1a1f5c4b507d6 0xff42814c878cfa 0xd643008a5e9913 0xfe42b584fc94bf) (w 0x11441f7842c9917 0x314e1ba8c52991b 0x171c2e182cf049d 0xfae04183ea991f)))) (q (q (q (w 0x3246217802d0855 0x136a649c3ef0855 0x325e2be8c9593e6 0x1a4a64cc9fd0af9) (w 0x32762be8c9b93ba 0x1a8a64fc67b0d25 0xc0c17c82910722 0x328e29b8c629943)) (q (w 0x2202650cca10ca5 0x180c2d94ca581fe 0xfc427e4ca787ba 0x180c1f289689953) (w 0xbba655c98513e2 0x1064476472d8e5a 0x9ca656c3cf079a 0xc8a657c08f0482))) (q (q (w 0x1712658c0ff06e6 0x32ce34885c3015e 0x101265ac3570d11 0x13ee029848109f6) (w 0x19e265bc0d702f1 0x167265cc5e30d72 0x32f62b08cbb8952 0x7040df82d10159)) (q (w 0x32fe21f855705a3 0x2baa660c779100d 0xa241cd4cc3930a 0x198454943998732) (w 0x1ff4094439b8cba 0x16cc3df87bd1496 0x2a4e52584de8253 0x1a342d9865f1485)))))) (q (q (q (q (q (w 0x186c3594a438736 0x142c08e8a088d67 0x12e0258b62998b 0x1a3a5b1c0ed10b1) (w 0x331e1ab85f918b2 0x33262be89db09d9 0x332e079807f02a9 0x1902666c6af13d1)) (q (w 0x15046644ccf894e 0xbb42538b7c99a3 0x335608d815299a7 0x160266bc07303fa) (w 0x5525bdc63f16f6 0xfa266cc14f0092 0x1a3a1f4c6bf0ebe 0x1a5a3afc4a7130e))) (q (q (w 0x14dc35246838d06 0x336e35786a4930f 0x171266ec38f0785 0x184466fc5c30166) (w 0x338e332896299c3 0x19462fb848f0ca1 0x33961b18bf91675 0x1a4a56fcadf0af9)) (q (w 0x11c423b4ce78c26 0x268c4bb861307e6 0x11de28d867888e3 0x33a628683fd0855) (w 0x29a2675c6650f1d 0xb243d54ce599ca 0x7e41c783c30d4e 0x2fe41df4ced9676)))) (q (q (q (w 0x55c0bf4cef8406 0x33ce0348b7e99e3 0x2d3a67ac4bd0ca9 0x25dc2774cf78a26) (w 0x33ee176863e99f3 0x64267ec3df09c1 0x16720d5c1ab0362 0x8841924cff897a)) (q (w 0x340e08384ee9a03 0xc8c20f82570759 0x1efc3ad87491666 0x23e458385d30f82) (w 0xf341e783331182 0x23b41b981d907a6 0x1cec377813684af 0x774683c3191a0b))) (q (q (w 0x59c42e835501c6 0x13fc07c883d024a 0xd5c44c4d098a56 0x1adc48489051a17) (w 0x95c47a859911f2 0x47443d813f01f2 0xff419988c109fe 0x14a429584fd1a12)) (q (w 0x14ac33984ff01ae 0x23b40368bf484af 0x21ec27f81c90a1a 0x29940b680d710ba) (w 0x3426294852b079a 0xd7c47a89bb0b31 0x1b6409b84f103be 0xf4426e878d0de2))))) (q (q (q (q (w 0x1662686c0e3079a 0x343442e4d0f8d76 0x3e409281a502ce 0x2304684867309fe) (w 0x235c198832f107a 0x95e294852b04ae 0x23e2684c3fd11d9 0x4ec3768771153e)) (q (w 0x59c43d80ff03a6 0x142447a83cd079e 0x20f428688ed00da 0x77c5fa4a9f8a22) (w 0x1b454f885d17eb 0x144447688f5107a 0x2a7e1e6850d0a12 0x77c5f8cbf1026d))) (q (q (w 0x7746304d0d81ca 0x242446b890d06b6 0x23d42cc8d0f0d5a 0x6940b3885d1a1a) (w 0x3e41e6812d024a 0x14a429584ff01ae 0x2a6e54d890c9a23 0x1a9454d4d138d5a)) (q (w 0x2a6e1b9835b1a26 0x2a6a689c2191a1d 0x5ec0b883470396 0x132254dc87b0a56) (w 0x16642cb807f0d6e 0x3cc106815515b2 0x344c46b8a9b10ba 0x14ac21c843f1212)))) (q (q (q (w 0x2de45184d158a52 0x66440e834b0946 0x2b64013807f11da 0x9e07983cd02aa) (w 0xb9c1d68bd50ea9 0xf440138209103a 0x32144ab4027879a 0x9c42e835b1626)) (q (w 0x9e1b981d91212 0x203438083830345 0x19e24abc9830a8a 0x3302518c6af17ca) (w 0x243433389830cf6 0x9c46b89091462 0x47443d8d1511ea 0x35c1e58d11107a))) (q (q (w 0xf4454f84ff01f2 0x95c294852b07a6 0x28c60428aa4804f 0x66c0e6812510ba) (w 0x20f254fc1c70796 0x59c08e885d03be 0x2a7e06b8a9f10f6 0x1a41a58cef1039)) (q (w 0x1bc437e813502fe 0x3940ef84e10f1a 0x59c0b781af10ba 0x226c07c80d7024a) (w 0x20f40ab83cd11fe 0x9cc182881c826b 0x1bfa0b7c05900d2 0x74c0d1813b0da2))))))) (q (q (q (q (w 0x21ec07f83830a8a 0x5bc5fa885d02ce 0x4d428285df0166 0x144447688f5107a) (w 0x55c1e6850d0a12 0x9c46082570a56 0x21ec54f8956826b 0x2424689811d11ea)) (q (w 0x13fc68880f9107a 0x14a42958157026a 0x4d601388c104ae 0x47443d89571211) (w 0x144427f80f9153e 0x230412b852b02ae 0x59c42e416f804e 0x3e406b81251a1a))) (q (q (w 0x2d7a37fc83d079a 0x1643c682730eb6 0x7ac0728bf509c2 0x59c5ca887a81cb) (w 0x177c05980e510ba 0x20f40f586ff0a0a 0x95c29583cd02de 0x235c1ba80271182)) (q (w 0x142468840e5826a 0x345209ac0e511ea 0xf2c09a883d198a 0x23d428484ff01ae) (w 0x39612b852b01ca 0x23e454f8ab91a11 0x1ab435588f5120a 0x13fc27e85df0cf2)))) (q (q (q (w 0x95c29583cf0a22 0x39448680271182 0x9c688883c804f 0x1e243b88b82826b) (w 0xf3c07584dd11f2 0x241425083cd07a2 0x394486852b18c6 0x14344768027107a)) (q (w 0x9e09a850911ea 0x39642e816710f5 0x39209ac0e3026d 0x13720b7c1d303be) (w 0x1e444f8825781d6 0xf441e78d030dff 0x2a7e4788669079a 0x2a963c889f11859))) (q (q (w 0x17644824ab99a06 0x173420c84a11627 0x2d7e3b883cd079e 0x7941ad80ed02fd) (w 0xe3c5f2c85d11ae 0x243443d86a502ce 0x25dc2778ad50222 0x30b43c687830dfa)) (q (w 0x55c1e883cf1212 0x9c47886690a56 0x1abc0b38be4990b 0x2b54088890d10f6) (w 0x1e0c37e897709de 0xf441e78c2d0f1a 0x2b56484866902ae 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,986406526297096259),(20,7969822190145161576581),(26,108312969494662),(37,15570378887),(64,70124486732194071404748933),(87,13356032126),(89,13356032097),(92,38388006850641155605127190),(104,15237379914348661735443),(114,986373535041830940),(148,309517654655852348487082934292),(154,1261025489796145174),(183,8080372015557836546073),(213,67405731727066671241920652),(284,10773348923201055662084),(286,11275640964),(287,11544076420),(292,1324083581899038726),(295,95668787273862),(299,186922480205849),(304,4612194980714980384806),(319,14794766160564486242338),(331,14020088513049668231213),(339,1927609368179515493),(340,77380144857965164930662604),(342,7969822190145161576469),(358,25568772116),(360,549707643026093256057979797638),(365,122105418783587037975224354),(368,981902380337037398),(376,2271892338242268744948661323317264),(382,633898146676301985933656662152),(384,8892384591956164354210),(415,1270082716897075218),(416,15495814495159450034202),(435,227055460081734),(436,12685009052),(450,2555846072693576652367855465283614),(452,9408893426020367302818),(460,139650863194270),(461,4612172461617533386772),(462,169882935984193),(469,3579028674007997480992),(485,80273342496835),(490,887298196832829572),(491,896305396087570564),(500,2028429149014349121198275170451460),(501,8560262140434175893637),(502,13423386756),(503,13691822212),(507,1468216364308684806),(514,963883583378350214),(537,15053020595190753755202),(539,923326993851793540),(542,932334193106534532),(545,986377388634980484),(547,129202415255684),(550,1711436586065436741),(552,8560262140434176327816),(554,9445818464106941358256),(555,20871348244),(557,25569148996),(559,11806208974137992675345),(565,572025878663061574),(568,1022576860013884418400430186569),(570,77380661164109754017243289),(571,77379812753510446111588504),(578,563017029134024724),(581,131401304367238),(586,123314603042287727034376258),(590,11806425149670160670752),(611,2398355979149968146454),(620,29319919505397767492337684),(629,1540282755446259734),(632,20670021657),(634,4612172462717984645180),(636,58337681405931764137058449),(637,122608969900183),(657,68727664730141),(658,15495814512753716641818),(720,222108060508226),(735,1008925627435770008),(771,13429734148748914294828),(773,16108069036),(774,131957301805228),(775,77380144857965164930400428),(779,1648379043718479918),(780,1648386740299874350),(787,1144046262788145326),(807,1157564750667579456),(808,9445818464103182475345),(817,1927607718643515474),(826,8321835045),(833,14093884494344268267579),(844,1720444884026638398),(845,38387453479834795660148768),(857,9408924973757881524386),(863,14351864145614343290884),(864,13422788677),(865,14499438098204019703812),(866,6936768500367971418221),(867,27985068052),(868,14352044302795457003554),(869,14942159955973048942596),(870,15089733908562725355524),(871,15348222541916635971606),(872,3449113),(873,18857885716),(874,117659019165733),(875,187475122028604),(876,3547445),(877,227057070293014),(879,3252489),(881,14499618255385133416482),(885,1445673074249859080),(887,3514649),(888,3547417),(891,3318043),(892,2531613),(893,3514653),(894,3547421),(895,188571747647513),(896,3547423),(899,3318049),(901,3252517),(904,3252519),(908,3449129),(909,5192928278684144909916849378164881),(910,3137893),(911,3547433),(912,15237560078127516311578),(913,14499618272979467206722),(914,14610298719827390726178),(915,14942340130748496445506),(916,14905446625006743552034),(917,15089914065743839068194),(918,2271892336428547960621492127154192),(920,11252811141231138619396),(922,5192891141994123632034088530215056),(923,12581147876616525348872),(926,3121509),(927,1013428677844263110),(929,1024029),(932,3547447),(933,218259769811010),(934,224307083763778),(936,25502392427),(941,3547457),(942,3252551),(943,37783101313559910164987921),(944,2150183033198643116711202311913476),(946,3252585),(947,3318087),(951,3023177),(952,3481929),(953,1441240395807178812),(955,8389099545),(956,1878068122742440018),(957,11474406286437630132246),(958,1896082521251922002),(959,1945622117152997458),(960,3318111),(962,7416352313389977116820),(963,1013430327178879174),(965,4612140927074628345885),(967,531476438914875412),(969,1711436586065731629),(971,900799093062967305),(973,80273342496803),(975,80273342496875),(976,756685010740740136),(979,27649523732),(981,8633945525139679756445),(982,80273342496868),(984,729663412976517220),(985,900800198816596040),(986,864771401797632064),(988,1878060425221546052),(989,3449189),(990,3481957),(994,80273342496892),(998,2271899778577775274351287710793772),(999,34894767841059528424976400193305442996530736103458),(1000,1783487032539594798),(1001,1143994578694602878),(1003,15200626083974682902576),(1005,77378373754333815083688096),(1006,3481969),(1007,196271214460957),(1009,13422338053),(1010,1080944183911415920),(1011,963850593599782998),(1012,684627416702812184),(1013,1008886589873487968),(1014,657604719426961424),(1015,4564081965550534640428572447301767),(1016,169331569008660),(1017,3210026229191667867677),(1019,1153061707440439455),(1020,13134568226422339960873),(1025,3137877),(1026,169331569164329),(1035,10469515325),(1039,229254952878121),(1055,89467889907615574369050641),(1071,29058629668),(1082,711649014467035166),(1086,689133764974657566),(1100,563012082606768169),(1121,1396180761509896223),(1132,238052186767382),(1143,210564396072982),(1145,9408893443614701092999),(1147,7416419872880536379524),(1149,65969876167093161302309371872576454660),(1152,900806791725064255),(1153,391848905735921684),(1155,4686004471161141313558),(1157,15680218908594258329636),(1159,11400641839687277518884),(1195,38388006895649661806395414),(1196,8519632134514079739691298338881601),(1197,391858252255903766),(1198,2892057),(1199,3579091706258489769992),(1200,436900843049132054),(1201,14093884498194169839678),(1202,1720444885033271327),(1203,1540295950055694358),(1204,1711554783767003204),(1205,563012082606874660),(1206,1720444882952806462),(1207,77380661164109754017374368),(1208,5503418397),(1209,3416421),(1210,1148536666665377990),(1211,3383639),(1212,12654934849062871531528),(1213,3383607),(1214,2547993),(1215,4353710842166215098388),(1216,531458843037868054),(1217,1720444885033295903),(1218,3416445),(1219,140754602672223),(1220,4612235516962065334352),(1221,4612235516962065334304),(1222,1396185711392448553),(1223,421971238626579806178417046278520461901828),(1224,105014636109975),(1225,1261055726567235604),(1226,544759509646406076895413289100),(1227,2810137),(1228,188574767497238),(1229,3025410157021814226952),(1230,292766964349435936),(1231,22817726484),(1232,999917878961758361),(1233,3383679),(1234,3137917),(1235,12544686795606588915732),(1236,572025877656207380),(1237,12618104419007622332447),(1238,4686035989759650930713),(1239,572022029701070879),(1240,8523538463),(1241,37783433377477285340905520),(1242,37783433377478385121165392),(1243,169328817446937),(1244,101715093749800),(1245,141295566454848),(1246,725147716170547230),(1247,68010047175512486482985096),(1248,8633945526239057166495),(1249,65289115531152180200521864),(1250,119303454654488),(1251,5192893616363044919269152202686623),(1252,2810197),(1253,3121473),(1254,141304357945408),(1255,141295700901952),(1256,9445777919610364362792),(1257,105565801250971),(1258,869283249036984350),(1259,4381456082570165067537778129305630),(1260,77076142159802075190575246),(1261,2892119),(1262,3137889),(1263,188571747647508),(1264,1860053724232958034),(1265,77077323035185857238147232),(1266,633902377769191261237710962847),(1267,3449141),(1268,1153061707239137439),(1269,2548021),(1270,1153040265353035945),(1271,13134550210373355077668),(1272,3416405),(1273,2892117),(1274,1544788004810915872),(1275,2213771436025863897100),(1276,77379554359467531004412061),(1277,3137845),(1278,3514721),(1279,2892097),(1280,2629941),(1281,118761685852310),(1282,101709120864280),(1283,3449173),(1284,1013428677843869846),(1285,14093884494345342271571),(1286,436896997979717661),(1287,9371923354684687646792),(1288,1720444884831944769),(1289,7305671843998910709895),(1290,3137857),(1291,534845713425740300353582661660),(1292,7121168378863580069916),(1293,2629943),(1294,57429843203460139597349006),(1295,19647332235245232410853396),(1296,132506252288184),(1297,70729281728435107755532450),(1298,67101249760377172994998414),(1299,3726426968067915546632),(1300,1144046262788087982),(1301,4685909891720340357152),(1302,1855536379099480096),(1303,2150158270771006118241827568320546),(1304,65288783422205409042309253),(1305,1148536666664984729),(1306,6198831174628346757150),(1307,3416373),(1308,2793781),(1309,22884417556),(1310,45084540436500),(1311,119307279974472),(1312,12581165904211053658180),(1313,940872212773717115897454755860),(1314,187473242751008),(1315,1391648023012311072),(1316,436893148883714068),(1317,3514709),(1318,72846340790327503502999688),(1319,725165861937872960),(1320,725165861937872926),(1321,1044936279962443912),(1322,8302007728899599098006),(1323,14093884494344469831742),(1324,77380661308242536426627225),(1325,77379554490088964775739547),(1326,8560118009301033877639),(1327,4612194960922630266912),(1328,13171443683126738976776),(1329,633896030576569881606447734944),(1330,999920078253432979),(1331,1153049063056924856),(1332,633896029395852146902847185041),(1333,72845197092194933510815880),(1334,65288783413198209519108231),(1335,1400655222401368096),(1336,3121461),(1337,25568968724),(1338,68727664255001),(1339,69827377684511),(1340,68727664312349),(1341,369312763308326932),(1342,65289410570967669760229521),(1343,7674552683927042113669),(1344,1387177407123005460),(1345,233104853991453),(1346,67101286662870320377127054),(1347,1535796200598241340),(1348,314474553411886585107184074812),(1349,572025876515356710),(1350,3514711),(1351,227057674493990),(1352,109964048244800),(1353,235850747641876),(1354,2810165),(1355,77379554463065167451390111),(1356,571992890830798880),(1357,4564084426317121864983509287313437),(1358,69827377504294),(1359,14361845785),(1360,2531625),(1361,77380144799408473029337248),(1362,2809923),(1363,9371954918370892693659),(1364,5152286701149998147341654684778638),(1365,93998336330025013019721750),(1366,1400688211777126460),(1367,77379554476576516559077533),(1368,5829855727766254919704),(1369,277332120402534598015944507438),(1370,3449175),(1371,8855301943827497287845),(1372,4353823459647710322713),(1373,31435650338658765257310216),(1374,257520848090832965900962103304),(1375,3449143),(1376,3137847),(1377,572024229194088486),(1378,5608458756888971116553),(1379,940942028866989159237143601188),(1380,563017030879035412),(1381,262468376417292007190525165572),(1382,194072191909948),(1383,4612235510913610252320),(1384,86869740806167),(1385,292768064666370080),(1386,9482612827423765094467),(1387,2793801),(1388,65289410679057909577621637),(1389,170432825663526),(1390,13134550210374361710633),(1391,38387896309796550079922208),(1392,628940642424295230179183345806),(1393,2695479),(1394,572025878663004191),(1395,13134568226422340083780),(1396,3121495),(1397,14020088513050473963580),(1398,188022797295686),(1399,11474406290286256472134),(1400,10920940921525859852326),(1401,10920981453922506186790),(1402,4686035998007800414273),(1403,563012082606874665),(1404,881445952805698026144964837385),(1405,22817685533),(1406,3579091724402914983968),(1407,226507784929340),(1408,572025878662660127),(1409,12987016787982039982112),(1410,91817744769089),(1411,13134536697924534435881),(1412,11400619310142791925782),(1413,1711436586065731685),(1414,1144031963700494431),(1415,187473242865696),(1416,140753663361208),(1417,15637282883),(1418,1391648023146627104),(1419,292768064666337300),(1420,1387248331662893076),(1421,1585329197751541792),(1422,4612235510914549776416),(1423,101716705206406),(1424,170430141284383),(1425,132506252411064),(1426,1540300898059345990),(1427,37783433354935644885319712),(1428,11438134387407160565782),(1429,8389099540),(1430,47833453723673),(1431,188574163320854),(1432,15570616391),(1433,3514697),(1434,2695465),(1435,114852565098909483380736049),(1436,1080973870121197640),(1437,633896029395834128106291191965),(1438,15569838119),(1439,5192876272810673168443386681876637),(1440,186923755389001),(1441,3481897),(1442,3121493),(1443,25569034260),(1444,563017030878920724),(1445,169882935590932),(1446,139651399532613),(1447,140751985516728),(1448,118761684983831),(1449,14647012050793696116740),(1450,99136086640987943144570948),(1451,8389140505),(1452,544751652698575308123723169932),(1453,226507784814612),(1454,855787295844065437),(1455,1914157941247254595),(1456,22818234436),(1457,92369446043669),(1458,14094388937636923261046),(1459,15385147566807795408932),(1460,20669825049),(1461,940942028867007175288410374204),(1462,131948442361897),(1463,1261096408027660296),(1464,14610298737421724516418),(1465,1855551774141587557),(1466,15348263093557152038974),(1467,99136086640987943144554504),(1468,229256563556412),(1469,34156213156237183216386080),(1470,34156139369260888378179616),(1471,99136086640974748669059080),(1472,38388006967749042185568304),(1473,12101573074642065236038),(1474,141304357945456),(1475,141295700902000),(1476,65289410679062857581273236),(1477,1337586683192983560),(1478,2531609),(1479,99135754491495030840434705),(1480,10920981453923647037478),(1481,2924841),(1482,69821136101401),(1483,2695449),(1484,900799097895395409),(1485,66497856775238581375606917),(1486,27984953364),(1487,756683907134595081),(1488,20737310740),(1489,2793753),(1490,391851652635893780),(1491,905316444572688532),(1492,9445602261633180622909),(1493,1080950779504418839),(1494,29058433049),(1495,20669816857),(1496,64683361092535831728144422),(1497,62871559003799854343397511),(1498,29319919505397767626555414),(1499,1261025489527570437),(1500,10920927395333345165320),(1501,14093884496542821785631),(1502,66497856775239681491239059),(1503,5838962717),(1504,1481701871268839432),(1505,29319661219450038192955414),(1506,140754603090110),(1507,716158662482231443),(1508,1148541614534877334),(1509,117658348609669),(1510,28723085332),(1511,39881383643390443131807643919503704200),(1512,176478126473248),(1513,1080943079768596521),(1514,27985068100),(1515,208915733127228),(1516,2548009),(1517,1080943083728019497),(1518,12544155305428878786569),(1519,13288915055),(1520,132506252148889),(1521,1153061707977572551),(1523,9445881511752475803863),(1524,140754602934335),(1525,11438134387407160524822),(1526,633902377769191254640641196191),(1527,3579028675655385718809),(1528,306262368525139988),(1529,306262368525123592),(1530,436886549196644360),(1531,27984887828),(1532,8633945523490613641361),(1533,14647012050794166018052),(1534,7121289990348714803263),(1535,1333122667527872547),(1536,968361341395042451),(1537,1396180759831846931),(1538,4685909895567288565780),(1539,279240771163594772),(1540,7084274891259944075280),(1541,1148536666665377993),(1542,981897982156210240),(1543,1396180758422536199),(1544,1144034165945630846),(1545,62871559003799854209179781),(1546,195720318353443),(1547,122060287959241),(1548,869283249304879120),(1549,1396180759831896089),(1550,130869688240410236721250326),(1551,195720653897795),(1552,25502244924),(1553,14020097521898996146236),(1554,15385147569556574478372),(1555,229255758544931),(1556,208915598417979),(1557,14093884496544902029359),(1558,2785347),(1559,170432221552687),(1560,1603340298196131876),(1561,1396180758959611942),(1562,3837377668280098250760),(1563,841831266974871976957838409732),(1564,9445701345770503897118),(1565,9445881516150992011440),(1566,1720444884563615838),(1567,130857454723273),(1568,140203907539145),(1569,1053962173398220900),(1570,1148550411701502118),(1571,115457101795695840645996606),(1572,1603340298196131908),(1573,14093884494345342009403),(1574,1148550411030372511),(1575,1837530228068040750),(1576,22817759300),(1577,227057674493974),(1578,77077913385040509440196770),(1579,10367538587771379154952),(1580,14056905430107817787460),(1581,122106193731488467881656354),(1582,9445602261634254364733),(1583,1400689311489990687),(1584,572025876515356704),(1585,17114734814),(1586,8191327264454657376402),(1587,4686035998008270094368),(1588,2287567419519688425480),(1589,119688342092277903713206338),(1590,1085495067975213222),(1591,1720444884832075838),(1592,176478126587936),(1593,1004420922859872286),(1594,77378373745326615895974033),(1595,118761685434503),(1596,1873550777608962080),(1597,15385147569556574478404),(1598,15385071003414905503812),(1599,8855419053362740494448),(1600,1010265461698437987236273733664),(1601,176479535611926),(1602,9445719339278829101123),(1603,208915598770267),(1604,999917878962102422),(1605,972895730905194655),(1606,8560262138234951237764),(1607,127556637753478),(1608,8560262142083443769477),(1609,70125667467949220828856452),(1610,23690100756),(1611,436900846404632596),(1612,235851754487840),(1613,13023973340269748535390),(1614,38387896309803697107091488),(1615,14093884498194169970782),(1616,42540468476325277764821471385024192657),(1617,17114734687),(1618,963857187447447575),(1619,107599010100150317097787465),(1620,122060287959111),(1621,229256563826765),(1622,1477290635920277571),(1623,70125113957525223174709287),(1624,1396151621163147289),(1625,17114710248),(1626,1711436586065690689),(1627,981886983952621719),(1628,1085486270942552248),(1629,77379554490087314904653984),(1630,77379554463060768935116959),(1631,557139212270719285252192338054),(1632,1724945735411843154),(1633,15385147574504980783164),(1634,123709487833241),(1635,37783101295547713229193281),(1636,35666890770368059538669590),(1637,65288783381671362860032133),(1638,140202632290463),(1639,111225344855152483302244369),(1640,35666890738840110012555286),(1641,34156139369260887371415569),(1642,65288783381672462371586183),(1643,7969822189595405721735),(1644,7969822190145161560199),(1645,140202632290494),(1646,77380661164111953577377951),(1647,15973810273),(1648,15570165857),(1649,14093884498192559169598),(1650,633896029395834120409508454545),(1651,115457101795695841719861327),(1652,1044953325010231492),(1653,572008835561209876),(1654,5192928278685214843591122669002909),(1656,10478448724796764299284),(1657,99136086640974748669124625),(1658,77380144848956865694474416),(1659,140752589496504),(1660,15237542077474378661910),(1661,111225344864159681416273937),(1662,186923755315220),(1663,77380144799411771631280288),(1664,170432221659171),(1665,12618104419007622332441),(1666,1391629878721429524),(1667,270233571506176020),(1669,563012082606809129),(1671,8302034753247350628512),(1673,8302034753247350628505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562890,get4 s1562890 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562890 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c5f2ca931799 0x23d468988d71212 0x14ac1e683d115aa 0x2cdc34a4cef8a52) (w 0x201c3fa8b37874e 0xd5c3bc89e10eaa 0xdd433d83d307a2 0x243448289091a13)) (q (w 0x344c35686b711ae 0x2b546424d0d8cd2 0x23c428b88f515ab 0x32160138a9f107a) (w 0x2b560138ad511e1 0x217443d80ed1205 0x14a42958a6502da 0x80467785989a23))) (q (q (w 0x235c42e8a9b01da 0x2a6e29585291a26 0x2a6c1068d0d0b31 0x235c48483571a22) (w 0x321456a88f51a26 0x14a42958a9f107a 0x340a013c02711e2 0x2a6e33483d1079e)) (q (w 0x2a7e29f81e50af9 0x332256ac5171a25 0x32160888541039a 0x21ea677cd0311e1) (w 0x1a94594838f01fe 0x392594c67b121a 0x26aa072c1d903ca 0x1e624d5c3d1079e)))) (q (q (q (w 0x278457f4c1d983a 0x2bfe1e983d106ae 0x13ca4cac09f1329 0x30761e883cf183a) (w 0xf2a686c55f0d4d 0x12b4688c0150016 0x345607683189a27 0x345e19681ff029d)) (q (w 0x217268cc09102a1 0x12dc6894d1b82c6 0x34761fe842c9a27 0x21ea649cc911925) (w 0x150460e4d1b9a36 0x17744764d1f8222 0xf4c1e68adc9a43 0x348e257859c95bb))) (q (q (w 0xc6c692c6d90f81 0x13fc24085009a4f 0x145c10c814e9a53 0x19a42774d2b8662) (w 0x29f2696c3d1079e 0x79468d4a7d83fa 0x1be40bf4d1b83b2 0x19a468f46f98632)) (q (w 0x278439983189a3f 0x28262848a089a5f 0x34c60fe808b0295 0xf341e880ed17c9) (w 0xd7c07186f89a67 0x34d658d89048df3 0x7ac46b4d378d56 0x141269bc6af1a6e))))) (q (q (q (q (w 0x15a62b48d398802 0x260c43d856b1a71 0x243461687831346 0x75c40e45698ad2) (w 0x122423d895714fe 0x21ec0b98125121a 0xfe46458c0b09fa 0x242401381570a1a)) (q (w 0xfe606b83cb01f2 0x24340d8898310f5 0x2782244c97509fa 0xf444abc6670cf6) (w 0x18843534c0b87a6 0x6bc605890d1a6e 0x144427b883d024a 0x27c43d2878301ae))) (q (q (w 0x15a41fc88ed185a 0x1a9a27bc90911ea 0x20f46328d37035e 0xd1c3544c6581ae) (w 0x9c6328a3302f2 0x30b44f887a501ae 0x302c4864c6591ea 0x122427d848318ca)) (q (w 0x30b43c189a309ee 0x23d42b483f911da 0x320c1d443f99212 0x1e243b88cac8913) (w 0xfe61fc88f089ef 0x13ee3c18c0b1211 0x23b463181df1a69 0x2174288850d107a)))) (q (q (q (w 0x307a2b4c16309fe 0x79434785810c66 0x1aac46b890506b6 0xa241a38bed19b6) (w 0x226c42e81770506 0x1e943c487bd11fe 0x30b452587ff13e2 0x307a5f6c90911ea)) (q (w 0x207428683eb0b9a 0xfae25084a711da 0x2e0c476850d1911 0x1dc41f583cf11f2) (w 0x302e61687890f7a 0x279647f889b13c9 0x302c632cc631209 0x15a41e5800b11ea))) (q (q (w 0x30b44f887a511fe 0x2fe41e2456991ea 0x235c40e86af06ca 0xfac2c081eb03d2) (w 0x23fc44d8c63120a 0x7ac66d88d69817 0x27921f5c3eb0b02 0x302c1f589050d56)) (q (w 0x5945f643eb82ee 0xf2c41e800b07d6 0x35c08e81a5035e 0x23fc27d890d0ad2) (w 0x1e943c487bd11e2 0x69647a8c2d13e2 0x1284476850d182d 0x235c48281d90b02)))))) (q (q (q (q (q (w 0xd1c3528cdb0d56 0x74c6318d3487d7 0x1444286883d11da 0x24341f58cb709fe) (w 0x23c40d2887b1306 0x27c43d287831346 0x69648488f5185a 0x20f42888331029d)) (q (w 0x71c68d81d311ae 0x82c0a743eb81aa 0xfac2be45698662 0x27c43d28179196e) (w 0x24121f5c87b185a 0xf042e68643183e 0x1abc19886a30cf2 0x7642be46438a22))) (q (q (w 0x2fb60e9857c93cb 0x279446b8643107a 0x15cc1f58345068e 0x1e943c487bd10f6) (w 0x14dc47a8c2d13e2 0x66c27d8c7287d7 0x23c461681a507d6 0xfae17383ac834b)) (q (w 0x13ee1fe85dd08a1 0x69601383f90349 0xfe642e835f1a65 0x20f404383cb02c6) (w 0x19a44d5887b1536 0x190e616878312ee 0x106c4f2c4a118c9 0xf3402c864311da)))) (q (q (q (w 0x2bb429b87890ee2 0x1e0c4bb8b25121a 0x2302321c3cf185a 0xd5c50b4c0b8666) (w 0x1a3c460833306be 0x23e460f85f90ba2 0x1ef43218c63120a 0x20f452587ff0f12)) (q (w 0x21ec57685371536 0x34b407c86691356 0x1e0c4bb8b25121a 0x190e1e78909185a) (w 0x318c48285cf11f1 0x2c944868aed0a6e 0x190c28c88ed079e 0x1e0c4bb8a9b107a))) (q (q (w 0x31960d288f5185a 0x23b463289e51959 0x14dc48686430a32 0x2a6c5768b25107a) (w 0x1e0c3c489770ee2 0xf3c47a81a5185a 0x190e47f8d12834b 0x5d44f2c3470d49)) (q (w 0x190c2ce8a59041a 0x1e441ab8b7898cb 0x235c47886691356 0x32dc06a85691792) (w 0xf3443d817902ea 0x13dc26b41758a2e 0x58c1e5800b197a 0x14d41e683d111fe))))) (q (q (q (q (w 0x29642cc848f08a6 0x24244f281750402 0x26aa0bac6ad0a2e 0x21ec4788669154a) (w 0x5d60ba85630ab6 0xf4c1e88cc112c9 0x13de43d867b0cce 0xf2a29ac67b1421)) (q (w 0x34ac19880d50052 0x2a34405853511ae 0x8040d888f109d2 0xf3c29b84f70aba) (w 0x6c6333851707a2 0xf2e33d866715fd 0x19ec61689e10f05 0xf440ba890d0cce))) (q (q (w 0x24220bac90907a6 0x1aec33c44f78796 0x23024d5c5170662 0xccc1ab88f91132) (w 0x1ab46328679120a 0x145c48484f7121a 0x13de2e689ab11ae 0xdcc590866915dd)) (q (w 0x158c2ad887b11e2 0x14dc0d8890d15df 0x17344d588d709ee 0x24241e883cf02ea) (w 0xf441e78aee82eb 0x330429a41b18a6e 0x243433384f78cf6 0xf4c1e885370362)))) (q (q (q (w 0x307c4f087b68363 0x5d2577c3d307a2 0x198a0bac1a5004e 0x14244788aed151a) (w 0xf4c1e883cf1646 0xcbc56e88c095ff 0x6c44f088d70f6e 0xf4429b8aff11f2)) (q (w 0x2bfe33d866707a6 0xf3c2848ab911e1 0x1be442e4c6587a2 0x16742ca81c7030a) (w 0x31940c2c6b702ae 0x1be6333864315fe 0x33ba42ec10709e5 0x25cc60f4aff8a12))) (q (q (w 0x1be4577890498cb 0x5d441e81a5004e 0x1be6484867b0cce 0x2bfa577c5d111f1) (w 0x217257fc3d1079e 0x306a42ec3d1079e 0x157443d8c1b8706 0x2a343a4885d11e2)) (q (w 0xf4c1e886630efe 0x322629b867b0cce 0x199c1e983d10cc5 0x190c0c24c8b8cf6) (w 0x32b65468c8a830b 0x6144608aef1209 0x235c35d8679065e 0x32246568aff0796))))))) (q (q (q (q (q (q (w 0x9c33386f90b9a 0x5d441e81a51212 0x1a940d78124804f 0x6165e4855b01ae) (w 0x61447889df1535 0x20f41e683d101d6 0x9c48686ad02ea 0x1bfc54d4027834a)) (q (w 0xf341e8850911e2 0x2b741188d26830b 0x1be62ef88c0835f 0x5d441e8185004d) (w 0x1b45304027834a 0x177448288ed183e 0x17341e683cf0bb2 0x696102859c82eb))) (q (q (w 0x1e22102c40309f9 0x5d437c46ff96be 0x1be637f8c2c82eb 0x21ea37fc5110409) (w 0x156c2ae890d12ca 0x1be43db88f51346 0x177448288ed183e 0x1bfc29b85cd0bb2)) (q (w 0x9c0ba883d1212 0x20f407581ae82eb 0x2d520d7c8f90a22 0x235a37fc3cd079e) (w 0x277e48683570d5e 0x1402530c4030b8d 0x23e256ec0510a1a 0x230456e88ed0ba6)))) (q (q (q (w 0x100c2e38403049a 0x144284850095df 0x140257fc4030b8e 0x14412688c1035e) (w 0x5d42018aef0b8e 0x31943b64175804e 0x2bbe1068598835f 0x445aac6210d41)) (q (w 0x5dc0fd85990a62 0x1ab44f2800d11fe 0x1a940d3859882ef 0x5de35681770a52) (w 0x166431182130729 0x5c429486a10d4a 0x344f2817702f2 0x235a0bbc6ad004e))) (q (q (w 0x71c1098c1d06e6 0x68a0d3c1110cd2 0xc420d1c37303aa 0x235c1e183c5065e) (w 0x167c25c881d0346 0x1e6430d8701034e 0xd141a384f30d46 0x14c408882830512)) (q (w 0x23cc43d817902e6 0xf3c29b852b0ac6 0x340ab83d111fe 0x9c0bb86ad0cd2) (w 0x30b20b9c17511e2 0x23e42fc83570dae 0x68e46b81779212 0x318c48286a5071e))))) (q (q (q (q (w 0x68e35781a2834f 0x188c3d583310e35 0x1a8441e88d7103a 0x71c0b780e503ae) (w 0x21ec0bc81711a3e 0x279435281a706d6 0x226c63189050346 0x9c006815711fe)) (q (w 0x5cc47a817511e2 0xf3c5528aec804f 0x23c4013853701cb 0x12c646402782ea) (w 0x55e00285dd07fe 0x135a0b7c1fb0b31 0x242464581719496 0xf341e88027121a))) (q (q (w 0x145c0c2883c804f 0xf3c484846b11ea 0xf341e8825682e7 0x5ce0b988f0830b) (w 0x1e242e787bd183d 0x23e430d8c2d120a 0x5c43df41a39966 0xf340b8c3d1160e)) (q (w 0x1be40d141a787a6 0x146428b88ed11ea 0x1e444f8818484af 0x95c55c883c868f) (w 0xf441e78173121a 0x10620b9c8f10cd2 0xf3c47c85cf035e 0x5cc01341af879a)))) (q (q (q (w 0x328c072402782ea 0xf3c6568d0282e7 0x14d20bac66907a2 0x27041df42578a7e) (w 0x1c0624785788df3 0x165a295c52b14b5 0x7441d448f38966 0x4432149e586e6)) (q (w 0x296e0088d108c87 0x2a9613682cb078d 0x190e25688ff0c85 0x183252dc8ff14b5) (w 0x156452d460d8562 0x15542964b5f8aa6 0x11ec23e86a6983b 0x11fc05b82d098cb))) (q (q (w 0x11e0df814d008e 0x2de29883f91211 0x3422168c091085d 0x24244828ca38cce) (w 0x1adc656c8d7121a 0x2dc2ca8ad50d5a 0x328e65188d6996f 0x1ab435b86bb1959)) (q (w 0x235c0d88908995b 0x2dc656859f0432 0xd1c42e41b1996e 0x24342ad88f10cd2) (w 0x165448485371912 0x6c441e8cad016e 0x1efc5258c2c816f 0xc9a0d8c5cd183e)))))) (q (q (q (q (q (w 0x14bc1fc434786ea 0x188452d8c1d07f3 0x255c486485d9966 0xf440d8890910ba) (w 0x6c605b802707a6 0x2304486832f1945 0x307c47c85d110ba 0x2dc33c80271212)) (q (w 0x69242ec1b10f6e 0x2c1c46041a58ac6 0x17742ef88ed11f2 0xf340d887b710ba) (w 0xe0c43d41b187a6 0x165429b85570d3a 0x19ec3be880907f2 0x186c52d890d0cce))) (q (q (w 0x242415486110c3a 0xf4c1e888ff0bb2 0x4445558b208553 0x155c486887b0706) (w 0x14dc1e883cf0aaa 0x6c415489048f6f 0x172a05bccad016e 0x19a43db41b18482)) (q (w 0x2422154cb5f11e2 0xaa4013852d07f2 0xaa62ef8678804f 0x12a448281af11d9) (w 0x123c0138a5b0c86 0x6bc4824027816e 0x12dc25988ed091e 0x2ae2013c0b7004e)))) (q (q (q (w 0x145c478883d0cd2 0xf441e780270a12 0x9c37f88f4804f 0x2de69087710b9a) (w 0x2ca429b8bed18e5 0x25ec33d88d70f4a 0x2d6c5648b5713e2 0xf341e880eb09c2)) (q (w 0x302a0d7c02711ea 0x2dc60f86790ba2 0x6bc41e85110f7a 0x2de48488f90bf2) (w 0x17740d7c3310cf1 0x2dc3c48c2c87f3 0x24344f4887a816f 0x235c29b853f0a82))) (q (q (w 0x2dc478817701ca 0xc5a05bc02711ea 0x28dc18b417786ae 0x1a3a37fc2290c87) (w 0x17e43ff8c8b13be 0x2dc61688f91496 0x323c56e85c6816f 0x24223dbc5dd07fa)) (q (w 0xf2c48640b7816e 0x217635c86ab11ae 0x24241e58c411219 0x1eda1e5c0b7120a) (w 0x19e41e588d7065e 0x24142f1890910ba 0x13da1e5c50d016e 0x23d41e983d10a7e))))) (q (q (q (q (w 0x243227bc669004e 0x2dc48284f702e6 0x266227bc3cb11e2 0x13dc484487b86ea) (w 0x2dc0b9890489ef 0x23c20b9c3cb11e2 0x5cc48683cb02ea 0x14640d741739212)) (q (w 0x235c35c8173107a 0x2dc48285e309ee 0x1ae41988b1082e7 0x6be05b8b1282eb) (w 0x2dc482885d1211 0x69e0d388f88797 0xccc460817111f1 0xf340d783cb0cf2))) (q (q (w 0x5c60b988ed07a6 0x69e0b981a711d9 0x39429f81a31219 0x23b40d388c10bca) (w 0x241428888f102e6 0x5c401388f5016e 0x27c40c2883c81cb 0x39441e8a9b0f22)) (q (w 0x68e5d1813882e3 0xf220d7cc7318c5 0x7ac46b86b9065e 0x3ac1a5813d038e) (w 0x1e3436c86f109e2 0x106c251881d0612 0x20f40c287890ee2 0x23b41e783cd01ca)))) (q (q (q (w 0x241401388f502e6 0x9e0d388c1016e 0x2b6c65881af1219 0x9bc197824111ae) (w 0xc245b4822904ea 0x9c02c8069103a 0x6143c687490db2 0x23c40d388c10bca)) (q (w 0x23b4072883d02e2 0x9e05b890502e6 0x2de47e88970e59 0x532072c1e50751) (w 0x15042be417180f6 0x61625e843082e7 0x10c20d3c6af1451 0xcc0a841af8122))) (q (q (w 0x2440a9402d805a 0x5a60b480d884df 0x264a1e5c3570751 0x294509441b81d6) (w 0x14c404e819089ef 0x207616486268e5b 0xfba41ec2f31445 0x734587485d8066)) (q (w 0xe04517489795f6 0x19ec4c548c186fa 0x23c633d8c9c91af 0x1b3247ac1eb1561) (w 0x1fa247ec0e101de 0x212c0058011002a 0x24360698a8491ff 0x255e25484b30021)))))))) (q (q (q (q (q (q (q (w 0x262e4a3800b18fd 0x1a2a4ccc1c90269 0x1a2a4efc67b06be 0x303c11c49e986ba) (w 0x1c94365870b0226 0xa743474a138e52 0x261451b835d062e 0x288e23383f6853b)) (q (w 0x1e6a0bbc21f02ed 0x296e0a7802901e2 0x296c08b8ccb0f35 0x2a344b34a5b99ae) (w 0x2c840888a858e8e 0xdac2a08a9b8cd2 0x2f6412d4aab8786 0x223c332806b1a02))) (q (q (w 0xe3c59f88151176 0xdac555887319ca 0xf241e182d9058a 0x22b410e82210696) (w 0x8760768855043e 0x14fc4f087a30af1 0x228425084cd0cca 0x88c28c8511113a)) (q (w 0x2c0443948ad8cf6 0x2c02555c221023a 0xbac12d4ab18442 0x2143a2888f1686) (w 0x45c40a879b0652 0x1994558887314b6 0x1640248aab1142 0x82c0a7815501f2)))) (q (q (q (w 0x21523cdc21f0442 0x19ec456879b14f2 0x22ec45288b71166 0x1abc35d83310d72) (w 0x2c540bb479b843e 0x13fc45048ad86ae 0xdd456185370a7e 0x296e33d88930442)) (q (w 0x13344f0877d12b1 0x144445086650a7e 0x224c111867b14b6 0x1640e3814c8efb) (w 0x2d0c3a9825b075a 0x2b6c1ba874512f6 0x884199888f05d2 0xd541d74959843e))) (q (q (w 0x22c4474a5b8eb6 0x29e617682e9102a 0x36c3cd877d116d 0xd5c52381768efb) (w 0x36c0a78a47838e 0x5da555ca79116e 0xccc447825b1542 0x2aaa12dc21f0442)) (q (w 0x16453c825b0cd6 0x22cc06d879b1126 0x1df445d88b70d56 0x22744b588a884b7) (w 0x87c558c5191557 0x2ae4523814c9573 0x2152523c79b1126 0xccc0a5820901da))))) (q (q (q (q (w 0xbb41748815111e 0x22cc45b825b148e 0x224c3be88bb0d56 0x22a212dc0db0f36) (w 0xd6c52d880115d6 0x29e40e3820d10aa 0x19ec4ac8151029e 0x1ab445988b71176)) (q (w 0x96c45285170d6e 0x96e06d879b1126 0x28dc3bec177116d 0x19a419489598e82) (w 0x224c110811d1142 0xc8a523c0f90f36 0x21cc110837312b2 0x1e6c44980f9148e))) (q (q (w 0x5dc64c873a8f37 0x36c3cd825a92b3 0x1e6e2508aba84b7 0x17e460a873d0d0d) (w 0xf7c2db4a479152 0x29e6111821f14b7 0xea255cc2eb17fd 0x282c2764abb8396)) (q (w 0x2b76033813c9417 0x1de2580c1ff0785 0x1a4a587c223099a 0x1602589c67b0a7e) (w 0x17e460a4b158946 0x7fc37c4b299152 0x2cfe0ed813c8df3 0x1714241c4830809)))) (q (q (q (w 0x2fb60e9817296bf 0x2c4c2bc8631148d 0x201c3d2867b0a7e 0x1abc55886788c63) (w 0x22943188ab19176 0x22a2318c21f1356 0x302e3478bff8bf2 0x302a60ec6ad0fed)) (q (w 0xd5c0bb86d91002 0x2c3c33d8ab09817 0x87c60588930c62 0xd5c44c88a88c63) (w 0xcc41998893111e 0x96c5e246318c62 0xd5c56d8b2b1176 0xcc4680889306d6))) (q (q (w 0x2ac631888b30442 0x22ec5e2c61b1965 0x2d043c189e10cf6 0x19e428c88a9113a) (w 0x22ea605c4cd0446 0x1ae4355889315b6 0x2ac46054c1f8442 0x18c631888b3183e)) (q (w 0xb6412d83310781 0xc6c449834b06d6 0x226436c8d0115e6 0x223c3e0871704c2) (w 0x17a44548b29184e 0x2aac2e6821f0442 0x87c31885d91166 0xc5c3428c1484c3)))))) (q (q (q (q (q (w 0x1d044b98a37043e 0x18c61308741161e 0x229428c821d1139 0xcc44d5820b0cf2) (w 0x3b412d889310aa 0x87c18d831702ee 0x17341308741146e 0x145c33c421d8c62)) (q (w 0x3ac5d08bae84c3 0x876266821d106a 0x2e22318c20b0785 0x29e445446858a2a) (w 0x96c41a4855913a 0x96e10f8baf0636 0x2c0210ec21d116d 0x11ec2cf4aab865a))) (q (q (w 0x2c0634087789563 0x2f1210ec6690439 0x25644524b0f8bb2 0xdac35285370ab6) (w 0x22dc10e88a1115a 0x3e41b58322915b 0x14242ad8bc90d4a 0x256610e88a10442)) (q (w 0x21cc5c4c5111465 0x22b40f581d9106a 0x1ccc4bd8959114a 0x22dc10e88a102ee) (w 0x174c53c48738d56 0x25664008bd6915b 0xd5c0bb8ba18db2 0x5de45b88731176)))) (q (q (q (w 0x19540e3848f1491 0x16e41a585f70792 0x1e2436c87bd063a 0xf7c0758cfd0f1a) (w 0x22a44528835113a 0x19e428485110a1a 0x87c18385e5065e 0x1ae410e88a10446)) (q (w 0x30d2439c1771126 0x22741ef85d300da 0x144428688a9106a 0x1ae410e88a10cf2) (w 0x21cc44781771126 0x2f161f8842c914b 0x22a445687b71139 0x20d45b487390f7a))) (q (q (w 0x228410f88a50662 0x223c0bb8893043a 0x1a3a0bbc5d910e6 0x22dc2fc887386ae) (w 0x20040bb88b31152 0x17a442a48a58db2 0x173c53c48558b9a 0x22a444e81771166)) (q (w 0x87445086790a1a 0x19ec5ff8686915b 0x22b435788bb116e 0x5dc459832f10aa) (w 0x1b6440087390f7a 0x2ca242ac8a51126 0x22cc45488b70ba2 0x223c39c87bd02ee))))) (q (q (q (q (w 0x96e12d885590aa 0x1df2452c855175d 0x8541e448ad90aa 0x2ae41a582d9102a) (w 0x177c447831704ba 0x22dc59487c10e3e 0x22cc10f82210662 0x96c2e6885502ee)) (q (w 0x20d2110c8ad1126 0x88642a8221175e 0x2441fe83d90859 0x1eec447889d0b72) (w 0x291c3fd85d10b9e 0x22ec2fc867b0d0e 0x19e445b86af1152 0x229441a85110662))) (q (q (w 0x8744508223043e 0x5de11081771166 0x21540bb877d1125 0x876042815482ef) (w 0x2dba10fc1191405 0x143c501422180b2 0x96e1e985a08447 0x1d322d0c3d30e95)) (q (w 0x118430643d387a6 0x16e622c885c88c3 0x13ea10fc50f043d 0x84439644fb8a1a) (w 0x1cb633488c28c1b 0x340a3a5c1cb0fe5 0x10fc3f7474d8cd2 0x1df600288f6887f)))) (q (q (q (w 0x2a923ddc667185d 0x77c5f747ef85e6 0x205614a8ac68fe7 0x11c241ac2e514bd) (w 0x19a419444718a96 0x21763328a0a90ab 0x1df2447c6651625 0x124c238477d80fa)) (q (w 0x10b40198c8c88e3 0x1e5c56288409127 0x18842af86a08f2f 0xce42d08724913b) (w 0x338c349829f0582 0x1de440587510d0e 0x259c3c88a8d130a 0x5dc26686670216))) (q (q (w 0xa7c19c8c5a8b43 0x202c3a8868719c6 0x5dc3c88a8d130a 0x1a1c14f87249143) (w 0x278440387f5187a 0x199c19c83810ef2 0x330434b48a582ee 0x2d4c36683d3114a)) (q (w 0x5dc33380270226 0x14940be815a914b 0x1f2430386130e4e 0xa7c19c83810d92) (w 0x1d443438ce30d26 0x22844c2880b0dee 0x259c3c88a8d156a 0x199c01385a1114a))))))) (q (q (q (q (q (q (w 0xf841ef8a77099a 0x27820adc17707b6 0xfd408586cd07a6 0x9c4bb84e909da) (w 0x136a0bec1770cce 0x1fd43c1868b02b6 0x13341ef83e102fa 0xf4c2fc861682b7)) (q (w 0xa7c331872b0faa 0x1a2c1f983390702 0x338c3498c3d0d0e 0x25dc4d187ff09d2) (w 0x56c26b87831496 0x56e0bb84cd0cce 0x135a0bec2370635 0x13341ef829f8e6e))) (q (q (w 0xfa60bb83e88673 0x16da292c97b10a9 0x259a2d0c31b1a4a 0x1cc239bc137132e) (w 0x2de0bb82ef016e 0x310a398c1070271 0x1407b4855927a 0x1e742a748a1801a)) (q (w 0x17ec2d9454f8e46 0x135a2d9c66107ba 0x42c194472387d2 0x27c422684d68f3b) (w 0xafc30c48a5930a 0x15142a0892c9153 0x220429f888c915b 0x2fe441048ad915a)))) (q (q (q (w 0x22ce25084a71232 0x22de25384a31235 0x259a45dcab10b31 0x166a461c57913b6) (w 0x15e247bc4b70a62 0xafc31f451f8a3e 0x196c6734997856e 0xe3c3fb49db8cbe)) (q (w 0x199c64183a69417 0x10408a4a4786ea 0x140a08ac327064a 0x13fa52fc049009a) (w 0x1e1a53cc55d0242 0x1da41fb4aa587fa 0x151c2a58a2e9563 0x1d6c1d34ab582ee))) (q (q (w 0x5dc35f4ab99002 0xe0bb80028d7f 0x2b2a361c1770d85 0x5dc3664ac582ee) (w 0x2b1e0bb8b528d9b 0x1ca2365c1770d95 0x5dc395472982ee 0x1c960bb87248e57)) (q (w 0x1b8a364c1770d91 0x5dc13f46e382ee 0x23ee0bb88fa84ff 0x1f3a565c177186d) (w 0x5dc51747cf82ee 0xb6e0bb82da945f 0xe12178c17705e1 0x5dc5fd438582ee))))) (q (q (q (q (w 0x23060bb88c09627 0x284a47ec17711f9 0x123c32a417782ee 0x2ca636084dc9427) (w 0x9225a9c5df19bd 0x1ca25b7c6cb0e26 0x3ac58b4baf8d96 0x7642a28afc97df)) (q (w 0x22c1354bfb86f2 0x302e059827297ff 0x1c3235fc6bf0db9 0x54a36ec2390d96) (w 0x1cda386c2090116 0x1faa60ac669020e 0x24cc00a800b0022 0x1a1c2d38778983f))) (q (q (w 0x201c4f8898509ae 0x1994266867b111e 0x30b63668432984f 0x1062617c36d05b5) (w 0x27e261ac49107e6 0x16a41cd49f98f56 0x1b644f08c37863a 0x137e26f878d0f06)) (q (w 0xdac1c78b211065 0x65c0d481989883 0x6a63018a2e832f 0xae139802b04d9) (w 0x310e10c850b0b3d 0xac615882af0331 0x297e08f8a5f0299 0xc5c18c80210db9)))) (q (q (q (w 0x29861268a608dbb 0x316e29e853916e1 0x3452639c66514ad 0xf6c6164c7f86aa) (w 0x19a40838326985b 0xdac3c687491913 0x13741ef893c9917 0x246447f80eb1916)) (q (w 0x110421d85130a2e 0x337a64cc4cd088a 0x249a64ec5f50cde 0x327449985091932) (w 0x3c402984469933 0x212c0aa815301e6 0x90402c806d0b96 0x2a0c579826310d6))) (q (q (w 0x1fe43e087bd0e3e 0x233c2fc83df0462 0x177c4a589471232 0x21542e685d90bba) (w 0x17d416c8c990cf2 0xecc22284410876 0x338a1dac3b7076a 0xc2c4a343b78a7e)) (q (w 0x8c413144479052 0x171402a85c29053 0x1d741fb4af38bea 0x14fc0ad475d96e2) (w 0x34c0aa415b8cf6 0x27ac18d4c9982a6 0x17e409449eb864e 0x3ac09c412986be)))))) (q (q (q (q (q (w 0x328e3008a2e993b 0x1a8a656c6a3129d 0x2c7c33c4cb18d5e 0x55c2ee85c5196f) (w 0x28dc5b44ccb8bea 0xb6411882630e2e 0x10ec22288550b9a 0x177c467806d0882)) (q (w 0x2a8418b4ce39232 0x32da550c23104c6 0x101449986bb0a12 0x17142e18af319be) (w 0x32de22085f519c6 0x24cc35d85131995 0x17d465b85dd19be 0x14960838524996f))) (q (q (w 0x111a558c6cd1561 0xa3c45888b30946 0x32dc47f428f9232 0x111e22284410876) (w 0x22c64d58cdf183d 0xf0c4a5834b1131 0x26ca459c3310d76 0x17e433d8c1f051e)) (q (w 0x233c10a894b1166 0x17744a3831110aa 0x17642ef894f0b9a 0xa1416c8cb11162) (w 0x111c1da828b0bea 0xa3e21d8441088a 0x110421d85f51161 0x1aa44a74311888a)))) (q (q (q (w 0x10ee079814a876b 0x26aa222c10b09d9 0x14453644478bba 0xd5c66187409163) (w 0x192a459c67b064a 0x337c49986b70986 0x2b82325c5f30bea 0xc32027c053009e)) (q (w 0xa3c142830f0c96 0xa1418785d90516 0x337a142c28f0516 0xa142ef830d8bea) (w 0x26ce2ef85c48c97 0xa12325c64b1265 0xdd41da4a6d8bbe 0x10121dac5f506d6))) (q (q (w 0x24f265bc5090a26 0x2c8c4a3894b1166 0x9041328667196e 0x171457985c3129e) (w 0x17d41da85df1966 0xa1414788e50882 0x19ec56142658c96 0x90405783751296)) (q (w 0x23942fa8a6d0b8a 0x9961328537051e 0xa3e2fa8a6d0b91 0x17d414782670b85) (w 0xe9a132c265050a 0x23421742679402 0x1c2147c50f050b 0x45c69840718d7e))))) (q (q (q (q (w 0x1b413143b581e2 0x192e39587d48883 0xeba35fcc5b0af1 0x2bcc12748b3862a) (w 0x17d4145832f0b8a 0x29b666f89328517 0x32b2537ca6f1911 0x2bce2fa836b06ea)) (q (w 0x23941998b571095 0x2264467894b0516 0xa2c472893d06ae 0x99432689471296) (w 0xf1a145c5f30bea 0x21ac26e82131916 0x24f43a180eb07be 0x142448c8927099a))) (q (q (w 0x252c18689330a26 0x19e413283111096 0x145c53642658516 0xc4614586790bea) (w 0x115e07584571911 0x1424493894b06ae 0xc44425830d1266 0x2394579828b0cf2)) (q (w 0x1aec536426584ca 0x2b6a145c2650bea 0x17d42e283118482 0x19ec57588010e92) (w 0x23941ab86ad129e 0x24cc35b89470516 0x24f4132894b061a 0xa2e114827484cb)))) (q (q (q (w 0x233c48c8af7128d 0x9942ef85dd0bb2 0x15e2132c93d1296 0x17ce250830d8a7e) (w 0x28ba2facc71075d 0x14d22fdc5fd0bf6 0x19941ba810711de 0x19365a28b408bfb)) (q (w 0x2ae4575484b8d0e 0x16dc02c828a90d7 0x3ac5fb428b8846 0x23961ef8c50919f) (w 0x246601080cf175d 0x16da3e4c6c90f91 0x2b1a119c23307ce 0x1a222dbc725048a))) (q (q (w 0x28bc493c67f06a2 0xd6417283a69267 0x1b7e36f8724927b 0x1c3a1e5c1eb0795) (w 0x18da4a3c2490dc6 0xdbc394494b8bfe 0x1334452436f86ee 0x29b60788bbc929f)) (q (w 0x2b1a21dc0850875 0x94c1924ab98226 0xc3724af3874e 0x9143654115822a) (w 0x27be1ef89ee8dcb 0x2b1a5dec1ed07d5 0x41409c4c7181de 0x44c366405d80ba))))))))) (q (q (q (q (q (q (q (q (w 0x181630286889917 0x32b621983e509ad 0x32de29785311819 0x97a661c06704c5) (w 0x9042e34ccb808a 0x7e4109888299c7 0x33be0b281bc99cf 0x9fe1b0827f0e9d)) (q (w 0xd861a98235063d 0x27821acc3590c09 0x17bc4f0433b8676 0x11bc31b46058be2) (w 0x1a04219446788ce 0x1a6434b846f0d03 0x8c4115898e8e9f 0x340e1c087249a03))) (q (q (w 0x96a684c0a500ad 0xb74392425b8e4e 0xd4418b42dd85c6 0x344619083a68e4f) (w 0x332a689c20110a5 0xec12f403f807e 0xee01f84ef0082 0x13ba01fc5411115)) (q (w 0x42c1934ccb8216 0xe2613283889a2b 0x298a148c2650521 0x9944e04a6384ca) (w 0x2cee1328b3a9383 0x1eaa307c2650c1d 0x9944e347ab84ca 0x29a61328a68938f)))) (q (q (q (w 0x1c6a005c2650015 0x9945fc471b84ca 0x46132801097f3 0x315200ac2650029) (w 0x9941804c5584ca 0x32861328ca08603 0x3392359c2650d65 0x9946764ce584ca)) (q (w 0x20f6132883c99db 0x1be24abc26512ad 0x9944fc46f984ca 0x27e608b87c484cb) (w 0x81c4194d1b829e 0x219268fc9d5108a 0x1ca2690c20b0432 0xdec2a74d2786e2))) (q (q (w 0x2ad22a7c8c1145e 0x543e24d2d8702 0x12a44ab800b1a67 0x12a46084d358966) (w 0x7e44364c118966 0x7e44084d3791ce 0x23fa604cc090406 0x27c45a04d398a5e)) (q (w 0x11b423484189a77 0x2194103885288d3 0xbec1c44ce799ce 0x1b7269ec3c30792) (w 0x543d04d3f853a 0x20f41e34d418016 0x7fc50c4d438712 0xe4e1c982909433))))) (q (q (q (q (w 0x34ca6a2c08b1041 0xe9a699c00b0022 0x351e18b86dd052a 0x35261a683530e51) (w 0x13ba6a5c0eb1089 0x3b44184d4d87ea 0x3ac4234d4f81d6 0x5145e284ee9aa3)) (q (w 0x44c6a6414581f2 0x29446898864978b 0x7d40fe881094a3 0x214c10488129023) (w 0x22c0aa48119022 0x28d651a88589a27 0x16ea6a6c74d1061 0xd946a14d538bf2))) (q (q (w 0x350e35a8d3d06c6 0x1faa02dc05b0275 0x21e26aac0f101e6 0xa426abca1903ea) (w 0x23f426e4d5982ca 0x7ec10988789ab7 0x864106885a9abb 0x3586253881a9abf)) (q (w 0x2c00a8011002d 0x26fe28a89be802f 0x358e43f8b411109 0xd4c6b2c235062d) (w 0x33ee2528cfa9acf 0x186445483710649 0x35060088d409153 0x283e507826f123d)))) (q (q (q (w 0x52a6b4c2bd0491 0x27026b5c0790236 0x2aac1e48d6d85f6 0x5c628a81709557) (w 0x1b32616c3e11859 0x1a5206fc0df01d2 0x2444df4d6f8c2a 0x2c061e98b00937f)) (q (w 0x18e2615cc2b074d 0x3bc5d746158c2a 0xf4c3bc4d7181c2 0x35d62338ab09ae7) (w 0x35de015823f04d9 0xf7c61686cd1601 0xbcc3d54b0187c2 0x2bec1af8a869af3))) (q (q (w 0x35ee28b814e950f 0x177c5afcb5f0b8d 0x35fe28989ec9afb 0x2a7a6bdc20d1af5) (w 0x121254fc4cd192a 0x35fa242c67b06b6 0x14641374c958d5a 0xd6c3268bd69b03)) (q (w 0x361630f85c49b07 0x133426e8ba31325 0x2c560f68b149b0f 0x3626088854112cd) (w 0x362e2a081d91991 0x4446684d8d8222 0x363e261859e99a3 0x29120b6c16d197d)))))) (q (q (q (q (q (w 0x259a522cb410942 0x364629f887b90f6 0x267a3dcc7b90f21 0x13ca6c9c74113e2) (w 0x71c6644d9587e2 0x19343454d9781f2 0x179435b86788c9b 0x8046b58d1a9b33)) (q (w 0x366e4d285349a37 0x36762ef86231965 0x1ffc35c8b0b1269 0x292c1a589d51556) (w 0x360c5a0864d11be 0x56c45388651106 0x360e53b867b099a 0x367e04280790f89))) (q (q (w 0x36863d681171109 0x53a6d1c0f91b16 0xf642184da59b42 0x36a603c8d7c9b4f) (w 0x2d02642c6691909 0x9041384dab93e6 0x36be0228ab09b5b 0x328a6d8c9770e99)) (q (w 0x1411f4ca38bfe 0x36b26d9c2a31afa 0x36cc1394dad8452 0x14c400a4db384e2) (w 0x290426b4db58a5e 0x292c32e82a69483 0xa9e2fc84d71482 0x7626e801d0345)))) (q (q (q (w 0x13345a089c91789 0x19743ff86868347 0xf9426b8a411496 0xfd44bc46038c06) (w 0x4ea4bcc669178a 0x1dc421049c998ae 0x36de28b8d9898af 0x27b2520c3df1481)) (q (w 0xb2c6c24db98a32 0x361610987ab078e 0x1d026ddc5df1355 0x13341ba832717aa) (w 0xdde1bb8c2a97ab 0x17e4615c4cd09e9 0x292c3ff88729b7b 0x3bc6ba4dbf95f6))) (q (q (w 0xc64277804501c2 0x1b644bb87dd0652 0x20043fa87fd0e92 0x35d62fc84cd15d6) (w 0x259c1b884670a9d 0x37061938d6709de 0x36f46ba865d198d 0x1f746e04dc386ae)) (q (w 0x1ff43a486d912ee 0x21cc26688010fea 0x35d433e8dc307ca 0x37062fc83571b7a) (w 0x30ae2fc83571855 0x35ec66c81170fc9 0x1e466a4dc38a2e 0x28c46e180f10fca))))) (q (q (q (q (w 0x1d0c4448a5110da 0x145c2ba895314ee 0x3e46de8d749b87 0x145c2ba8a51029e) (w 0x36f448f4dc5804e 0x2eec438820d174e 0x13342fc8dbf1b8a 0xd5c57587f51346)) (q (w 0x185616f86149777 0x2eec6e2c0db1655 0x283a5ddc3571b86 0x8346e080f91856) (w 0x254c2fc8dbf10e2 0x13340138bbb0cf6 0x17c09c4a0f8aea 0x13341ef8be49777))) (q (q (w 0x1adc5ab884c9b7f 0x35d60138d749b87 0x35d456d811316dd 0x214430a8d759856) (w 0x94407580e101de 0x1f7440087490bf2 0xd5c57580270ffa 0x371e2fc84cd1592)) (q (w 0x371c33d8b5710a1 0x1adc3568a0f1b86 0xdd422b4a0f8cd2 0x35d222bc953109a) (w 0x9c12880e101de 0x185440087490cca 0x19ec57587fd0fba 0xd5c59585f906ae)))) (q (q (q (w 0x19a40838dc08c2b 0x9c22b861510a2 0x15d41ab8a0f0666 0x36ca22bc6b70d5a) (w 0x87468d4a0f9b52 0xf9c5b7421d8402 0x13741d38041056e 0x1d5456d83271a2a)) (q (w 0x1cec51b897b1496 0x87406d83190e66 0x13341ba89af1116 0x2554332890904a2) (w 0x3c46cf421d8a2e 0x83428b81531af6 0x27e608d89f89a37 0x346c1ba89af1116))) (q (q (w 0x87440b820d1462 0x8764aa86650a2e 0x1b1e64486c70e81 0x26be42780eb06ea) (w 0x115c4aa84cd043a 0xccc4d7421d8d5a 0x133422b8955043a 0x28c46d0421d8d5a)) (q (w 0x35446bd8d6b0a2e 0x115e44281fb01b6 0x268c3aa8801166d 0xc643998a370db2) (w 0x1d0c4338457135f 0x1adc49f837514ee 0x250c33d866506ae 0x364c64444578d5a))))))) (q (q (q (q (q (q (w 0xccc6a8884706ea 0x8744a0894308ae 0x2004439421d8d5a 0x346e02987c488af) (w 0x151c6bac25b0ef1 0x241c3a083db0a96 0x19ec266832717aa 0x28dc69f4bd586ea)) (q (w 0x30a41b881769a7f 0x261414e8327062e 0x1e643c887490db2 0x1b646a34da986ae) (w 0x42c4ac8d478eb6 0xd5c1ba8bd50226 0x1de44a7825a97ab 0x241c3a0854b0a8e))) (q (q (w 0x133433d8375064e 0x36ce525899e84b7 0x371e2788dc38e76 0x351c47e83d30efd) (w 0x133407083750226 0x19ec332802706ae 0x20343aa8b369b93 0xc646a38a371002)) (q (w 0xd5c1ba81130216 0x1f1259bc67b0cca 0x45c3e94dcb9462 0x30d42194dcd8236) (w 0x2de433e88fd0eda 0x180c1ef864d0346 0x16c44394dcf899a 0x28dc4c28b79062e)))) (q (q (q (w 0x11b46d745b186ae 0x133427789670652 0x2bb451185789b5f 0x2e44414dd198b6) (w 0x195c58e40b99272 0x259a58ecd8b03b2 0x1994574cbd715d2 0x2e44568b1d111a)) (q (w 0x9d205cc4cd09c6 0xc9c16c87410dfe 0x19a41ba8085148e 0x250a37fc9390fd6) (w 0xd5c0ad8b2b1b9e 0x2ba629f8ae89ba7 0x2cac6eac0e11b5d 0x16c400c87410f22))) (q (q (w 0x374c57489430fa6 0x45c37f866906ae 0x179435580b90236 0x3e4013833306ae) (w 0x1bfe2a08b1c8173 0x24bc49a86691b81 0x373c3c2891a95d3 0x1d0c595886d01b6)) (q (w 0x2c7601383571112 0x25dc5038dd509b5 0x20043fa87fb0e92 0x36f4153887307ce) (w 0x1bfc0138b1d0bf2 0x252a6eac4cd06ae 0x10cc3a087d91152 0x128447e8d3f0faa))))) (q (q (q (q (w 0x245423683f50a72 0x36a43c284ef12ce 0x6443380db01c2 0x46c6d187431656) (w 0x9446ea8885127e 0xd5c07c86ff004e 0x2ba433486ff899a 0x3e405c86bd0d22)) (q (w 0x2e6013821d073e 0x1de418b85a90d11 0x244a344ca37130a 0x90413980910c9a) (w 0x1d041d38adb05b2 0x19ec1ba86890eaa 0x133449789390cd2 0x37140a848a986ae))) (q (q (w 0xd5c48f85190122 0x366c5eb494b8666 0x252c6cdc53f1a7f 0x19a401383571ba6) (w 0xe7c35e85e51152 0x252e05c8333043a 0x9ba5c1c76d1705 0x29446158913138a)) (q (w 0x24d457481110e86 0x9be0968027125e 0xf7c1538d8d1639 0x7b46694ae9899a) (w 0x358c698882099a7 0x358c28c8d189ac7 0x281c26d80db19a6 0x2c742fc88730ff6)))) (q (q (q (w 0x2ba65748333099a 0x2ba258ec98510e5 0xeaa574cdd50222 0x209c45b81ed05da) (w 0x219c06d8d310f0a 0x36343a18b2b110a 0xd5c2668ae9127e 0x9bc3348ae98666)) (q (w 0xccc05c894b0d56 0x2d5c42240b9843a 0x1afa137c0b9043a 0x44c47e8ac7092a) (w 0x16ac4f0867d1b5e 0x20043fa86d9062e 0x21342fc82a710e6 0x373c12b88510d56))) (q (q (w 0x1e9440380e101de 0x16c459587410f22 0x180c5ab802706ae 0x2d5c4238669099a) (w 0x247205cc0b904de 0x3b454f426f9b02 0xafc24c87ce8d7f 0x1a646398c350af2)) (q (w 0x1dc43d28adb1ace 0x27c43a486d91346 0x2d043c687830f12 0x14fc48484cd07be) (w 0x7d413787cf86ea 0x1afc07c8ad110de 0x1af44aa86291b22 0x250410e8937073e)))))) (q (q (q (q (q (w 0x256a137c0b90666 0x1afe1fa8979007a 0xdb41b886df00dd 0x1f141938d670032) (w 0x46c08b87490db2 0xa7c445878d03da 0x1afc6c58b41148a 0x94426683df0942)) (q (w 0x2ed2037c0f9025a 0x150441683f1094e 0x222c0e38209191a 0x138c3c28ba71796) (w 0x24428c85e901f2 0x224c0798d1a8d7f 0x14642f486bf01a6 0x28e463f46bf8122))) (q (q (w 0x1afc48e46df95f6 0x21bc4a0806f0d7f 0x1f124a5c4cd0dbe 0x10641da83f109ee) (w 0x1643b8843b105a 0x1e240e381ed1116 0x2d045228d8d053e 0x1b7c43783df0942)) (q (w 0x2b445e1429f899a 0x7d41f884a71116 0x54c449882d038e 0x146404881510e1a) (w 0x252c14f891d0bd2 0x9bc5c286df10de 0x250410e8937099a 0x9be33483330172)))) (q (q (q (w 0xdc451b8361145d 0x41c53d436186da 0x7ac20cc4cd01d6 0x24dc137884f09ef) (w 0x10ea05cc21d0172 0x351c406421d83ea 0x36441ba82570082 0xd5c59580e1153a)) (q (w 0x21945288a3084df 0xe761ce8c7e8877 0x148c3da80f110b5 0x36c1af89a88e1b) (w 0x214518815510b6 0x80408d81170f6a 0x1ab44758a7710f2 0x252e26686bb0a2e))) (q (q (w 0x10ea4bcc3df054d 0x1fac33d85230cd6 0x29dc441811b022e 0x252c46f86af1272) (w 0x10ee05c82511372 0x21403c870d029d 0x29dc43c89d70402 0x145c35688eb0cf6)) (q (w 0x135a386c2510d76 0x252e2668b7f15ae 0x270c68b80791aa9 0x19ec29188650cd6) (w 0x1abc49c8a771106 0x26e421d870d11be 0x18fa03cc0b904a2 0x3ac6e3443b85b2))))) (q (q (q (q (w 0x13342fc8ac88a47 0x238431fc67b01d6 0x1adc47386ad11d6 0x1e435d80b91076) (w 0x2b242fc892e8e1b 0x1ae449c89350cf6 0x1c3446f8d4b0d5e 0x1e603c80b9099a)) (q (w 0x72386c35f1359 0x1b243848239004a 0x2e403c89ba803b 0x1b261a58bfc80f3) (w 0xe12384c2bd0709 0xca42bb835d132e 0x15de644841b09e2 0xd4416087c90c0d))) (q (q (w 0x223c4b188db07be 0x135c345868713d2 0x26144a7880b174e 0x1e4454681c713e2) (w 0x1e3c4b38cc901b6 0x1f2629f867b099a 0x236c42d8d571b01 0x3e453b815b0e86)) (q (w 0x944502883b0f92 0x41c3c747c991d6 0x1f244dcc0eb1353 0x1af447586290a7e) (w 0x1e405c88e90aea 0x12845d388da8f93 0x332446180db038e 0xa9a51cc4cd0f1e)))) (q (q (q (w 0x28c2522c8e11522 0x3b442d8d570cd6 0x29162038a4494a3 0x2b5e47388e9099a) (w 0x10b447083d9054d 0x2b5c46d85e90a32 0x1e0c4bb84ef07e2 0x1ed40428a5109b6)) (q (w 0x150443c811b022e 0x23a426680f91472 0x20ec1288a0511ce 0x164548894a94a3) (w 0x206c3c2814b11b6 0x3b4698885b1aae 0x21e435588e701b6 0x1aac52288e69297))) (q (q (w 0xb41f74a45899a 0x1464048842d08a2 0xfc452288db0bd2 0x136c3c1897709de) (w 0x133451c85411296 0x2832016c6ab11ce 0x285c0e381fd1ac2 0x236c28c809102a6)) (q (w 0xb40888879148a 0x944502883b14a2 0x1aac47388e900f2 0x259a016c0b90f92) (w 0x1e945f681070aee 0x1bc436c89770fba 0x1e0c3c489f10e92 0xb407584db0f1a)))))))) (q (q (q (q (q (q (q (w 0x1f2434886ab11ce 0x1e405c84cd11d2 0x223c3168686805b 0x2e9c6a244518cf6) (w 0x184c55845778296 0x75c0878a2b11e2 0x13345d3857710fe 0x223c3168ac8821f)) (q (w 0x1f923e4c4cd0cf6 0x3cc07889c30236 0x21b428c8091174e 0x1d0c4448a191236) (w 0x21344a98a7702b6 0x33e45ad494b865e 0x2e9c44980db07e2 0xa9c5a685e90a32))) (q (q (w 0x1f4c04289430bf2 0x22b40ff811b022e 0x3e426684e30a7e 0x202c228891e854f) (w 0x71c2508ba7130a 0x230c06d8791151a 0xa9c3c789671992 0x1ca2153c0f9099a)) (q (w 0x129c14e81ef0e0e 0x230c1c0837d0f22 0x114648389671992 0x214453b853f0e86) (w 0x2e426680f9054e 0xb435786b91296 0x25e44a142a780f2 0x360448f84cd0e0f)))) (q (q (q (w 0x138c29f88ad03fe 0x15da50bc6af065e 0x36c0e384a1094e 0x13343c78cc91186) (w 0x17e44f887229473 0x15e44c487a50bfe 0x3bc2bb88b7148b 0x15e22bbcd8101b6)) (q (w 0x27c44d187a50f92 0x1f2626684db0f06 0x13340ff81130aed 0x28622bbc0e1065e) (w 0x3bc2bb810f0222 0x1f2406d80e101da 0xcbc51c867b02b6 0x3604383891e821f))) (q (q (w 0x43c088888d03fe 0xcbc2668a171472 0x1e401686b90d5e 0x29dc2668450821f) (w 0x28aa228c7430a7e 0x133425381ef1446 0x1b0c3b48703148a 0x3bc228811311fa)) (q (w 0x14fc3e4874301c2 0x214453b815b0cf6 0x13344a582a7021e 0x1ae435780790172) (w 0x2502087c027005a 0x1e444f884cd1682 0x2bec43786bf054f 0x3e44b3879113e2))))) (q (q (q (q (w 0xb435c8951099a 0x43c4e7853f109e 0x135a228c0790172 0x15e43d289f11602) (w 0x13a45e2810b07e6 0x133425082a712ce 0x21ba2bbc53f004e 0x270c105888b112e)) (q (w 0x247428c80911b02 0x213c29f84510aee 0x133408789cf12a2 0x1ae419780790172) (w 0x14fc4d4410f805a 0x1f22228c0eb12a6 0x129c2c046bf8a7e 0x1b24278470783d2))) (q (q (w 0x20bc18282031912 0x114435f888d0e0e 0x1d2436c87a517da 0x133426d878d13e2) (w 0x32ba228c0eb065e 0x20b419485e9060a 0xa9c0f48749123a 0x41c4b38c150f32)) (q (w 0x11444e782a78a7e 0x1abc35c810f01d6 0x1e405c802d065e 0x1a243a0402d8cd2) (w 0xd5c266825b064e 0x1e61ba867b0cca 0xd5c266864d17a9 0x374205cc67b0cca)))) (q (q (q (w 0x44c3618ac70ec6 0x1d043c887a51b5e 0x38426685b10c06 0x43e1ab8b2b01de) (w 0x15e212dc3b10d49 0x230a1d8c4db13e6 0x19422d8c5410222 0x223c34385790c22)) (q (w 0x2c82328c67b0a7e 0x29ec3c6819d0e92 0x3ac26684db0f1e 0x2e441d41018202) (w 0x36da05cc02704a2 0x14c447f46898666 0x16742cf85570d93 0x271441884bd197a))) (q (q (w 0x20ec05c86df1082 0x2f5205cc575099a 0x9c12883571b7e 0x259a3b1c0eb0cca) (w 0xd441ae8c891a5a 0x1e0c5f2874912ee 0x13344d38a910f1a 0x101c08380eb0cca)) (q (w 0x1f2430188e08f93 0x2e401384cd0ec6 0x1e2301c02d0d12 0x14dc6754763820e) (w 0x144c25e81070b3a 0x3ac3018b5711b6 0x2e6344802d0172 0x23ac07583571b8d)))))) (q (q (q (q (q (w 0x2e634480b910a2 0x20ec419811100f1 0x9c3b14603804e 0x2c842a68a848f93) (w 0x1f2443c81070706 0x240a2a6c6650c06 0x2234075860386ae 0x2e42a6885111d6)) (q (w 0x144c67f40b98d12 0x2e658780b88f93 0x12166a784851061 0x20ec24281fb0a99) (w 0x2e434484cd10a2 0x1b7c3b18870890b 0x7ec24284cd004e 0x1bc420d47638172))) (q (q (w 0x1d8c42d8afb0f1a 0x2e40e384cd03f6 0x180c44640b9890a 0x3ac05c854d11d6) (w 0x2e65878689090a 0x3ac26683a10d8d 0x1334242c52314f6 0x31fa2a6c10701d6)) (q (w 0x15344274603946e 0x2e605c88e90d12 0x20ec363c5170551 0x1b1e19986c68ec7) (w 0x18546e44897805a 0x944426885100f2 0x185459b48b7804e 0x213442888b700f2)))) (q (q (q (w 0x1e60138251112e 0x16742cc84b31a71 0x27142b181fb197a 0x44461588331082) (w 0x19a401385751b82 0x211c26686df1062 0x1e444b884d005a 0x1e4502876280f3)) (q (w 0x1e605c802d04a2 0xb403c86c7109d 0x5be2b1816e80f3 0x25dc1948b3d0e99) (w 0x1e0c2ef87490c2b 0x133420389a70f1a 0x1b1e083866901d6 0x21e236fc4b31819))) (q (q (w 0x227465b816f0202 0x370c278835f10b6 0x23ac36388db0a26 0x239c075802d0c7e) (w 0x2e403c8b570cd2 0xca415e801c8173 0xd441ae8b691912 0x2e42918dc31b26)) (q (w 0x9442668669020e 0x260200ec07901d6 0x121205cc1d106e6 0x3ac00e88e9020e) (w 0x214200ec4cd00f2 0x373c5954079961e 0x1bfc574448586ae 0x1bfe1998db88d8f))))) (q (q (q (q (w 0x22a45878dbd1269 0xd5c42289130666 0x195c24247638bbe 0xd5c01384cd0c9a) (w 0x43e334810e890b 0x12160138763090a 0x101c37f810f1089 0x43e013802d090a)) (q (w 0x211c6e98b0f0d8d 0x24bc013866904de 0x2452137c251021e 0x1b1e42384858dfe) (w 0x2d5c016810f04de 0x25e4473410f803a 0x184444788eb161e 0x1e0c4d185df19be))) (q (q (w 0x7446f84cd1682 0x9445028db911b6 0x2384087802d1076 0xd74384426f821e) (w 0x1d245e68c890652 0x1e3c3c68a4b0a7e 0x3ac083810109b6 0x43c46f866904de)) (q (w 0xa7a080c01d099a 0xa7a037c95100de 0xccc6c887cf01f2 0x247400e89370cd2) (w 0x23a4016884f0dfe 0x2c3c037410f8202 0x7449b810f12aa 0x1bfc48e833311d2)))) (q (q (q (w 0x404334802d109e 0x43e587895480df 0x1be080806f1281 0xf94236853906c1) (w 0x2e9460a89810dd2 0x19a4083841b1b0e 0x1bc0f580eb1212 0x74080893711d2)) (q (w 0x2cea00ec1011282 0x406555806f9af2 0x9be1098d850791 0x353c418835f09bd) (w 0x27041b18b5c853f 0x20cc59d82fb107a 0x133433d829f14ee 0x350a17dc83707be))) (q (q (w 0x197409443618426 0xd846a78831053e 0xbec4288b0f109a 0xf7c26689ab106e) (w 0x40214fc32f0bbe 0x29dc6c1888313aa 0x34f2080c8a7065e 0xe7c52782fb8f56)) (q (w 0xd7c1cd81288ec7 0x1d8c432812981da 0x2c3c6ce89350bf2 0x229c42281011272) (w 0x19a419783df053e 0x4044e282a88203 0x40600e802d065e 0xa7e10587ab0791))))))) (q (q (q (w 0x290c14585f71425 0x21c4076835f186e 0x2c3c30f88bd053e 0xcbc183865119be) (w 0x1dc43c686d907be 0x292c3ff87890f7a 0x1e0c4d189f10f4a 0x1d8e26685df1682)) (q (w 0x96a17dc20b05f5 0x11d44b38d3d0a6e 0x2b1c444810b03fe 0x19f411b8b71190a) (w 0x30dc26f831d194e 0xbec43680ed06be 0x56c0d189531b3a 0xb43b188b50cd2))) (q (w 0x1b64013801d065e 0x1ef43c189770f1a 0x2d043c48771186a 0x1334080897907be) (w 0x138c20385df08ee 0x15d400e832f005a 0x1a38202 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,981897982155915292),(14,864784044302073943),(19,67),(20,7969822190145161576581),(21,8560118009301034123397),(22,1157518020081156183),(26,108312969494662),(29,6937316980619277223369842771656711),(31,711636917355798615),(35,4503229785279919867520021058207892),(37,15570378887),(39,628940642682630719701058314375),(45,10330320810210796642311),(46,10330568516986596392967),(55,633883637758609121719283343517),(56,178283313818643190094904737796),(60,132501352726552),(64,70124486732194071404748933),(87,13356032126),(89,13356032097),(91,18610368442077862137924355328336510980),(92,531460492238200854),(104,15237379914348661735443),(111,1842008533156143110),(114,11806353092076257116189),(128,418461516121499663597065396248),(135,16174268540),(138,51509978373944357292772984349700177924),(148,37783101313563761207443485),(154,1261025489796145174),(162,465544829636971239326060838634037904597074),(171,14497161351),(173,572025878663061577),(180,986374640124461203),(182,557139212270719283052967755910),(183,77380661308244735986753693),(184,68009493665100585403318407),(185,1585320400987095071),(186,132505648242841),(187,3456776136663732670424807779802353640602222596),(190,169331568836613),(194,72846340934460285912645768),(203,67405731857672160349945996),(209,418461516121499663596461301784),(210,77380661308242536426627217),(211,9482707449202274214062),(212,20771398479259925572409333558976823340),(213,67405731727066671241920652),(215,70125667467947571225632921),(216,15973531687),(258,122060287959175),(270,55616823417928518548504709),(271,118210990121107),(272,1261096415543894036),(273,118210990121110),(281,13134550210374361489413),(284,10773348923201055662084),(286,11275640964),(287,11544076420),(292,1324083581899038726),(295,95668787273862),(299,14093884498192760496193),(301,9445881505703014146225),(304,1153049063056670873),(306,633893309312739995191453434013),(307,1391648023146627120),(311,5192893615759762623600554103029917),(319,307041168638452088749129302044),(322,70125667467947571359719569),(325,3969979134355195467393028803295029492837851204),(327,70125630574459423940616337),(328,102266259734690),(331,14020088513049668231213),(334,27985420333),(335,633883637574105654933947916441),(339,32071357780140288589717657383851991060),(340,140751985377449),(342,7969822190145161576469),(344,8744747577974843482260),(358,25568772116),(360,70125667467947571359850649),(365,14905446628855839596585),(366,14610330271413866733609),(368,981902380337037398),(376,277330607695589446404865884176),(381,5192928266292323154414932445077657),(382,633898146676301985933656662152),(384,1085473625552068770),(390,1585336894333050960),(392,170435510526017),(412,3837377678728076271624),(413,15237542083521692540987),(415,1270082716897075218),(416,15495814495159450034202),(419,1396185711392595990),(428,14020088513049668362285),(432,77077322904561673680732317),(435,227055460081734),(436,12685009052),(439,14905541226988472623148),(443,945882908765622199109221318703),(450,311992928795602618697247981598),(452,1148524020670759074),(457,9408699767386824523935),(460,139650863194270),(461,4612172461617533386772),(462,68726725025821),(469,3579028674007997480992),(472,436900846405025812),(474,55616823417928518548480145),(475,14093884498192760496190),(485,11806479210458210877465),(489,27381235811),(490,887298196832829572),(491,896305396087570564),(500,247610980104290664207699984388),(501,11806208975237504303121),(502,13423386756),(503,13691822212),(507,1468216364308684806),(508,1153040265353109657),(514,963883583378350214),(524,5838733337),(525,153937466621977),(537,15053020595190753755202),(539,923326993851793540),(541,13577600837514064363600),(542,932334193106534532),(543,557135889458790364289495687303),(544,89464347903039054343864345),(545,986377388634980484),(546,12618104422856248672275),(547,123708548587673),(550,1711436586065436741),(552,5152326308883287629132156031918105),(554,9445818464106941358256),(555,237502901092417),(557,25569148996),(559,11806208974137992675345),(560,16108069005),(563,13577312604388730724423),(564,12101532538946816909380),(565,572025878663061574),(568,15237582624165011775561),(570,77380661164109754017243289),(577,1076477972109123718),(578,1153014423607869512),(580,4353724369460120518678),(581,131401304367238),(586,123314603042287727034376258),(590,11806425149670160670752),(611,2398355979149968146454),(620,29319919505397767492337684),(629,1540282755446259734),(632,20670021657),(634,4612172462717984645180),(635,53332152950809),(636,58337681405931764137058449),(637,118211258949768),(655,1585320401255948368),(657,5838962713),(658,227054989918233),(661,9445746396066468855963),(666,1720444885033271361),(678,5839003673),(679,17614218290707897049534109230584676396),(692,7969862720892540469396),(699,314474251032835209762767036489),(720,3837377684774584614932),(728,531478088182792223),(729,107598567378292547061915721),(731,2150098843603384418182525842767876),(732,14832672917),(735,1008925627435770008),(761,12987079847173117632585),(762,3579091724402780667936),(765,2292182188181463838263381710028846),(766,4686035996358532931609),(769,27984928797),(770,227057070858322),(771,13429734148748914294828),(773,16108069036),(774,8301958157414907936913),(775,9445818464106941120684),(778,1022632172760564963619236945942),(779,1648379043718479918),(780,1648386740299874350),(787,1144046262788145326),(792,77378373754336014710841497),(799,4686036006804833099801),(801,27984887844),(805,1652879341253935148),(806,4612235513112767832124),(807,1157564750667579456),(808,63478344985966288367404283769838641239),(817,1927607718643515474),(826,8321835045),(832,123315119627687931564097602),(833,14093884494344268267579),(834,68009493773195773224362132),(836,132506252026009),(844,1720444884026638398),(845,38387453479834795660148768),(857,1148550409084084386),(863,4686036006804564664340),(864,13422788677),(865,1769950938648330244),(866,6936768500367971418221),(867,1153014420050870296),(868,68010231796101449700802584),(869,1823994134176776196),(870,1842008532686258180),(871,15348222541916635971606),(872,3449113),(873,18857885716),(874,117659019165733),(875,187475122028604),(876,3547445),(877,227057070293014),(878,762601289780525072966471532550),(879,68010121075104613750276160),(881,1769972931565568044),(882,14942159959822749024260),(885,1445673074249859080),(887,3514649),(888,3547417),(891,3318043),(892,477901681466873220910678270105),(893,3514653),(894,3547421),(895,140750978621593),(896,193528073035870),(899,1585329197751148561),(900,311992928795602618697113722910),(901,3252517),(902,572025877655953433),(904,3252519),(908,3449129),(909,633902376256405123706014400657),(910,3137893),(911,3547433),(912,15237560078127516311578),(913,6896266878035208551691605457813508),(914,1783483730447679532),(915,169333179768868),(916,1819512527466643500),(917,1842030525603495980),(918,170430141308959),(920,1261055726097432584),(922,5192891141994123632034088530215056),(923,35666780058348179494715412),(926,3121509),(927,1013428677844263110),(929,1024029),(932,3547447),(933,391848904930615325),(934,1540278906820018201),(935,67798375979971741657494453086925111358),(936,25502392427),(941,3547457),(942,262470492037476336092599304198),(943,37783101313559910164987921),(944,2150183033198643116711202311913476),(946,3252585),(947,3318087),(951,3023177),(952,3481929),(953,1441240395807178812),(955,8389099545),(956,1878068122742440018),(957,11474406286437630132246),(958,110513268007047),(959,1945622117152997458),(960,3318111),(962,7416352313389977116820),(963,1013430327178879174),(965,4612140927074628345885),(967,531476438914875412),(969,1711436586065731629),(971,900803498021822473),(973,34155991763769906499420168),(974,1396180761509675027),(975,80273342496875),(976,756685010740740136),(979,27649523732),(981,869298643609600157),(982,80273342496868),(984,729663412976517220),(985,900800198816596040),(986,864771401797632064),(987,14430052520),(988,1544794052796129348),(989,170432825532463),(990,3481957),(994,80273342496892),(996,9445818456959444656288),(998,2271899778577775274351287710793772),(1000,1783487032539594798),(1001,1143994578694602878),(1003,15200626083974682902576),(1005,77378373754333815083688096),(1006,3481969),(1007,196271214460957),(1009,13422338053),(1010,1080944183911415920),(1011,963850593599782998),(1012,684627416702812184),(1013,1008886589873487968),(1014,657604719426961424),(1015,633895424932924320242417828000),(1016,169331569008660),(1017,436893148883689497),(1019,1153061707440439455),(1020,13134568226422339960873),(1025,3137877),(1026,169331569164329),(1032,725163654659670032),(1034,114861087508177387602190381),(1035,10469515325),(1038,1144046262788145329),(1039,229254952878121),(1044,10920940921525859852296),(1050,563012080190726176),(1054,869296994543542434),(1055,89467889907615574369050641),(1061,4612235516962333671497),(1066,119860593524836),(1070,115465033918161135642271766),(1071,29058629668),(1077,309521886228262374873621823536),(1081,208915598770241),(1082,711649014467035166),(1085,4686004471161141338134),(1086,689133764974657566),(1095,14093884498193632993367),(1097,8560262138234951344264),(1100,563012082606768169),(1102,140754602959055),(1104,10470203527),(1106,1878069772278186061),(1110,1144031963700273247),(1112,7969822193993922060423),(1113,11806208967540654473237),(1117,9445746396616225054880),(1120,314468809833471633322033012780),(1127,27984887833),(1131,4686036004055785652256),(1132,238052186767382),(1138,186923755462729),(1143,210564396072982),(1144,38388006990268139364401184),(1145,68010268698602297154412704),(1146,711652310518341665),(1147,77380144799411770892746909),(1149,8052963399303364416785811996065796),(1150,224854557237254),(1151,981897982155882520),(1152,900806791725064255),(1153,391848905735921684),(1155,4686004471161141313558),(1157,15680218908594258329636),(1158,8191075032088595030158),(1159,11400641839687277518884),(1164,2150098843603384418180325745795078),(1171,208915598770235),(1177,63140865368411048762361011645593272364),(1182,11806479219254303899693),(1187,32038674249289998237229062),(1191,1878069772278227021),(1195,1013429776953188487),(1196,237503035449404),(1197,391858252255903766),(1198,2892057),(1199,3579091706258489769992),(1200,436900843049132054),(1201,14093884498194169839678),(1202,1720444885033271327),(1203,1540295950055694358),(1204,1711554783767003204),(1205,563012082606874660),(1206,1720444882952806462),(1207,77380661164109754017374368),(1208,5503418397),(1209,3416421),(1210,1148536666665377990),(1211,3383639),(1213,3383607),(1214,2547993),(1215,4353710842166215098388),(1216,531458843037868054),(1217,1720444885033295903),(1218,3416445),(1219,140754602672223),(1220,4612235516962065334352),(1221,1080983771162443888),(1222,1396185711392448553),(1223,421971238626579806178417046278520461901828),(1224,105014636109975),(1225,1261055726567235604),(1226,4462669916623847844076646281920645),(1227,13577312602188096593959),(1228,1261024940040331286),(1229,3025410157021814226952),(1230,292766964349435936),(1231,22817726484),(1232,999917878961758361),(1233,3383679),(1234,3137917),(1237,127558449897625),(1238,4686035989759650930713),(1239,2576175541550174927700107159109652),(1240,8523538463),(1241,15973294246),(1242,37783433377478385121165392),(1243,169328817446937),(1244,64877494984729),(1245,141295566454848),(1246,725147716170547230),(1247,68009493773195773157253270),(1248,869299742987010207),(1249,65289115531152180200521864),(1250,119303454654488),(1251,633898145016036472503902929055),(1252,257515709381282286892631638024),(1253,3121473),(1254,141304357945408),(1255,141295700901952),(1256,9445777919610364362792),(1257,105565801250971),(1259,4381456082570165067537778129305630),(1260,77076142159802075190575246),(1261,14093884491595489370191),(1262,3137889),(1263,208915733127197),(1264,1860053724232958034),(1265,77077323035185857238147232),(1266,1441187618913247257),(1267,3449141),(1268,208915598884909),(1269,531458843306278932),(1270,1153040265353035945),(1271,13134550210373355118628),(1272,3416405),(1274,1544788004810915872),(1275,2213771436025863897100),(1276,716156463525953660),(1277,3137845),(1278,3514721),(1279,2892097),(1280,2629941),(1281,118761685852310),(1282,101709120864280),(1283,3449173),(1284,123709487833238),(1285,1153061707440464031),(1286,436896997979717661),(1287,70125593644933131707662489),(1288,1720444884831944769),(1289,9445818463007429492817),(1290,3137857),(1292,869283249036443676),(1293,2629943),(1294,57429843203460139597349006),(1295,19647332235245232410853396),(1296,132506252288184),(1297,1468218013576126470),(1298,67101249760377172994998414),(1299,3726426968067915546632),(1300,1144046262788087982),(1301,4685909891720340357152),(1302,1855536379099480096),(1303,262470492037476332793191841836),(1304,65288783422205409042309253),(1305,1148536666664984729),(1306,6198831172421740118044),(1307,3416373),(1309,22884417556),(1310,45084540436500),(1311,119307279974472),(1312,3984965149814424223817),(1315,571992890830880790),(1316,436893148883714068),(1317,3514709),(1318,72846340790327503502999688),(1321,1044936279962443912),(1322,8302007728899599098006),(1323,14093884494344469831742),(1324,77380661308242536426627225),(1325,13134550210374361751588),(1326,8560118009301033877639),(1327,67103352950413652806238343),(1328,127557778612359),(1329,77379554463061318557016224),(1330,999920078253432979),(1331,1153049063056924856),(1332,77378373745326614956466321),(1333,72845197092194933510815880),(1334,66497856775239681491280019),(1335,3210026236890128318489),(1336,3121461),(1337,25568968724),(1338,68727664255001),(1339,69827377684511),(1340,1013428677843869843),(1341,369312763308326932),(1342,65289410566464070132859025),(1343,7674552683927042113669),(1344,1387177407123005460),(1345,233104853991453),(1347,563017030879035421),(1348,314474553411886585107184074812),(1349,572025876515356710),(1350,3514711),(1351,227057674493990),(1352,109964048244800),(1353,235850747641876),(1354,2810165),(1355,77379554463065167451390111),(1356,571992890830798880),(1357,51682885484575),(1358,69827377504294),(1359,4685909891719199170580),(1360,3837377663882521550856),(1361,77380144799408473029337248),(1362,1013430327178879177),(1363,9371954918370892693659),(1364,5152286701149998147341654684778638),(1365,5192774760216294470220711923540121),(1366,1400688211777126460),(1367,77379554476576516559077533),(1368,23576710133423741717233668),(1369,277332120402534598015944507438),(1370,2576128491667288936085707345477676),(1371,8855301943827497287845),(1372,14647106643978392584196),(1373,11806208975238779363357),(1374,257520848090832965900962103304),(1375,3449143),(1376,3137847),(1377,572024229194088486),(1378,32039596730626465721270276),(1379,1787965337157812228),(1380,563017030879035412),(1381,102762605831893550935097348),(1382,194072191909948),(1383,4612235510913610252320),(1384,86869740806167),(1385,292768064666370080),(1386,1013431976714576025),(1388,65289410679057909577621637),(1389,170432825663526),(1390,10330361346455935025169),(1391,38387896309796550079922208),(1392,628940642424295230179183345806),(1393,2695479),(1394,572025878663004191),(1395,13134568226422340083780),(1397,14020088513050473963580),(1398,188022797295686),(1399,77379554490089514531528857),(1400,10920940921525859852326),(1401,792375321247387879156599824421),(1402,4686035998007800414273),(1403,563012082606874665),(1404,881445952805698026144964837385),(1405,22817685533),(1406,3579091724402914983968),(1407,127558450077831),(1408,567612091912145243901474126753432743329798),(1409,12987016787982039982112),(1410,91817744769089),(1411,13134536697924534435881),(1412,11400619310142791925782),(1413,1711436586065731685),(1414,1144031963700494431),(1415,2089201),(1416,140753663361208),(1417,1787965337627713540),(1418,1585320400047841297),(1419,292768064666337300),(1420,1387248331662893076),(1421,1585329197751541792),(1422,229256563884097),(1423,101716705206406),(1424,170430141284383),(1425,132506252411064),(1426,1540300898059345990),(1427,37783433354935644885319712),(1428,1531333832790917140),(1429,8389099540),(1430,47833453723673),(1431,188574163320854),(1432,15570616391),(1433,3514697),(1434,2695465),(1436,1080973870121197640),(1437,77378373727307818400473245),(1438,15569838119),(1439,10330307299411780313096),(1440,186923755389001),(1441,3481897),(1442,3121493),(1443,25569034260),(1444,563017030878920724),(1445,169882935590932),(1446,139651399532613),(1447,140751985516728),(1448,118761684983831),(1449,15973294177),(1450,140754602934479),(1451,8389140505),(1452,544751652698575308123723169932),(1453,226507784814612),(1454,855787295844065437),(1455,1044952774717259910),(1456,22818234436),(1457,92369446043669),(1458,14094388937636923261046),(1459,15385147566807795408932),(1460,20669825049),(1461,940942028867007175288410374204),(1462,131948442361897),(1463,19948973304261589440970756),(1464,14610298737421724516418),(1465,1855551774141587557),(1466,15348263093557152038974),(1467,99136086640987943144554504),(1468,229256563556412),(1469,34156213156237183216386080),(1470,34156139369260888378179616),(1471,99136086640974748669059080),(1472,38388006967749042185568304),(1473,15348200031614946320454),(1475,141295700902000),(1476,140202162249881),(1477,1337586683192983560),(1478,2531609),(1479,99135754491495030840434705),(1480,10920981453923647037478),(1481,2924841),(1482,69821136101401),(1483,2695449),(1484,900799097895395409),(1485,66497856775238581375606917),(1486,27984953364),(1487,756683907134595081),(1488,169883070341180),(1489,2793753),(1490,391851652635893780),(1491,905316444572688532),(1492,9445602261633180622909),(1493,1080950779504418839),(1494,29058433049),(1495,262463237744553761983627837444),(1496,64683361092535831728144422),(1497,62871559003799854343397511),(1499,1261025489527570437),(1500,10920927395333345165320),(1501,10330505457795518857223),(1502,11806353092076256960529),(1503,5838962717),(1504,1481701871268839432),(1506,12618104419007622356999),(1507,716158662482231443),(1508,1148541614534877334),(1509,117658348609669),(1511,39881383643390443131807643919503704200),(1512,176478126473248),(1513,1080943079768596521),(1515,208915733127228),(1516,2548009),(1517,1080943083728019497),(1518,12544155305428878786569),(1519,13288915055),(1520,132506252148889),(1521,1153061707977572551),(1522,45084540633108),(1523,9445881511752475803863),(1524,140754602934335),(1525,11438134387407160524822),(1527,292768064666337305),(1528,306262368525139988),(1529,306262368525123592),(1530,436886549196644360),(1531,27984887828),(1532,869296994543485073),(1533,572010483352567839),(1535,55617081717386495296479377),(1536,968361341395042451),(1537,1396180759831846931),(1538,4685909895567288565780),(1539,279240771163594772),(1540,725166955476254736),(1541,70125040170548928336429153),(1542,981897982156210240),(1543,1396180758422536199),(1544,9371959419221405409406),(1545,62871559003799854209179781),(1546,423386195876323348),(1547,122060287959241),(1548,869283249304879120),(1549,1396185711392317465),(1550,140202833592479),(1551,1008926177124515936),(1552,25502244924),(1553,14020097521898996146236),(1554,15385147569556574478372),(1555,4686036005155565740119),(1556,208915598417979),(1558,262470492037462823644113813510),(1559,14905446628856175140905),(1560,1603340298196131876),(1561,1396180758959611942),(1564,9445701345770503897118),(1565,9445881516150992011440),(1566,1720444884563615838),(1567,130857454723273),(1568,93701159728911094555271192),(1569,77379554481079565961142425),(1570,1148550411701502118),(1571,115457101795695840645996606),(1572,1603340298196131908),(1573,14093884494345342009403),(1574,1148550411030372511),(1575,1837530228068040750),(1576,22817759300),(1577,227057674493974),(1578,9408924967160811716770),(1579,15680200880999730036744),(1580,14056905430107817787460),(1581,119687567288493311217205314),(1582,9445602261634254364733),(1583,1400689311489990687),(1584,572025876515356704),(1585,17114734814),(1586,1153061706366836926),(1587,4686035998008270094368),(1588,2287567419519688425480),(1589,119688342092277903713206338),(1590,1085495067975213222),(1591,1720444884832075838),(1592,1787965337359237126),(1594,77378373745326615895974033),(1595,118761685434503),(1596,1873550777608962080),(1597,15385147569556574478404),(1598,15385071003414905503812),(1599,20670062621),(1600,1010265461698437987236273733664),(1601,176479535611926),(1602,436896998113927197),(1603,208915598770267),(1604,170430141284377),(1605,15089828501747421822980),(1606,8560262138234951237764),(1607,127556637753478),(1608,8560262142083443769477),(1609,8560262142083645120710),(1610,1148541613527990441),(1611,436900846404632596),(1612,7969822190145161552008),(1613,13023973340269748535390),(1614,153933305790472),(1615,14093884498194169970782),(1616,5192928280801425499380662037373073),(1617,2535581007852476998544656895000622),(1618,963857187447447575),(1619,107599010100150317097787465),(1620,122060287959111),(1621,229256563826765),(1622,1010261834662702204469851570242),(1624,140203706032318),(1625,17114710248),(1626,1711436586065690689),(1627,8302030241949530955840),(1628,1085486270942552248),(1629,77379554490087314904653984),(1630,77379554463060768935116959),(1631,557139212270719285252192338054),(1632,1724945735411843154),(1633,89464347790445215033270289),(1634,123709487833241),(1635,37783101295547713229193281),(1636,35666890770368059538669590),(1637,12618104419007622332435),(1638,140202632290463),(1639,111225344855152483302244369),(1640,4353868498393568116767),(1641,4169450606599229415441),(1642,65288783381672462371586183),(1643,7969822189595405721735),(1644,7969822190145161560199),(1645,140202632290494),(1646,77380661164111953577377951),(1647,15973810273),(1648,15570165857),(1649,15570878503),(1650,77378373727300121617735825),(1651,869283245211238428),(1652,1044953325010231492),(1653,572008835561209876),(1654,633902377326338797979305238685),(1655,57430876234641815261855886),(1656,10478448724796764299284),(1657,99136086640974748669124625),(1658,77380144848956865694474416),(1659,140752589496504),(1661,111225344864159680946511889),(1662,186923755315220),(1664,51510160965148391581697605023976964100),(1665,14610393321808985538604),(1666,1391629878721429524),(1667,270233571506176020),(1668,59847953106111429574983815),(1669,563012082606809129),(1670,9445881514501254799550),(1671,8302034753247350628512),(1672,11806208974138462494743),(1673,65288783422205408773832849),(1674,1396180761509871635),(1677,896299348773601404),(1678,8560262145931734450312),(1679,869283245211238424),(1680,869283249036984348),(1681,77379554490087314904318097),(1682,2924853),(1683,14905446628856175214636),(1684,118761685901462),(1685,1013416029299327124),(1687,4501537032622733492244),(1688,55616823417926319323906193),(1689,119860593524860),(1690,1013429776953188476),(1691,8855162322339282550812),(1693,229254953058377),(1694,633902376256405123706484179104),(1695,572025878461554748),(1696,981897982156013608),(1700,1819512527936528430),(1702,103368913645796769437106204),(1703,10470227989),(1704,10201366549),(1705,107599010140684363212816420),(1706,8264848494286016135264),(1707,5940558740992907526172),(1708,6420241645857945133211),(1709,15090967921252259872774),(1710,1013398437381013534),(1711,1013398437112578076),(1714,169331569164333),(1715,169331569205293),(1716,1324092927747874822),(1717,55616823422433217687486599),(1718,7121303497298836471967),(1719,115457101795695841719599151),(1720,32038969451239472898416646),(1721,15386422093199862169682),(1722,69288484026446274874226380924678406210),(1723,8560118009301235474598),(1725,8301863581822666064020),(1726,963880282762821766),(1727,1153045213155360937),(1728,7416419872882147139734),(1732,1540295950257020959),(1734,4353868498393568387103),(1735,77380144799410672119316625),(1736,4686004472810408779798),(1737,20871569428),(1738,103370499912668569754288150),(1739,48664835687677173219123282),(1740,1085491219751436457),(1741,4686035998007800373308),(1742,17114194089),(1743,761192459464155260),(1744,5645383803774993989662),(1746,4381456084685895986391912255619102),(1747,8560262142083443261509),(1749,194070580969545),(1750,8560118005450527793189),(1751,6937351642939749957156242043584516),(1752,1860034480363323417),(1753,28790415380),(1754,1013431426018943123),(1757,123708011520153),(1761,20737351700),(1762,10000244796),(1765,4381456087406237375484702779031676),(1766,9371662145907978174590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562890 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11de57d835f0dad 0x11dc430889f05f5 0x247c5878d9d1672 0x1bfc66f8611184e) (w 0x137e2ef832f099a 0x203c41984a70b61 0x1eac69e820f03f2 0x19a42fc84771062)) (q (w 0x21445878d9d109a 0x20dc66f8611184e 0xcbc26685df09be 0xe3417983c689bf) (w 0x10a417e438d85f6 0x137a17ec6530c1e 0x7401681010346 0x68e509828a8203))) (q (q (w 0xfc4145cce30651 0x1d240968d4d020e 0x137e3c189770f1a 0x1b5e112822704d9) (w 0xd8c1e1836b1911 0x1d8e015823e86c7 0xf1c14082cb0fde 0x84c1b1883d04ca)) (q (w 0xd8c38684de86c7 0x1d2419784cd0cca 0xd741c243638f1a 0x259c19482bd033a) (w 0x41c644841b09e2 0x1b6437887490cd2 0x137e3c189770f1a 0x1c3607584cd09ba)))) (q (q (q (w 0xd8c00782271af9 0x177c33c851b0e1a 0x138c20383df09ba 0xcbc1cf802d099a) (w 0x404075812d003a 0x1e3436c84f086c7 0x9bc4308afb06be 0xc1c36b84cd1226)) (q (w 0x2e52386c32f0bca 0x2cec1e48883038e 0x169c69747cf8f56 0x21941af8a8717ca) (w 0x24e4332867b0f9e 0x3ac2668b0f0c3e 0x35fc2f283070dae 0x71c1e447cf865e))) (q (q (w 0x1c343e782fc8fdf 0xb42f283070cf2 0xd8c080801d065e 0x1c3631f891a85fb) (w 0x137c1b08afb10c1 0x244c44f870d123e 0x74197839f099a 0xd8e17e83630202)) (q (w 0x136a31fc63f1269 0xd8c6bf863f09be 0xe7c01684cd05fa 0x404075801d065e) (w 0xc1c32884de85fb 0x268c00e839f005a 0x1ffc4f887a50f06 0x3ac17e84db1496))))) (q (q (q (q (w 0x11421b1c4cd0202 0x137c228c6910cca 0x3ac17e84db06c6 0x741cf84cd0202) (w 0x24bc34488468203 0x211c0ad848485fb 0xd8c587894286c7 0xbf6080802d05fa)) (q (w 0x121649789ab108d 0x18fe00e81010bbe 0x18fc080802d06c5 0x1f7421d847486c7) (w 0x2bec6428789110a 0x367430882fb10ce 0x250c25085df19be 0xcbc26688ab127e))) (q (q (w 0xd8c42382fd003a 0x1b1c016863f0202 0xf0a17dc101005a 0xd7c1b5838319ce) (w 0x364c29183270696 0x1994075832f020e 0xbf617d801d005a 0xd8443384df15f5)) (q (w 0x133449788ab1286 0xf0a1b1c32f073e 0x10ee1a5836b038e 0x40400e82fd06c5) (w 0xc1c328410185f6 0x1e943c189a308a2 0x136c52587ff13e2 0xaa217ec4cd01d6)))) (q (q (q (w 0xbf426f4363865e 0xbec075810109b6 0x741cf802d099a 0xabc32e81a28203) (w 0xf1c1b589c10d3a 0x1ef456881ff1556 0x1e243c789a30ee2 0x21bc0768afb0f06)) (q (w 0x337c308861f053e 0xcbc26685e5060e 0x24dc29f86651172 0x1bfc48e83df1b76) (w 0xbee33285768347 0xbec4a881a31281 0x1bfc48e8dbb126e 0x40400e802d109e))) (q (q (w 0x106c21d84f08347 0x1d2437886d91912 0x35fc594832f0f1a 0x74197802d099a) (w 0xbee0d180eb0202 0xbec49b853f1371 0x68e08086650346 0x136217dc20b0719)) (q (w 0x96c416853703c6 0xc741148275060a 0x15ea12dc0ed0696 0x34f40e381ff007e) (w 0x2ddc02c85df04b6 0xf7c58789510942 0x1e3436c86ff123a 0x27c43d287890ee2)))))) (q (q (q (q (q (w 0x22e417d886f15f6 0x13346dd8937065e 0xaf414d8384807f 0x13c45b489990652) (w 0x1b6433481071912 0x13743c687490de2 0x35fc1b086c110de 0x3ac45c839f099a)) (q (w 0xcbc4a0803f109e 0xb400e81a312aa 0xe3c445425b8202 0xbf629b854119b6) (w 0x96c49b86691372 0x25544a0803f109e 0xb400e81010346 0xb63018740803b))) (q (q (w 0xfe0f682ed0759 0x1e32080c1ed075d 0xdc45d741a3975a 0xbb4667425b86da) (w 0x10ee1b68d26871b 0x77463f8b8d0835 0x13660f58a7a88a3 0x9d213fc29b04fd)) (q (w 0x145c2ce429b811e 0x148e36683d289bf 0x13622bbc0ed10e1 0x35b41e144d9899a) (w 0x18fe0fc8b3b0c07 0x180e10386030791 0x13b2328c22f1a01 0x8bc4c7470d965e)))) (q (q (q (w 0x1d2419d86508f9f 0x136a19dc78d0f06 0xcea44bc2311476 0xc6418d822f0a46) (w 0x256a19dc78d0db2 0x256a291c24507ea 0x17142e1824107e2 0x22de6d585789153)) (q (w 0x2e3a461c06b16fd 0x120c647494b8946 0x25e60f48adc8907 0x209c4428ce510cd) (w 0xf3461649999156 0x172630e85c8934f 0x26a636c86510635 0x23124dccb8d0271))) (q (q (w 0xc024eac8390a32 0x1c324f9c3c516ba 0x31e2509c113048a 0x285e2a089f1094e) (w 0x227c51cc09114a5 0x290e3d285789477 0x5400580110f65 0x17261fd85c8948b)) (q (w 0x28421c8c3910725 0xb1c18743939346 0x30c2163c0cb0186 0x352238ecc3d0e3a) (w 0x2f641924a4f8d96 0x29461b882431722 0xee38b87910075 0x2a1607c8a7d1031))))) (q (q (q (q (w 0x21c03d8bc70fa5 0xe5a56bc1f5029a 0xc5a051c0a30506 0xfc46474add8ca2) (w 0x145c106859e95d3 0x57e290815e9653 0x124c23886130fad 0x1f5e16f8d4888e3)) (q (w 0xc5a597cb3516ed 0x3cc5cd4b378456 0xe9c5fb8754970b 0x148a5d6c3751737) (w 0x141c55245238226 0x5ee0bd8d56954b 0x16ca2e4c5db0b91 0x1ad450545b38b9e))) (q (q (w 0x1ad6334879c8bb7 0xd1a3cec6691a29 0xccc6c043478cce 0x1f2635b87c89417) (w 0xfa2562c3d11589 0x9c03843e9879a 0x2ac61e78ab080e3 0x5b25dac6691789)) (q (w 0xcb417d416d801a 0x230e2ea88c285f7 0x1d723b0c3cd0ec1 0x7fc555475d879e) (w 0x2f0e2f58ca29557 0x2e22f5c5eb0bf5 0x19a438640b981fe 0x1c363348d8c8bf7)))) (q (q (q (w 0x1d3a509c6691425 0x1994483474f879e 0x5060a08144920f 0x1c8a0a2c66902ed) (w 0xf345804177958a 0x1c8e0138dae879b 0x2aaa19dc6670675 0x19946c84aab865a)) (q (w 0x1d3e61e874e9603 0x1cc2391c6690e45 0xf7c26e473180da 0x2f1e1048154978b) (w 0x32f25e6c5190cf1 0x27c45e24bd58402 0xf361e684dc97cb 0x4f25f6c5cf0039))) (q (q (w 0x9825fbc1e700d2 0x46c6aa42618666 0x2ff60fa87851416 0x2ac2613c3731535) (w 0x12a40054ab18c26 0x77409b4c2b8966 0x1866325861883bb 0xc6a325c1670381)) (q (w 0x41c5804c2d845e 0x2e443728d48986b 0x2cbc13146e594a2 0x129c5e8803e965f) (w 0x1fc0a6403f83da 0x166e0fd859a986f 0x219a639c0ed10c1 0x330434a4c7981da))))))) (q (q (q (q (q (q (w 0x328e2f885ed0bde 0xd1a657c541184d 0x3bc5274cc18e92 0x333e2aa898a949f) (w 0x338e42680911235 0x3f467ccd050635 0x33fe51b87f081fb 0xb6a4aec95d026d)) (q (w 0x1f5c1d642db869a 0x3223ebc36f0752 0x340605481c508f6 0x1bb2682c2c50521) (w 0x2fdc03484a518ae 0xb96172836e8ddb 0xeba1b7c2ab0521 0x3522172c3a905ca))) (q (q (w 0xb963eb82e504ee 0x11ec16b8d590385 0x357442d47d788fa 0x23ec23787d098af) (w 0x1f4633284eb10ba 0x217427682c112d9 0x5123e8c6650fa2 0x98a0a2c2310456)) (q (w 0x174448a485d9166 0x1f42459cb6d1236 0x5123e8c9771346 0xdac5904145804e) (w 0x345e53280149a2b 0x21763ad871f10b9 0x2062222c4d30889 0x30a68cc2e905da)))) (q (q (q (w 0x44c60740c3814a 0x313e3958c4e981f 0x23aa133c2671009 0x712693c8510662) (w 0x29c68081bd154e 0x2f065e08420954f 0x1cc2168c5e105a1 0x1d541d246d38da6)) (q (w 0xc241394d0185ce 0x11141be8adc9a5b 0x1a0c3284add981e 0x111456e8317181e) (w 0xbe41484651987a 0xf3c1e884e885f3 0xc3e152830e879f 0x322a341c0730295))) (q (q (w 0x185a56ec3cf088a 0x1c1230bc6930582 0x1eca349c1ef158e 0x2ffc3f64c3d80fe) (w 0x240078225044e 0x42c55c4bff8026 0xfc4273828a9573 0x4d608381348517)) (q (w 0xd1a389c7670e25 0xd5455d4767820e 0x322e0888c529577 0x333a69cc4b711fd) (w 0xbac6614ccf8abe 0x13e618284f89987 0xd541d78a011009 0xd3418b4a0183ca))))) (q (q (q (q (w 0x2dbc38782370dc6 0xc9c0898d670492 0x1d2436c83250f3a 0x173c1ef8c7a8f3b) (w 0x14a629485329a87 0x35161fe85e10b8d 0x16826a3c5110a01 0x352e11885d307be)) (q (w 0x31226a6ca4b09c1 0x84c6874c4987be 0x6740d081369a1f 0x6864b98c30833b) (w 0x16da618c5dd0b85 0x1adc4a845b78486 0x19ec4d74d57926e 0x51418b49af8cce))) (q (q (w 0x28026acc7490db2 0x113c04b4a0185d2 0x16dc5898328812f 0x93a227c0dd01ce) (w 0x93e2e285c300aa 0x357618c8a710d19 0x306a6b0c35f01da 0x158c6764c1b8cce)) (q (w 0x8bc1f08a3c99db 0x1f6e16587da87c3 0xe5a6b1c5d10b75 0x1564691439785a6) (w 0x35b60868ac69a47 0x184e2a186130d31 0x1b726bcc1c71a79 0x32a36ec6010bf2)))) (q (q (q (w 0x1fb26c0c4c10606 0x2340438813022e 0x208408b8c3c9027 0x53c66c881310fe) (w 0xd7459b481382aa 0x30f61eb84fc966f 0x184430d86950fa5 0x27ee4fd86949b07)) (q (w 0x21ae1ba867b10d5 0x2fa41d38b1d0ea9 0x21ac3e9855b0d5a 0x338464f4b1d8bf2) (w 0x36162848d9897d3 0x29326c3c4cd14f5 0x318c4aa4a4d8bca 0x352c3308bc49b17))) (q (q (w 0xff411385c69b1b 0x2e844024d919146 0x179436b4da386ae 0x2f362f18bcc9b53) (w 0xe526d5c3070dad 0xa1c35586a31466 0x1eda146c511051a 0x35144484daf8666)) (q (w 0x22e46dbc8b51a16 0x1ed4113828d0f5a 0xa3600780090026 0x342c44885df1b21) (w 0x28ec6d187a09b73 0x1eb46dc87e50bc6 0x138c00780090026 0x22f46d788b9080e)))))) (q (q (q (q (q (w 0x4c3da8611051a 0x1f92146c00f0012 0x2bac16c88911b52 0x1b644c283a7100a) (w 0x1a5440688070eb6 0x1eb4333837506ae 0x4c3da867b051a 0x22e46d7800f0012)) (q (w 0x1aac5e6428d917a 0x22e46d787ad1b6e 0x4c3da8227051a 0x402146c00f0012) (w 0x2c743f088a70eb6 0x2400982ed19f6 0x4062e78357001e 0xdcc0e3887d02a5))) (q (q (w 0x1f843ad83a7075e 0x2ffc04582d90c72 0x173c2fc81010fda 0x3c004851109c6) (w 0x40645583570026 0x1e8431ccd0b1155 0x4c00780090202 0x2c3c3f241019172)) (q (w 0x4c00780090202 0x18e44d988908203 0x4043088b0f116a 0x1ecc3da82271172) (w 0x4c0078009051a 0xa3631c88b48203 0x1ed458786399172 0x3c08083330f42)))) (q (q (q (w 0x2dba080c0130012 0x1f8602080cf0042 0xc5c18c8253056e 0x1d2436c83a7068e) (w 0x2a746c1880d0eb6 0x24009866706ea 0xd5c33d889b001e 0x89c2e385c51452)) (q (w 0x4c3da88bd050e 0x406080800f0012 0x17642ef828d0f41 0x40400780090026) (w 0x3c00480130f6a 0x368c45c41019172 0x240098a3b0f42 0x94e44f85e3001e))) (q (q (w 0xd5c33d89fb062d 0xccc3d082311172 0x1874202840704a6 0x171433283750c22) (w 0x2c3c2ec88bd0b8e 0x40445187b5044e 0x22ac0098009001e 0xa361ab83a684a7)) (q (w 0x35f419985df1471 0x1e82202c227001e 0x40412984050c72 0x2400987b5106e) (w 0x3c5af4101801e 0x14c44794253844e 0x3840778114880b 0x18e60708c70822b))))) (q (q (q (q (w 0x2f32479c5371951 0x27ee19889b38d72 0x40451ccb571171 0x350c5214a3b873e) (w 0xdf46254b1d8942 0x2ffe0758d8c96bf 0x964448832f04d5 0x190421182d900b2)) (q (w 0x25ac2fc876d0fb2 0x128411382251a86 0xf7c2e78a3b112a 0x2400987ad1172) (w 0x17fc4b44259801e 0x69c33c426b87b6 0xcc42ee85c70b8a 0xa1c11388370202))) (q (q (w 0x242e32e890a834f 0x1eb24b4ca3702f9 0x2400988b90bf2 0x133444b496b801e) (w 0x17746c8889781d6 0x41c0f4899a9477 0x228c3f680eb099a 0x9c42868059011e)) (q (w 0x22442f4832f0cf2 0x3c00480131476 0x323a4cdc227044a 0x3c2ee8cdf1452) (w 0x7a45be4a3b850e 0x23c16c87ed094e 0x17a419782710dae 0x1eb44cd86af1476)))) (q (q (q (w 0x24009862912d6 0x227c1138225001e 0x28e43da46d784b2 0x3c00486d712d7) (w 0x14640d346d78026 0x227c36b81a7906e 0x364236bc62904b2 0x69c36b85cd09ee)) (q (w 0x266e3148259113e 0x28a421286af0cf1 0x337c19785c714a6 0x22543d685d11122) (w 0x227c36b85cd1336 0x24009862904b2 0x9661438227001e 0xa1e35d832f1afd))) (q (q (w 0x2cb2212ca950e99 0x3c6c88c8f07e2 0x1e841188629034e 0x2412c88a7050e) (w 0x69e2ee8013001e 0x24ca129ca6704a5 0xadc17184670936 0x2ee4131841f0846)) (q (w 0x363406d815500b2 0x8c4457889b11ca 0x1f6459987c10e3e 0x20dc3de87fd12e6) (w 0x1fe43df8a4b17fe 0x84c1ef85cf0bf2 0x1fe43de8a8310ae 0xf7c129866f0462)))))))) (q (q (q (q (q (q (q (w 0x69c3d985cf0d76 0x96445388b90bf2 0x3c00480130f5a 0x89c2718d7c84a7) (w 0x142415442b7801e 0x229c35d82b70fce 0x3c00481a704b2 0x1eb412988910026)) (q (w 0x94e00780090026 0x96611881a317fd 0xcc43f4832f0f42 0x1eb40d387b304a6) (w 0x69e00780130012 0x25aa129c207152d 0x40400780090026 0x114c2cc400f834e))) (q (q (w 0xbb40f383ae8027 0xaa603687b2834f 0x295215bc50909f9 0xada171c50b023a) (w 0x2032233c00f07ae 0x3e429a849b9982 0x74447f850b0a02 0x156c2ae87d310ea)) (q (w 0x110c3e284670a6e 0x3c21b843d07ae 0x3c1eb8d4688cf 0x7ac0ec88ff10fa) (w 0x10f42218467183e 0x119e271800f086e 0xada29ac51111fd 0x3c1eb866f8ab6)))) (q (q (q (w 0x1efe047842c8daf 0x1a2a3f3c3570911 0x320c1d648578cae 0x226e2ee8a44912b) (w 0x25ae2888b570fd1 0x25ac27e85370af9 0xd5c1d4875913fa 0x1b5c60f846707ae)) (q (w 0x10dc221843d0f8a 0x25ac61e46d7801e 0x3c1b988750ada 0x6c236bc7c50dae) (w 0xf5c34d8a8f0c22 0xdd41d68753001e 0x1434154813a8363 0x14dc2828c3d01f2))) (q (q (w 0xeb43ab86d10362 0x119c00783d705d2 0xaa636b87d306ea 0x260234dcabf064d) (w 0xf5c29b850501f2 0xdd43338467001e 0x170a368c6d70fa6 0xf5c34c86110bbe)) (q (w 0x3e434d4759801e 0x14245818c1e8d37 0x1efa34dc69b0a02 0x1a6c522850d0bd2) (w 0x1d64404880b13fa 0x1b440d882ed0fda 0x199c1ba82a90f42 0x10f41eb83d50886))))) (q (q (q (q (w 0x1f4c233800f086e 0x10dc29a81b18dae 0xaa60078443087a 0x1d4c1d483570f89) (w 0xf5c28080f918a6 0x3c36b87d308ce 0x151460f44678552 0x141461e887d0a16)) (q (w 0x10dc21e83d70886 0xaa4280453589c6 0x23fc233837910fa 0x110c36b87d30362) (w 0x3c21b843d07ae 0xe0c43e41b189c6 0xf5c28042a989c6 0xaa628882a9001e))) (q (q (w 0x171c2e182cf0c4d 0x1edc12c87b288cf 0xaa43f485df0f42 0x1a441eb84670f5a) (w 0xaa6314800f087a 0x258a34dc06d1939 0x3e43e286d191de 0x142429b86d78a02)) (q (w 0xaa400783d7056e 0xf5c36b47598cce 0x1b5e00786670552 0x268c4b686130799) (w 0x15e43d287a313e2 0x1d241938c030206 0x3ac25086670f3e 0x25b45e28854879b)))) (q (q (q (w 0x3ac1e6878d101a 0x144428687e90f66 0x1d6460f82a90dae 0x3c2218437087a) (w 0x134402f89a6879b 0x1bbc26d84e10272 0xc9c3a0874713e2 0x14343f487b301d6)) (q (w 0x141461e853501f2 0xf3429b853b0a86 0x1e7c3338759183e 0x10dc221843d07ae) (w 0x2c2a154c2a9001e 0x3fc4b043cd8cbe 0x14dc2b6887503a6 0x336c1c781248a6b))) (q (q (w 0x4b41eb85350a0a 0x6c460682a90fa6 0x3c21b8443087a 0x14dc58e889a8a6b) (w 0x1f1461e86790f5a 0x14d447f83310a22 0xf5c357866f183e 0x110c21e81b1181a)) (q (w 0xaa43e9800f086e 0x14d62ee8c8e8553 0x111c3da8d0b10a9 0x3c21b843d0886) (w 0x1fa444b87ac888f 0xaa417084470daf 0x3c2218437087a 0x146436b44478f8a)))))) (q (q (q (q (q (w 0x10dc21e82a905c2 0x1e2236bc00f0886 0x1ece26d8ac91216 0x1fb425382eb0c81) (w 0xcc41058155011a 0x3ac07688ff002e 0x30343ec87b301b6 0x17441188d0b184a)) (q (w 0x13343e287ad0bf2 0x111c60f82a905c2 0x3c2218437087a 0x10f42218a450dae) (w 0x359200bc00f086e 0x23c265444786ba 0x1ec236bc42b085a 0x35e420d47b1801e))) (q (q (w 0x1ffc357868f0696 0x292c19787d30de2 0x136c606867b0f1a 0x1fa40758b571592) (w 0x29143d885f90a32 0xb8426680170f42 0x10dc22182a90f8a 0x1baa3d8c00f087a)) (q (w 0x3ac1ab81a703ce 0xa1c3f487ed0f6a 0x1b5c02c8091011e 0x1f143d885e9085a) (w 0xf5431480170f42 0x10f42218a4507ae 0x2bb200bc00f086e 0x2e0a1eac3f308d2)))) (q (q (q (w 0x1e82234c4a11a86 0x2bdc3d646d7803a 0x261a375c0170f8a 0x1bac36b47b186d6) (w 0xb843cf87ad0b9e 0x110c21b843d0552 0x278a00bc017001e 0x197c27742a98432)) (q (w 0x1974520443d8cae 0x1bae34386d78cbe 0x5ba3cfc0dd0d85 0x2c00b416f8d5a) (w 0x255c00a87bf9316 0x22ec2cf85550966 0x1fa628986ad0b32 0x13c203bc0770185))) (q (q (w 0x12723f6c4cd084a 0x324a404c68f1396 0x117a43ac5dd07f6 0xd7c4b8445f83da) (w 0x226e266895510fb 0x3f606e823101f9 0x27c44b989ef09ad 0x1d603a8a5c91df)) (q (w 0x2b4a485c2f50f55 0x2f4422f495786ae 0xa324b8c4a312d7 0xaac4e0498185d2) (w 0x80c5348305078e 0x266e16c83c8930f 0x278e2e1848709f9 0x27be02f80410275))))) (q (q (q (q (w 0x28e60368b8b1771 0x32a39fc4010e7d 0x63a062c0c5035a 0x2a020d6c0d301ae) (w 0xd442db4a3b81c6 0x41402d82ee9483 0x1ca437186cb0e5e 0x16e1d783a90572)) (q (w 0x4160c889d30331 0xae62a082430709 0x362177c55309fd 0xb0c684438581e2) (w 0xb0e0528aa9154e 0x21bc40b80ed1735 0xfae0ea83ea8dc7 0x1402358c6b11875))) (q (q (w 0x14fc633472f8232 0x10d423e887493a7 0x13aa529cc3108ce 0x41c4bb8525167a) (w 0x4fc23c850289d7 0x14962ac88bb0b2a 0x165621c85311329 0x212a45dc0f30299)) (q (w 0x2694585484b8dae 0x269633d8965132b 0x35ea351c7350d45 0x197463e473581e2) (w 0x17e431b89b50fb2 0x29562a289a4936b 0x30f252ec2d30521 0x299e27f81230242)))) (q (q (q (w 0x2a0625281cf1391 0x141c547c55b182d 0x2a9e1fe8a528a0f 0x2972554c2870f6d) (w 0xd0c32a8653055e 0x2afe35d836294bb 0x337a040c3050101 0x14fc6754af78bb2)) (q (w 0x2cb62668c969607 0xa7a566cacd0af1 0x1b124b7c20b12de 0x14344f646c58452) (w 0x350c3d28b1a9667 0x2c4635c8b109637 0x183a59ec2811aed 0x1eac1b2861f8c3e))) (q (q (w 0x1b4633286d096fb 0xbde4e382f70f55 0x2fe25c1c66118b1 0x15458f4b8b96ba) (w 0x267a02ac5c30b8a 0x2c7e39885c39746 0x2e6e032805f158d 0x2e8e26885b70651)) (q (w 0x31ba5e8c47912e9 0x307e3088bff86ea 0x6ba4d0c5111341 0x8c3b041af8bce) (w 0x69625f81a49877 0x135a01ac0350859 0x185c34b4c3d87b6 0x1a5e03980c28c2f))))))) (q (q (q (q (q (q (w 0x12462a184910af1 0x2daa5dec3751779 0x1f64625c973130a 0x31662fc85cf0c6e) (w 0x1652633c2d30c4d 0x1656106800701e6 0xf7c2fc8ae71789 0x3232573c97313e2)) (q (w 0x178604883fd0bc2 0x31be4698333109d 0xd23cfc0e70f3d 0xd6287821f07fa) (w 0x341210fc11d1385 0x1da287c343054a 0xe1c67744b5896a 0x218a4e1c1f717f2))) (q (q (w 0x34b2638c84301c6 0x283a641c08b0666 0x283e2ef85190a22 0x1f9264ec6610b41) (w 0x3c45a47e5802e 0x24ac3a18862801f 0x24743a18860916b 0x234c3a188589953)) (q (w 0x336e266887c9983 0x33be4a8886d1252 0x1c4e1fb87131ad1 0x2cfa10dc21b1a45) (w 0x46c3414b3f81c6 0xc9c6b483288d07 0x142c2a9859c99f7 0x34260b281c29a0b)))) (q (q (q (w 0x25a696cb0f001d 0x36ac00740978542 0x26862b289a08543 0x2f525c2c2091709) (w 0x19a422245158a2a 0x29361978a4c888b 0x320a5afc66716bd 0x19a46074bd58bca)) (q (w 0x8961128986981f 0x14924c3c40113c5 0x143c52e45258a16 0x1c4e022871293c7) (w 0x2b722f6c5ed189d 0x10d443a4a5d8cd2 0x23be1ef88ee90eb 0x1f5a1e7c3cf11f5))) (q (q (w 0x3bc1f0447f88fe 0x1f5e0348a8087c3 0xa2a47dc1ed12e1 0x9c08a428b89ca) (w 0x1396334879c822b 0x19421e8c3d11745 0x17bc3bc46518cce 0x3ac427479d8be2)) (q (w 0x1184158810492e3 0x136c3a88c3a88c3 0x155c2cd4a8189ae 0x1acc358459b8a5e) (w 0x59c0b187be8d67 0x2e8e3028d7495bb 0x1f5421985470c2d 0x1adc6c746178d02))))) (q (q (q (q (w 0x28430484628d03 0xa7421d8afc8143 0x135c01186cb06ae 0x1e94089810b13e2) (w 0x13342be8c971992 0x1f5633d8b0a8c13 0x24da57ecc3304b9 0x4b468f821914ee)) (q (w 0x26de1af89b69867 0x30ee08c811f0fd5 0x65225ac09d0969 0xe2c4e087ab0136) (w 0x2bbe2978aee989f 0x153a0bac51702e9 0xca4276846d057a 0x25ec4bb874d1912))) (q (q (w 0x170a2a7c1070cd2 0x292c56545c381d6 0x11b45b4873b122a 0xca43a684ed04aa) (w 0x19a4266897b12ee 0x170c09c806300ba 0x1e9c0758107122e 0x1c4a236c4cd01d6)) (q (w 0x19a43a684ed0a7a 0x3ac26d4713820e 0x1c4c3c887a793e2 0xca42368913099a) (w 0x1c4e3348107064e 0x227c1b0887d10c1 0x1a92565c91d099a 0x307448f4c838d5a)))) (q (q (q (w 0x24061b583751202 0xbcc3d589ad10c1 0x180c103834b078e 0x2b2c48f89b110fe) (w 0x240446d86bb065e 0xdac23688c50e26 0x19a4266889f064e 0x4e2103c107123a)) (q (w 0x2312031c06301d2 0x2c3c48f40e988da 0x200436c8c7e8e27 0x15740098a969203) (w 0xa6e182829a935b 0x58c0c7850f0385 0x7d4325490d921a 0xd541768a468c97))) (q (q (w 0x1ab44dd8d5712aa 0x31fc4744c978aea 0x2ea418c4d1f8662 0x19a41934ba9864e) (w 0x4743fb892b06d6 0x2f9c49547f781f2 0x19e43fb888b0e5a 0x3e41a389550d5a)) (q (w 0x370c18c47f78a2e 0x2bbc023881701b6 0x1a8423e8d330a56 0x158c52c859908a6) (w 0x32fa023c2010a2e 0x14ae69a84bf0a56 0x2f9e0768dc318fd 0x15744454cbf90de)))))) (q (q (q (q (q (w 0x351e3b38c1b1256 0x259a6b2c269085d 0x2a3429b8667020e 0x351e4278d470e8e) (w 0x199c2ae80b91115 0x35a42848c169ad3 0x35d454789549aeb 0x196c5e24a8f8a12)) (q (w 0x1d0439d83271496 0x3e407588cf09e2 0x1a945e4894106d6 0x2474284855b0d5a) (w 0x35de2988d329aeb 0x20b41088599155e 0x25444a085cf0dda 0x1ab40758401161e))) (q (q (w 0xfc42848d75102e 0xade2ad891d056e 0xc8c0ac82990b6d 0x1bec0bf89f7143e) (w 0x205c0e5833712f6 0x23a41ca87330e76 0x31bc1988d1f0462 0x222c42789091292)) (q (w 0x5661b5886f01da 0x640ac85bd0cf1 0x1a9422182d31282 0x81407c81190d42) (w 0x268457784ff0f0e 0x137c2298bd11a66 0x156c35688b90b32 0x25420acc84f0a12)))) (q (q (q (w 0xb9c17688d30d12 0x31fc51b8755074a 0x222c416881706e6 0x80410b886f11d2) (w 0x5640e3820d0432 0x2a3c15b4159909e 0x1a941b58c068533 0x156c356886f0392)) (q (w 0x2f442ce41c981d6 0x14bc29882131a66 0x156c35685091a1e 0x30e414c88e90392) (w 0x7260ac86ad0d22 0x5640e4829911d1 0x72640b8b1682b3 0x25541ba829981da))) (q (q (w 0x16740e3886f02b2 0x2e5442742b78a12 0xadc47489bd0432 0x71c0ac89550aea) (w 0x4e215bc5090b3a 0xc8e0348cf3172e 0x834474829910dd 0x72214cc1c70432)) (q (w 0x309a0e4c3830396 0x45c495888b161a 0x1ab40aa8d9f0232 0x26ac130820d11d2) (w 0x25c44378c6f0a2e 0x177c06d80ed01d6 0x1c09341cb91a6 0x1e641d088d8824f))))) (q (q (q (q (w 0x19a43a68ba50fda 0x144c2ef8c8d07e2 0xcde266828711d2 0x4b419b8005024d) (w 0x16bc5b441279256 0x1ba451b89f109ba 0x7409380590272 0x25044a4892b099a)) (q (w 0x49e14388e9151e 0x25541a38b9d0e81 0x26ec1b1433782b2 0x142419b839591d2) (w 0xcde09386c10aea 0x25dc275828b0e99 0x2f143c687830e92 0x247419b892b099a))) (q (q (w 0x49e2ef8941024e 0x1f12145c4cd1789 0x2474048877d1932 0xc6440b8a310516) (w 0x1d0414c8a3713e2 0xe544a087f706ea 0x1ab44aa85750a2e 0xcde49585df04c2)) (q (w 0x28c451b88170631 0xde43fb82990e82 0x47c08c888b0f8a 0x1ab44aa8337198a) (w 0x31bc28b8261072a 0x15d40e58127109e 0x21ba093c8d30bbe 0x1d643a987351576)))) (q (q (q (w 0x25442c6802918a6 0x213c637868904c2 0xde463b84ff0bbe 0x15d44698509072a) (w 0x2824445815912aa 0x15d41ca8d69024e 0x142409384ff11a6 0x1dea0e5c15912aa)) (q (w 0x2554529834707e2 0x144c64a8a21072a 0x19a426685df0aea 0x2fb46ab43379256) (w 0x1e0a1bcc9411292 0x36cc14587470c2a 0xde4130884f12e2 0x177c4a08575123a))) (q (q (w 0xe864958669099a 0x14ac2cf859b1aed 0x2e444581fb197a 0x31bc228815710de) (w 0x144c19b83950cda 0x72c49586690742 0x2e64698575024e 0x3fc4958a091115)) (q (w 0x2e407c8c6f020e 0x1cd40e4886e824f 0x53c01480db0eb2 0x26ec57f80ff109e) (w 0x25542c6888b12a2 0x13fc5048d850cf2 0x3e42ba850902b2 0x24ac1bc891c8397))))))))) (q (q (q (q (q (q (q (q (w 0xcdc4df8ad0866f 0x24ac07c857504c2 0x213a19bc5df0396 0x72c4958337020e) (w 0x234c2ef80b9024e 0x49e10b8d128173 0x158c0e5cc271115 0x14dc0e543378a6e)) (q (w 0x25042e98aa08397 0x25244bd898d1a92 0xde6173806b0cd2 0x25041cac5d31051) (w 0xb9c1bc87150743 0xcdc4aa80b900d6 0xb94340895086f3 0x31fc43781f10a62))) (q (q (w 0x15d44a487530e66 0x1d3c27441f1905a 0xde40f889771346 0xcdc4aa83750cd2) (w 0x8040cd8517025a 0x155c2b08d330892 0x42c36686cb0396 0x2ae438285371426)) (q (w 0x2e426683e11212 0x255429b866910f6 0xcdc4aa8d47066e 0x32240758d928397) (w 0x23bc3a041f186ea 0x107a172c2310ba6 0x1db402c85c707e2 0x207c0a7814d0ce2)))) (q (q (q (w 0x2b6c6a480f90482 0x1b2c172898d068e 0xf7c51e80db01c2 0x8044a085d30462) (w 0x26c4291888b07c2 0x252426681f1109e 0x7c633480b91212 0xc9c172cd3b0e81)) (q (w 0x213c08384cd1282 0x19a41ba81f10a2e 0xb9626682e483e3 0xc9c699836b18c9) (w 0x166407c8aef0a62 0x2964100804710de 0x1cb451e888b01da 0x19a405c85170462))) (q (q (w 0x7c44aa86ad0396 0x11e17283df099a 0x11c427810717d5 0x1ab40e5866905ca) (w 0x11e4a081f112aa 0x11c5778d351239 0x145c52c8563197e 0x167c298886e8397)) (q (w 0x247451b8d3518fe 0x23a439680470e82 0x24ac28b8331027e 0x157c2aa8d3302b2) (w 0x3b4334878e85cb 0x24ac2cf853110de 0x34cc29b80f902b2 0xcde28b855f0aaa))))) (q (q (q (q (w 0x20b447482e70e95 0x83410b821910de 0x2e3c59a883e86f3 0x24743608bdb105a) (w 0x123c69a84b70972 0x19e42e68379066e 0x157c2aa8d3305ca 0x56449585170172)) (q (w 0x21bc0768a3c85cb 0x34cc2ee8aef0d82 0x137c2cc847d08a6 0x19e40ac892b099a) (w 0x145c35080b90cea 0x8041bc888a866f 0x56449580b9066e 0x7860f08a1e866f))) (q (q (w 0x21bc40b836b01da 0x20b45ed82310d4a 0x34d425f894115de 0x137c023891d0f92) (w 0xcdc198813f11d2 0x56449585170172 0x158c172888a808f 0xd544814047808e)) (q (w 0x21bc44588e901da 0x24ac10682010432 0x370c18d413f82b2 0x2e433a81591256) (w 0x145c09f814f01b6 0x2c3c4a84047808e 0x38407786e5027f 0x2d0c4a087f1100a)))) (q (q (q (w 0x1cb43a08745146e 0x11c19888e90cd2 0x24ac05c89091292 0x72c474404782b2) (w 0x222c2b183370662 0x11e0ac892b008e 0x23441682e703c1 0x3b42ee86750862)) (q (w 0x14c422c886f102e 0x2e469a8d330b3e 0xcc447483750a2e 0x2eb20acc04712aa) (w 0x205c25f8bdb01da 0x2bbc2ce87c910de 0x255405c81590aae 0x32f419888e9008e))) (q (q (w 0x34ca0acc2010a2e 0x26844d68a9708f2 0x72e100851705c6 0x78619881f111d1) (w 0xb9633a86c11479 0x1b0441f8b3516fd 0x2f6c41685d500d6 0x2e425b84b912a2)) (q (w 0xce44a04337923a 0x12bc1aac82d00d6 0x19e419b85cd1a66 0x2e469a891d03c2) (w 0x24ac02389550a2e 0x2e219bc48f0396 0xd5648e848f06aa 0xd54534834b177d)))))) (q (q (q (q (q (w 0x7c433c88e90b9a 0x255445c891d03c2 0x21bc0e5892b008e 0x145c19b855715de) (w 0xcdc0ac8cf6866f 0x5640f0891c866f 0x72c495804712aa 0x2e407682e482b3)) (q (w 0x24ac266853110de 0x155c2b08d330396 0x80419b859f09be 0x5660ac8cf70a2e) (w 0x2e449584cd05c9 0x198454941cb99ee 0x1fc42d0873b03c3 0x36c33a89410d82))) (q (q (w 0x340498217029e 0x173405c8251000e 0xb9667b85170cf2 0x1f141c182990051) (w 0x11c4aa85010806 0xb9428b81591116 0xcde4d8888a85cb 0x24ac0e583790559)) (q (w 0x56444580b905ca 0xcdc49541cb8a2e 0xab60ac804712aa 0x2d0c172cbdb04c5) (w 0xe0c19387450bb2 0x19d43e2807f0cce 0x3e402482ad0232 0x255405c80590396)))) (q (q (q (w 0x17340ac888b008e 0x27aa0e5c5170cf2 0x54c0aa80f901b6 0x19d433383830532) (w 0x222c02389550172 0x72e0e5851702b2 0xab41068587056d 0x21bc07681c8856f)) (q (w 0x34142ac8d330a62 0xcc447482b709be 0x564445804712aa 0x34020e4c1cb055a) (w 0x85c63f882d146e 0x167c4378817038e 0x145c05c81c91652 0x25541c1833111d2))) (q (q (w 0x72c0ac888b008e 0x1d5c38c83a08393 0x20b40ea806b075a 0x12dc25c8bdb056f) (w 0x154c69a8d33123a 0x2e429282990b32 0xe0c19888e90a2e 0x222c02389550396)) (q (w 0xd560e482ad02b2 0x3e4437802d064d 0x2252016c4ff155e 0x20b428181d501f2) (w 0x12b4257847917b6 0x114c2c8802d1a66 0xab40e483550b06 0xcc447486670706))))) (q (q (q (q (w 0x25540ac888b0396 0xb628b80b9008e 0x3e41f58a1b068d 0x20b417185031116) (w 0x20b2023c4af08f2 0x205c5c2875307d6 0x291c3e2897b0696 0x3e408f8119068e)) (q (w 0x247425c82b682b3 0x5641778d351a66 0x11c2c78d5705d2 0x26ec35689550b12) (w 0x2e428b802d0aea 0x2552023ccc51116 0x24ac01686ad066e 0x64a0e4c0470336))) (q (q (w 0x12a425980f315ba 0x291c48e834b102e 0x46c08b87c503e2 0x1ab44aa86b701f2) (w 0x15d44dd8d5705d2 0xb42c9858f0172 0x65405580a28327 0x59c325834b144a)) (q (w 0x5c406d88a1175a 0x28e0b689550f8a 0x28c055c66d0051 0x145c69a84b3097e) (w 0x355c17486bb0d5a 0x163c05c85751376 0x28e01685930b12 0x255405181f11239)))) (q (q (q (w 0xb42ba89bb0d5a 0x724445892b0326 0xdd44dd4047808e 0xb435689550aea) (w 0x325c4164047808e 0xb4106821710de 0xfc414240a381f2 0x2c341f584f3105a)) (q (w 0x1fe20b6c92b1116 0x250452885d10bd6 0x13cc1ec85470a96 0x324404383f10862) (w 0x5b408d81170f8a 0x13340f8891d0bba 0x11c28b89091256 0x291c1a683750cce))) (q (q (w 0x25cc05c8d5705d2 0x1d4c3a38a8d0e82 0x1ab44aa834712f6 0x15d401689bb01f2) (w 0x63c141817882db 0x14bc03f8099058e 0xfac0ac80f3105a 0x47c08c888b0f8a)) (q (w 0x205c3a9816d023a 0xd1c523897b0696 0x94407c80a306ea 0x1ab44aa86bb0d6e) (w 0xb44dd8d5705d2 0x28e02380b90aea 0x24c04e83ed08c5 0x1b8c078822308c2))))))) (q (q (q (q (q (q (w 0x34a427f8d330b0a 0x1aec35b82510f8a 0xa6402380b905d2 0x1ab44aa89bb06ea) (w 0xbbc2ba802d1aae 0x14020acc5170146 0x2ac0ac416d809a 0x26ec1ba829902da)) (q (w 0x15d401686ad12aa 0x54a055c5170146 0xa6405185170cda 0x1ab44aa89bb06ea) (w 0x2ae0558575005a 0x1f12043c0871175 0x53421780f107fe 0x29b44454159810e))) (q (q (w 0x1f1438a8db51916 0x56402c807b04c6 0x99c1a58817010e 0x250443a82310ba2) (w 0x11c05c82e90a2e 0x17741ba82990146 0x2ac49581f1123a 0x355c4dd86ad12aa)) (q (w 0x324a016c575005a 0x36c2023c42b08b2 0xfc44958733099a 0x19d429a87b716d2) (w 0x2e4128851302ae 0x2502043c02d109e 0x2e4043891d04b2 0x692016c02d109e)))) (q (q (q (w 0x14b2043c5130d5a 0x2bca051c1670a5e 0x14ca055c7490eb6 0x5660ca81bf0a4e) (w 0xf1a0b6c09b1b01 0x337a0b8c307065a 0x174409f41798c36 0x25020c9c8d31282)) (q (w 0x17444a041a58ba6 0x72e54a87f08393 0x213c4b8810712ce 0x255429f866513f6) (w 0x247401689370326 0x2c920eac8d30ba6 0x25dc4d186cd0e9e 0x28f439983e707ca))) (q (q (w 0x14fc33284cd0fe2 0x25ec4c641f18462 0x2ef456987531a92 0x29f4365882d03da) (w 0x8c40f880db01de 0x146407c81130216 0x26c442789071116 0x7544748c3506ea)) (q (w 0x24244a485d3123a 0x255429f866511a6 0x250401689370326 0x64e46981c912a2) (w 0x133448e84a1116d 0x250401689370a7e 0x25dc52e89668393 0x1fc451e873307ce))))) (q (q (q (q (w 0x1334509866911fa 0xfc452941d58462 0x1a443148977164a 0x129c34941f18bba) (w 0x15f407780e10dca 0x1fc418b8afb061a 0x1c5439987830f46 0x8c40e4851903e2)) (q (w 0x24244a4812d1282 0x14fc50989b10cd2 0x234c266802d126e 0x4e412a8b688393) (w 0x17ec3cc86f10db2 0x25c408381f192ce 0x133429f81c9109e 0x19a4469802d126e))) (q (q (w 0x41c07581f08393 0x234a0f8c669099a 0x2c8444542238cea 0x82c1e1836b071e) (w 0x1b9447489cf0662 0x3bc070886f1282 0xc5c18d8afb0696 0x1d2438f86d913e2)) (q (w 0x24244a487990f22 0x7c442784cd0cd2 0x9564aa822311a6 0x23a44e7833119b9) (w 0x25241a586e504c7 0x2a82141c9551212 0x25bc0a582d900b2 0x2e42142c6af0662)))) (q (q (q (w 0xa1447482e91a22 0xa0c18b8a370eaa 0x7d407c89551172 0x98c5288d48850b) (w 0x1c5c51b83170696 0x21bc36581f5050a 0x252406d80ed01de 0xb92131c9551212)) (q (w 0x10b45a18059011a 0x1b0439c85dd0a32 0x98c51e831b07b2 0xfc456889410c52) (w 0x9545768967088a 0x284c0f8884f0446 0x19a40c988d3099a 0x98c5a087228447))) (q (q (w 0x27c44bd8977181e 0x7d414187170e2a 0x3b407780e110de 0x2da440287f1109e) (w 0x222c3348193099a 0x8c401689370a82 0x95646982231282 0xf94366875d1995)) (q (w 0x133447e8a3d07ce 0xec5a08cad0cd2 0x1cec51b89771496 0x250411882550e66) (w 0x724111853d0a72 0x24dc26689091292 0x19a40c988d3005a 0x97417580708393)))))) (q (q (q (q (q (w 0xb6c474407184be 0x1ae419889c68447 0x23a41a9843a84ab 0x22e44a4834b04aa) (w 0xcc461788e884c7 0x97c12e80590296 0x98c18b87391686 0x3bc43786cb03ea)) (q (w 0x24244a480db01da 0xfc4622895484c7 0x111427782410a7e 0x1ccc4bd89770d6a) (w 0x133408580e10636 0x1764334802d126e 0x14dc29f8d8a8217 0x2bb2141c02d126e))) (q (q (w 0x1ccc142c9771662 0xa6614185d90636 0xa1614185d90509 0xd2c6a4825511d1) (w 0x7d41428733062e 0x90445c894915a2 0x1ae41988630850b 0xdac1a58d4911d2)) (q (w 0x1d2436c8327062e 0x1b2c14289670f32 0x25c407680ef10de 0x90412282430532) (w 0xa0c33489091292 0x95411142858216 0x2d0c18b825d0696 0x7d43a08745146e)))) (q (q (q (w 0x98c43786cb064a 0x24244a480ed01de 0x146421642239172 0x97c02c840d123a) (w 0x2cc4bb8b4315da 0xa641ec87330e72 0x2b441118a3d0636 0x42c14285fb01f2)) (q (w 0x284c2ec86690326 0xa0c0f8884f099a 0x24dc46981c912a2 0x42e4698675005a) (w 0x222c4168a1715f5 0x82c0ff821510de 0xb449b84cd038e 0x42c4a4801c8327))) (q (q (w 0x8562e789408393 0x213c37f8223923a 0x247420584d684ab 0x2bb44b380f91416) (w 0x1e943d189f112ee 0x19a44e7853f0afe 0x24dc266839f0326 0x7220c9c10b005a)) (q (w 0x32646e542238446 0x7d4657888a84bf 0x24428c877d04be 0x21bc0c988e90446) (w 0x213c0168937141a 0x72412a825118de 0x321444541938216 0x133410481fd10de))))) (q (q (q (q (w 0x346a111c02d126e 0x2e9c5058c990066 0x146421784310446 0x1284416891d0116) (w 0x17340c9848f094e 0x213c01689370392 0x64e085825118de 0x326445880330f89)) (q (w 0x14645d384c1035e 0x2f54045825118de 0x2a7c4374033909e 0xb449b80db01e2) (w 0x52c08b8336835f 0x944637884f035e 0x1f4451641af8216 0x52c06580f9091e))) (q (q (w 0x242400c8031005e 0xb449b8b870a7e 0x944637830904ea 0x24742f2884f0116) (w 0xbe08589510066 0x6bc017824d0f89 0x213c085808b17aa 0x2e1c4a886b911d2)) (q (w 0x356c30b402f8326 0x30f459283f30816 0x1e8c4f889771346 0x1334251857f0f4a) (w 0x282c48e853f0cca 0x252458080f90226 0x42c01689371212 0x74474802f105a)))) (q (q (q (w 0x213c4a486b9170e 0xbe0c989510216 0x1e94592840f0af5 0x14fc3c189f112ee) (w 0x104c4fa8b248067 0x133401984d70816 0x24dc0e480338a7e 0xbc5e6891d005a)) (q (w 0x2544085825118de 0x2544087884f0326 0x64c09f402f8326 0x24dc019891c827f) (w 0x7d45684033805a 0x54406d8a9f10de 0x213c016893701f2 0x3324085825118de))) (q (q (w 0x2444fd851911d2 0x199429f81c90066 0x2544017813f12aa 0xb449b84cd0326) (w 0x20b2017c84f0216 0x7640eb88e9060a 0x27e4028888b04e6 0x2440e38ad904be)) (q (w 0x23a4040882c8067 0x3dc0f281e30062 0x282c64c803310de 0x2442f48519174e) (w 0x177c0854033838e 0x1ae42f989508103 0x20413a8225139e 0x20b43d2808b060a)))))))) (q (q (q (q (q (q (w 0x78c47489f11116 0x13340f28afb039a 0x31bc0178033123a 0x24dc085884f04a2) (w 0x85400e40f7805a 0x64e0378aaa827f 0x24744a4813f12a1 0x213c1288c6f0066)) (q (w 0xce01689370216 0x1f1410e80f91601 0x76444583b5049a 0x213c085825118de) (w 0xb449b81ed105a 0x43c07b886f005e 0x213c0f6882d17aa 0xcc01689370216))) (q (q (w 0x2f54416410f805e 0xa7c44587db03ae 0x23a435c83070326 0x24dc45c8033021e) (w 0x944637884f005a 0x21bc01781c70216 0x1994153402f81ee 0xbc075802d126e)) (q (w 0x2ea2019c10b065e 0x71c3cc87330e92 0x3ac60a896709d6 0x24da07bc1070cd2) (w 0x273c07b802d05fa 0xe7c197803312aa 0xce01780810216 0x24dc01984f711d1)))) (q (q (q (w 0xa3a017c02f005a 0xb449b403387fa 0x3de2b782c28103 0x30fa087c1fd0d05) (w 0x179c64882750c92 0x13444d3413f87fa 0x64e27084db099e 0x6be28581191791)) (q (w 0x198465382331589 0x19845a041c98ba6 0x257a10acca7039b 0x14e4640421d80da) (w 0x350c3ec42238afa 0x177467442258c82 0x95619a86788467 0x2b6464c80530fc9))) (q (q (w 0x37c6d9425f82a6 0x98e18182f881bf 0xa0e58e88f308d1 0xa16406875b1779) (w 0xccc5d38d9702a1 0x2d6c1f8836682a3 0x13340a880db1126 0x8fa147c6690bd2)) (q (w 0x9cc13882a30062 0x2ce2f488930166 0x8fe0f2835b0755 0x2bb2139c28504ad) (w 0x27c44bb84d70816 0x13342bc87a50f46 0xa660798c36850b 0xa8e2bc844b0d0d))))) (q (q (q (q (w 0xa9e18584c11765 0x2bf2156c3fd05a1 0xade12187490e3e 0x20045d3875b0ee5) (w 0x231c048868f0166 0x1ab41ab88991242 0x248c2fc85dd0cf2 0xb0e28c892d1256)) (q (w 0x1e14347890110c5 0xdcc49088810166 0x24449682c3192a 0x1464199892b06ae) (w 0x2c9c0e386848587 0x26bc33d86bd01b6 0xd5c161869106ea 0xccc4f6892b0bf2))) (q (q (w 0xb0e28c8629073e 0x46e0cd811b1b41 0xa4442a80f70f59 0x7140b2816702c6) (w 0x46c0fb88ab143a 0x250a07bc09d0136 0x27041c888e104ae 0x158442a42c79156)) (q (w 0x159442a42db8aae 0x2ec24642e38ad6 0x12bc21f80c88177 0xb5c05e848c85cb) (w 0x2ea05ec9430c4a 0x11fc064404d809a 0x2ee3d6804900a2 0x19a40838d510f1d)))) (q (q (q (w 0x2741718923025a 0x1cc3d642d78a6e 0x7dc0de80f702c6 0x46c04e82e305b6) (w 0x3de04c82d7108e 0x2940da83850f59 0x26416b88470236 0x19ec1ab868a85af)) (q (w 0x261445583911286 0xb5c07b82c7100e 0xb6c49789410136 0xbe604e82e31246) (w 0x3dc17c89c111c1 0x3de04d88ab05ae 0x58c5fc80bb10a9 0x70c68481c502ce))) (q (q (w 0x3dc04c809d03ee 0x2ee455809b1382 0x29c14887ab16b9 0x26c45589c10176) (w 0x29940c68b5c8177 0x29442a82910f5a 0x26c45580a9014e 0x63607b8099013a)) (q (w 0xb944978b010179 0x12402980511246 0x3e442a87ad0246 0x7140b381630522) (w 0x22ac0c681c31a12 0x26404e809b03ee 0x14605d88e101ee 0x48c4238c351245)))))) (q (q (q (q (q (w 0x12bc02b892f0236 0xb1402680c908f2 0x238414883970596 0x13645583911286) (w 0x202c45280df0865 0x12343088695100e 0x19ec2fe84af0a8e 0x133461a8941125e)) (q (w 0x46c09188471246 0x134144804f15c2 0x238447c893b08ca 0xe444a1866706d6) (w 0x14b2026c0391156 0x24bc297816701ee 0x250c05d88e1186a 0x22ac04d80510722))) (q (q (w 0x211c491809d10aa 0x59c0df811b0246 0x2740fb804d10aa 0x14405d80f70132) (w 0x364c193404d8136 0x46c09089231aa2 0x1eb40b181bf01f2 0x3dc04c81f7009a)) (q (w 0xe444a1866706d6 0x136455809b00a2 0x1eb406c81890a59 0x2a405281b310aa) (w 0x3dc028804d036e 0x2502026c09d0132 0x2704027c8e116ae 0x1b145b440519156)))) (q (q (q (w 0x1d044bd8a3716b6 0x15e2268a2e80a7 0x1a5462384e1057e 0x1b644d18a4b1002) (w 0x26633d87330e76 0xacc01285f71691 0x2645b48229131e 0x14c19383250206)) (q (w 0x19ec3338b2b06a2 0x238417f838f1286 0x62c4a0892f16ae 0x13447c893b1b6a) (w 0x211c06d836b019a 0x96149851d01e2 0x11cc5178d6f0f99 0x345a04cc9630d2a))) (q (q (w 0x2a442a8051004a 0x9607888470376 0xabc231842707d9 0x143c1a180cb0522) (w 0x36d425c81950b2e 0x27f4248819280a3 0x40c39d89151496 0x8f41938b69011e)) (q (w 0xacc33380530452 0x114c22e89430196 0x313c1c787ab17f2 0x2d5c47089c1070e) (w 0x1340fb88ab1276 0x24bc4a0805386d6 0x3c4423802500a2 0x1340fb88ab01b6))))) (w 0x6ec05380a902c6 0x4b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(7,1966243),(8,119860593524871),(9,77379554490087315038904480),(10,119860593524883),(11,80273342496881),(14,92915846938711),(18,3874333946685798013618372884856932),(19,67),(20,7969822190145161576581),(21,8560118009301034123397),(22,1843324),(23,1015895),(25,8560257638483816030353),(26,70125630542914432319684742),(29,1030001779834429645858621652999),(31,508960088569397265),(35,8560284664480096919750),(37,15570378887),(38,716158662146629732),(39,12885721113),(41,18727619686331602282103761487598722200789003214868),(42,130857454477489),(43,517249969381977045912384761810765018939436),(45,1961803823414759016182111563419314597774636487886028029956),(46,10330568516986596392967),(49,1261030437330010117),(55,633883637758609121719283343517),(56,402913099889380477215662886066372529405956),(58,8560118009301033951367),(59,62871558931741709610090631),(60,132501352726552),(64,1015904),(67,1148541613527785617),(75,1207024624592855044),(76,285857938298936282707408083334315654616395251412582444),(80,72845898136035275568423069),(81,1013431976647188637),(85,130870573697653068282535973),(87,13356032126),(89,65289410679062856842936417),(91,18610368442077862137924355328336510980),(92,15100510248),(97,62870046294216368882516103),(98,67405289081771194986889352),(104,15237379914348661735443),(114,11806353092076257116189),(116,900812290289893401),(126,3726634138599046717459),(128,12886237208),(130,66498004403236016451911820),(133,11275305047),(135,6789117975588439728263),(138,767558490841733622347335901190),(141,716156463525953636),(147,68010047175517984041107601),(148,37783101313563761207443485),(154,1261055726567268377),(159,4888595569564203080609244537487493),(160,56829202836544340738044535964860866642),(162,6287809446716622938160786701434884),(168,294037365301191005848089368592058992484434),(171,14497161351),(172,37222521959050607052932416709768364172),(173,572025878663061577),(175,10404391531424638009371),(180,986374640124461203),(182,72845197002109746018394248),(183,9408852908468805558429),(184,77380144655278988214927513),(185,1585320400987095071),(186,132506252222617),(187,56494340003888496390264673381396824068),(188,140203907678305),(189,725165861937610782),(190,169331568836613),(194,72846340934460285912645768),(201,12544263394568848965638),(203,67405731857672160349945996),(206,10330604557878645956628),(208,1878059875465732132),(209,22884417561),(210,68176767950889),(211,11806425149670160539665),(212,20771398479259925572409333558976823340),(213,67405731727066671241920652),(214,6936696433976968110220),(215,1148541614467260563),(216,7932757550916841644097),(228,7220847335950076851926163622535174),(229,188573022494740),(230,186923755528265),(234,15089891567539663159337),(238,10330469431197724491796),(240,235851888492564),(248,51682885312537),(258,122060287959175),(259,1396225841486692377),(266,107606942294679253848531017),(269,77379554463065167384551569),(270,29319919442325929816432660),(271,65289927228437564365152392),(272,1261096415543894036),(273,1010265461698437987236072407072),(274,309519165960714331812182695984),(281,118211460276420),(284,10773348923201055662084),(287,4612122911576070422557),(292,1324083581899038726),(295,130857454387368),(297,77379554463065167451660447),(298,9445777919612982460568),(299,14093884498192760496193),(300,55530236485657),(301,262463238002884740209226858500),(303,4868313155729237254552852064575624),(304,1153049063056547993),(305,1085469776657268881),(306,633893309312739995191453434013),(307,3726535070953995894825),(309,14021056788619625865289),(311,5192893615759762623600554103029917),(313,38388006895679900657983505),(319,307041168638452088749129244700),(321,65289926922153753148399689),(322,3874253156325746409545),(323,123708548587689),(325,1531279404482240532),(326,1441220604597878832),(327,35893233068993042263294193889471873111),(328,102266259734690),(331,14020088513049668231213),(332,65287897924442826694860933),(333,70125113998062017867710609),(334,27985420333),(335,633883637574105654933947916441),(336,1044941228771451043),(337,114860939934234693262360653),(339,72845197092181738700021895),(340,77077323035185857238147225),(342,7969961828125110509721),(344,8744747577974843482260),(347,15975411849766260514852),(348,171519927166726102179031074584208056066087),(353,529899091572267002558855954497),(355,945843922568313230989049208919),(358,25568772116),(360,7969930299079226892441),(365,1013432525396369508),(366,14610330271413866733609),(368,981902380337037398),(369,1004420928095117412),(375,1013430327178879126),(376,277330607695589446404865884176),(379,5192893603971223177274185726812317),(381,77380661164101506740494489),(384,1085473625552068770),(390,1585336894333050960),(391,8855301950424768430248),(392,170435510526017),(401,279805883643336815767372070929),(412,3837377678728076271624),(413,56660919448825217344222889458448613382),(415,1270082716897075218),(416,15495814495159450034202),(419,170432825663510),(428,14020088513049668362285),(432,77077322904561673680732317),(433,140751985451177),(436,12685009052),(439,851282595832701090),(443,945882908765622199109221318703),(452,1148524020670759074),(454,111225344855152483302383633),(457,1860056473280430145),(458,10920927395333814951944),(460,139650863194270),(461,4612172461617533386772),(462,68726725025821),(472,436900846405025812),(474,55616823417928518548480145),(475,14093884498192760496190),(485,11806479210458210877465),(486,1711436585461653587),(487,983027758704023976658423955460),(488,6287839163020885821705403402207236),(489,27381235811),(490,103375259109585343207776324),(491,896305396087570564),(500,30225949719762040749342724),(502,13423386756),(503,13691822212),(507,1468216364308684806),(508,1153040265353109657),(514,68010268680581851062206621),(524,5838733337),(525,153937466621977),(530,1391660119116791833),(539,923326993851793540),(541,1819512527936544812),(542,1540298698364862486),(544,89464347903039054343864345),(546,188022797295635),(547,169333180112941),(551,65969227129989470451483832263689576469),(554,9445818464106941358256),(555,237502901092417),(557,25569148996),(559,11806353092076122742801),(563,1144046262318383302),(565,572025878663061574),(566,900767759062081561),(568,38387564205347329960124464),(570,77380661164109754017243289),(571,68726725165085),(577,8818588620007882948742),(578,1044941223133708312),(580,4353724369460120518678),(581,131401304367238),(584,1585336894332985417),(586,123314603042287727034376258),(589,210565000077334),(590,11806425149670160670752),(602,61964864567030738534408327),(611,2398355979149968146454),(620,3579060199203040051220),(623,9445746397715199426713),(626,8782545832198088770198964239974440),(632,20670021657),(634,4612172462717984645180),(635,53332152950809),(636,58337681405931763667296401),(637,118211258949768),(643,140202833797321),(647,105016045478050),(650,9445746389468392448153),(655,1585320401255948368),(657,391858252457254919),(660,123160135041179),(678,5839003673),(679,68623545455525960599561125613449609241),(692,7969862720892540469396),(699,139648446742549),(714,8301958157964865118341),(728,531478088182792223),(729,13134590742770001485897),(731,262463237744544753136515039236),(732,14832672917),(735,1008925627435770008),(737,18858303513),(740,132505044328614),(749,140202833617055),(752,7969961824274672197764),(758,4132570614954423861292),(761,12987079847173117632585),(762,3579091724402780667936),(765,423386199231873046),(769,633893309312758013987673882783),(770,227057070858322),(771,13429734148748914294828),(772,2535593386345843464262453545148448),(773,16108069036),(774,8301958157414907936913),(775,9445818464106941120684),(777,14093884491595690663998),(780,38085258972469627871150124),(783,9445818460804648132780),(787,1144046262788145326),(796,218257487470598),(799,633883637721715633571864240285),(801,27984887844),(806,4612235513112767832124),(807,1157564750667579456),(808,63477574150430098133384254892620087337),(817,1927607718643515474),(823,140202833797318),(834,68009493773195773224362132),(836,132506252026009),(843,62870046294220767264604295),(844,1720444884026638398),(845,1261048030589820950),(849,5192928280497533648345992797618320),(856,9408924972660517634224),(857,77077913376034960459702434),(863,4686036006804564664340),(864,13422788677),(865,1769950938648330244),(867,1153014420050870296),(868,68010231796101449700802584),(869,1823994134176776196),(871,15348222541916635971606),(872,4686035996358532907030),(873,3210062254140664520724),(874,117659019165733),(875,554002134774620233),(876,3547445),(877,227057070293014),(878,6247291677090711927236384484638726),(879,68010121075104613750276160),(885,14020088505353288589385),(887,3514649),(888,3547417),(891,3318043),(892,477901681466873220910678270105),(893,3514653),(894,3547421),(895,140750978621593),(896,193528073035870),(899,1585329197751148561),(900,311992928795602618697113722910),(901,3252517),(902,436896998114205727),(904,3252519),(905,132504573952072),(909,633902376256405123706014400657),(910,38387748686308213263155236),(911,3547433),(912,15237560078127516311578),(913,103374594950229245835755524),(914,1783483730447679532),(915,169333179768868),(916,1819512527466643500),(917,1842030525603495980),(918,170430141308959),(919,972895730300821651),(920,10330568534579856220180),(923,35666780058348179494715412),(926,3121509),(927,123709555400911),(929,1024029),(932,3547447),(936,25502392427),(941,3547457),(943,37783101313559910164987921),(944,262473514794756239832910438404),(945,70124486732195721007906981),(946,3252585),(947,1396185709312221209),(951,3023177),(952,3481929),(955,8389099545),(956,1878068122742440018),(958,110513268007047),(959,1945622117152997458),(960,3318111),(965,4612140927074628345885),(967,531476438914875412),(969,1711436586065731629),(971,900803498021822473),(973,34155991763769906499420168),(974,229256094113874),(975,1769950939118215174),(976,756685010740740136),(979,27985068057),(981,869298643609600157),(982,80273342496868),(984,140754601893951),(985,37782916828106975059673108),(986,864771401797632064),(987,14430052520),(988,1544794052796129348),(989,170432825532463),(990,3481957),(991,8855419053362740609158),(996,1085491220154228896),(998,2271899778577775274351287710793772),(999,421971238626579806178417046280720760324102),(1001,1143994578694602878),(1002,1711437685778686053),(1003,279805883643336819066108297233),(1005,9445602261634188107936),(1006,3481969),(1007,196271214460957),(1008,19948973304261590716178453),(1009,13422338053),(1010,131951194325124),(1011,4612217478921706536982),(1012,9408920465212263964832),(1013,1008886589873487968),(1014,47833453920281),(1015,9445602263833815416865),(1016,169331569008660),(1017,436893148883689497),(1020,13134568226422339960873),(1025,3137877),(1026,169331569164329),(1028,37783101313542317979017248),(1032,725163654659670032),(1033,534845713462633787397194891280),(1034,114861087508177387602190381),(1035,10469515325),(1038,1144046262788145329),(1050,563012080190726176),(1054,869296994543542434),(1061,4612172464368527229001),(1066,119860593524836),(1067,208915598860348),(1070,1072087508490742223327675457544),(1071,29058629668),(1077,38388006967745191277461552),(1081,208915598770241),(1082,118761216139465),(1086,8389279773),(1095,14093884498193632993367),(1097,8560262138234951344264),(1099,55531176009753),(1100,563012082606768169),(1101,139646433157149),(1102,140754602959055),(1106,1878069772278186061),(1108,1071984260502142998),(1110,1144031963700273247),(1113,131954817966121),(1114,14362574934),(1120,314468809833471633322033012780),(1121,12101573059248096878609),(1127,27984887833),(1131,4686036004055785652256),(1138,186923755462729),(1143,1878058225996734500),(1144,38388006990268139364401184),(1146,711652310518341665),(1147,77380144799411770892746909),(1149,3578997148810605830161),(1150,224854557237254),(1151,981897982155882520),(1157,7121294490099111927953),(1158,4503133211751977227388334988443788),(1159,11400641839687277518884),(1164,2150098843603384418180325745795078),(1171,208915598770235),(1177,63140865368411048762361011645593272364),(1182,11806479219254303899693),(1187,32038674249289998237229062),(1189,99135754568056224505733137),(1191,1878069772278227021),(1195,562985691710259232),(1196,237503035449404),(1197,391858252255903766),(1198,1589788262325731348),(1200,436900843049132054),(1201,14093884498194169839678),(1202,1720444885033271327),(1203,1540295950055694358),(1204,229254952550405),(1205,29319402897473514894524433),(1206,1720444882952806462),(1207,633902376256387104909458383001),(1209,3416421),(1210,1148536666665377990),(1211,3383639),(1212,10330613552982870097937),(1213,3383607),(1214,2547993),(1215,4353710842166215098388),(1216,11806479219254303899689),(1217,1720444885033295903),(1218,3416445),(1219,127557846098127),(1220,4612235516962065334352),(1221,1080983771162443888),(1222,1396185711392448553),(1224,105014636109975),(1225,1261055726567235604),(1226,1724947384947843173),(1227,13577312602188096593959),(1228,77378373727266028099174416),(1229,9445602263833815285809),(1230,292766964349435936),(1231,22817726484),(1232,120410952949913),(1233,3383679),(1234,4686036006804833157151),(1235,32039854985041848588976134),(1236,71950753133304512586687807332458577926),(1237,127558449897625),(1238,77379554463065167250063519),(1239,38388006967725399866834964),(1240,8523538463),(1241,1085478024068399257),(1242,37783101322570960462282820),(1243,169333179523097),(1244,1391626030229389320),(1249,477898356109135971996419629198),(1250,119303454654488),(1252,257515709381282286892631638024),(1253,3121473),(1254,141304357945408),(1256,9445777919610364362792),(1257,4686035998007800332320),(1258,977373482948296728),(1259,4381456082570165067537778129305630),(1260,77076142159802075190575246),(1261,14093884491595489370191),(1262,3137889),(1263,208915733127197),(1264,1860053724232958034),(1265,77380144830929270763659426),(1266,1441187618913247257),(1267,3449141),(1268,208915598884909),(1270,1153040265353035945),(1271,10330505465492771381255),(1272,3416405),(1273,5192893603971444587742666142507165),(1277,132504641609881),(1278,3514721),(1279,2892097),(1280,4169419077551399444509),(1281,118761685852310),(1282,101709120864280),(1283,3449173),(1284,123709487833238),(1287,977382285551911065),(1288,1720444884831944769),(1289,423386199231897607),(1290,3137857),(1292,869283249036443676),(1296,132506252288184),(1297,1468218013576126470),(1299,3726426968067915546632),(1300,1144046262788087982),(1301,4685909891720340357152),(1303,262470492037476332793191841836),(1304,65288783422205409042309253),(1305,1148536666664984729),(1306,6198831172421740118044),(1307,3416373),(1308,30528070354572625846673430),(1309,1387177407123005465),(1310,45084540436500),(1311,119307279974472),(1312,2535563663694314028210985183100932),(1313,228704928907344),(1314,981897982156275784),(1315,571992890830880790),(1316,436893148883714068),(1317,3514709),(1318,1085473624411111560),(1319,262463238002875734109685170182),(1321,9372026980912867123398),(1322,4686036006804833181727),(1323,14093884494344469831742),(1324,77380661308242536426627225),(1325,13134550210374361751588),(1327,67103352950413652806238343),(1328,127557778612359),(1329,77379554463061318557016224),(1331,8191327264454925869188),(1332,77378373745326614956466321),(1333,72845197092194933510815880),(1335,3210026236890128318489),(1336,3121461),(1337,25568968724),(1338,68727664255001),(1339,69827377684511),(1340,1013428677843869843),(1341,369312763308326932),(1342,65289410566464070132859025),(1343,7674552683927042113669),(1344,7708157486396970436827842188247112),(1345,233104853991453),(1346,4381498177065304712005090233475088),(1347,563017030879035421),(1348,314474553411886585107184074812),(1349,572025876515356710),(1350,3514711),(1352,109964048244800),(1353,235850747641876),(1355,77379554463065167451390111),(1356,571992890830798880),(1357,51682885484575),(1358,69827377504294),(1360,3837377663882521550856),(1361,77380144799408473029337248),(1362,123709756727497),(1363,9372026980912867238089),(1364,123709488177345),(1365,77378373745318368619258009),(1366,1400688211777126460),(1367,77379554476576516559077533),(1368,314470926228392185669124931588),(1369,277332120402534598015944507438),(1370,2576128491667288936085707345477676),(1371,8855301943827497287845),(1372,1787976885251268612),(1374,257520848090832965900962103304),(1375,123709555220649),(1376,3137847),(1377,572024229194088486),(1378,3911083585281550499844),(1379,1787965337157812228),(1380,563017030879035412),(1381,631417429492464188467945594952),(1382,4612235510914549940284),(1383,4612235510913610252320),(1385,292768064666370080),(1386,1013431976714576025),(1387,5152266890178884779361178118946942),(1388,65289410679057909577621637),(1389,170432825663526),(1391,38387896309796550079922208),(1393,2695479),(1394,572025878663004191),(1395,126035128889807458127126548),(1396,127554624208967),(1397,14020088513050473963580),(1398,188022797295686),(1399,77379554490088964775714969),(1400,10920940921525859852326),(1402,4686035998007800414273),(1403,16175186017),(1404,881445952805698026144964837385),(1405,22817685533),(1409,572010484828651540),(1410,91817744769089),(1411,13134536697924534435881),(1412,11400619310142791925782),(1413,1711436586065731685),(1415,2089201),(1416,132505648242872),(1417,1787965337627713540),(1418,1585320400047841297),(1419,292768064666337300),(1420,1387248331662893076),(1421,4612194980717128130592),(1422,4612194980717128302665),(1423,391853302507315220),(1425,132506252411064),(1426,1540300898059345990),(1427,37783433354935644885319712),(1429,8389099540),(1430,436900846740176916),(1431,2292169806059954773563903186337800),(1432,15570616391),(1433,1153039715597222057),(1435,169333179654185),(1436,1080973870121197640),(1437,77378373727307818400473245),(1438,8560118009301436801190),(1439,1261023840260202504),(1440,186923755389001),(1441,3481897),(1442,3121493),(1443,25569034260),(1445,169882935590932),(1446,139651399532613),(1447,140751985516728),(1448,118761684983831),(1449,15973294177),(1450,140754602934479),(1451,8389140505),(1452,544751652698575308123723169932),(1453,226507784814612),(1455,210015244632123),(1456,22818234436),(1457,92369446043669),(1458,14094388937636923261046),(1459,15385147566807795408932),(1460,20669825049),(1461,940942028867007175288410374204),(1462,131948442361897),(1463,19948973304261589440970756),(1464,14610298737421724516418),(1465,1855551774141587557),(1466,15348263093557152038974),(1467,99136086640987943144554504),(1468,229256563556412),(1469,34156213156237183216386080),(1470,633898146454905031001103417501),(1471,99136086640974748669059080),(1472,38388006967749042185568304),(1473,14056905430107817664580),(1475,141295700902000),(1476,140202162249881),(1477,477902286077361478916809924753),(1478,2531609),(1481,2924841),(1482,69821136101401),(1484,900799097895395409),(1485,14647043593583743614985),(1486,27984953364),(1487,756683907134595081),(1488,169883070341180),(1489,69294386217548084602061635661519749186),(1491,905316444572688532),(1492,6288309625574591352972005112725524),(1493,1080950779504418839),(1494,571992890830880788),(1495,262463237744553761983627837444),(1496,64683361092535831728144422),(1498,1540278906820042759),(1499,1261025489527570437),(1500,10920927395333345165320),(1501,10330505457795518857223),(1504,257515709381291294091886379016),(1505,309519165997544756919495245870),(1506,1531279404146696212),(1507,65288783368158364619120776),(1509,117658348609669),(1511,39881383643390443131807643919503704200),(1512,1148536666665394383),(1513,1080943079768596521),(1514,1085460430070161553),(1515,208915733127228),(1516,2548009),(1518,12544155305428878786569),(1519,13288915055),(1520,132506252148889),(1521,1153061707977572551),(1522,1878056575454224404),(1523,5839003677),(1524,115460975634473167488819294),(1526,6235508461952616292425),(1527,292768064666337305),(1528,306262368525139988),(1529,306262368525123592),(1530,436886549196644360),(1531,10330505479785952739345),(1532,869296994543485073),(1533,572010483352567839),(1534,67707262250732623760662624),(1535,1720444884832075841),(1536,968361341395042451),(1537,1396180759831846931),(1538,4685909895567288565780),(1539,279240771163594772),(1540,725166955476254736),(1541,70125040170548928336429153),(1542,981897982156210240),(1543,170430141112327),(1544,9371959419221405409406),(1545,62871559003799854209179781),(1546,423386195876323348),(1547,122060287959241),(1548,869283249304879120),(1549,170432825384985),(1550,140202833592479),(1551,1720506457818873921),(1552,25502244924),(1553,14020097521898996146236),(1554,15385147569556574478372),(1556,208915598417979),(1557,1013429776953188485),(1558,169327542304773),(1560,15973556422),(1561,7121168376113056710743),(1564,9445701345770503897118),(1565,8265109703064537825376),(1566,186922480279625),(1567,130857454723273),(1568,93701159728911094555271192),(1569,77379554481079565961142425),(1571,115457101795695840645996606),(1572,1603340298196131913),(1573,126035128867289459990233148),(1574,1148550411030372511),(1575,4462608015390717002396293422858385),(1576,22817759300),(1578,9408924967160811716770),(1579,8301899612812734611484),(1580,309519166034487785762796896316),(1581,119687567288493311217205314),(1582,9445602261634254364733),(1583,1400689311489990687),(1584,572025876515356704),(1585,17114734814),(1586,1153061706366836926),(1587,1144046262788145343),(1588,2287567419519688425480),(1589,119688342092277903713206338),(1590,1085495067975213222),(1592,963856092365504533),(1593,109961632350229),(1594,77378373745326615895974033),(1596,10469802005),(1597,15385147569556574478404),(1598,15385071003414905503812),(1599,20670062621),(1601,140202833854654),(1603,208915598770267),(1604,170430141284377),(1606,8560262138234951237764),(1607,127556637753478),(1608,8560262142083443769477),(1609,8560262142083645120710),(1612,7969822190145161552008),(1613,13023973340269748535390),(1614,3837377676528247406612),(1615,14093884498194169970782),(1616,5192928280801425499380662037373073),(1617,572022031043412030),(1618,963857187447447575),(1620,13423050824),(1621,229256563826765),(1623,53332152950815),(1624,140203706032318),(1625,17114710248),(1626,1711436586065690689),(1627,8302030241949530955840),(1628,1085486270942552248),(1629,77379554490087314904653984),(1630,77379554463060768935116959),(1632,11275567144),(1633,89464680084040120937947153),(1634,123709487833241),(1635,37783101295547713229193281),(1636,35666890770368059538669590),(1638,140202632290463),(1639,9408920465212465315952),(1640,4353868498393568116767),(1641,4169450606599229415441),(1642,65288783381672462371586183),(1643,7969822189595405721735),(1644,7969822190145161560199),(1645,8389320733),(1647,15973810273),(1648,15570165857),(1649,8855198339041673674776),(1650,77378373727300121617735825),(1651,869283245211238428),(1653,572008835561209876),(1654,633902377437019262421562548381),(1655,131955757908080),(1656,10478448724796764299284),(1658,77380144848956865694474416),(1659,140752589496504),(1660,162147180449284116),(1661,11438305448864239501318),(1662,186923755315220),(1663,229254952722452),(1665,14610393321808985538604),(1667,270233571506176020),(1669,563012082606809129),(1670,9445881514501254799550),(1671,8302034753247350628509),(1674,170437120811039),(1676,756683909819277361),(1678,8560262145931734450312),(1680,869283249036984348),(1681,77379554463065167384281233),(1682,2924853),(1683,1144016018633916440),(1685,1013416029299327124),(1686,2089123),(1687,4501537032622733492244),(1688,55616823417926319323906193),(1691,8855162322339282550812),(1692,72846082648514208631816216),(1694,633902376256405123706484179104),(1695,572025878461554748),(1696,981897982156013608),(1697,1878069771674361929),(1698,118210990252198),(1700,1819512527936528430),(1701,454917443333464084),(1702,28790259732),(1703,10470227989),(1704,10201366549),(1705,107599010140684363212816420),(1706,8264848494286016135264),(1708,8782545827965852241328538023772164),(1710,563017030878855188),(1711,1013398437112578076),(1712,68727664902173),(1713,107598567396306944564469796),(1714,574469467897426504580970389671),(1715,169331569205293),(1717,55616823422433217687486599),(1718,14647012049144764317700),(1719,115457101795695841719599151),(1720,32038969451239472898416646),(1721,15386422093199862169682),(1730,1085491219684327593),(1731,391830761445179412),(1732,1540295950257020959),(1738,103370499912668569754288150),(1740,1085491219751436457),(1741,4686035998007800373308),(1742,17114194089),(1746,4381456084685895986391912255619102),(1747,8560262142083443261509),(1750,8560118005450527793189),(1753,28790415380),(1754,1013431426018943123),(1761,20737351700),(1762,10000244796),(1766,9371662145907978174590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562890 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30044d183b71245 0x1461b58bd70fea 0x128414689ff0af1 0x316c631893f05d2) (w 0x24ec2668523158e 0x144427f409b91f2 0x2cac077809b1246 0x23404589151196)) (q (w 0x114c0658b57108e 0x36d449780cd0892 0x1b6405583168177 0x26c61e878d0157) (w 0x2cac0778669099a 0x32619983b4817b 0x2f448a851914f9 0x268449180c91196))) (q (q (w 0x2ec42a8b57108e 0x250449780511286 0x1eac2878db511c2 0x940c781910696) (w 0x22ac05480a70376 0x58c066804d03ee 0x11ec42a402586d6 0x143c29380c708a6)) (q (w 0x146455818f0322 0x6fc02682db02b1 0xb1402940bb83ee 0x114c49780c71282) (w 0x36c0c580bb0a62 0x7dc02681bf00a2 0x14c627804e80a7 0x6fc02880f1108e)))) (q (q (q (w 0x1340fb88ab004a 0x12bc6da402582c6 0x1461c587aa809f 0x4ec373897b1911) (w 0x24bc02888e103d6 0x3040638059009e 0x211c48681911246 0x6e40698121035a)) (q (w 0x9407c811b036e 0x1340fb88ab06d6 0x15840e1402582c6 0x13dc4978db50152) (w 0x48442381911246 0x1340fb811b01a6 0xc9a027c02502c6 0x90c3a48d5906da))) (q (q (w 0x19a44b385fb0f32 0x102c1f44051899a 0x1c5c12e84d715da 0xa74115878d0f32) (w 0xe8c21d83211ab2 0x1334509836d06e2 0x14659580ef00a2 0x2bb42bc840907d1)) (q (w 0x1e343cc87af09ae 0x1b2c02880ab099a 0x32407788cb1426 0x19a426686091656) (w 0x211c06688f91276 0x250a028c92f16ae 0x144491856d1a7e 0x36d442a84490a6e))))) (q (q (q (q (w 0x2a40e0834b0a4e 0x7dc0b181bd1282 0x3c45ab884680a3 0x13c4a080510322) (w 0x940b1804d03ee 0x149c2298854809f 0x31c069847b0322 0x29c17a81c3037a)) (q (w 0x22ac02788e10f56 0x940b1804d03ee 0x1463578570809f 0x14419782330129) (w 0x23841df83c5018a 0x146423894116ae 0x14e4b689db1181 0x2d5c4708b8b00a1))) (q (q (w 0x211c6da84531282 0x3c42dc80a910aa 0x63c0e081bd0a4e 0x9402781ad032a) (w 0x7dc455800d02c6 0x1cc6a8400d809a 0x27c44e184db0182 0x48c1ab87a511c2)) (q (w 0x12842b88acd0af2 0x29402688ab0aea 0x10d44a1867b0a6e 0x7dc25a89150872) (w 0x3d4158860a804b 0x14c425c869708c6 0x12d41f68025125e 0x343d6804d03ee)))) (q (q (q (w 0x18b452140258c52 0x13e26d8ac913e2 0x2ac423d84070989 0x354407780e10d2e) (w 0x248c447846b009e 0x9416d82e3125e 0xe402681f70c52 0x19ec29b800d0f5a)) (q (w 0xb1c0de404f9286 0xc0c17181651246 0x1a5c06084bb04c6 0x7dc455811b00e6) (w 0x343d680a5009a 0x25638080c680a3 0x23844f8830b0f4a 0x211c6a88b5709b6))) (q (q (w 0x29402681f700a2 0x14629b800d0f5a 0x2a607a830b0209 0x1a5c06383ed0142) (w 0xb6c26184b50a62 0x24fc028892f0177 0x29402681f7009e 0x2ea027c00d0f5a)) (q (w 0x1eb4052804d03ee 0xc2c04a4051801a 0x24bc345835711c2 0x29402681f700a2) (w 0x19ec29b800d0f5a 0x15e4247807680a3 0x24bc49185f3122a 0x24fc01282db05c6)))))) (q (q (q (q (q (w 0x202c4c289fd00a2 0x1340fb804f100e 0x250c29b800d0f5a 0x276c0c940259282) (w 0x65c4f889a301b6 0x15e41a587a50f46 0x197c29b84a1159a 0x1a5c05480c6809f)) (q (w 0x13c49f84bb0142 0x29401c804d1276 0x24542ae892f1286 0x248c17184b507da) (w 0x1eb40fb8025099a 0x238201cc941001a 0x211c027c9c316ae 0xe42298697018e))) (q (q (w 0x248c17181231282 0x7dc4558025099a 0x343d680a5009a 0x211c024804e804b) (w 0x22ac34b80c3018e 0xe6052804d03ee 0x1cc5e783b916b1 0x36c6a8810f0332)) (q (w 0x123c25d84530762 0x133425a89410072 0x159c49789230022 0x942b1856d0ade) (w 0x1eb4052804d03ee 0x18ea012c537001a 0x232c46984a10bf2 0x334450c403991a2)))) (q (q (q (w 0x13340e3866910fa 0x2bec32f8ace8093 0x16043d289f106be 0x254c4d9891e809f) (w 0xbdc59d40518662 0x1444d8887f00e7 0x21f4430820b161e 0x1334017889f0662)) (q (w 0x146448d86b9147e 0xcc4588891a80ef 0x1abc5a7409580ee 0x28604a80770662) (w 0x294c49483f108d5 0x24d412885dd0f6e 0x27ec1fc89510d76 0x294c1de8c0a814b))) (q (q (w 0x27ec19880b302aa 0x234467180a98bd2 0x1aec49a812d014a 0x1dc050805107f2) (w 0x3352028c09513f6 0x45c3f2407780f6 0x33da04ac07700f7 0xbc49540a18d76)) (q (w 0x2ee2718cee814b 0x1664202852f1315 0x7c44448537197a 0x14442680bb1362) (w 0xa1c46885130d76 0x32ec4c540bd9236 0x2ec298852f199e 0x1aec05e89530fd2))))) (q (q (q (q (w 0x323a05dc91b0a26 0x2f62ee815707fa 0x246c05d8aa91251 0x3061978b328177) (w 0x225c49f40bd817a 0x213405e892911a2 0x2f419789ec817b 0x19a40838ba8817b)) (q (w 0xca2062c32f0187 0x13c459b8b030572 0x19a408381f11912 0x1d2436c80c511a2) (w 0xbc26684db0f1a 0x2f4286892901d6 0x24d44268945073e 0x1edc4cf8928817b))) (q (q (w 0x3ac39d891b1496 0x24fa062c051109a 0x234406280eb0fe2 0x1cda062c051109a) (w 0xd2c27c882b03d2 0x3ac083832f0632 0x41c44486d106d6 0x199c4a8853f1362)) (q (w 0x9d2064c6af12a6 0x2c4c68140d3860a 0x37e0758961180a 0x7a406f8537182d) (w 0x8d41a8829b1056 0x2da4278817d0452 0x24a4286893f01d6 0x254c48289450192)))) (q (q (q (w 0x17a419789510d5e 0x268c3338be88193 0xe044f4805681bf 0x1a545af80eb09c2) (w 0x37c29d854319c2 0x1b644d18a4b1002 0x32433387330e76 0x254c33d8905128a)) (q (w 0x15e2f489510d5e 0x38c1af8a7313bd 0x2f402b80c48193 0x246c42680bb126a) (w 0xb2c1b7405780a2 0x278c2148a6b149a 0x27b41e383c90686 0x1ae419783070542))) (q (q (w 0x19ec54440bb8bc6 0x3160758d86817b 0x13b4302819d0e11 0x32241ae8b030652) (w 0x133418c81070cd2 0x1e3436c86f10e92 0x3ac4cf878312ee 0x2da207ac39f01bf)) (q (w 0x1a1a07bc0bb0daa 0xc2c26086550bee 0x25e426d88230cbe 0x1b643778a4b1002) (w 0x3d446380f70e76 0x3ac05d85e30d72 0x1a1a07ac057014a 0x15b466640f7859a))))))) (q (q (q (q (q (q (w 0x2ec3db80f4820b 0xd2c59540f580ae 0x1ae419783070792 0x2302087c91d01d6) (w 0x133c1f289e90a86 0x199c33d8695193e 0x247c30884db09c2 0x337c4d18a4b1002)) (q (w 0x1cec36c8b0f0bb2 0x245c4768b690e66 0x43c462823101d6 0x2df2087c91d122a) (w 0x2e3459f411b8772 0x3d40874123936e 0x1edc42140f580ae 0x2cdc53889e8821f))) (q (q (w 0x2ae436c8c2c82b3 0x18e44cf878f0f1a 0x58e2668a130cd2 0xec4564844b0c0d) (w 0x253c2258a4282cb 0x281c0bb41678c0e 0x7bc3fd8497093e 0x59c46b86871312)) (q (w 0x1f2c0b280e101de 0x56450981630e0a 0x9c33d853f1362 0x211a0b1c4cd10fa) (w 0x2ba20b2c05101ea 0x213c420846b02ae 0x178c03c8841021e 0xc320b3c8410176)))) (q (q (q (w 0xfdc511846f1936 0x754509876908d6 0x199433d84cd004e 0x29403c81778a7e) (w 0x5940b3850d1086 0x3d442080bb1072 0x2a8207ac05700a2 0x358416c8d2f0b46)) (q (w 0x20c46a7865506be 0x614298845d00b2 0x11c2408a6311fe 0x211c25e859f0a4e) (w 0x178c266802d0cf6 0x210c33387c91072 0x59614386b91552 0x178c0b286b310a1))) (q (q (w 0x211442089c5097a 0x7c44964165906e 0x1f2429b8b0f11aa 0x12f42cf804707fa) (w 0x2c3c49c41678bc6 0x59e05d86b902ce 0x73c02c816d1049 0x315420d81391106)) (q (w 0x14dc2e18865189a 0x13340f8893710fa 0x232449080eb020e 0x144c28688a71272) (w 0x36620b3c0bb02ce 0x59c389416d865e 0x14402b80f502ca 0x14dc0758cea82cf))))) (q (q (q (q (w 0xd220c2c1070f92 0x208c37d81db19e2 0xc2c1dc83010e76 0x19541af89b70766) (w 0x1174016886318e2 0x167c51085e30a62 0x228c28986b9097a 0x1bbc0e781328313)) (q (w 0xc2c02c87471046 0x10bc07580ff1836 0x121c24088810ca6 0x6140c482e1197a) (w 0x12f42cf85270bc6 0x2aa43e485130d72 0xfc421287f0830b 0x24bc64780eb099a))) (q (q (w 0x178c3db892102ae 0x33436141899192 0xa9c60987030fd6 0x20940f9830b0982) (w 0x106c02e813900ce 0x21f42e1886500c6 0x3ac2668883126e 0x143449081071362)) (q (w 0x9c0c288c90312 0x3d40b2839f0176 0x1760b3805100ae 0xcbc43f807310c1) (w 0x3a44d8891d10fa 0x1ae42848911099a 0x5b40744063913e 0x1740b3891300c6)))) (q (q (q (w 0x15c02880f502ca 0x4cc0ed88608177 0x3e44108797155e 0x26b450484c3148a) (w 0x1bbc60d887f04a6 0x1fc4399873b12f6 0x24440758aa3122a 0x18c0b688c50176)) (q (w 0x14402b81650d72 0x3d402e891302ce 0x1764db891c80af 0x21fc4ef8105123d) (w 0x4d409b891101fe 0x247436c880101c6 0x71c02e873b0dde 0x21fc5ca871280bb))) (q (q (w 0x71c02e886103f2 0x317c60d405d80ae 0x232406f88c680c7 0x3362fb8d608177) (w 0x31608381c70189 0x22040fc89df10c5 0x2c3c49640e99836 0x1b644bd880101d2)) (q (w 0x106436a8b690e66 0x1edc02b81c7014a 0x84c42c40e980ba 0x231c26680bb10fa) (w 0x3ac67c40f5873e 0x2e540fc8880826b 0x339a0b2c1c710c6 0x71c1cf80df172a)))))) (q (q (q (q (q (w 0x2cb2064c0c902ca 0x30406441658a7e 0x30402b80a50d72 0x32635c805d01d2) (w 0x1ae406084191259 0x17407480c9161e 0x2b7a02ec057038e 0x199433d89d318ba)) (q (w 0xbc58788510a7e 0xc1c06088451086 0x1ae40e38287065e 0xb040218bae8193) (w 0x3bc56f835d06a2 0x274c4788cc901c2 0x5943328a2b0cf6 0xbc03c84cd0a7e))) (q (q (w 0x32e428689c51086 0x3a64208849004e 0x59642481631089 0x84c67a80cd1061) (w 0x21140bb8164819b 0x178c35c839f019a 0xeec03c867b1072 0x21040e380c901d2)) (q (w 0x213c028805700ba 0x324087805100ba 0x15c028805d1082 0x34dc5ca888880bb) (w 0x1abc4a8874312a6 0x1e60e3839f0182 0x1e449480df12a1 0x1e61cf8287126a)))) (q (q (q (w 0x15c02880c51099 0x1edc49440c980ba 0x246c42680790192 0x146028805700ba) (w 0x259202bc5570145 0x167a03ccc1b1582 0x248a051c59d0a4e 0x128458e83b1099a)) (q (w 0x1ae435786268193 0x27c44c28a80819b 0x1d5429c853d0bfe 0xba424e85f51012) (w 0x272c65a40e9899a 0x143468e410f851a 0x59e075899e82cb 0x32d20b6c5550d49))) (q (q (w 0x2fb4470418594e2 0x238c47388db11ba 0x33f45a286ea8313 0x17e42e7884a8317) (w 0x25a43b68b76831b 0x173c03283e301ce 0x656266818c8323 0x167a0cbc40112e9)) (q (w 0x21743ba419d8972 0x6b603581ed1296 0x292c3de87ff16d5 0x1f7c3fc41b38f12) (w 0x61418c41b78462 0x2f120dcc3570cbe 0x17e42e783df0366 0x219c685885a8367))))) (q (q (q (q (w 0x6fe487868c8377 0x706470825911b5 0x15044a98ccd1111 0x296a0e1c5370a7e) (w 0x292c39c87bd039a 0x123c11941c58e76 0x17742868aa6839b 0x218412c886683ab)) (q (w 0xfc429b8abc83b7 0x1eca0f7c50109fe 0x17e40f9c0f70cbe 0x8c40fbc5d101d6) (w 0x752119c8e111d2 0x337c27e86790d3e 0x8f62ee850d07fa 0x1bac0c683df1705))) (q (q (w 0x211c2fc823d1082 0x247c141895484a7 0x98e12c887e84bb 0x223c4b380431561) (w 0x10e29f8665164a 0x1ac0aa82091059 0x198451e428980b2 0x35cc3d242939a96)) (q (w 0x3241fa85f311fa 0x199429f84cd08d6 0x294a064c67b1246 0x28ea153c5dd1452) (w 0x20c20dfc35f037e 0x20ea157c74303b6 0x27c0d541c18382 0x7ec00588f70a62)))) (q (q (q (w 0x964421409f80ae 0x2a0d5c9231222 0x2c1a0fdc5310a5e 0xc7c3de873b03c2) (w 0x8c41af80ed1506 0x247c12c885083c3 0x22fa158c8d51286 0xd5c5d041c18382)) (q (w 0x98e13188768567 0x1b242cf42b9910a 0x1840e440a38146 0x174c3b887bd0846) (w 0xfc457a41c987be 0x267c401888e8583 0x2d5c07588eb11ba 0xf7c1188292858b))) (q (q (w 0xb1e5ab80de8527 0xb5e42882cb805e 0xb6e28985191272 0x1aec19782130185) (w 0x1cec278835711d6 0x226c6d988710e8e 0xbc28b885101d6 0x3640f18cf08187)) (q (w 0x51c04587d3105e 0x8a45268143010a 0x21c42bb835f063a 0xccc45e8307053e) (w 0x21cc2d6831681b3 0x364475801d06ae 0x292c36c86fd0ffe 0x6345a089530f1a)))))))) (q (q (q (q (q (q (q (w 0x283c4a1824b049a 0x24e401784cd129a 0xccc16d891f0186 0xd5c5a68b7881b3) (w 0x34c407c8cfa8287 0x2c54361882f0e1e 0x1d043c887a5176a 0x36c07080ef0286)) (q (w 0xd5c3868b2b111a 0x13340178669004e 0x3620a1c91f04a2 0xb6c061851b0cd6) (w 0x50c32740c3925a 0xccc33c8943031a 0x177c266802f05ae 0x104409c40d9923e))) (q (q (w 0x41c07587ed0dd2 0x177c1308851119e 0xd5c4a6891f003a 0x36449c8abf11d6) (w 0x173c4a14143805e 0x740a186b712a6 0x253448f80d91272 0x1a1412f889281b3)) (q (w 0x214410683330122 0xbc43e88710a9a 0x23ac06c85df099a 0x21420a1c6b7157e) (w 0x23ac0a182610a9a 0x21c20a1c5df157e 0x2e9c45681f510fa 0xccc04880b302a2)))) (q (q (q (w 0x3640a1893905ae 0x24b4266802f0cd2 0x3ac58f40c38186 0x1aec2a688ea81b3) (w 0x19c41784bf0b3a 0x10642898139038e 0x14dc06c891f0b86 0x3ac16b81f11272)) (q (w 0x23544968851020e 0x370c58c41438186 0x51e06188d5125a 0x1e3459b82b70e49) (w 0x8c45a081c50e4e 0x18e44a181518ba6 0x2534013891f0a46 0x2354266802f0cd2))) (q (q (w 0x78e49681470186 0x223439180f915ad 0x190c65787410f22 0x7c6203802f06ae) (w 0x309407c83f10d9d 0x1442b48a530ba2 0x7c44758d271622 0x4b4266802f0cd2)) (q (w 0x177420380ef01c2 0x78c4a182310a32 0x50c0a380db0aee 0x78e06188d5125a) (w 0x7c646a88051285 0x2b644a9866d013d 0x30446e68d0b10ea 0x145c02b8ad71286))))) (q (q (q (q (w 0x17744d588eb041a 0x1ccc4bd872d111a 0x26ac475835703e2 0x27e46a892d0bba) (w 0x2c443e08d5312a5 0x1c944758d27056e 0x201459b872706ae 0x2dc20f8c231129a)) (q (w 0x292c10a88e507aa 0x1cec4bb87710f7a 0x174c0f887330e72 0x148c4a18b4d0c72) (w 0x24e428b809f123e 0x51c06d857703c6 0x30c46a8143025a 0x24b4334802f099a))) (q (q (w 0x2ee204fc94d004e 0x254c02c8d531726 0x349c588820b02aa 0x3bc1ab85b711d6) (w 0x2cdc39380db01c2 0x21c40e287f1100a 0x96415881e10a22 0x9c2e983df0462)) (q (w 0x94448f809f129a 0x1d52061c9551286 0x43c146865d18fa 0x22342fc85cf06e6) (w 0x331405c8943169a 0x142455f88eb123e 0x50e06188d5013e 0x17e41ab81b90365)))) (q (q (q (w 0x6ce4a1814781d6 0x23ac0a18851005a 0x247c04f8509157e 0x250a0a1c0c311aa) (w 0x6e649c809f04ba 0x250c2e785f90449 0x50c49c84a112aa 0xf7c5244143923e)) (q (w 0x25520f1c1eb0942 0x14440dc41f196ae 0x27c2ba81f110a2 0x326401881b0841b) (w 0x85c093807504ea 0x14242ef83330116 0x1d40d9885080eb 0x20bc1068939005a))) (q (q (w 0x235448f809f05da 0x1d60a182d90186 0x62a0a1c509157d 0x3ac4a185cf0bf2) (w 0x50c0dc851110a2 0x27c03a88eb12aa 0x1d606188d5123e 0xd2c13a82210791)) (q (w 0x1b645b483190452 0x3ac67e878d0de2 0x2c444a1851110a2 0x27c19786b9060e) (w 0x7c4475418b8bbe 0x1d44a9818b0363 0x6ce48f80c311aa 0x2c54417808b178d)))))) (q (q (q (q (q (w 0x2de443880db0f4a 0x2d341ab87431656 0x2144199851112aa 0x27c0c588eb0366) (w 0x254c06188d5123e 0x353439d418b80ea 0x3ac1ab81b389e2 0x2d3442880b911d6)) (q (w 0x62c49c86890286 0x30c46a807512a6 0x3fc3eb4075813e 0x2e1c5ab88ea8317) (w 0x101c0ea862900ba 0x6c202ec09f00ea 0x27c03a805d0182 0x8f401a813e80bb))) (q (q (w 0xccc04885e10efa 0x14342ee805d10a2 0x4ca01ac09f00ea 0x79c377888d01fe) (w 0x1f4c417873b14f2 0x1f404784f101d6 0x10bc1ab885100b2 0x23ac4aa82d11922)) (q (w 0x24e455281431822 0xff428685dd006a 0x1d43db809f00ea 0xbcc1364035813e) (w 0xa0430f405d8496 0x34946a940758bb2 0xba03ec2310fe2 0x88c02d409f81be)))) (q (q (q (w 0x30841d782950e56 0x1bbc4fe8753062e 0x1d1c4bd8a37130a 0x39c06e81eb0e82) (w 0x10f4345405b86ae 0x1ba4373898512ee 0x2dbc01e80450276 0xdc41b6805b0652)) (q (w 0x19a4013835714de 0x39c06e81eb020e 0x27c2718251014a 0x16e04f810709b2) (w 0x350c28d82fb18f1 0xf0204fc575080e 0x18f450c82d91882 0x23f41a584951a7a))) (q (q (w 0x4440898c870d1e 0x27c36387230bf2 0x267c3ce80e101de 0x25dc3ee84cd0e86) (w 0x1ea43a489f1130a 0x9c3d787a50f46 0xcbc33484e31a5a 0x337c30886af06c6)) (q (w 0x71c0b9409f8bbe 0x1eac31f8d3d1066 0x63443340c19062 0x30437f82fb1952) (w 0xcbc35784cd0e86 0x27e6ce8d2d013e 0x20f4056834513b1 0x2eac5558475060a))))) (q (q (q (q (w 0x21b4076878f01f2 0x70c50782fb049a 0x3674310809f109a 0xcbc1b18b0f19be) (w 0x19a42ef8d2d0d5e 0x16b442f878c813f 0xd5c27a801d1682 0x239c4a2893f1236)) (q (w 0x2b626686ff161e 0x2b4060cb0f1099 0x1ec0a740ad813e 0x7d406d8cd91462) (w 0xccc1ab8cef1656 0x213438688890cd6 0x133405686ab11ce 0x211a03dc09f09c6))) (q (q (w 0x8c02140ad8bf2 0x268c503844509ae 0x8e3fa87fb12ee 0x14fc26686bf0d0e) (w 0x2b40ad80350cf6 0x15b45334043806a 0x268c60f85c481bf 0x2f5c54587f50482)) (q (w 0x1e4c49941338cf6 0x274404880a8827f 0x56c02180508153 0x294421809f006a) (w 0x1afc26680228087 0x223a011c15b0a7e 0x18cc315830d13ba 0x8c3a88687003a)))) (q (q (q (w 0x5ce04f80350cf6 0x94451f80a91221 0x2e0a054c39f0bbe 0xf7c2fc87d50b9e) (w 0x2a449181b1831a 0x3162054c0a5006a 0x18441ef84a106be 0x32cc4918a3f10c6)) (q (w 0x2a4357836305f6 0xcbc15080a502e6 0x24a2054c0430bbe 0x2a4052809f161e) (w 0x3b45a389de813f 0xa7c491886307be 0x24a435c830700ea 0x14404f803502b6))) (q (q (w 0xa8405280430152 0x2482021c5df065e 0xc7203ac8431356 0x1b644f083390b4a) (w 0x9d43c6878300b2 0x219415580ed15f6 0xd2c5be848f0522 0x121412589e30686)) (q (w 0xc1c50781710792 0x30cc49a8b110d72 0x177c19782a11356 0x14433d8667099a) (w 0x27842d4831c813f 0x2a1c3c687830db2 0x353c418828b06be 0x121413780a9899a))))))) (q (q (q (q (q (q (w 0x211442686bb060e 0xcbc1508051013e 0x27e33d86670bbe 0x20cc301806f0151) (w 0x1aec4208a77090a 0xcbc1508845050e 0x1be33d86670bbe 0xe6a054c93117d9)) (q (w 0x1b644f0831d0b56 0xd7c34588010fea 0x348412f417181da 0x244529817110ca) (w 0x17e40548913138a 0x199c266832f090a 0x26ac04f86290cf6 0x2942ef803500de))) (q (q (w 0x1be2ef804300ea 0x173c2fc86d7150d 0x211417d8864813f 0x26ac1b088308153) (w 0x1abc19782a10152 0x21344d589348153 0x12144e280a9013e 0x1bc58786af06c6)) (q (w 0x2940218075099a 0xddc27240438bbe 0x1de43bf8755100e 0xd5c2668669004e) (w 0xc5a037c3750cf6 0x1bc2d285a3030a 0xd2037c3570cf6 0x27e58780758266)))) (q (q (q (w 0x177c41d884d06ae 0x5ce1ab81328153 0x2f8435688e712a6 0x177c054833304c2) (w 0x1bc49740a98086 0xd44988251003a 0x248446f8935161e 0x1222054c0430152)) (q (w 0x6160888373038e 0x2ff46aa8883174e 0x1df41ab847710ca 0xccc2fc85cf1226) (w 0x742668669108a 0x45c00b41b99262 0x237c0dc892e822f 0x6e605480431242))) (q (q (w 0x177c33c86ad00e9 0x14bc36441c386ae 0x1fa40c2883283e3 0x22740f8866902de) (w 0x742e789c51082 0x177c35682611092 0x1bc00e41858c52 0xd41ba8ca300df)) (q (w 0x94433484cd030a 0x49c411418586ae 0x21ac4d782ed01b6 0x145c356803506ea) (w 0x177c421833304c2 0x1bc01a412786ae 0x20c443482610d5a 0x17e41ce8127030a))))) (q (q (q (q (w 0x2a40dc85df04a2 0x211c19981c280df 0x61628b8846824f 0x1be0dc806f024e) (w 0x177c048825f14a5 0x5c442d8d5f0312 0xd4470867b0bf2 0x133413085170d5a)) (q (w 0x281446e883b0cd2 0x2a431481b900de 0x20402185df04a2 0x12841ef8c5880df) (w 0x2c3c49482c31222 0x248c1ab8133006a 0x177c66f861111ba 0x45c0a740a9814a))) (q (q (w 0x21fc0fa8d6b1462 0x28c46d2411790c2 0x221443381f51ad6 0x71c3af8810824f) (w 0x6342fc8117174e 0x1d0c59580db024e 0x133419983570e1a 0x206c253804e822f)) (q (w 0x21e40bd81fd10b6 0xa3c0aa8541038e 0x6242fc80910166 0x1af403d811711c2) (w 0x2942ef86790aea 0x1bc02180a90666 0x1d2418888da8123 0xfc440682d10b8e)))) (q (q (q (w 0xd40ad846b111e 0x2a40488b0f0c8a 0x337c33c8611014a 0xccc03780430bbe) (w 0x1c2c62d82848123 0x9c3218239122a 0x2a61ab8b2b01de 0x15e41b8853d1785)) (q (w 0x2a43aa87a5051a 0x17e42ff86350c66 0x1a3c00e867d0c02 0x9c3a8868b1852) (w 0x316a054c35704a2 0x30f45da82850c72 0x135c2d789150942 0x18145038317003a))) (q (q (w 0x1fd43fd86d912ee 0xd403d80a91002 0x9c1ab8b2b1b36 0x1464054c4cd0cd2) (w 0x2382059c06f0122 0xd403d8117831a 0x133405988db02b6 0x1bc04885190086)) (q (w 0xebc17689288167 0x1ebc01a875b161e 0xd5c0f68b1518c2 0x2f545828034824f) (w 0x36b418b4133961e 0x20043a086d90652 0x197c26a868b16f2 0x248a0bdcb2b0cb6)))))) (q (q (q (q (q (w 0x24a407c817b031a 0x22c09982090296 0x2cac06d81271046 0xccc2ef8357116a) (w 0x10c0598a3f11ba 0x452048c09100de 0x2b6c18d80b38082 0x199c3a486d9068e)) (q (w 0x244052411586ea 0x49e1ab8d9a8123 0x281c18b85af09ad 0x21cc40087fb0db2) (w 0x1c8a099c3570bf2 0x20043fa874912ee 0x316c12385fa8297 0x21cc30085ff0e56))) (q (q (w 0x1b0c089814b1852 0x175c3e187c70eca 0x101c07080ef0266 0x1ec1ab80a91656) (w 0x9440138127006a 0x10c41d8849003a 0x2444278843099a 0x173c129401d80de)) (q (w 0x3e424d86988087 0xdd427e85010a6e 0x173c3308cc680df 0x17e442083df09ea) (w 0x2c3c4268507108e 0x177c03a801d06ae 0x2cc1a3407586ae 0x2fec5eb88010e92)))) (q (q (q (w 0xd5c3338375153a 0xc9c059832480f7 0x210404781648123 0x135c1ec8847031a) (w 0x318c42680910cb6 0x23d40f6856d101e 0x1d2450383a903b2 0x177c40087fb0eb6)) (q (w 0x1d4422807b006a 0x7427183571656 0x211c2fc80c08153 0x1ec01a80a910e6) (w 0xd5c5958075108a 0x21ca054c01d09c6 0x18da059c801015a 0x6340998841039a))) (q (q (w 0x184426b83d9108e 0x20cc2b6865f0d52 0x1f743fd8a0706e6 0x213405688730ffa) (w 0xd4054836b02f2 0x138c1ab8b2b00f6 0x177c03a8845003a 0x203c04180de8183)) (q (w 0x21041c6850d02ca 0x177c1ec83df0b5e 0x20e1cf8101003a 0x15441d184730c79) (w 0x314424a89890b02 0x10ec39587810106 0xdc442480271ace 0x281c1b9883306da))))) (q (q (q (q (w 0x27f43fe87dd0ff6 0xc5c05688730ffe 0x5e442680b30db2 0x2cac03d80350152) (w 0x211400e84e306ae 0x211c06085df00ea 0xc6c0868a4e80eb 0x1b6408a8347062e)) (q (w 0x213a03dc0270e92 0x205c4ce407580ea 0xc4c0aa81c70412 0xb64114823b0062) (w 0x1f94042802b04e2 0x13f427f80af0232 0x2c3c6598d9d0d3e 0xccc33c839f006a))) (q (q (w 0xc62ef8a610a22 0x28a440e85c11679 0x1af40e180b88107 0x177c33c839f04a2) (w 0x30ec27f40858d22 0x21940e385371462 0x1d0c33d8a991586 0x1714040824106ae)) (q (w 0x14442ef833319be 0x15ca054c03106ea 0x66c40b80db02d2 0x1b6408a83170636) (w 0x13fc29b8699101a 0xac11483d70232 0x191c03785c104da 0x21435b80a90c22)))) (q (q (q (w 0x261c018869106ea 0xccc288867914c2 0x7427185df00ea 0x2102015c39f0202) (w 0x2134423823d0506 0x213c1288a051622 0xac41d8143108a 0x10c4234031803a)) (q (w 0x21144278251140a 0x2104015883b0286 0x213400e80310a1a 0x203c251804e8087) (w 0x20cc59d82031062 0x20dc0e388f10a8a 0xdac5bc8b74809f 0x13c1e483c70696))) (q (q (w 0x18441ef86670cf6 0x2c3c57b8847006a 0x210402186b9060e 0x213c42280310a1a) (w 0x281400e883b0286 0x2d82018c2510056 0x474403814f13e2 0x10e1b583990d2a)) (q (w 0x2445b88d6d064d 0x239424880e101de 0x27c465589fd09c2 0x2034403880b0e92) (w 0x19ec33380270d2a 0x122c0de404f87be 0x53c04587b501aa 0x184402181530052))))))))) (q (q (q (q (q (q (q (w 0x14dc47881c7023a 0xe0c43c811d09fe 0x184427183df009e 0x10e33d866711c6) (w 0xd402182ad11b5 0x2c3c32288e111d2 0x337c53089d11622 0x177c00e80310a22)) (q (w 0x10e128802b140a 0x273203ac08308cd 0x238447388db0506 0x10c11e80750d5e) (w 0xac50289d119be 0xc4288898704a2 0x31ea021c01d0bbe 0x2d444b240858b9e))) (q (q (w 0xe0c3a088070656 0x46427f408b8cce 0x90463d808a8123 0x236c54885c50b9e) (w 0x239c01a81d500ea 0x33145f086ad10f2 0x274450288e111be 0x14444c3802b04a2)) (q (w 0xc402180810bbe 0x30ec0a7408b803a 0x21946908d551462 0x244c1ef85cf0252) (w 0x121449a81d50bf2 0x22c0a18b110d5e 0x274453080430102 0xac50280310a22)))) (q (q (q (w 0x7612885df003a 0x17e42dd873d0fa9 0x8c406185d307be 0x232448989350d5e) (w 0x1edc4d58679090a 0xae1988b11003a 0x1c9c02c85b71771 0x1c7c36c8155166e)) (q (w 0x348406d80e101de 0x1fe40db807d0f82 0x24d41ef85f90462 0x24bc49888c91226) (w 0xcc458887b7004e 0xd2c4cd83948063 0x1b640aa880500b2 0x1f43e080db0e3e))) (q (q (w 0x16da021c2311aa6 0x2cdc393810901de 0x1b6419283270fe2 0x22e11880270e92) (w 0x1404054c11f0fc9 0x1dd420e83f10e5e 0x199c1c1806b0116 0x123c25c80351056)) (q (w 0x165456a8c430ab6 0x2224557898b0a62 0x784021894510da 0x2c4466286bb07be) (w 0x2b6198873f0432 0x15242ff83510131 0x259434381590d16 0x9c333867b0706))))) (q (q (q (q (w 0x19ba04cc80d1002 0x1f3a057c55b17c6 0x36c18c831b06a2 0x91407c81091a56) (w 0x1d2436c8325064e 0x22141c1809902b2 0x199c013893f1276 0x22c40040998cf6)) (q (w 0x245c43f87d50706 0x331404c80ad00a2 0x26633383311622 0x8140fd8db50f41) (w 0x358429b885915aa 0x232c46885f9134a 0xd433d809910ee 0x1aec662873f015e))) (q (q (w 0x1edc01585cd0062 0xae1988b11003a 0x2bc4030863905b9 0x2cdc39385b71772) (w 0x3bc3e0871f0db2 0x17e403e8d6301c2 0x174c11883df004e 0x2a8c69c80a28063)) (q (w 0x84c5578031109a 0x211c1ef81e11062 0x211435d8aa91082 0x7401588491072) (w 0x144428488448057 0x1cc441402b8056 0x1e2c61989b110ca 0x229c35c8b0f006a)))) (q (q (q (w 0x26626683311192 0x2b649880311191 0x744228099126a 0x24bc4e2802b1242) (w 0x2b6056892e8133 0x2b646aa80950ad1 0x244c03b817110ca 0x30cc53b8883015a)) (q (w 0x24842668669003a 0x2c4449a85f90056 0x21141988099125e 0x1de35780350cf6) (w 0x19e42ee80311225 0x2c44497893500ee 0x24c446483310132 0x10a03bc01d108a))) (q (q (w 0x1c9c6b8404387be 0x1b6415b8c0f166e 0x1fe403e87c10e92 0x19a411885f9004e) (w 0x36d405f859e80fb 0x25bc5e5812b0126 0x1f5401a8ced113a 0x33640aa80f90296)) (q (w 0x36c0708c731a56 0x1f43f18629001e 0x8640218911122e 0x28435d86790b9a) (w 0xf0c68a887e812b 0x1a3401a834b19da 0x19746b088610faa 0x1ce43a087bd0b6a)))))) (q (q (q (q (q (w 0x2543f882cd19fe 0x17e411880431222 0x17340508629001e 0x10e10c86bb0cf2) (w 0x29a402c8b7f1031 0x4441a589d710ee 0x1b645d4831901f2 0x2b9c3c687410eda)) (q (w 0x18a4007839f0516 0x1db204ac66907be 0x339440c8b7f010a 0xf7c314800f0d76) (w 0x1c6a04cc0a1118a 0x24c01a896f1216 0x26443b8bcb14ee 0x34ac66c815500b2))) (q (q (w 0x21f442c809501b6 0x10c46288c7099a 0x284314800f0432 0x10e35d86790b9a) (w 0x212441c80311081 0x1dc01580a10086 0x29dc01a4043803a 0x15c29788330fd2)) (q (w 0x84c05184b311fe 0x1334314887d1062 0x17740ab8c8f07f6 0xc4420801d0d76) (w 0xcc450288491086 0x1dc015839f0086 0x4425b80a28087 0xe2c12784830c3a)))) (q (q (q (w 0x26c4419805713e6 0x20c401a82130236 0x21340f085d9161e 0xcc450288371086) (w 0x101c00e86bb073e 0x1c5a02bc05107be 0x2cec16c839511de 0x262a04ac0590462)) (q (w 0xd4667889d15de 0x24c06b89b10c1a 0x2545e5812b1112 0x36c6958cd902aa) (w 0x2db410c829319de 0x3c494884d11a2 0x7435d80571646 0xac0218051080e))) (q (q (w 0x19cc039404380ee 0x2c3c01a89b11066 0x1aec1498d4f0426 0x210c41b801d1072) (w 0xc442640578a2e 0x2714424883900ae 0x1dc01580430a2e 0xe246584043803a)) (q (w 0x151c32840578c46 0x22944bb89a31746 0x1db43b587490db2 0x172c1f884210eea) (w 0x1ac25282c908e2 0x22144cc8b3b05d6 0x15c01a867b14ee 0xd2c1b287ab0fb6))))) (q (q (q (q (w 0x19a4314800f004e 0x24e266887d10ce 0x1de41e988fd0325 0x258a04ac02713e2) (w 0x201c193842109ce 0x129404a87410eda 0x29dc238899900d6 0x21f4334893b0cf6)) (q (w 0x132204cc4cd0a46 0x14dc15484df0a62 0x227438d88851536 0xb6404c803519da) (w 0x24c1e183c906d6 0x177448a887d10ce 0xcc410c84cd0b9a 0x211c49184851196))) (q (q (w 0xac314800f030a 0x10c00e80770d76 0x211c0ba893e8057 0x20403b80430056) (w 0xac1ab883a8057 0x13343264043909e 0x211428489c51086 0x176412a40778cf6)) (q (w 0x2c3c01a40998d6e 0x10c04c80770143 0x213c0158845003a 0xdc430c4043908e) (w 0x342c426407786ea 0x20ec42788470086 0x10e015801d1072 0x8c451e8b371ae1)))) (q (q (q (w 0x1e0c36c8977176a 0x236c5488b410f1a 0x133447088e3004e 0x1cec2d38a928147) (w 0x3b46b088051a5e 0x2b665b885b06be 0x16642cf85570dbd 0x13340518515015a)) (q (w 0x238433d82010cce 0x294a051c8bf0a2e 0x1c9455c8ab51b2a 0xd744bb83e707ca) (w 0x174444c8b7300fa 0xd433d8667004e 0x238c47085dd099a 0x239c46e8517117e))) (q (q (w 0x236c01888e0815b 0x28c35b88e7015a 0xd445f88e311ba 0x237c43c8081198a) (w 0xdd41be83810706 0x114c60640a3806a 0x158c52c859918ca 0x4c26f40af8402)) (q (w 0x1dc446140138a2e 0x236c4b38a910f2a 0x12cc25c881b0167 0x23743348537117e) (w 0x1ee44b340b98ab6 0x13ca05fc8e11522 0x11c1f880ed0396 0x17e426680bf0bba))))))) (q (q (q (q (q (q (w 0x167c65b808110b6 0x237433481110172 0x303400985370ab6 0x239c35688e10ba2) (w 0x11e45f8517161e 0x22fa05cc6211a19 0x6da059c6690166 0x2040a485f91b4e)) (q (w 0x44405985dd19ee 0x14dc2ad858b11ba 0x85c6af881b1906 0x17440578879008e) (w 0x5b445f88e711c2 0x1ab405c8517161e 0x2ce6858080815f 0x158c44288771112))) (q (q (w 0x2c3c05783730d4a 0x24ba057c36b0d5a 0x232458789350166 0x28c05780b391be) (w 0x28e00e802b0086 0x2be00e802b0165 0x28c059c0ab12b1 0x237c333801d1192)) (q (w 0xd5c05780350056 0x35c2057c02b11be 0x2bc04040b9848a 0x85c5e983a4815f) (w 0x199c05940bf838e 0x148439040b386ae 0x30623985ed1566 0x141c4598a5b1235)))) (q (q (q (w 0x24fc32c86691252 0x2bbc1778cee8187 0x3560098b551316 0x156c2b18bab1251) (w 0x30c19380f901aa 0x25ec3de8755017e 0x20143998739146e 0x1ab41ab893f0462)) (q (w 0x2040598035161e 0x10c05785170146 0x23442ec809e817f 0x740408357017e) (w 0x2a605484fe813f 0x2041ab8c231195 0xc5c6b787e0817f 0x1b644d1834715b6))) (q (q (w 0x2fc40087f50e92 0x19ec1ab89af0166 0x20404f80270cce 0x2d8a05fc01d0146) (w 0x348c2cc87a103f6 0x36c2ad81af14be 0x1b642728319118e 0x200468c82df038e)) (q (w 0x9c575810f164e 0x30e2fc88cd06ae 0xc6416f80411231 0x24f41928327062e) (w 0x1d6c3a486d9074e 0x19fc22b8357004e 0x232c2fc80c30cae 0x10628b86ad119a))))) (q (q (q (q (w 0xc9419380cf0b6d 0x30e01386570cfe 0xc5c18c822f0d16 0x25ec51b8985166e) (w 0x22643a987551276 0xd41ab80411302 0x28c040809f017e 0x10602180af003a)) (q (w 0x137c0098bd10015 0xd7c42d8d5f15de 0x16d43e086d9100a 0x23842fc85d10462) (w 0x156c0d788e70152 0xd446e86ad161e 0x145c32c86670cd2 0x12a401888da8027))) (q (q (w 0x145c2cc84df196e 0x357c42d88e3117e 0x158c0238878813f 0x357c04f855f0aaa) (w 0x2bc6b080478d5a 0xac02085f90086 0x30fc056409f803a 0x238c01888db0bba)) (q (w 0x22fc44c83510c52 0x265434a8d6f0c22 0x4c051809f006a 0x2bc00e8041117e) (w 0x183a04fc02b0086 0x15602a824f0502 0x1fc459b87270171 0x1d2436c898d064a)))) (q (q (q (w 0x1662056c231004e 0x2e642d8d5f196e 0x3e427f8cdb11b9 0x2014399897b064e) (w 0x1a7429b80b906be 0x184430e80ad101a 0x1adc587803500aa 0x27c47385d917c2)) (q (w 0x4c47185170146 0x2bc00e8041117e 0x104470802b0086 0x1f7c2da40138056) (w 0x17e42e880470462 0xd458788e711c2 0x2bc009865d0cf6 0xac02088bf0086))) (q (q (w 0xac02088e9003a 0x3842db80708027 0xd4438b803b07ce 0x309403e87b306ba) (w 0x17442fc82311132 0xae2668669004e 0xee013835d1481 0x238c45f802b11c1)) (q (w 0x7420388dd11ce 0x133408b404191d2 0x10446d88e711d2 0x238c018404191ba) (w 0x1eda021c01d117e 0x10c4704047803a 0x23a4473804711b6 0x24405440418082)))))) (q (q (q (q (q (w 0x2bc44c682f08087 0x1c9c2db87410e2e 0x38407788ef02b2 0xa4c33d81c50cce) (w 0x236c47480350ba6 0x238c0138033161e 0x8c405885d90c52 0x148c31c81508067)) (q (w 0x133433480270526 0x11c0bb80a0808f 0x4c01988dd0216 0x7402088e3117e) (w 0xce47080410976 0x174c4a588ef0ed9 0x2372038c8db1522 0x1c420387b702ee))) (q (q (w 0x8c458788e9006a 0x22fc02080331036 0xce4708013003a 0x56c038c1790069) (w 0x4c46d85d911d2 0x58a03ec8dd0082 0x2c3c474803502ee 0x4c46e807d080e)) (q (w 0x18a4471801d117e 0x743db807d8082 0x1a1c24887cc8123 0x27f459b804f0546) (w 0x201c40586d9130a 0x260c2a28383101a 0x303428e89a110f2 0x236c66f86110c3a)))) (q (q (q (w 0x23a401a867b0122 0xcc03e84e3161e 0x238c02086290bb2 0x4c00e8027117e) (w 0x24542508ae48067 0x1c740564041927e 0x13e33388b30462 0x13c46882831189)) (q (w 0x15141c1880d0082 0x53a027c5111306 0x4740de8369030e 0x1f614081ff0df2) (w 0x2214048c28310fd 0xb54027807d1112 0x261c0668c67103a 0x1edc009867919be))) (q (q (w 0x1444588800f003a 0xefa027c6910662 0x22641a5835f1432 0x27e444887700fb) (w 0xefc0a7834b1b89 0x7404f81ff023a 0x27e19885111622 0x1fc44688d431189)) (q (w 0x258c40686d9100e 0x10c06d85370cce 0x7fc08e8029029e 0x24604888888147) (w 0x743db836b0146 0x4c19885111622 0x24628880908147 0x2d400b816b0379))))) (q (q (q (q (w 0x2e045cc8cd717f2 0x7fc01482d90bf2 0x2a606d8292802f 0x7fc198811d029e) (w 0x5c46880510a22 0x27c048811d043e 0x3c00e87b70146 0x4c19885111622)) (q (w 0x234200bc04f0b9a 0x26144d287510116 0x15141c1880d100e 0x2c4400e80171306) (w 0x4c33383310a22 0x1e8c4d18052802f 0x15e422484cf0c02 0x14dc17183b11312))) (q (q (w 0xa40a7804301b6 0x10444281ff023a 0x128449d867b004e 0x4c00b893f122a) (w 0x1444588801d0f6e 0x1c6c41540178662 0x1db4436894b0416 0xc5c47781e10696)) (q (w 0x24fc11883df038a 0x3c198805111a2 0x26445ef40298d5e 0x1e6c0f78b7b07e2) (w 0xf0c413806b03ae 0x10646584a10e36 0x10415280570f55 0x219c105896f05b2)))) (q (q (q (w 0x3c14188850e86 0x19e42e68029020a 0x2c4400b80350d5e 0x4c00e83310a22) (w 0xb645cc86408083 0x2184105896f0e36 0x2d9c1a5835f0fb2 0x231459c82311132)) (q (w 0x1edc020800f122a 0x1abc33c85cd0052 0x14445888017006a 0x5e009801d0662) (w 0x3b45bb828910dd 0x23bc149876d01b6 0x2504118891d0d82 0x247446981a512a2))) (w 0x14443db8b11002e 0x5e1988013003a 0x20c033014a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(6,5866771761404971090020),(7,1966243),(8,119860593524871),(9,786456),(10,119860593524883),(11,118210453250072),(14,1384472),(17,14056991010046415216727),(18,8227964015536606576740),(19,67),(20,5172608718486902532172594727944289),(21,309519165886913837021343850520),(22,1843324),(23,1015895),(24,4612194983466175635497),(25,105563384447000),(26,2080894),(28,7464520996141614874482873951715368),(29,37782842847442908009873412),(31,508960088569397265),(32,84120961548312),(33,8855437073259546484868),(35,4612163455519065448489),(36,7121168376112922501207),(37,15570378887),(38,716158662146629732),(40,12952928328),(42,9445818464106941194408),(45,92915242819609),(46,8560158546096129646756),(49,572025878662602777),(55,7969961822622585831489),(56,132506721435745),(57,633898145016018446010631315613),(58,76775645059172201294921897),(59,33551602555366095314173996),(60,572025878461276185),(61,8782597827190859132686602319626258),(62,32071479511750922089534578791301849118),(64,1015904),(65,628946084324738673009006936233),(66,15385147569556372922436),(67,1148541613527785617),(73,2854758114805926486574670741423610821639479337),(74,8458066897759555038353314200231942),(75,1207024624592855044),(76,8892344072204304318616),(77,23295157897836102936065636759574403269526326231044),(80,1974398),(82,1753212),(84,81920394862633),(85,15975411828326790561833),(89,572025876515373097),(91,18610368442077862137924355328336510980),(93,67707741861556242641911833),(94,38388006990267039651184700),(96,4605269959903074647624126627099506932348993580),(97,6287856499320219118633215131295748),(98,10805239833),(100,529876724821110502300494405698),(102,1157556509699743918),(104,15237379914348661735443),(105,70124818809616195195641992),(108,47833655091225),(111,9408812373319756275844),(114,11806353092076257116189),(116,20771479594041850671139364830374600736),(122,64684652549288369206919193),(123,563017030878658580),(126,3726634138599046717459),(128,12886237208),(130,140202162528415),(141,633898146454905031001707397277),(145,562965898017775624),(147,572025878663061569),(153,4612194982916419895361),(154,19793356988438),(159,517249969381994382514134057650763080417326),(160,56829202836544340738044535964860866642),(161,123709488111785),(162,6287809446716622938160786701434884),(163,4612194980715517452313),(165,14056810836918154706948),(171,14497161351),(172,68727664386089),(173,572025878663061577),(175,10404391531424638009371),(179,22817726489),(183,9408852908468805558429),(185,127551872671809),(188,140203907678305),(190,169331568836613),(197,34155991655680764046155793),(198,563012082606948425),(200,4169419077551936184325),(201,12544263394568848965638),(202,563012082606989385),(203,140202229817551),(206,77379554481080115515359377),(208,1878059875465732132),(209,22884417561),(211,11806425149670160539665),(212,20771398479259925572409333558976823340),(213,963880281621315625),(214,2109610781212800345785218311036945),(216,572025879736918089),(217,37387422081044),(221,7084252354573397991452),(223,940872212773717115895307018265),(224,900825489865900096),(226,1391669466240720932),(228,8620333598602042111179623808704553),(237,900805690132758553),(238,10330469431197724491796),(241,34155881083305463906508820),(249,4612172464368526852116),(251,4612194980713369731097),(259,1396225841486692377),(269,77379554463065167384551569),(270,29319919442325929816432660),(281,864753255157407769),(286,1080982121559294049),(287,4612122911576070422557),(292,1324083581899038726),(299,14093884498192760496193),(300,55530236485657),(301,262463238002884740209226858500),(305,7379454321089415725081),(306,633893309312739995191453434013),(307,3726535070953995894825),(309,14021056788619625865289),(313,38388006895679900657983505),(319,307041168638452088749129244700),(321,65289926922153753148399689),(329,55530236485652),(331,14020088513049668231213),(332,65287897924442826694860933),(333,70125113998062017867710609),(334,27985420333),(336,1044941228771451043),(339,9372026984761157820590),(343,900805697582637097),(345,169883070341185),(347,15975411849766260514852),(348,900812295054278681),(352,7342376167215064604737),(354,76774685616752355596574745),(355,68725987008537),(357,6510272537),(358,25568772116),(368,981902380337037398),(376,277330607695589446404865884176),(391,8855301950424768430248),(401,279805883643336815767372070929),(413,56660919448825217344222889458448613382),(415,1270082716897075218),(416,15495814495159450034202),(419,170432825663510),(428,14020088513049668362285),(432,77077322904561673680732317),(433,140751985451177),(457,1860056473280430145),(485,11806479210458210877465),(486,1711436585461653587),(487,983027758704023976658423955460),(488,6287839163020885821705403402207236),(503,13691822212),(539,923326993851793540),(542,1540298698364862486),(544,89464347903039054343864345),(547,169333180112941),(551,65969227129989470451483832263689576469),(554,9445818464106941358256),(557,25569148996),(559,11806353092076122742801),(563,1144046262318383302),(565,572025878663061574),(566,900767759062081561),(570,77380661164109754017243289),(580,4353724369460120518678),(584,1585336894332985417),(611,2398355979149968146454),(632,20670021657),(637,118211258949768),(655,1585320401255948368),(660,123160135041179),(678,5839003673),(679,68623545455525960599561125613449609241),(728,531478088182792223),(729,13134590742770001485897),(731,262463237744544753136515039236),(735,1008925627435770008),(740,132505044328614),(749,140202833617055),(758,4132570614954423861292),(769,633893309312758013987673882783),(777,14093884491595690663998),(799,633883637721715633571864240285),(801,27984887844),(817,1927607718643515474),(823,140202833797318),(843,62870046294220767264604295),(845,1261048030589820950),(849,5192928280497533648345992797618320),(856,9408924972660517634224),(864,13422788677),(865,1769950938648330244),(869,1823994134176776196),(873,3210062254140664520724),(874,117659019165733),(876,3547445),(877,227057070293014),(878,6247291677090711927236384484638726),(885,14020088505353288589385),(887,3514649),(888,3547417),(891,3318043),(893,3514653),(899,1585329197751148561),(904,3252519),(909,633902376256405123706014400657),(914,1783483730447679532),(915,169333179768868),(916,1819512527466643500),(920,10330568534579856220180),(927,123709555400911),(929,1024029),(932,3547447),(936,25502392427),(944,262473514794756239832910438404),(945,70124486732195721007906981),(947,1396185709312221209),(951,3023177),(952,3481929),(955,8389099545),(956,1878068122742440018),(958,110513268007047),(959,1945622117152997458),(973,34155991763769906499420168),(974,229256094113874),(975,1769950939118215174),(979,27985068057),(981,869298643609600157),(984,140754601893951),(987,14430052520),(989,170432825532463),(990,3481957),(991,8855419053362740609158),(1002,1711437685778686053),(1006,3481969),(1009,13422338053),(1010,131951194325124),(1011,4612217478921706536982),(1012,9408920465212263964832),(1014,47833453920281),(1015,9445602263833815416865),(1016,169331569008660),(1017,436893148883689497),(1026,169331569164329),(1033,534845713462633787397194891280),(1034,114861087508177387602190381),(1038,1144046262788145329),(1050,563012080190726176),(1066,119860593524836),(1067,208915598860348),(1081,208915598770241),(1086,8389279773),(1100,563012082606768169),(1102,140754602959055),(1108,1071984260502142998),(1113,131954817966121),(1120,314468809833471633322033012780),(1127,27984887833),(1143,1878058225996734500),(1149,3578997148810605830161),(1171,208915598770235),(1187,32038674249289998237229062),(1189,99135754568056224505733137),(1195,562985691710259232),(1197,391858252255903766),(1198,1589788262325731348),(1201,14093884498194169839678),(1203,1540295950055694358),(1205,29319402897473514894524433),(1209,3416421),(1211,3383639),(1213,3383607),(1214,2547993),(1215,4353710842166215098388),(1218,3416445),(1219,127557846098127),(1222,1396185711392448553),(1225,1261055726567235604),(1227,13577312602188096593959),(1231,22817726484),(1232,120410952949913),(1233,3383679),(1235,32039854985041848588976134),(1236,71950753133304512586687807332458577926),(1238,77379554463065167250063519),(1239,38388006967725399866834964),(1240,8523538463),(1242,37783101322570960462282820),(1243,169333179523097),(1244,1391626030229389320),(1252,257515709381282286892631638024),(1258,977373482948296728),(1266,1441187618913247257),(1267,3449141),(1271,10330505465492771381255),(1272,3416405),(1273,5192893603971444587742666142507165),(1278,3514721),(1280,4169419077551399444509),(1281,118761685852310),(1283,3449173),(1284,123709487833238),(1288,1720444884831944769),(1290,3137857),(1299,3726426968067915546632),(1303,262470492037476332793191841836),(1305,1148536666664984729),(1306,6198831172421740118044),(1307,3416373),(1308,30528070354572625846673430),(1310,45084540436500),(1311,119307279974472),(1315,571992890830880790),(1316,436893148883714068),(1317,3514709),(1321,9372026980912867123398),(1322,4686036006804833181727),(1323,14093884494344469831742),(1325,13134550210374361751588),(1331,8191327264454925869188),(1332,77378373745326614956466321),(1338,68727664255001),(1339,69827377684511),(1341,369312763308326932),(1343,7674552683927042113669),(1346,4381498177065304712005090233475088),(1350,3514711),(1352,109964048244800),(1355,77379554463065167451390111),(1358,69827377504294),(1360,3837377663882521550856),(1362,123709756727497),(1364,123709488177345),(1366,1400688211777126460),(1367,77379554476576516559077533),(1370,2576128491667288936085707345477676),(1371,8855301943827497287845),(1375,123709555220649),(1376,3137847),(1377,572024229194088486),(1378,3911083585281550499844),(1379,1787965337157812228),(1381,631417429492464188467945594952),(1385,292768064666370080),(1393,2695479),(1397,14020088513050473963580),(1400,10920940921525859852326),(1404,881445952805698026144964837385),(1412,11400619310142791925782),(1413,1711436586065731685),(1415,2089201),(1416,132505648242872),(1417,1787965337627713540),(1419,292768064666337300),(1421,4612194980717128130592),(1422,4612194980717128302665),(1425,132506252411064),(1427,37783433354935644885319712),(1429,8389099540),(1431,2292169806059954773563903186337800),(1432,15570616391),(1435,169333179654185),(1436,1080973870121197640),(1437,77378373727307818400473245),(1441,3481897),(1445,169882935590932),(1449,15973294177),(1451,8389140505),(1453,226507784814612),(1458,14094388937636923261046),(1460,20669825049),(1463,19948973304261589440970756),(1467,99136086640987943144554504),(1469,34156213156237183216386080),(1476,140202162249881),(1478,2531609),(1482,69821136101401),(1484,900799097895395409),(1485,14647043593583743614985),(1486,27984953364),(1487,756683907134595081),(1493,1080950779504418839),(1494,571992890830880788),(1496,64683361092535831728144422),(1498,1540278906820042759),(1499,1261025489527570437),(1500,10920927395333345165320),(1501,10330505457795518857223),(1504,257515709381291294091886379016),(1505,309519165997544756919495245870),(1506,1531279404146696212),(1516,2548009),(1518,12544155305428878786569),(1522,1878056575454224404),(1523,5839003677),(1527,292768064666337305),(1528,306262368525139988),(1529,306262368525123592),(1530,436886549196644360),(1531,10330505479785952739345),(1533,572010483352567839),(1535,1720444884832075841),(1536,968361341395042451),(1537,1396180759831846931),(1539,279240771163594772),(1540,725166955476254736),(1543,170430141112327),(1546,423386195876323348),(1548,869283249304879120),(1549,170432825384985),(1550,140202833592479),(1552,25502244924),(1556,208915598417979),(1557,1013429776953188485),(1560,15973556422),(1564,9445701345770503897118),(1567,130857454723273),(1571,115457101795695840645996606),(1572,1603340298196131913),(1573,126035128867289459990233148),(1579,8301899612812734611484),(1585,17114734814),(1587,1144046262788145343),(1588,2287567419519688425480),(1589,119688342092277903713206338),(1590,1085495067975213222),(1593,109961632350229),(1594,77378373745326615895974033),(1599,20670062621),(1603,208915598770267),(1604,170430141284377),(1606,8560262138234951237764),(1607,127556637753478),(1608,8560262142083443769477),(1609,8560262142083645120710),(1614,3837377676528247406612),(1615,14093884498194169970782),(1616,5192928280801425499380662037373073),(1618,963857187447447575),(1620,13423050824),(1627,8302030241949530955840),(1632,11275567144),(1633,89464680084040120937947153),(1636,35666890770368059538669590),(1641,4169450606599229415441),(1647,15973810273),(1650,77378373727300121617735825),(1655,131955757908080),(1661,11438305448864239501318),(1662,186923755315220),(1663,229254952722452),(1667,270233571506176020),(1669,563012082606809129),(1671,8302034753247350628509),(1681,77379554463065167384281233),(1686,2089123),(1694,633902376256405123706484179104),(1696,981897982156013608),(1698,118210990252198),(1700,1819512527936528430),(1708,8782545827965852241328538023772164),(1710,563017030878855188),(1712,68727664902173),(1714,574469467897426504580970389671),(1715,169331569205293),(1730,1085491219684327593),(1732,1540295950257020959),(1741,4686035998007800373308),(1753,28790415380),(1754,1013431426018943123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1562890 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1ff2027c0ed0525 0x26d437584730392 0x17e41ef8b1d031a 0xd2029c4a10baa) (w 0x82c039803b1762 0x38407786b9161e 0xa4c494880510c6 0xc42e981c5009e)) (q (w 0x231c49289230daa 0xcc4009801d1146 0x56c01a4031802e 0xc40098b0f009f) (w 0x2344023893e80af 0x15c018801d128a 0x22c0ca80308117 0x16c2048c0330082))) (q (q (w 0x3394351409f8cd2 0x1abc04f8885071e 0x1d0c024803510ce 0x22c25080910192) (w 0x740138057001e 0xc400b83310026 0x1f52018c0330082 0x29a435140238046)) (q (w 0x208202bc1ff071e 0x33240e381d70e36 0x15c43f85410222 0x18a444f868f0696) (w 0x19a46c4408b8cd2 0x2e646728c728123 0x21fc23a82d90c82 0x281c3ee899f0122)))) (q (q (q (w 0x1fd43fd87fd12ee 0x8c01a86af0116 0x18a448a8b391166 0x1444ea8a3f099a) (w 0x7428c8031113e 0x10401983310026 0x245c01580508047 0x244448a801d118a)) (q (w 0x295403e4031802e 0xfc423588c71246 0xd452982c905a6 0x19e466f86af054e) (w 0x7402880310bba 0xcc458880170026 0x24a402989228063 0x221203ec8c7124a))) (q (q (w 0x27c465809300ae 0x12401484a1032a 0xd435786790b9a 0x4c00e807d02b6) (w 0xcc4588800f002e 0xcc02080230062 0x4c4248052802f 0x7400b8839109a)) (q (w 0x5c4238017109e 0x252c1788af08047 0x1c5c3b6803b131a 0x23bc40287270e82) (w 0x174c33d81c502b2 0x3bc07083df0462 0x284014c6670526 0x20e44248847109e))))) (q (q (q (q (w 0x5c011801d0c52 0xac42340238026 0x20e442487b71086 0x1444278841003a) (w 0x5e00b883b0046 0x20e4011cd0b108d 0xc600e80170057 0xd4355861b1941)) (q (w 0x17640bc80128067 0x1261ba80b28083 0x49c0094053806a 0x213442180a1002e) (w 0x7f434b40318062 0x10bc160803480af 0x4c28c808d161e 0xca03ec5d9002e))) (q (q (w 0x176403e891502b6 0x5c1cf81010026 0x343f240338062 0xdc22c8528801b) (w 0xc3c55b8199031e 0x1fc53f80cb014e 0x15c0fe800d01e6 0x8fc25080e8801b)) (q (w 0x3443381e506b6 0x15d4465893f05d2 0x4c00e8033073e 0x219a006c031002e) (w 0x5c006804d17ce 0x101c1ab80e8801b 0x5c00e88cb0026 0xd3c1f980768067)))) (q (q (q (w 0x23ec41a879b007e 0x2454459806b16f6 0x2c3c49f84a70066 0xd40f682e71276) (w 0x34465882704e6 0x360098017003a 0x4c0f6835712d5 0x5c00e88cb091e)) (q (w 0x3564400868e8067 0xde13c82770c02 0x1d240558c0f04b5 0x26a01fc669004e) (w 0x17fc5e1876106e2 0x21cc29b853d0a72 0x200426b85791852 0xdc01f878d0f5e))) (q (q (w 0xd5c59580e101de 0xd4266893b004e 0x123c00b8013024e 0xde006801d1196) (w 0x13c01fc56718c5 0x130425d891510aa 0x209c01b893f0962 0x3600680130066)) (q (w 0xdcc0ec81110fcd 0x4c334800d110a 0x255a006c923002e 0xdcc0ec80338462) (w 0x74463800d0026 0x11ec1704037802e 0xfc30d84550ca6 0xd416c86ab18c6)))))) (q (q (q (q (q (w 0x231c00680b304ce 0x176401b8881003a 0x1c201bc01706ae 0x176400b801306ea) (w 0x24a201bc037007f 0x7446380371a16 0x246a01bc00d002e 0x342c1188805038a)) (q (w 0x204a026c8b306ae 0x14643aa80db08be 0x11c0fa86431696 0x33bc1188805009a) (w 0xd5c0cd894511a2 0x36c6698812808f 0x2cac09989d5146a 0x342c26681950e86))) (q (q (w 0x741ab80470bf2 0x3401880170026 0x2a12023c19b006e 0x3bc070814b19a6) (w 0x4cc4ea88c501b6 0x13340ca8b2b10e6 0xdc0188013003a 0x3468585f906ae)) (q (w 0x5040a6404f802e 0x146404680db07b2 0x1345a584d70bba 0x117c41581fd099a) (w 0x28dc4bb8a4b0eaa 0x234440287330e76 0x740238357009e 0x3401880170026)))) (q (q (q (w 0x1f9a018c0370cd2 0x22245d5837303b2 0x44424440478cd2 0x342c43b837303b2) (w 0xc43348357008e 0x740098017006e 0x11e314800d801a 0x1d4c4d182570141)) (q (w 0x3401f83570752 0x3601b80170026 0x4c0208d9b0069 0xde00b8357006e) (w 0x76401b80311111 0x5c0098047001a 0x21dc6858884801b 0xc600b801d1112))) (q (q (w 0x2cc01bc5f91195 0xd43338375017a 0x40402180df0a6e 0x5c1ab801d073e) (w 0x2162020c00d0a22 0xe7c00e82990376 0x4c00b81e5038e 0x209a021c00d0a22)) (q (w 0x10402188191a16 0x7b4006801d023a 0x7401580170026 0x37c029402b802e) (w 0x20ac288811d0532 0xac42688d110da 0x71c0f281ed0062 0xe7c0808013003a))))) (q (q (q (q (w 0xd2015c00d002e 0x144400b80491466 0x10600e88d1001a 0x2c9a021cb890019) (w 0xdd433d80b3006e 0x1041ab8043006a 0xac0188017003a 0x20e4011884c8057)) (q (w 0x8e00b801d0056 0x21cc34580c30db9 0x255c0108027106a 0x28dc3a9897b162e) (w 0xea43aa89851842 0x2c5c067810d06ae 0x860ec835706e6 0x261401088570fcd))) (q (q (w 0xdcc1ab83a90eaa 0x4c00b802303b2 0x2344019893e8043 0x8c1b981d90042) (w 0x8600b8013003a 0x10dc0da80f11801 0x27427f8057018e 0x4746a082990976)) (q (w 0x216463685111342 0x90441c88771032 0xe7c0808a9d0166 0x71c07285d9001a) (w 0xb641d481ed03b2 0xfc1ab8013074e 0x8e00e80170042 0x302015cb0f0041)))) (q (q (q (w 0x1a546b38449057e 0x268c51b8d4112c6 0x1d4c3aa8c6d1342 0x904466883910ee) (w 0x2fec54e80b30046 0xac01a86670cf6 0x4c00e802706ae 0x1764314800d002e)) (q (w 0x232a006c021007e 0xfc00b801d0166 0x84050800d0042 0x1ea010c941001b) (w 0x1f040708023856e 0x174c4a48a5b0526 0xae3338231123a 0x38434a80231019))) (q (q (w 0x252401582930cba 0x199c118891d0ba6 0xd42ec8cdf0c22 0x8401f8017161e) (w 0x34009801d11a6 0x2a448e402389c6 0x3401180a48057 0xc600680a48047)) (q (w 0x99c26382431a91 0x474445837303b2 0x20b4104814d01f2 0x6b402c80610d96) (w 0xa4c59780e101de 0x21bc015803107be 0x8c4a882e91402 0x252448e85d30462))))))) (q (q (q (q (q (q (w 0x5c009802711a6 0x4e010800d003a 0x29200bc3df1189 0x213c00680130a22) (w 0x1edc0524013801a 0x4c006801d0043 0x4e6158c90801b 0x10b200ec1071949)) (q (w 0x1efa011c3ff0096 0x36d429780118022 0x964491402b8a62 0x4600a80108063) (w 0x4200ac2110339 0x84400a8aaf1a46 0x23442e788ca8023 0x2b045ff40339166))) (q (q (w 0xf9422d8b0a806f 0x1061ba80a0807f 0x174c14b822d0881 0x3124635857c8087) (w 0x105c3de87a51736 0x1e244f880fb0932 0x33f45f88bf31492 0x2472023c3df004e)) (q (w 0x2e52024c0a50a1a 0x964464404b83a6 0x2edc5c6817c809b 0x3ac023404f80ca) (w 0x13445f2874080a7 0x1c445898ac719f6 0x327451e4057804e 0x15c3748bba80c3)))) (q (q (q (w 0x9fc39288cf1626 0x199c013837d0702 0x108a02bc23501d6 0x40c02f832715c6) (w 0x184c2d98ac480cb 0x27c44b9880d178a 0x265a035c7410e92 0x4c45b784230ede)) (q (w 0x1ac6018327064a 0x199c013805700ca 0x18402984a10fe6 0x18411b80eb0b9e) (w 0x24fc12c88d080af 0xc940818b6e80cb 0x2f1432d84d1064e 0x13c43a0873b1496))) (q (q (w 0x9c1a6836d119e 0x289a035c25901d6 0x39c027407180da 0x40c1228a38809f) (w 0x1fc4097832880ef 0x1c5c38a8a3712f6 0x1fc203dc06d1772 0x8c45b7407d9372)) (q (w 0x2c5c56980fb01ce 0x199c01383750912 0x14dc32f839280ff 0x5f45338a3d0e66) (w 0x1a6a045c019046e 0x16dc589832912fa 0x244a046c0270e4a 0x237a026c92f009a))))) (q (q (q (q (w 0x32048c9210a9a 0x2372049c0a5058a 0x34052805b16ae 0x324a04dc00d0122) (w 0x2762ee8c310c8a 0x3341b18157191d 0x30c42ee85c7059e 0x141f78022813f)) (q (w 0x19e404e84ca800b 0x11f42e38269011e 0x146478c311926 0x159409240238bba) (w 0x2c04d8a0309fa 0x323c0118c8d000e 0x30c4649847d013e 0x1774002800d025a))) (q (q (w 0x41c26688a8800b 0x1e0068cdf1242 0x1fc415e803d128d 0x1bc436c83270272) (w 0xd741a887990e92 0x13343f684ef12b6 0x24bc334810701d6 0x20a005c9211262)) (q (w 0x8e19783630d5e 0x294005c2c70015 0x20e00683f107fa 0x1b54047c5d103e5) (w 0x18a42fc80230176 0x3ac5ab88dd00a2 0x29400380831246 0x3400283fb07fa)))) (q (q (q (w 0x3592002c5dd080e 0x1e1fd85c90956 0xdd4011c69f0069 0x1641348c690cf2) (w 0x13f427d824101f2 0x26c6a28a0307fa 0x7ac00285dd19be 0x84006808111d2)) (q (w 0x337c3578074813b 0x8419783630143 0x20404e80510c52 0x1421a85dd080e) (w 0xd8c31480a08043 0x17742038051065e 0x10da04ec005086a 0x22458785730242))) (q (q (w 0x13ec11e84fd044e 0x26c6a28a0307fa 0x1421c84350efa 0x9a427d4089813a) (w 0x1404d80a19a8a 0xd1a044c089013a 0x24201bc67b006e 0x27a04dc00d0112)) (q (w 0x248404d80838106 0x26e0448005086a 0x237c27e806f0045 0x30fc04f86790c22) (w 0x177404d83fd0142 0x8e0448005086a 0x8c00687b70121 0x1421a808280df)))))) (q (q (q (q (q (w 0x1bc3db8921000b 0x7dc463406f8046 0x3400289230daa 0x8420380510046) (w 0x82002c0230f6e 0x239a010c00d16ae 0x2c3c01088bf0466 0x1edc66f86110126)) (q (w 0x34011806f000a 0x202c64f40058bba 0xd741a88a8d156a 0xfc415a87ed09de) (w 0x22a452982a70c22 0x1401685dd004e 0x340838669099a 0x238c470803f006a))) (q (q (w 0x133401a867b0c52 0x25fa010c005005a 0x1fa40e38c150f62 0x84356889d196e) (w 0x41c33480eb0c52 0xb4266887d10b6 0x167a010c00d000a 0xd465b8a7718ae)) (q (w 0x2c8c35b8007097a 0x844738099161e 0x2374266887d10b6 0xb42ee800d025a) (w 0xacc2784007800a 0x140168357001a 0x2c3c2a689288043 0x860068021006a)))) (q (q (q (w 0xdac1ba8c1d0069 0xfe2a6800c8047 0x8c04389af0069 0x27940d388811046) (w 0x3ac2788a370eaa 0x1c1ab8021007e 0x1e002802d001a 0x19bc1348d8508cd)) (q (w 0x32343db85c7130e 0x1c1fe8aa50026 0x6fa003c0050bba 0x218c2e885f9059a) (w 0x3ac06289230daa 0x3da009c21301ea 0x248c36a80eb0bf2 0x207463383c48043))) (q (q (w 0x13343f688a90696 0x19ec0098021020e 0x2aa4016800d006a 0xfc420380510c52) (w 0x2afc0ab8c8f07f6 0x177400280070d76 0x84c01587e88027 0x8620380510c52)) (q (w 0x200411885d1037d 0x17e400689b70db2 0x1c0288005005a 0x1fb44634023880e) (w 0x8c3f6892280df 0xb4006835f00de 0x55c64783f11552 0x17740028007157e))))) (q (q (q (q (w 0x19a458487f08047 0x218c42c8867099a 0x7401080eb0046 0xfc41fd80130bb6) (w 0x2afc5548157191e 0x17740068005000e 0x1cec5258166800b 0x2c2c028400796d2)) (q (w 0x2d5c26d88dd0cbe 0x1b645258801000e 0x340758b690e76 0x101c00280490a1a) (w 0x2cc427740078462 0x41c33482410bba 0xd444a34013801a 0x1e7c18d8319046a))) (q (q (w 0x322467d82bd0e1e 0x4c3cc87490db2 0x101c0028049004e 0x340838669000e) (w 0x144c005800c8043 0x101c00280490a1a 0x843ce87908017 0x19a400580450026)) (q (w 0x8a414d88228017 0x1e94009cb690e0e 0x27c4028832f0db2 0x3ac26d88dd0f1a) (w 0x3449088c716ae 0x12428685130bba 0x1d02010c407000a 0x41c00583290f4e)))) (q (q (q (w 0x1c00680210cd2 0x1b644fe80128017 0xcbc58588010ffe 0x231c5ab88dd00a2) (w 0x144c2ee800d1242 0x101c00280490a1a 0x1334005865f000e 0xb1c49740078016)) (q (w 0x140248513001a 0x14344918007080e 0x29d2002c007000a 0x6c00186f5067e) (w 0x5fc07f80fb0206 0x1bec09e81370306 0x26dc1af873b0dde 0x340ef80e3004e))) (q (q (w 0x292c67e89408007 0x34a003c005123a 0x234c41685df065e 0x3402c806d00d2) (w 0x2fd2005c005123a 0x23a4114800b0d82 0x1c39d8c7f16d2 0x3407180050006)) (q (w 0x13450482b88007 0xc9412482510356 0x6040b0827b067a 0x1b84379870f012e) (w 0x35843f18b130d86 0x138432d865f099e 0x3fc07d810310fa 0x9c091813901f2)))))))) (q (q (q (q (q (q (q (w 0xd7c0718005025a 0x1bec377873312f6 0x2044db873b1496 0xc92003c00d0006) (w 0x9ec19e806716de 0x1b843798161012e 0x4c4589817f0306 0x38c01380ff0206)) (q (w 0x1bec399897b06be 0x142009c9b70e76 0x2dbc03689150bf2 0xc9c548803d057a) (w 0x358400981dd0652 0x197c26784d1003e 0x9c43e84e10cb6 0x1ccc4bd80e3000a))) (q (q (w 0x26dc39d8a4b0dde 0xc0408007001a 0x1e0f580528007 0x234a009c98700e9) (w 0x24744a0825916a6 0x254200dc00d000a 0xd400d861b03c6 0x3ac48e88e9000e)) (q (w 0x1e0028941001a 0x1844e482290015 0x12842e780ff03a6 0x1abc58789511872) (w 0x1448e80eb0d22 0x1ae4039400b801a 0x173c02b401b83f2 0x12c445801b12a2)))) (q (q (q (w 0xe7c197800b006a 0x1b0412c88d3000e 0x24744a488b91282 0x21bc00680eb000a) (w 0x2e4ae8580800f 0x6a200fc3db1181 0x1a54343853b0702 0x199c33d8491193e)) (q (w 0x865878611006a 0x82011c02719be 0x238c0114021804e 0x27c43d287831346) (w 0x2da411a8a4b0ffe 0x1e3436c84f106a2 0x145ab88db19fa 0xb62ef800d01d6))) (q (q (w 0xb447383cd0319 0x70467e8a4b0ffe 0x3ac5ab88db11c2 0x1c002800d025a) (w 0x1b403e402d8006 0x23a024c0dd007b 0x17e446280eb0462 0x1400382830097)) (q (w 0x9640064057801a 0x2d92030c05100b3 0x154333867b1346 0x46c01a878313e6) (w 0x176435c8b0f19fa 0x2344075801b03f2 0x34030885910ee 0x2fc2004c0510012))))) (q (q (q (q (w 0x74c12c801701d6 0x15c028800901fe 0x260068005000e 0x196c268822b0119) (w 0x29ec09a837b06fe 0x3ac07f81d3180e 0xd4432d83d080af 0x25ec2788b3709b6)) (q (w 0x1ba43738a3713e2 0x2b0a030c0eb0d36 0x14dc2b680350702 0x1c92033c65f09fe) (w 0xd4401d806702b2 0x19e006865f0eee 0x136c19d81050069 0x3ec0818b1300ce))) (q (q (w 0x15c442806101f2 0x245449d88cb01d6 0x1c01380190012 0x872004c00d000a) (w 0x14dc012882703d2 0x3e407f84ff110a 0x340758005122a 0x1ba43f18b9c8033)) (q (w 0x3ac00c869b00c2 0x245449d88671196 0x660068005000e 0x34012c04b00a1) (w 0x6402c804b800a 0x8202cc0070012 0x13c402a823506a2 0x268c3d287ff16d2)))) (q (q (q (w 0x176435c8b110db2 0x1e343c189f11496 0x3ac14184e111a2 0x12c02c8017119a) (w 0x1400380090032 0x1abc0094009801a 0xcbc1b18b1119be 0x2ce2004c0090bbe)) (q (w 0xa742708751003e 0x27c401380eb16b6 0x1a5464f853b130a 0x1d044bd8749101a) (w 0x1412009c67b0cce 0x904009832901f2 0x11942df84870b8e 0x199c2ba812d00ea))) (q (q (w 0x1d8c02e40138c22 0x14009800c802f 0x177c01a8009000e 0xbcc00b4013865e) (w 0x337a00bc2810496 0x1fba009c5df0026 0x219c59580470696 0x71c029401981d6)) (q (w 0x1eac59d83c9110a 0x1ae418380510032 0xa8400b80130c52 0xd403185df065e) (w 0x22aa009c00d000e 0x6645788910052 0x14200fc2af1981 0xe7c314801b0032)))))) (q (q (q (q (q (w 0x3400280630572 0x124428f8a2e8033 0x1ebc26d826b131a 0x1bc44f8898512f6) (w 0x199c01386e90dce 0x1dc45bb40218942 0x64c29d8789134e 0xa625084910af2)) (q (w 0xa43d787491351 0x8434d80fb0206 0x6c449d88cb00da 0x3ac013803300ca) (w 0x863bb835106ba 0x1400680251229 0x1400c8020804b 0x8200cc025001a))) (q (q (w 0x1a2a010c00d000a 0x1a5402185ed06a2 0x268c5a18801188e 0x1ce436c82430642) (w 0x1c43f8807b0e66 0xa633d8667007a 0xd044d18a5702b9 0x1c9c1be873313ce)) (q (w 0xf633d866706a2 0x311c34a88150bd9 0x1ef4400836b131a 0x1b641e2897b1346) (w 0x201416c87330e72 0x10e33d86671542 0x1c945dc8bd91319 0xf4021835d0076)))) (q (q (q (w 0x174c11886670de6 0x91403d8076807b 0x374073803d158e 0x8a014c06d0052) (w 0x292c4d187a50ffe 0x33f4466878313e2 0xd441ae80eb04b2 0x1382011c00d0eee)) (q (w 0x3ac3f1822f0346 0x27c42a18192807b 0x26341c087411586 0x3ec081808d0b6e) (w 0x24ec465803d00c2 0x1ddc1ae83510046 0x6433b802101d6 0x19ec009801f004a))) (q (q (w 0x4b401380350cce 0x240068005000e 0x15c08288848013 0x1448a800d007a) (w 0x3fc00540139276 0x34f42508885038e 0x2c3c3d5893f020a 0x232c2ef832f002e)) (q (w 0x245443380eb0026 0x1abc696800d000a 0x302442940138012 0x4f407f80691832) (w 0x661cf81c7026e 0x7e357832f1a79 0xcc16c86110071 0x15b458783c50d4e))))) (q (q (q (q (w 0x7c3578005071e 0x74c5f840219a5a 0x7c010826301fe 0x1f7418c834b0032) (w 0x1e343c486f10db2 0x1407583df19fa 0x4c0048d2d001a 0x3fc5cc800a8033)) (q (w 0x7c43f81c7041e 0x3ac595834b020a 0x6443088c500a2 0x34b40068005000e) (w 0x96401240098012 0x1c009800904a2 0x1e001802d001a 0x208410d802b0021))) (q (q (w 0x8c467f87171986 0x18a446288b3122a 0x14428486bb157e 0x14006891310c2) (w 0x140c23c88548013 0x22142ae89ad152e 0xd2005c0f901fe 0x343c442855b1836)) (q (w 0x1cfc42a8531135a 0x2c34d86e712f6 0x1aec557800d04b2 0x2722005c2130a12) (w 0x12dc07f81cf0066 0x98c5cf8819091e 0x14c44d680150b3e 0x3502009c8cb07be)))) (q (q (q (w 0x2abc00580130e7e 0x142400680050426 0x76c42c400b8d76 0x24002804d0016) (w 0x24d2005c00d01d6 0x1abc35c80350362 0xc1463a40138102 0x2c3c0428934802b)) (q (w 0x4e45ca86e9006a 0x544128069039e 0x4c31f888301fe 0x219449787ab07be) (w 0x50c19782a1002e 0x24040800b0bbe 0x6ca004c00d01d6 0x219c1ab80eb07be))) (q (q (w 0x14006886110b6 0x71c5ca8c568017 0x1cfc0b98cb70b32 0x284446788068027) (w 0x157403c887906ae 0x1adc33d80130a6e 0x2c284800d0bb2 0x23840d888e68027)) (q (w 0x1ac05b401591b6 0x1eec1ac808b0206 0x22241ef83471806 0x24fc059897b1002) (w 0x1b640f381d11236 0x2fbc5d689af0e66 0x19ec33380eb09e2 0x541ba8357001e))))))) (q (q (q (q (q (q (w 0x204002800d0026 0x2fba009c5090012 0x173c0c5401586ae 0x239c43c881b07be) (w 0x71c00a88db11c2 0x5bc2cc801106d6 0x65c587802b0d4a 0x4c01a86ad0ab6)) (q (w 0x2c2848005001a 0x32005c0810012 0x20446f83570eee 0xc00380090016) (w 0x742e78322800f 0xc1c31f88231252 0x5c13287ab060a 0xf7c46385df065e))) (q (q (w 0x218c45189230062 0x3407586bb0006 0x2600280071222 0x1ac430886950069) (w 0xc2426180410ca6 0x196c32f85df0d6e 0x51c5e288c71252 0x2fdc41189230062)) (q (w 0x1cec4d186ef1496 0x3407584f10e66 0x23741ab80051222 0x26003892b0012) (w 0xdd45ff8a150795 0x40c03f400b8cf6 0x2a741ba8489057e 0x199c0f583570016)))) (q (q (q (w 0xcbc01488c68017 0x1ae40fc801b0236 0x18c440800b11ba 0x176458780350cce) (w 0x228c49580270c52 0x24840018863124a 0x14488800d0012 0xd2005c0071246)) (q (w 0x2c494892b0362 0x1c00289111246 0x1b9c02286da8023 0x40c02f813b1782) (w 0x190415d87288027 0x1f7422389270c6e 0x1d043a28a37130a 0x2c6c49540158bf2))) (q (q (w 0x248400589291246 0x1400389110012 0xec07d80488033 0xcbc463889900f6) (w 0x220441186af19ca 0x7ac0e981e911ba 0x218c49288a30032 0x248c49581910006)) (q (w 0x24490800b1252 0x140038911001a 0x196c0c640038022 0x248c00589290006) (w 0x1400389111256 0x16dc0d086e88007 0x3f409d835d06a2 0x1b411888991472))))) (q (q (q (q (w 0x13c2e78107004e 0xd44d88886800f 0x1aec197801f0c06 0xd7c47188690426) (w 0x26001834b06ae 0x1bc419489ef16dd 0x357440080dd0e92 0x24c446680091842)) (q (w 0x19a401385f104fa 0x260068003020e 0x1d0400a84151895 0x1e7c365870f19f6) (w 0x9c09d813700be 0x2e02785cf0bf2 0xf7432f867d0a9d 0x2614625844715d6))) (q (q (w 0x9c37486e7146e 0x2a008c5cf0bf2 0x19a4008813701ba 0x251a005c007020e) (w 0x1b9c4bd8329057a 0x406e897f026e 0x16cc249813e8003 0xfd45da8013087a)) (q (w 0xca415e8c8716de 0x26144bd89771912 0x9c37486e712e6 0x173c2fc81070cd2) (w 0x2be2008c007009e 0x33ec3a0801512e6 0xc543cf86cb0e1e 0x4409d813700be)))) (q (q (q (w 0x2c1ae83510002 0x13c58d80070012 0x41c33480270b9e 0x18a4007800d0006) (w 0x25f410340018bf2 0x1400680eb1326 0xb1c00140078006 0x2600680051226)) (q (w 0x2452000c001000d 0x32003c001000a 0x2e465800300b6 0x3ac68340118002) (w 0x4e0068003020e 0x180c01a89b11109 0x219c19786bb06c2 0xd2c1ab835f11c2))) (q (q (w 0x44465892f0026 0xc0008629001e 0x3440cf815e8023 0x8bc0a283cf09a6) (w 0x1ca422786f70da6 0x32244bb80270e4a 0x19a44bd83290486 0xd442784013820e)) (q (w 0x2cdc49d80138026 0x1ba43738a37136e 0x1c008806d0276 0x3400181070002) (w 0x28dc59b80128003 0x26da003c6e90dce 0x1a6a008c0e31372 0x41c0368011000e)))))) (q (q (q (q (w 0x1e001800d1276 0x1eac301400b8016 0x177c19780170d76 0xdc3178aac8023) (w 0x41c1ab8a470ece 0x1d0c43340138cf6 0x221400988e10022 0x3c001800d1362)) (q (w 0x7c47040138c52 0x1cec278834b06ae 0x4c01a80eb1b66 0x71c00788cb125e) (w 0x40068003000e 0xa000c00b0c52 0x32000c001032a 0x4001800508da))) (q (q (w 0x2e01f8002800f 0x4401a89b110fd 0x236c1978ca91596 0x18a400780030016) (w 0x40028007118a 0x138c05280010012 0xbc00140018006 0x4e45ee84ee800f)) (q (w 0x198c37887911496 0x3ac266877f0ef2 0xc08386690bde 0xd744a34009801a) (w 0xca4278837d0702 0x36cc3a3873b1912 0x19a4398813900be 0x240068003020e)))) (q (q (q (w 0x3407580070cf6 0x152c04a400b806a 0x13345e28967176a 0x1b9c4f8897701d6) (w 0x41c334800b0dd2 0xd433d8009001a 0x236a004c003000e 0x3400480510a9a)) (q (w 0x260008003000a 0x2e00182cb0019 0xd82007cb0f0011 0x13c41ab88e7065e) (w 0x3646d988d10e76 0x3c49a8cef01d6 0x3400184e30016 0x2469680070002))) (w 0xc587891a8007 0x280010012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h28 h42 h44 h46 h64 h115 h122 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s1562890 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,Z810,(R u115 Z1808 115),Z2768⟩,⟨⟨Z179,Z3971,Z179,Z179⟩,(R u85 Z1060 85),(R u101 Z1995 101),(R u57 Z3117 57)⟩,⟨⟨Z519,Z4093,Z519,Z519⟩,Z1223,(R (R Z2220 u105 105) u123 123),Z3467⟩,⟨(R Z696 u46 46),(R u27 Z1571 27),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3906,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z842 1) 21),(R Z1843 u44 44),(R u115 Z2849 115)⟩,⟨⟨Z293,Z3997,Z293,Z293⟩,(R u21 Z1086 21),Z2028,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z551,Z4124,Z551,Z551⟩,(R u27 Z1358 27),(R u37 Z2291 37),Z3517⟩,⟨Z743,Z1609,(R Z2511 u51 51),Z3756⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3928,(R u1 Z102 1),(R u1 Z102 1)⟩,Z936,(R u101 Z1896 101),(R Z2885 u64 64)⟩,⟨⟨Z400,Z4020,Z400,Z400⟩,(R u21 Z1144 21),Z2056,Z3318⟩,⟨⟨Z599,(R (R Z4146 u114 114) u126 126),Z599,Z599⟩,(R Z1470 u25 25),Z2389,Z3574⟩,⟨Z773,Z1654,(R u115 Z2639 115),Z3783⟩⟩,⟨⟨⟨Z151,Z3949,Z151,Z151⟩,(R Z1014 u28 28),(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨(R u42 (R u26 Z469 26) 42),(R Z4071 u114 114),(R u42 (R u26 Z469 26) 42),(R u42 (R u26 Z469 26) 42)⟩,Z1193,(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3375⟩,⟨(R Z644 u5 5),Z1524,Z2417,Z3635⟩,⟨Z791,(R u42 Z1727 42),(R u115 Z2683 115),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,Z814,Z1819,Z2795⟩,⟨⟨Z183,Z3977,Z183,Z183⟩,(R u85 Z1066 85),(R u101 Z1999 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u27 Z524 27),(R Z4099 u126 126),(R u27 Z524 27),(R u27 Z524 27)⟩,Z1227,(R u124 Z2255 124),Z3488⟩,⟨Z715,Z1583,Z2469,Z3712⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3913,(R u65 Z63 65),(R u65 Z63 65)⟩,Z883,Z1862,Z2859⟩,⟨⟨Z335,(R Z4001 u114 114),Z335,Z335⟩,(R u85 Z1106 85),Z2042,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z563 u91 91),Z4129,(R Z563 u91 91),(R Z563 u91 91)⟩,(R (R u27 (R Z1365 u25 25) 27) u28 28),(R u101 Z2311 101),Z3524⟩,⟨Z754,(R (R Z1629 u28 28) u64 64),Z2548,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z959 u51 51),Z1905,Z2895⟩,⟨⟨Z404,Z4025,Z404,Z404⟩,(R u85 Z1159 85),Z2060,Z3323⟩,⟨⟨Z608,(R Z4158 u126 126),Z608,Z608⟩,(R (R Z1496 u89 89) u125 125),Z2398,Z3579⟩,⟨Z778,Z1658,(R (R u115 Z2645 115) u123 123),Z3810⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,Z1023,(R u37 Z1960 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u42 Z474 42),(R Z4077 u126 126),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1200,(R Z2191 u44 44),Z3433⟩,⟨Z651,(R (R Z1551 u90 90) u126 126),Z2425,Z3651⟩,⟨Z795,Z1735,(R u124 Z2693 124),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3896,(R u65 Z27 65),(R u65 Z27 65)⟩,Z818,Z1828,Z2806⟩,⟨⟨Z187,Z3982,Z187,Z187⟩,(R u85 (R Z1075 u69 69) 85),Z2016,Z3211⟩,⟨⟨(R u27 Z531 27),Z4104,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1231,(R u124 Z2259 124),Z3501⟩,⟨Z719,Z1595,Z2476,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3918,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u26 Z898 26),Z1870,Z2865⟩,⟨⟨Z353,Z4008,Z353,Z353⟩,(R u85 Z1112 85),Z2047,Z3298⟩,⟨⟨Z570,Z4135,Z570,Z570⟩,(R u124 Z1439 124),Z2370,Z3547⟩,⟨Z763,Z1634,Z2560,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3939,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,(R u101 Z1932 101),Z2909⟩,⟨⟨(R Z429 u25 25),Z4030,(R Z429 u25 25),(R Z429 u25 25)⟩,(R u85 Z1169 85),(R u57 (R u42 Z2074 42) 57),Z3331⟩,⟨⟨Z615,(R Z4163 u126 126),Z615,Z615⟩,(R u26 Z1507 26),Z2408,Z3610⟩,⟨Z783,(R u37 (R u1 Z1677 1) 37),Z2660,Z3821⟩⟩,⟨⟨⟨Z163,Z3960,Z163,Z163⟩,Z1039,(R u37 Z1971 37),(R u124 (R u122 Z3093 122) 124)⟩,⟨⟨Z486,Z4083,Z486,Z486⟩,Z1206,(R Z2195 u44 44),Z3439⟩,⟨(R Z665 u69 69),(R u27 Z1558 27),Z2429,Z3656⟩,⟨Z799,Z1765,(R u37 (R u21 Z2720 21) 37),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3900,Z35,Z35⟩,Z822,(R Z1839 u44 44),(R Z2832 u51 51)⟩,⟨⟨Z284,Z3990,Z284,Z284⟩,(R u21 Z1079 21),Z2022,(R Z3235 u64 64)⟩,⟨⟨Z542,Z4109,Z542,Z542⟩,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),(R u124 Z2269 124),Z3510⟩,⟨Z723,(R Z1602 u91 91),Z2484,Z3724⟩⟩,⟨⟨⟨Z88,Z3922,Z88,Z88⟩,Z906,(R u101 Z1891 101),(R Z2881 u64 64)⟩,⟨⟨Z391,(R Z4014 u126 126),Z391,Z391⟩,(R u21 Z1131 21),Z2052,(R u124 Z3308 124)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4140,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u21 Z1449 21),Z2383,Z3568⟩,⟨Z769,Z1643,(R Z2566 u58 58),Z3776⟩⟩,⟨⟨⟨Z141,Z3943,Z141,Z141⟩,Z1001,(R u101 Z1936 101),(R u57 Z2920 57)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4066,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1182,(R (R (R u42 Z2139 42) u44 44) u46 46),Z3339⟩,⟨Z619,Z1515,Z2413,Z3618⟩,⟨Z787,Z1712,(R u124 (R u115 Z2678 115) 124),Z3827⟩⟩,⟨⟨⟨Z175,Z3966,Z175,Z175⟩,(R u21 Z1046 21),(R u101 Z1985 101),(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z512,(R Z4087 u114 114),Z512,Z512⟩,Z1218,Z2205,Z3454⟩,⟨(R Z670 u69 69),Z1563,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3663⟩,⟨Z806,Z1796,Z2764,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3880,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z811,(R u115 Z1811 115),Z2770⟩,⟨⟨Z180,Z3972,Z180,Z180⟩,(R u85 Z1062 85),(R u101 Z1996 101),(R u57 Z3118 57)⟩,⟨⟨(R u27 Z520 27),Z4094,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1224,(R Z2221 u123 123),Z3470⟩,⟨(R Z697 u46 46),(R u27 Z1572 27),Z2463,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z849 1) 21),(R Z1844 u44 44),(R u115 Z2850 115)⟩,⟨⟨(R Z296 u69 69),Z3998,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1103 85),Z2029,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z556,(R Z4125 u114 114),Z556,Z556⟩,(R (R u27 (R Z1362 u25 25) 27) u28 28),(R u37 Z2296 37),Z3519⟩,⟨Z747,Z1614,Z2542,Z3758⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3930,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u27 Z941 27),(R u101 Z1898 101),Z2892⟩,⟨⟨Z401,Z4021,Z401,Z401⟩,(R u85 Z1156 85),Z2057,Z3319⟩,⟨⟨Z600,(R Z4147 u114 114),Z600,Z600⟩,(R u85 Z1475 85),Z2390,Z3575⟩,⟨Z774,Z1655,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3794⟩⟩,⟨⟨⟨Z155,Z3951,Z155,Z155⟩,(R Z1015 u28 28),Z1957,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨(R u26 Z471 26),Z4073,(R u26 Z471 26),(R u26 Z471 26)⟩,Z1195,Z2170,Z3401⟩,⟨Z645,Z1529,Z2418,Z3644⟩,⟨Z792,Z1728,(R u124 Z2690 124),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,Z815,Z1821,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z184,(R Z3979 u126 126),Z184,Z184⟩,(R u85 Z1068 85),(R u101 Z2000 101),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u27 Z528 27),(R Z4100 u126 126),(R u27 Z528 27),(R u27 Z528 27)⟩,Z1228,Z2256,Z3491⟩,⟨Z716,Z1587,Z2470,Z3713⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3914,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u26 Z894 26),Z1865,Z2860⟩,⟨⟨Z343,(R Z4002 u114 114),Z343,Z343⟩,(R u85 Z1107 85),Z2043,(R u124 Z3295 124)⟩,⟨⟨(R Z564 u91 91),(R Z4131 u126 126),(R Z564 u91 91),(R Z564 u91 91)⟩,(R u27 (R Z1367 u25 25) 27),(R u101 Z2317 101),Z3525⟩,⟨Z757,(R Z1630 u64 64),Z2551,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u115 Z969 115),(R u37 Z1908 37),Z2906⟩,⟨⟨Z405,(R Z4026 u114 114),Z405,Z405⟩,(R u85 Z1166 85),Z2061,Z3325⟩,⟨⟨Z612,(R Z4159 u126 126),Z612,Z612⟩,Z1500,Z2399,Z3589⟩,⟨Z780,Z1659,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3813⟩⟩,⟨⟨⟨Z160,Z3956,Z160,Z160⟩,Z1036,(R u37 Z1961 37),(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨(R u42 (R u26 Z475 26) 42),Z4078,(R u42 (R u26 Z475 26) 42),(R u42 (R u26 Z475 26) 42)⟩,Z1201,(R Z2192 u44 44),Z3434⟩,⟨Z656,Z1553,Z2426,Z3652⟩,⟨Z796,Z1751,(R u37 (R u21 Z2710 21) 37),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,Z819,Z1830,Z2814⟩,⟨⟨Z190,Z3987,Z190,Z190⟩,Z1076,Z2017,(R Z3232 u64 64)⟩,⟨⟨(R u27 Z532 27),Z4105,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1232,(R u124 Z2266 124),Z3505⟩,⟨Z720,Z1599,Z2481,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3919,(R u65 Z70 65),(R u65 Z70 65)⟩,Z899,(R u37 (R Z1888 u5 5) 37),Z2871⟩,⟨⟨Z372,Z4009,Z372,Z372⟩,Z1128,Z2048,Z3299⟩,⟨⟨(R Z586 u28 28),Z4136,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u124 Z1440 124),(R (R Z2376 u106 106) u126 126),Z3563⟩,⟨Z764,Z1637,(R Z2562 u58 58),Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3940,(R u65 Z129 65),(R u65 Z129 65)⟩,Z990,(R u101 Z1933 101),Z2910⟩,⟨⟨(R u65 Z434 65),(R Z4032 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u57 Z2080 57),Z3333⟩,⟨⟨Z616,Z4164,Z616,Z616⟩,(R u26 Z1511 26),Z2409,Z3614⟩,⟨Z784,(R u37 (R u1 Z1678 1) 37),Z2663,Z3823⟩⟩,⟨⟨⟨Z172,Z3961,Z172,Z172⟩,Z1040,(R u37 Z1972 37),(R u124 (R u122 Z3094 122) 124)⟩,⟨⟨Z496,Z4084,Z496,Z496⟩,Z1213,Z2196,Z3445⟩,⟨(R Z666 u69 69),(R u27 Z1559 27),Z2432,Z3658⟩,⟨Z801,Z1770,(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3903,(R u1 Z36 1),(R u1 Z36 1)⟩,Z823,(R Z1840 u44 44),(R u115 Z2837 115)⟩,⟨⟨Z287,Z3991,Z287,Z287⟩,(R u21 Z1081 21),Z2023,(R Z3236 u64 64)⟩,⟨⟨Z543,Z4110,Z543,Z543⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z2271 u106 106),Z3512⟩,⟨Z724,(R Z1604 u91 91),Z2485,Z3737⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3925,(R u1 Z90 1),(R u1 Z90 1)⟩,Z921,(R u101 Z1892 101),Z2882⟩,⟨⟨Z392,Z4015,Z392,Z392⟩,(R u21 Z1133 21),Z2053,(R u124 Z3309 124)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4142 u114 114),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u21 Z1456 21),Z2385,Z3569⟩,⟨Z770,Z1649,(R Z2567 u58 58),Z3778⟩⟩,⟨⟨⟨Z146,Z3946,Z146,Z146⟩,(R Z1010 u28 28),(R u101 Z1938 101),(R u57 Z2921 57)⟩,⟨⟨Z459,Z4067,Z459,Z459⟩,Z1187,(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3341⟩,⟨(R Z639 u5 5),Z1516,Z2414,Z3619⟩,⟨Z788,(R u42 Z1723 42),(R u115 Z2679 115),Z3828⟩⟩,⟨⟨⟨Z176,Z3967,Z176,Z176⟩,(R u21 Z1050 21),(R u101 Z1986 101),(R u57 Z3106 57)⟩,⟨⟨(R u27 Z515 27),(R Z4088 u114 114),(R u27 Z515 27),(R u27 Z515 27)⟩,Z1219,Z2214,Z3456⟩,⟨Z671,(R u27 Z1565 27),(R (R Z2457 u44 44) u46 46),Z3665⟩,⟨Z807,(R u115 Z1797 115),Z2765,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,Z812,Z1813,Z2771⟩,⟨⟨Z181,(R Z3973 u114 114),Z181,Z181⟩,(R u85 Z1064 85),(R u101 Z1997 101),Z3167⟩,⟨⟨Z521,Z4095,Z521,Z521⟩,Z1225,(R (R Z2222 u105 105) u123 123),Z3471⟩,⟨Z701,Z1577,Z2464,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3909,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z862 65) 85),Z1853,Z2852⟩,⟨⟨Z331,Z3999,Z331,Z331⟩,(R u85 Z1104 85),Z2030,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z559 u91 91),Z4127,(R Z559 u91 91),(R Z559 u91 91)⟩,(R (R u27 (R Z1363 u25 25) 27) u28 28),(R Z2299 u46 46),Z3521⟩,⟨Z751,(R Z1627 u28 28),Z2545,Z3759⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3931,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u27 Z944 27),(R u101 Z1901 101),Z2893⟩,⟨⟨Z402,Z4022,Z402,Z402⟩,(R u85 Z1157 85),Z2058,Z3321⟩,⟨⟨Z601,Z4154,Z601,Z601⟩,(R u85 Z1481 85),Z2392,Z3577⟩,⟨Z775,Z1656,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3795⟩⟩,⟨⟨⟨Z156,Z3952,Z156,Z156⟩,Z1020,Z1958,(R u57 Z3011 57)⟩,⟨⟨(R u42 Z472 42),Z4074,(R u42 Z472 42),(R u42 Z472 42)⟩,Z1197,Z2187,Z3427⟩,⟨Z647,Z1540,Z2421,Z3645⟩,⟨Z793,(R u42 Z1729 42),(R u124 Z2691 124),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,Z1822,(R Z2803 u126 126)⟩,⟨⟨Z185,Z3980,Z185,Z185⟩,(R u85 Z1069 85),Z2009,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u27 Z529 27),Z4101,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1229,(R u124 Z2257 124),Z3495⟩,⟨Z717,Z1588,Z2471,Z3715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3916 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,Z896,Z1868,Z2862⟩,⟨⟨(R Z349 u69 69),Z4006,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1109 85),Z2045,(R u124 Z3296 124)⟩,⟨⟨Z565,Z4132,Z565,Z565⟩,Z1437,(R (R Z2325 u105 105) u125 125),Z3545⟩,⟨Z759,(R (R Z1631 u28 28) u64 64),Z2554,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3936,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u115 Z972 115),(R u37 Z1911 37),Z2907⟩,⟨⟨Z406,Z4028,Z406,Z406⟩,(R u85 Z1167 85),(R u57 (R u42 Z2067 42) 57),Z3327⟩,⟨⟨Z613,Z4160,Z613,Z613⟩,(R u26 Z1501 26),Z2401,Z3593⟩,⟨Z781,(R u37 (R u1 Z1666 1) 37),Z2647,Z3816⟩⟩,⟨⟨⟨Z161,Z3957,Z161,Z161⟩,Z1037,(R u37 Z1969 37),(R u124 (R u122 Z3091 122) 124)⟩,⟨⟨(R u42 (R u26 Z478 26) 42),Z4079,(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,Z1202,(R Z2193 u44 44),Z3436⟩,⟨Z657,(R u27 Z1554 27),Z2427,Z3653⟩,⟨Z797,(R (R Z1762 u106 106) u114 114),(R u37 (R u21 Z2716 21) 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z820,Z1831,Z2815⟩,⟨⟨Z191,Z3988,Z191,Z191⟩,(R u21 Z1077 21),Z2019,(R Z3233 u64 64)⟩,⟨⟨Z534,(R Z4106 u114 114),Z534,Z534⟩,(R u26 Z1305 26),Z2267,Z3508⟩,⟨Z721,(R Z1600 u91 91),Z2482,Z3721⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3920,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u26 Z901 26),(R u101 Z1889 101),Z2872⟩,⟨⟨Z385,Z4010,Z385,Z385⟩,Z1129,Z2050,Z3300⟩,⟨⟨(R Z587 u44 44),Z4137,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1441 u90 90) u91 91),(R (R Z2380 u106 106) u126 126),Z3564⟩,⟨Z765,Z1640,(R Z2563 u58 58),Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3941,(R u65 Z130 65),(R u65 Z130 65)⟩,Z992,(R u101 Z1934 101),Z2911⟩,⟨⟨(R u65 Z437 65),Z4033,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u42 Z2126 42),Z3335⟩,⟨⟨Z617,(R Z4167 u126 126),Z617,Z617⟩,(R u26 Z1512 26),Z2411,Z3615⟩,⟨Z785,(R u101 (R u65 Z1692 65) 101),Z2666,Z3825⟩⟩,⟨⟨⟨Z173,Z3962,Z173,Z173⟩,Z1041,(R u37 Z1974 37),(R u124 Z3097 124)⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4085,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,Z1216,Z2201,Z3446⟩,⟨(R Z668 u69 69),(R u27 Z1560 27),Z2435,Z3660⟩,⟨Z804,Z1774,(R u101 (R u85 Z2742 85) 101),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3904,(R u1 Z38 1),(R u1 Z38 1)⟩,Z830,Z1841,(R u115 Z2838 115)⟩,⟨⟨Z288,Z3993,Z288,Z288⟩,(R u21 Z1083 21),Z2025,Z3237⟩,⟨⟨Z545,(R Z4112 u126 126),Z545,Z545⟩,(R (R u26 (R Z1313 u25 25) 26) u58 58),Z2276,Z3514⟩,⟨Z734,(R Z1605 u91 91),Z2486,Z3752⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3926,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z933 u90 90) u114 114),(R u101 Z1894 101),(R Z2883 u64 64)⟩,⟨⟨Z395,Z4016,Z395,Z395⟩,(R u21 Z1140 21),Z2054,(R Z3314 u126 126)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4143 u114 114),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u21 Z1461 21),Z2387,Z3570⟩,⟨Z771,Z1652,(R u115 Z2626 115),Z3780⟩⟩,⟨⟨⟨Z149,Z3947,Z149,Z149⟩,(R Z1011 u28 28),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨(R u26 Z462 26),Z4069,(R u26 Z462 26),(R u26 Z462 26)⟩,Z1189,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3351⟩,⟨(R Z640 u5 5),(R u26 Z1518 26),Z2415,Z3620⟩,⟨Z789,Z1724,(R u124 (R u115 Z2681 115) 124),Z3829⟩⟩,⟨⟨⟨Z177,Z3968,Z177,Z177⟩,(R u21 Z1052 21),(R u101 Z1987 101),(R u57 Z3111 57)⟩,⟨⟨Z516,Z4091,Z516,Z516⟩,Z1221,(R (R Z2217 u105 105) u123 123),Z3458⟩,⟨Z677,(R u27 Z1566 27),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3668⟩,⟨Z808,(R u115 Z1799 115),Z2766,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,Z813,Z1818,Z2776⟩,⟨⟨Z182,Z3975,Z182,Z182⟩,(R u85 Z1065 85),(R u101 Z1998 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u27 Z522 27),Z4096,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1226,Z2254,Z3473⟩,⟨Z703,Z1582,Z2465,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3910 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R u65 Z868 65) 85),Z1859,Z2856⟩,⟨⟨Z334,Z4000,Z334,Z334⟩,(R u85 Z1105 85),Z2031,(R Z3262 u123 123)⟩,⟨⟨(R Z562 u91 91),Z4128,(R Z562 u91 91),(R Z562 u91 91)⟩,(R (R u27 (R Z1364 u25 25) 27) u28 28),(R u101 Z2304 101),Z3522⟩,⟨Z753,(R (R Z1628 u28 28) u64 64),Z2547,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3932 u114 114),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u27 Z953 27),(R u101 (R Z1904 u69 69) 101),Z2894⟩,⟨⟨Z403,Z4024,Z403,Z403⟩,(R u85 Z1158 85),Z2059,Z3322⟩,⟨⟨Z606,Z4155,Z606,Z606⟩,(R u85 Z1487 85),Z2394,Z3578⟩,⟨Z777,Z1657,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3800⟩⟩,⟨⟨⟨Z158,(R Z3953 u114 114),Z158,Z158⟩,Z1022,(R u37 Z1959 37),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u26 Z473 26),Z4075,(R u26 Z473 26),(R u26 Z473 26)⟩,Z1199,Z2188,Z3432⟩,⟨Z648,(R (R Z1548 u90 90) u126 126),Z2424,Z3649⟩,⟨Z794,(R u42 Z1732 42),Z2692,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3895,(R u65 Z26 65),(R u65 Z26 65)⟩,Z817,Z1824,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z186,Z3981,Z186,Z186⟩,(R u85 Z1073 85),Z2011,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z530,Z4102,Z530,Z530⟩,Z1230,Z2258,Z3500⟩,⟨Z718,Z1589,Z2475,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3917,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u26 Z897 26),Z1869,Z2863⟩,⟨⟨(R Z352 u69 69),Z4007,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1111 85),Z2046,(R u124 Z3297 124)⟩,⟨⟨Z566,(R Z4133 u114 114),Z566,Z566⟩,(R u124 Z1438 124),Z2359,Z3546⟩,⟨Z762,(R (R Z1632 u28 28) u64 64),Z2557,Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3938 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z983 u91 91),(R u37 Z1915 37),Z2908⟩,⟨⟨(R u1 Z408 1),Z4029,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R u57 (R u42 Z2070 42) 57),Z3328⟩,⟨⟨Z614,Z4161,Z614,Z614⟩,Z1504,Z2406,Z3602⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),Z2659,Z3820⟩⟩,⟨⟨⟨Z162,(R Z3959 u126 126),Z162,Z162⟩,Z1038,(R u37 Z1970 37),(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨(R u42 (R u26 Z479 26) 42),Z4080,(R u42 (R u26 Z479 26) 42),(R u42 (R u26 Z479 26) 42)⟩,Z1205,(R Z2194 u44 44),Z3437⟩,⟨Z660,Z1557,Z2428,Z3654⟩,⟨Z798,(R (R Z1763 u106 106) u114 114),(R u37 (R u21 Z2719 21) 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3899,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z821,Z1837,(R Z2829 u51 51)⟩,⟨⟨(R Z270 u5 5),Z3989,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1078 21),Z2020,(R Z3234 u64 64)⟩,⟨⟨Z539,Z4108,Z539,Z539⟩,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),(R u124 Z2268 124),Z3509⟩,⟨Z722,(R Z1601 u91 91),Z2483,Z3722⟩⟩,⟨⟨⟨Z87,Z3921,Z87,Z87⟩,(R u26 Z903 26),(R u101 Z1890 101),(R Z2880 u64 64)⟩,⟨⟨Z386,(R Z4013 u126 126),Z386,Z386⟩,(R u21 Z1130 21),Z2051,(R u124 Z3307 124)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4139 u126 126),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1447,Z2382,Z3566⟩,⟨Z767,Z1641,(R Z2565 u58 58),Z3775⟩⟩,⟨⟨⟨Z139,Z3942,Z139,Z139⟩,Z995,(R u101 Z1935 101),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z443 65),Z4065,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3337⟩,⟨Z618,(R u26 Z1513 26),Z2412,Z3616⟩,⟨Z786,(R u101 (R u65 Z1698 65) 101),(R (R Z2671 u51 51) u60 60),Z3826⟩⟩,⟨⟨⟨Z174,Z3963,Z174,Z174⟩,(R u21 Z1044 21),Z1983,(R u124 Z3098 124)⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4086,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1217,Z2203,Z3447⟩,⟨(R Z669 u69 69),Z1562,Z2444,Z3661⟩,⟨Z805,(R Z1788 u51 51),Z2753,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3905,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z836 1) 21),(R Z1842 u44 44),(R u115 Z2839 115)⟩,⟨⟨Z291,Z3994,Z291,Z291⟩,(R u21 Z1085 21),Z2026,Z3245⟩,⟨⟨Z547,Z4113,Z547,Z547⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),(R u37 Z2287 37),Z3515⟩,⟨Z740,Z1606,Z2487,Z3755⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3927,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z934 u90 90) u114 114),(R u101 Z1895 101),(R Z2884 u64 64)⟩,⟨⟨Z398,Z4019,Z398,Z398⟩,(R u21 Z1142 21),Z2055,Z3317⟩,⟨⟨Z597,(R Z4144 u114 114),Z597,Z597⟩,(R u21 Z1467 21),Z2388,Z3572⟩,⟨Z772,Z1653,(R u115 Z2630 115),Z3782⟩⟩,⟨⟨⟨Z150,Z3948,Z150,Z150⟩,(R Z1013 u28 28),(R u101 Z1940 101),(R u57 Z2924 57)⟩,⟨⟨(R u42 Z463 42),Z4070,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1191,(R (R (R u42 Z2142 42) u46 46) u58 58),Z3353⟩,⟨(R Z642 u5 5),(R u26 Z1519 26),Z2416,Z3632⟩,⟨Z790,(R u42 Z1726 42),(R u124 (R u115 Z2682 115) 124),Z3830⟩⟩,⟨⟨⟨Z178,Z3969,Z178,Z178⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R u57 Z3112 57)⟩,⟨⟨(R u27 Z518 27),Z4092,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1222,(R (R Z2219 u105 105) u123 123),Z3463⟩,⟨(R Z694 u46 46),(R u27 Z1570 27),(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z809,(R u115 Z1801 115),Z2767,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

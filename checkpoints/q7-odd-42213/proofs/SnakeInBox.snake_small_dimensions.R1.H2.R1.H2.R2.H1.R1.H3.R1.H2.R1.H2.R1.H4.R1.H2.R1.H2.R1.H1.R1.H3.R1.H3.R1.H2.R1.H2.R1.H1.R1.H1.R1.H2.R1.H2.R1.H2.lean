import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2612079 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1532077) (lf 14430134419) (lf 3187075)) (node (lf 112710479093893) (lf 135801968320663) (lf 14832803997) (lf 3359091)) (node (lf 100615582834835) (lf 106115691372719) (lf 66528037642343) (lf 1925155)) (node (lf 35736342749213) (lf 8486466157489704943750) (lf 2056371) (lf 15772319828))) (node (node (lf 13221568645) (lf 1433647) (lf 990910679573102740) (lf 3490073)) (node (lf 6493974569610265067656) (lf 8120623129) (lf 14967038111) (lf 116557896908816)) (node (lf 7896026205551489900690) (lf 106115691323553) (lf 16712016073) (lf 138549740404776)) (node (lf 12953329817) (lf 8560262138234951729288) (lf 2040055) (lf 16913358972))) (node (node (lf 7305658333200028598407) (lf 97318524493969) (lf 136903762043093) (lf 3506487)) (node (lf 29139004497941) (lf 16845889723) (lf 122060556402848) (lf 15771828248)) (node (lf 972865490711117960) (lf 46734143692805) (lf 16980484269) (lf 116560447045686)) (node (lf 810742502202318980) (lf 14027432077) (lf 16712007896) (lf 810742502202318980))) (node (node (lf 92918464454789) (lf 12550824083) (lf 104576584825608357357961242) (lf 3359063)) (node (lf 99516339626117) (lf 139101174472885) (lf 1892455) (lf 98966650126366)) (node (lf 121506840682645) (lf 56629748359175) (lf 958563) (lf 12885819456)) (node (lf 1035927981531652230) (lf 1712209) (lf 1139548160517701820) (lf 1035927981531652230)))) (node (node (node (lf 1204359) (lf 3020201997) (lf 12544308438262509879364) (lf 3350935)) (node (lf 918828892453732493) (lf 1107986125593821334) (lf 139103053717709) (lf 3187075)) (node (lf 118208171548823) (lf 12953575599) (lf 66527500754985) (lf 98967321215016)) (node (lf 10805829789) (lf 12101532530700077023240) (lf 1126035161941164210) (lf 15772336214))) (node (node (lf 13221666949) (lf 11879702671) (lf 12618104422856248672278) (lf 3178789)) (node (lf 7674638256168252833928) (lf 3557105689) (lf 14967038159) (lf 86871619387416)) (node (lf 10330320810210796666888) (lf 869299194305052832) (lf 1117020816129196200) (lf 109963242962996)) (node (lf 417827) (lf 1695949) (lf 2023655) (lf 417827))) (node (node (lf 13745036271621) (lf 106114751733905) (lf 14564384921) (lf 3408201)) (node (lf 46732801187861) (lf 1548349) (lf 1859683) (lf 86871887822876)) (node (lf 120407194820755) (lf 117111478853765) (lf 1957999) (lf 15772074038)) (node (lf 100617059377319) (lf 15906611405) (lf 16980599003) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 99517816152213) (lf 14967070875) (lf 3539287)) (node (lf 6641530511650192507012) (lf 103915996946589) (lf 108203214782563847118569510) (lf 10604118046)) (node (lf 8117414157133615939724) (lf 127007486189767) (lf 1007715) (lf 14362894422)) (node (lf 2751766537) (lf 14027432137) (lf 137455464202462) (lf 2751766537)))) (node (node (node (lf 1089541) (lf 15906250925) (lf 102762974726246480931749908) (lf 3440913)) (node (lf 96216999387271) (lf 3691421737) (lf 9298154428528259072156) (lf 3441021)) (node (lf 100615985488019) (lf 12819325087) (lf 62129453998121) (lf 109962437656616)) (node (lf 12953329823) (lf 114912455614601) (lf 8389566517) (lf 15435956326))) (node (node (lf 10134560903) (lf 16040452263) (lf 9076798002144061571270) (lf 3457321)) (node (lf 10403094675) (lf 8120705065) (lf 14967054545) (lf 100065759117336)) (node (lf 88520954929289) (lf 581699) (lf 1941739) (lf 12080472116)) (node (lf 99517413531813) (lf 1794255) (lf 16577781943) (lf 99517413531813))) (node (node (lf 40134926082057) (lf 864788446778294416) (lf 16711885013) (lf 3244363)) (node (lf 117108525670547) (lf 106115557187765) (lf 15906709701) (lf 105563585773596)) (node (lf 981886983818403986) (lf 13758931077) (lf 16040714415) (lf 12885450816)) (node (lf 127005875314855) (lf 14027448519) (lf 2072701) (lf 127005875314855))) (node (node (lf 7379454313395251101828) (lf 99517749035156) (lf 1810525) (lf 3514795)) (node (lf 7822230220957885309060) (lf 7084401006900703232156) (lf 131407143297191) (lf 12080021539)) (node (lf 52228882915351) (lf 127007083520135) (lf 679987) (lf 16643981379)) (node (lf 128104984289445) (lf 5839167571) (lf 135255903944894) (lf 128104984289445)))) (node (node (node (lf 1409392645) (lf 12684992653) (lf 990910679573217476) (lf 3375385)) (node (lf 113810124955783) (lf 4362526745) (lf 14967070935) (lf 92368640737296)) (node (lf 118209782210711) (lf 12819226783) (lf 15638257833) (lf 11275165736)) (node (lf 10805813393) (lf 128107668906121) (lf 8121147447) (lf 1925232))) (node (node (lf 11208351879) (lf 1450033) (lf 9076798002144061472918) (lf 3522863)) (node (lf 14161240211) (lf 12685107379) (lf 14832836769) (lf 116558433779736)) (node (lf 720660063086346376) (lf 1728707) (lf 1941613) (lf 138550545711156)) (node (lf 12148088997) (lf 1679437) (lf 136905708339416) (lf 12148088997))) (node (node (lf 92919001325703) (lf 12550840499) (lf 16711885001) (lf 3391829)) (node (lf 117108525703317) (lf 139100906021045) (lf 129757943185572) (lf 10469900316)) (node (lf 85837127663781805736230924) (lf 47834058006599) (lf 7584194665) (lf 117660629778496)) (node (lf 127005875298439) (lf 14966972615) (lf 139104127525053) (lf 127005875298439))) (node (node (lf 42333143965709) (lf 93696104730988573316399126) (lf 14832853149) (lf 3457383)) (node (lf 47830836387863) (lf 35738356211743) (lf 9076843046387410583718) (lf 13422362659)) (node (lf 8191210140627843072142) (lf 8486466157489772093634) (lf 2023635) (lf 13422690376)) (node (lf 1044931881915957384) (lf 14430150867) (lf 8389533761) (lf 1044931881915957384))))) (node (node (node (node (lf 1106053) (lf 1532079) (lf 14698569875) (lf 3227907)) (node (lf 112711552835717) (lf 855784546461073558) (lf 16980353229) (lf 3391859)) (node (lf 118207768879251) (lf 106115691372703) (lf 62129454243913) (lf 917539)) (node (lf 18144022437905) (lf 1646665) (lf 1859795) (lf 14227996756))) (node (node (lf 10000375941) (lf 91277957943850287122137102) (lf 1761367) (lf 3522841)) (node (lf 7674566190327676371080) (lf 4362510377) (lf 1827023) (lf 117657408552976)) (node (lf 7896026205551422750854) (lf 869299194305052832) (lf 16712016041) (lf 100067638165556)) (node (lf 12953329809) (lf 8560262142083443769480) (lf 16712130791) (lf 16643981424))) (node (node (lf 1122313) (lf 106114751783057) (lf 119311441764505) (lf 3522871)) (node (lf 46731190542357) (lf 12550824091) (lf 122060556337312) (lf 10201464856)) (node (lf 17044376608787) (lf 13758963909) (lf 15906480301) (lf 117659958689846)) (node (lf 1368103) (lf 14832738501) (lf 2056315) (lf 1368103))) (node (node (lf 92919001325701) (lf 1482805) (lf 14967087323) (lf 3408215)) (node (lf 117108525670533) (lf 106115557073053) (lf 108203214782563847118798918) (lf 100066161770526)) (node (lf 121506572181645) (lf 56630687948871) (lf 958547) (lf 136352327729216)) (node (lf 1384489) (lf 62127843385361) (lf 139104060407996) (lf 1384489)))) (node (node (node (lf 1597575) (lf 11879686309) (lf 12544200348022960848916) (lf 3547567)) (node (lf 918828892453707908) (lf 1107989974220062870) (lf 121510330736797) (lf 3375485)) (node (lf 100615582834823) (lf 12953575583) (lf 57731273269289) (lf 100066832859176)) (node (lf 106113677910169) (lf 12101532530700077006856) (lf 8389599349) (lf 14362214486))) (node (node (lf 13221798021) (lf 16040468655) (lf 12618104419007622332438) (lf 3309863)) (node (lf 1204243) (lf 8120606761) (lf 14967038111) (lf 10200834072)) (node (lf 88520954929301) (lf 106115624206496) (lf 893035) (lf 116560312827956)) (node (lf 811043) (lf 1679555) (lf 2023639) (lf 811043))) (node (node (lf 22541666230281) (lf 797232803100295312) (lf 119311441666201) (lf 3457353)) (node (lf 99516071190675) (lf 35738221977629) (lf 13060772241828601151522) (lf 92369446043676)) (node (lf 120409073901723) (lf 13490495621) (lf 16040911055) (lf 12214730806)) (node (lf 96218610196615) (lf 14832738445) (lf 16980598971) (lf 96218610196615))) (node (node (lf 110511187435657) (lf 103915996881045) (lf 14698569883) (lf 3391835)) (node (lf 7822122132367603810436) (lf 139100905971885) (lf 131407277777095) (lf 136350046027806)) (node (lf 8117414157133615890572) (lf 113812943986823) (lf 1007699) (lf 15436636262)) (node (lf 3288670217) (lf 14027432081) (lf 137455464202430) (lf 3288670217)))) (node (node (node (lf 872488965) (lf 12684992677) (lf 12544308438262509764628) (lf 3522833)) (node (lf 113809185431687) (lf 3691421721) (lf 1826911) (lf 3383707)) (node (lf 118209782145171) (lf 105015642808479) (lf 66527500509225) (lf 116559507521576)) (node (lf 88521223381137) (lf 128107668906183) (lf 7852433461) (lf 136354877866086))) (node (node (lf 11208302727) (lf 12819226767) (lf 8191327264458147414166) (lf 3506473)) (node (lf 14161191059) (lf 8120705049) (lf 14967054497) (lf 105563317338136)) (node (lf 88520954912905) (lf 811075) (lf 1958123) (lf 15772057652)) (node (lf 95119098552453) (lf 1794243) (lf 16577650871) (lf 95119098552453))) (node (node (lf 79791760605864921497911300) (lf 3691421747) (lf 14564368537) (lf 3293515)) (node (lf 117110136283283) (lf 106115557187741) (lf 15906709669) (lf 116558702215196)) (node (lf 981886983952621714) (lf 14295801989) (lf 1076488969238724782) (lf 13087801408)) (node (lf 127004935774343) (lf 14966989007) (lf 8389501021) (lf 127004935774343))) (node (node (lf 7379454317793297612932) (lf 846776247694688404) (lf 68725718556701) (lf 3228003)) (node (lf 1237015) (lf 9298023808194401632412) (lf 9076870068535266394310) (lf 12214255651)) (node (lf 88521357615255) (lf 127008023109831) (lf 111830139851395718072385586) (lf 16644595832)) (node (lf 792726454291169416) (lf 6107603027) (lf 1126035162746568894) (lf 792726454291169416)))) (node (node (node (lf 9463472261) (lf 15906349229) (lf 990910679573217428) (lf 3408153)) (node (lf 927837191354310790) (lf 8120705079) (lf 1827035) (lf 98965710602256)) (node (lf 118209782145159) (lf 7084410014100092207262) (lf 136904835915977) (lf 15771959336)) (node (lf 12953329821) (lf 8560262142083443769540) (lf 7986798679) (lf 16643981419))) (node (node (lf 11208417415) (lf 62125695688721) (lf 9076798001593970114710) (lf 3424565)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 14832771233) (lf 117657945423896)) (node (lf 972865490711134356) (lf 1859779) (lf 68727060930637) (lf 105565330604086)) (node (lf 11342749829) (lf 14027432133) (lf 16712122600) (lf 11342749829))) (node (node (lf 110511187370119) (lf 12148170899) (lf 14564270233) (lf 3424597)) (node (lf 99516071190661) (lf 139100906021021) (lf 127558517031076) (lf 136349911810076)) (node (lf 88521223397525) (lf 56630151028807) (lf 7584194641) (lf 126456722931776)) (node (lf 819750800968704134) (lf 16040714439) (lf 139105000063196) (lf 819750800968704134))) (node (node (lf 95117487743109) (lf 105015642841239) (lf 121510733455517) (lf 3506535)) (node (lf 47832447000599) (lf 106115691405495) (lf 9076870068535266164902) (lf 14227767331)) (node (lf 1318945) (lf 7896134315035445444742) (lf 2023603) (lf 136352864600136)) (node (lf 1044931881915941000) (lf 14698586323) (lf 8121098305) (lf 1044931881915941000))))) (node (node (node (node (lf 1204357) (lf 1925295) (lf 8043744303020015894674) (lf 3293443)) (node (lf 112711552966797) (lf 1107989974220161190) (lf 14832738461) (lf 3252619)) (node (lf 87421443301511) (lf 12953575607) (lf 62129454243881) (lf 16643981347)) (node (lf 18143888220177) (lf 12101532530700077023300) (lf 1859763) (lf 136353669906516))) (node (node (lf 11074117765) (lf 11879702695) (lf 12618104422856248672326) (lf 3440925)) (node (lf 7674638256168252850316) (lf 4362510361) (lf 1826975) (lf 136349106503696)) (node (lf 1253401) (lf 106115624304816) (lf 15638012073) (lf 105565196386356)) (node (lf 7084274890716363292816) (lf 8560262142083443753096) (lf 16712130775) (lf 16912449648))) (node (node (lf 13745036271623) (lf 106114751766697) (lf 14564384969) (lf 3547567)) (node (lf 46732801155093) (lf 16845856923) (lf 122060287901856) (lf 136349643374616)) (node (lf 32437673631771) (lf 112713432342661) (lf 139104127393965) (lf 126456051843126)) (node (lf 56628540153895) (lf 15906480325) (lf 8389615707) (lf 56628540153895))) (node (node (lf 110511187370117) (lf 3557072917) (lf 16846135515) (lf 3473751)) (node (lf 117110136348821) (lf 139101174472877) (lf 108203214782563847118798886) (lf 105563719991326)) (node (lf 8117288054694580748428) (lf 56630687883271) (lf 974931) (lf 138551351017536)) (node (lf 2751782949) (lf 14027448521) (lf 16846282943) (lf 2751782949)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 12544308438262509879316) (lf 3383707)) (node (lf 17043571204103) (lf 9076653868811560468630) (lf 139103053717661) (lf 3391869)) (node (lf 118207768879239) (lf 105015911309471) (lf 66528037642313) (lf 105564391079976)) (node (lf 10805829785) (lf 114912455614661) (lf 8121131093) (lf 136353804124246))) (node (node (lf 7231862348606289805445) (lf 12819226791) (lf 12618104422856248573974) (lf 3375401)) (node (lf 82814444134824463330082835) (lf 8120606745) (lf 14967087321) (lf 92369177608216)) (node (lf 84122774184073) (lf 106115489988768) (lf 876643) (lf 117659824472116)) (node (lf 1351717) (lf 1794253) (lf 2023607) (lf 1351717))) (node (node (lf 40133852274697) (lf 864788446912544912) (lf 136903762043033) (lf 3490121)) (node (lf 117108257235091) (lf 68723839311901) (lf 1892579) (lf 98966515908636)) (node (lf 837756402579759250) (lf 14295867589) (lf 16040911023) (lf 136351656640566)) (node (lf 127005338443943) (lf 15906480269) (lf 2056411) (lf 127005338443943))) (node (node (lf 110512261243017) (lf 103366241173668) (lf 16846119067) (lf 3440987)) (node (lf 7822230220957885309074) (lf 139100905971869) (lf 131407277777063) (lf 138549069316126)) (node (lf 1302559) (lf 127008023060679) (lf 811091) (lf 1925315)) (node (lf 7046832169) (lf 14027399313) (lf 137455464071358) (lf 7046832169)))) (node (node (node (lf 2483101701) (lf 11611185293) (lf 121510330785941) (lf 3358995)) (node (lf 96217938927759) (lf 8120623157) (lf 52232909938719) (lf 3309953)) (node (lf 100615985488007) (lf 12819292335) (lf 16712016103) (lf 117659019165736)) (node (lf 106113677893785) (lf 128107132035269) (lf 8121147495) (lf 138553901154406))) (node (node (lf 13355786375) (lf 16040583343) (lf 9076798002144061571222) (lf 3162411)) (node (lf 10403111059) (lf 8120508441) (lf 14966988961) (lf 13087473688)) (node (lf 119307817394325) (lf 1614019) (lf 1925347) (lf 12080513076)) (node (lf 11611218085) (lf 1925339) (lf 2039929) (lf 11611218085))) (node (node (lf 84122371432583) (lf 3557187603) (lf 119311307448473) (lf 3342667)) (node (lf 86321931657349) (lf 139101174472891) (lf 15637979301) (lf 117658213859356)) (node (lf 1286173) (lf 7822338331541218279556) (lf 7584211053) (lf 109964048269376)) (node (lf 100617059360903) (lf 16040730831) (lf 114852565098911132447113276) (lf 100617059360903))) (node (node (lf 15944059559941) (lf 103366241058964) (lf 14832853205) (lf 3359079)) (node (lf 17044108140551) (lf 9298010295745849426076) (lf 9076870068535266394278) (lf 12885426211)) (node (lf 8191075032088930599054) (lf 118211393151111) (lf 2056439) (lf 16913031292)) (node (lf 1044931881915957412) (lf 5704933395) (lf 8389599345) (lf 1044931881915957412)))) (node (node (node (lf 10000343173) (lf 15906218125) (lf 972894631594852500) (lf 3424537)) (node (lf 82209907429036952849072136) (lf 3691323417) (lf 14967038159) (lf 100065222246416)) (node (lf 6715326495144419672198) (lf 1581121) (lf 136904835915945) (lf 11275206696)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 7986798647) (lf 16644923512))) (node (node (lf 13355901063) (lf 62125695639569) (lf 14564384981) (lf 3522869)) (node (lf 1220629) (lf 16845873339) (lf 14564335777) (lf 126454038577176)) (node (lf 972861642219094152) (lf 1613893) (lf 68727060930605) (lf 13087719478)) (node (lf 12148121765) (lf 14832771277) (lf 16712122584) (lf 12148121765))) (node (node (lf 110512261111943) (lf 12550856883) (lf 16711884953) (lf 3473749)) (node (lf 117108257235077) (lf 106115557138605) (lf 129757540286628) (lf 138548935098396)) (node (lf 103914654638235) (lf 56630687899719) (lf 7584194609) (lf 12885778496)) (node (lf 1035927981531660455) (lf 16040845519) (lf 139105000063164) (lf 1035927981531660455))) (node (node (lf 112709673787525) (lf 100617327796375) (lf 14832804045) (lf 3457393)) (node (lf 47832447049751) (lf 106115691405471) (lf 9076870067985174806694) (lf 14362001443)) (node (lf 18144022470681) (lf 8486430125394151096454) (lf 2056419) (lf 138551887888456)) (node (lf 10994736881380318609442) (lf 14295916691) (lf 211114554949696) (lf 10994736881380318609442))))) (node (node (node (node (lf 1597573) (lf 128655344124076) (lf 1744981) (lf 3326211)) (node (lf 774704907479523460) (lf 1107989974220161174) (lf 16980353181) (lf 3449251)) (node (lf 100615985504407) (lf 106115691307167) (lf 66527500755017) (lf 16912449571)) (node (lf 106113677910173) (lf 12101532526851584983048) (lf 1728691) (lf 138552693194836))) (node (node (lf 11074183301) (lf 12819243183) (lf 12617996332616565440534) (lf 3522845)) (node (lf 7674638256168252850312) (lf 8120705077) (lf 14967070935) (lf 85772107743256)) (node (lf 1677910037) (lf 106115624304800) (lf 136904835670185) (lf 13087703092)) (node (lf 319523) (lf 12175328519692063703106) (lf 16712130743) (lf 138555109113976))) (node (node (lf 40133852209159) (lf 106114751766673) (lf 16711885015) (lf 3375433)) (node (lf 46731190509573) (lf 9224227824150620029082) (lf 120960776274080) (lf 138548666662936)) (node (lf 50029859676187) (lf 14295834821) (lf 1135037413930401964) (lf 12214689846)) (node (lf 88859811084653856798556166) (lf 13758931085) (lf 2072827) (lf 88859811084653856798556166))) (node (node (lf 110512261111941) (lf 93091568025196665124454420) (lf 14832853147) (lf 3490135)) (node (lf 117110136283269) (lf 139101174472861) (lf 108203214755541699262988326) (lf 117658348077086)) (node (lf 8117414157133615939732) (lf 118211393167559) (lf 974899) (lf 14228676692)) (node (lf 2751782921) (lf 14027448465) (lf 16040845503) (lf 2751782921)))) (node (node (node (lf 106662426886276) (lf 11879686285) (lf 12544308434414017740820) (lf 3178761)) (node (lf 25840603766799) (lf 4362526773) (lf 139103053652125) (lf 3416479)) (node (lf 118209782161559) (lf 12819325111) (lf 66528037642281) (lf 13087604776)) (node (lf 10805829777) (lf 128107132035271) (lf 8389566549) (lf 138552827412566))) (node (node (lf 4765048839) (lf 11745419407) (lf 103367511432038389123694614) (lf 3424553)) (node (lf 10134659219) (lf 4362412057) (lf 14967087265) (lf 98966247473176)) (node (lf 119307280507029) (lf 565315) (lf 1007723) (lf 126455917625396)) (node (lf 10773132750418740527108) (lf 1695939) (lf 16577781975) (lf 10773132750418740527108))) (node (node (lf 40134926016521) (lf 864788446912512144) (lf 14564368585) (lf 3539273)) (node (lf 99516339626131) (lf 68723570810909) (lf 15638225061) (lf 100066027552796)) (node (lf 981886983952629915) (lf 117111747289221) (lf 131407143362735) (lf 138550679928886)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 2056379) (lf 100616656707719))) (node (node (lf 7379382255801213173892) (lf 103366241173652) (lf 9224371956933029675162) (lf 3318163)) (node (lf 7822230220957683957892) (lf 139100905906333) (lf 128108608413863) (lf 11274616867)) (node (lf 52229017165847) (lf 118210990497927) (lf 811059) (lf 1597552)) (node (lf 89464347790445215167578120) (lf 941365585509941392) (lf 137454927200446) (lf 89464347790445215167578120)))) (node (node (node (lf 4630585349) (lf 15906218149) (lf 117112149942421) (lf 3522835)) (node (lf 96217938911367) (lf 4362526761) (lf 52232641437727) (lf 83572547584016)) (node (lf 118208171532423) (lf 12819292319) (lf 15638257865) (lf 126455112319016)) (node (lf 10805813401) (lf 128107132035209) (lf 8121147479) (lf 917611))) (node (node (lf 10134610055) (lf 16040452239) (lf 9076770979996205891734) (lf 3309867)) (node (lf 14161207443) (lf 12819341499) (lf 14832836817) (lf 109961363914776)) (node (lf 119307280490633) (lf 1630403) (lf 2056427) (lf 136351522422836)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 991337) (lf 99517145063557))) (node (node (lf 92918464454791) (lf 12282405043) (lf 136903762026649) (lf 3375445)) (node (lf 99516339658901) (lf 103916399665309) (lf 129757943185604) (lf 10469859356)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 7584211025) (lf 116561118134336)) (node (lf 127005875364007) (lf 14027448463) (lf 139105067180221) (lf 127005875364007))) (node (node (lf 24740957921293) (lf 1499191) (lf 16980353243) (lf 3408231)) (node (lf 30238650343447) (lf 1564735) (lf 8781695141208057757862) (lf 1597475)) (node (lf 8191210140627843104910) (lf 127008023044231) (lf 2023651) (lf 117661166649416)) (node (lf 1044928033423917192) (lf 6107619411) (lf 8389599297) (lf 1044928033423917192)))) (node (node (node (lf 11074084997) (lf 8707709976289488437388) (lf 990909030104334484) (lf 3473689)) (node (lf 82209907429036952849055752) (lf 8120623145) (lf 1827031) (lf 105562780467216)) (node (lf 7895918115861830975622) (lf 106115691421873) (lf 128108608430249) (lf 136350717116456)) (node (lf 10805780625) (lf 8560226109437932765320) (lf 7986667575) (lf 16912449643))) (node (node (lf 13356032135) (lf 106114751783081) (lf 119311441764553) (lf 3408183)) (node (lf 29139004465171) (lf 12819325083) (lf 122060556402896) (lf 10201423896)) (node (lf 972865490711134344) (lf 46734412161093) (lf 16980484301) (lf 109963377180726)) (node (lf 12148056197) (lf 15906513101) (lf 136905708339416) (lf 12148056197))) (node (node (lf 84122371432581) (lf 12282388627) (lf 9150562459341049888920) (lf 3539285)) (node (lf 117110136316053) (lf 106115557138589) (lf 129757942939812) (lf 92369580261406)) (node (lf 103914654638229) (lf 47833655336967) (lf 111225344864161882050265136) (lf 15772155968)) (node (lf 1035923583082487942) (lf 16040714383) (lf 139104999932092) (lf 1035923583082487942))) (node (node (lf 112711552868493) (lf 105015642742935) (lf 16980353237) (lf 3482023)) (node (lf 87421443301523) (lf 12953575611) (lf 1908841) (lf 15435874339)) (node (lf 18144022470673) (lf 8486466154191170060422) (lf 2056403) (lf 117661971955796)) (node (lf 1433773) (lf 14698602707) (lf 3162371) (lf 1433773))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea6158829b0e15 0x1eae3a285010e95 0x1eb602a805f001d 0xa0e141857b0515) (w 0x9d2145c257050d 0x10a23d7c0e1036e 0xc2410347b187e2 0x19400742ff85fe)) (q (w 0x159421347b380b6 0xb7c1374427885a 0x16ac2548430885b 0x1ede34986608f6b) (w 0xe1c21387b98c8e 0x1a323ddc35d0a16 0x15fc2f4468d8d1e 0x2c40a647bd8af2))) (q (q (w 0xaec0a940b182b6 0x18620adc16502d6 0x15c421441658f6e 0x126c1db45678ace) (w 0x171c2ed47bf8946 0x1f0e1f8840c8f83 0x4243e2c5ab0869 0x32c06d800e8f8f)) (q (w 0x3fc082800e8f93 0x167c07e842a8f97 0x15e421c47cd87e2 0x12741b384338866) (w 0x1f3e0c6813e8873 0xbf617e8307040d 0x1dea183c1b903ed 0x1ada3e8c45d08b6)))) (q (q (q (w 0x1f463e886c508b2 0x106a3e9c5c70bbd 0x1a4c32b47d581be 0x6443b147d78cc2) (w 0x1a1c31247d98dd6 0xb843e9463b8c76 0x183434085728fb7 0x1a0625284c08c1b)) (q (w 0x177a293c5270b81 0x16e23eec5c705d6 0xdbc020451b8a36 0x1f8633f86648fbf) (w 0xc5c14347e38cf2 0x1a3c32c47e58b5a 0x1c3429287548fcf 0x56431d82668fd3))) (q (q (w 0x1fae3f2873a8c77 0x196a3f6c36d086d 0x1fc631287ef8d0e 0x1d52208c1590822) (w 0x171c2ee47f388b6 0x1fde1b784328feb 0x16ea3fcc245040d 0x37c3c247fb8b42)) (q (w 0x85c10347fd8e6e 0x20060dc826c8fff 0x200e39a80df0f05 0xe9c31b866f0ca5) (w 0x16942de463783fa 0x201e2d385bc900b 0x2026069825b04dd 0x177a405c0d3001d))))) (q (q (q (q (w 0x158c209480d85c2 0xc2c195440b8816 0x16b414344138316 0x203e18581788ac7) (w 0x102408c25f050d 0xbb42ef4813839e 0x205e2e58206902b 0x106a3e3c4ab0f8d)) (q (w 0x82c1034819891a 0x20763b9800e9037 0xa0a40fc67f0cb9 0xc3c10348218392) (w 0x20960d087249047 0x19d2413c1a10eb1 0x161c14448298d26 0x1724237482b8af2))) (q (q (w 0x20be2d68288905b 0x1f4a418c5a10b79 0x119c260483388fe 0x2056243881488cf) (w 0x93241ac20d040d 0xf0c1db48378416 0xc5441b483988c6 0x20de14181f903ee)) (q (w 0x17a42f682350aa5 0xfa41db87bf0b9a 0x17ec361483b87ca 0x644252880e907b) (w 0x434081800e901f 0x65406b8140907f 0x210e2d982889083 0x21160858101001d)))) (q (q (q (w 0x1072405c0e71015 0x20e420d4847868e 0xd1c26d4839883a 0x212e2e385e89093) (w 0x151a426c6850c05 0x213e26b84db042e 0x214616c82eb040d 0x2136000884d0ca1)) (q (w 0x1922429c25704e1 0x135a42ac6590d1e 0x14fc26c48578a7e 0x216e0de826c90b3) (w 0xb6e16d82ef040d 0x2ea303c6090c0d 0x84c10340bb84b6 0xa2c138826f061a))) (q (q (w 0x9742c4460984ae 0x1904338866690bb 0x217e12e82068c83 0x2186358828b0d5d) (w 0x136a431c5c90b11 0x168c2dd4865867a 0x21a62cf842490cf 0x21a2435c0a70d3d)) (q (w 0x173c103486987e2 0x21be338864c90db 0xbf2438c60b0c45 0x61c196832b05c6) (w 0x21d606186cc90e7 0xc923f7c7ef0d21 0xa1a43bc22d044a 0x9b243cc1d710be)))))) (q (q (q (q (q (w 0x182c321487b84ae 0x21f612d800e8c87 0x18f20e6c1cd040d 0x6f443d463d8c16) (w 0x220632883a690ff 0x81a441c2d1040d 0x1b4416bc2e905ae 0x19fc33e48858ebe)) (q (w 0x221e2a184d88cfb 0x1ca444c02704dd 0x84c137488b803e 0x223e33f864a911b) (w 0x31443a48918c3e 0x224e2a084d890eb 0x244ac7e70c35 0x17aa2ffc6010bfe))) (q (q (w 0x14dc4364601860a 0x225e44a840c90db 0x226639d82af0e15 0x226414c829d0e19) (w 0x182e305865e9133 0x1b8a44dc5c70bd5 0x1a24314489d81f2 0x1a261a984da8c53)) (q (w 0xbce10d82bd05e5 0x108244fc043014d 0xd1c20c48a186a6 0x1cec0e8870c9147) (w 0x229e02f80a2914b 0x16e2454c4050b11 0xfe421a48ab889a 0xb141618588915b)))) (q (q (q (w 0xb1603681408587 0x167c13c86410855 0x220e16e88828c83 0x1012457c1bf04e1) (w 0xfe420e48b1816e 0x22d6117809a9167 0x9bc0578027001d 0x75c12b888310f6)) (q (w 0x170245bc03f066e 0x1b8245cc4590a42 0x3cc07c82830606 0x91c15c82069177) (w 0xcac19382850486 0x1a6c0d18305117b 0x1a4c323838907c6 0x1cd445d842b0cc2))) (q (q (w 0x1cac2cd83f106ba 0x16f422384510e5a 0x1cbc394850b00a2 0x169c15487330e4a) (w 0x22fe43f82069177 0x22c42c448c19106 0x14dc1da85350eda 0x111c22888c11163)) (q (w 0x169c17d83010b7a 0x5ec05448c384ae 0x2bc0758129003a 0xb5c1068219017a) (w 0x4940de887b10a6 0xc3c18a820701e6 0xf843b083e30d3e 0x1a4c30c86470712))))) (q (q (q (q (w 0xfc41ae842b0cc2 0x11443ac87570b36 0x3cc2d385bd088e 0x138a16bc7550ebe) (w 0xb5a462c42b0ada 0x1d6c3aa850b00a2 0x95c14482851186 0x22ee45c85a71176)) (q (w 0xcac19382431105 0x4a406186ce918f 0x1f0a464c17b0336 0x233606188cb88e6) (w 0xbfa467c0af01d5 0x177419388d18a82 0xbfa469c5c705c2 0x2356193832d048e))) (q (q (w 0x163c46686cf05be 0xf8c34e88d30e9e 0x195c46483890e96 0x198434986190c8e) (w 0x11443a083f10856 0x166c1ae85a10b7a 0x235e079873f0e92 0x1372402c4471009)) (q (w 0x6f4108826d0b0a 0x2366193832d05fe 0x22760c8889d1191 0x2332464c74911b1) (w 0x227436786230c16 0x203a305c58f0336 0x3e434e86e3012a 0x198c1c4842b07c6)))) (q (q (q (w 0x233432c868f0c92 0x232416f88830d9e 0x166c3a4833d0e96 0x182c2c783f106ba) (w 0x1d0c2de84510e82 0x10aa04ac73f100a 0x1974332840f024e 0x2541c3864b0cfe)) (q (w 0x1cfc1ae859b0b1e 0x16f4228874107e2 0x234a04ac8050e86 0x19843498619113a) (w 0x49e40287430e92 0x16041c3c20b04d9 0xbf4311c2110bba 0x1b8c0c88327065a))) (q (q (w 0xb84093842b01f2 0x1d041f880950e9e 0x166c3a485bd08a2 0x1cfc402874306ba) (w 0x49e0b28128812b 0x19240b2c3e30711 0x90c347869d0e96 0x25244ec32b0cb2)) (q (w 0x20143a188d70b42 0x1d1439f850b00a2 0x22e445d87231132 0x25614e82a903c6) (w 0x95c3a2c88910f5 0x22ee2d682849113 0x1032464c8830602 0xc0446048d788e6))))))) (q (q (q (q (q (q (w 0x51c31b48db85f6 0x6f41034637828a 0x1e7417d830111bb 0x1cdc14e874d10f6) (w 0x22ec46fc2b50552 0x1cdc14e874d04ae 0x1e7446482b50552 0xaa439b82570ec6)) (q (w 0xa7415a80950e9a 0x225644a8128812b 0x95c2d888db0509 0x1e743b187370e9a) (w 0x230e46182849193 0x13e246dc4510b79 0x23862d18515099a 0x238e39288531131))) (q (q (w 0x214c138825b0241 0x14001811e8243 0x239e2a6820691cb 0x23a6347861b0251) (w 0xe2a475c20d0495 0x2254207485590aa 0x12e43e9874e91db 0x30c47644b98c16)) (q (w 0x20143a148ed82fa 0x230e461828891df 0x238446448f184ae 0xa7415a82a9012a) (w 0x2326402872c812b 0x30c33f861f0251 0x7bc36a863102fa 0x48413781ad05be)))) (q (q (q (w 0x494373811f015e 0x894441412181e6 0x4840c8832b064e 0x95c0e1803b04fe) (w 0x1dfc2dd84ff0f12 0x11643bb805108a2 0x48640285a70b7a 0xa2c11682fb1181)) (q (w 0x20143c481210dcf 0x20143ac41218b4e 0x25415488c90242 0x44c0df881c9183) (w 0x220c0ea822d050e 0x95c3ce827104de 0x18a431a48f38b66 0x51410481fd035e))) (q (q (w 0x18cc0ac815703de 0x188434386710c4a 0x14428581290c3a 0x1264218414582fa) (w 0xfa41db81af87fe 0x1dec222839d07ca 0x3cc08c86eb028a 0x75c23982870f26)) (q (w 0x220c3d38221045a 0x21ec36d82c905c2 0x38400e80290f0a 0x70c00880e7004e) (w 0x1c143b9879d0f36 0x23cc05e85b304ae 0x1e7437340118e6e 0x44c40e41458b66))))) (q (q (q (q (w 0x440a2803b03fb 0x82c13a40118e6e 0x127c2f64145865a 0x1e32104c5b3060a) (w 0xaa446087630022 0x237a008c095056a 0xaa439b822d1106 0x9ba30ec2b50f3a)) (q (w 0x1886092811f015e 0x188408887451039 0x17c2310c03b04ae 0x1a3c33187b10926) (w 0x1e4c206859b0cb2 0x75c2c780c308e6 0x220c3d386db0462 0xfc431082e105be))) (q (q (w 0x3cc3b1879d0846 0x20e2310c257050e 0xff42f884a30966 0x108c0928191023e) (w 0x18a63b187730f3a 0xcaa31ac3fd1039 0x220c11882250c52 0x18843c2880b04de)) (q (w 0x1dcc3ce82870076 0x1032310c2570ec6 0x1882314c7b10fae 0x1d8c39b861d0b5a) (w 0x4404a82b50552 0x1b9e2c788cc8c3b 0x1d1619584b30be1 0x16f41188225045a)))) (q (q (q (w 0x1e8444148c18b4e 0x14540ef48cd85c2 0x169c2dd81e31182 0x14dc1da88a89183) (w 0x21ec0de84cf040e 0x16f422885bb04ae 0x14d445444cf8b4e 0x133c4418537076a)) (q (w 0xec0ea828b05f6 0x114446080090016 0x169c21182570b7a 0x1b8407c88ec876b) (w 0x1ce40c8833d0b1e 0xb94366832b09ba 0x84c171820d0436 0xa1c2c2825d040e))) (q (q (w 0x1ca41f88051060a 0x16f422884590e56 0xaa401d87330b4e 0x14d628a85ba899f) (w 0x22a616982e3040d 0x17b2460c4930bd9 0x169c29a48df894a 0x133c0f181df11db)) (q (w 0x226c17a44cf876a 0x894116832b0336 0x133c0ff82030462 0x1372267c3b50b4e) (w 0x1ca43dd88f3867a 0x12c22c820b0422 0x23042de820701f2 0x161412e86e10d36)))))) (q (q (q (q (q (w 0xa1c0c881a30b02 0x1ccc2d38325064e 0x77c01d83050e5e 0x12e43b82a903c6) (w 0x12a3ddc8970251 0x169c1da84cf0a6a 0x3e43f586e48097 0x1f8c215489781e6)) (q (w 0x13a2460c4e90fc7 0x191c33d83890aae 0x198433386930ce2 0xfc43ad835d0856) (w 0x169c2dd84ff0ec2 0x225c28a875500a2 0xa742dd85bd08b2 0x1c9412b85a70386))) (q (q (w 0x1d6a2abc2a90096 0x169c2ab859b0a6a 0x236c3ab45578096 0x18742d3804b0aae) (w 0x14d2008c0950022 0x66c19645358b46 0x21dc28a81dc8aaf 0xcaa0eec5a10b76)) (q (w 0x1d3c112822d0c16 0x1440ee82e11106 0x114422c87410e7e 0x1d2447785a10b7a) (w 0x443a687231132 0xad415481e3012a 0x182c44e4011853a 0x1cfc3a080510dce)))) (q (q (q (w 0x16f427f839308a2 0x1d3c36783090b76 0xb8416f88830b42 0x1d34391874911de) (w 0xd5c14e82b50552 0x230c2678120812b 0xe020eec2570b4e 0x75c2f883d9093e)) (q (w 0xa2c142803b0462 0x1e7410385ad060a 0x95c16e82d103ba 0x77604a8337056a) (w 0x97c01e88df023d 0x12c14282830b02 0x169c18288c90846 0x49404a81dd0e6e))) (q (q (w 0x25600882b50552 0x239412f803d001d 0x12c0c882850506 0xc1446483270846) (w 0xaa409287370b4e 0x2540088337056a 0x7762d388f08097 0x4860ee83b50241)) (q (w 0xec11288b703bd 0xc141458325050a 0x95c090879d0b5a 0x4415a81e30096) (w 0x2244094404b812a 0x2f40c181218712 0x9d434e80f907c6 0x82c12386e30e96))))) (q (q (q (q (w 0xc9c19682ff0616 0x1cfc3a080510972 0x16f427f839308a2 0x1d2447785a10b76) (w 0x254025874d0e46 0xd5c14e82b50552 0x1f84215404b8022 0xbec46e40518c96)) (q (w 0xf401f8288812b 0xe4e24884be83bb 0x21ec05780271039 0x18d21dac25704de) (w 0xd1c138841d037e 0x1e8a25cc80b089e 0x11642de44cf8a0a 0x182e26684f48b47))) (q (q (w 0xe0c1bd83db0a2a 0x1c9412b81dd066e 0xad43b185a70552 0x187621181e31132) (w 0x1d5228dc4590a35 0x1d8c2d3851b0c3a 0x146e0f18899056a 0x1d6428a84470b7d)) (q (w 0x78c44c85a70a36 0x16ea28dc2b50ec6 0x1d8c2d3851b09de 0x78c0258899056a) (w 0x11641bf45bf8022 0x16fc2de8337088e 0x22642d3825703ba 0x4402587630e4a)))) (q (q (q (w 0x460f182a9056a 0x4fa025c22d03bd 0x774025437f8066 0x43c21b8289050e) (w 0x1f0c3eb842a8097 0x16fe1f8859b06ba 0x44359845d0b79 0x50400f82708c3b)) (q (w 0x168430e463581b6 0x19c433d84e68c3b 0x22a22b7c6670ade 0x1f5e195832d0602) (w 0x11cc14580f30b7d 0x2f436386a70602 0x214c17082df1106 0x13a23f0c6c110f6))) (q (q (w 0x160433b85eb0a92 0x3cc32c82870d1e 0x11cc2df87c3060a 0x17aa33bc59b06ba) (w 0x8ac142880b8b02 0x1f5c19388a9044a 0x66c18286c11123 0x130a33bc6770d4e)) (q (w 0x11c424986970346 0x103421283e107c6 0x191c32b86650712 0x19d433c86930cfe) (w 0x152444d489d87e2 0x1b1c182889d09d2 0x1f8435782650cee 0xd740d681e503d2)))))))) (q (q (q (q (q (q (q (w 0x1aec2cd85b50fa2 0x16f422886b9100a 0xa14112883483cb 0x16042e7832b064e) (w 0x15242f885eb0966 0x91c10341e98d82 0x1a5c0d1832b044a 0x18b412e81ef009e)) (q (w 0x3cc34982870506 0x7a427488c10cea 0x166c1ae86c1060a 0x1a5c0d188bc84cb) (w 0x1a4c323838907c6 0xa0c079842b0cc2 0x79e0e181e70d82 0x794079859310c1))) (q (q (w 0x7a40f382651182 0x13fc13b86c3060a 0x16d43e8835d0ff6 0x201435d83f10b36) (w 0x7962de84510d72 0x124c441822902f1 0x644434832b064e 0x3f433f86a90cca)) (q (w 0x13a4460867901e6 0x79e1f8859b0d82 0xc9c4418229101d 0x3f435481910656) (w 0x17520f4c6c101e6 0x1a9c23982658aaa 0x12cc19382c905be 0x1b0c44d85f10d8e)))) (q (q (q (w 0x19ec27385610ad2 0x199c34986710d16 0x15240f4842b0cc2 0x1f441ae84ff03ce) (w 0x1ae41f8859b0b6a 0x19020f3c1c508a2 0x7a62cd842b0ade 0x7a407e830b0d51)) (q (w 0xa4435781e705ee 0xfc40f286b1038a 0x1f4435d86b906ba 0x16d42de880508a2) (w 0x7962d087fb09fe 0x120c0f3c3e9098d 0x15a60a384608aab 0x19e22b7c7ef0ba9))) (q (q (w 0x11e4260462d8cfe 0x117441846418932 0x187400881e50ccf 0x79433386bc83cb) (w 0x13b414241e58022 0x1c230ec3050bd6 0x4ec1448033003a 0x14542e04675827e)) (q (w 0x4fc00e813a8cef 0x1aa606b82748cf3 0x4fc09d80cb0f59 0x89419547ad833e) (w 0x220c123832c8fc3 0x68c463830905fe 0x79629a81e48fdf 0xa1411882250e89))))) (q (q (q (q (w 0x95c3a2c3010b5a 0xa7c35886c11106 0x20d636282ab0d5e 0x102429c833d079d) (w 0x1a4c34586570baa 0x11cc1f884290cc2 0x21c05788390d72 0x12bc472811f0d76)) (q (w 0x1efc25184a5093e 0x15fc2e18493096a 0x17ac2f8832b0b2a 0x8c40ea82250d7a) (w 0xa2c14280f303ae 0x162c41a85ad0fde 0x220c36386a70602 0xb2417082df05ba))) (q (q (w 0x1ac412b86c10d6a 0x1b1415586af053e 0xc0443b88ba8a73 0x1abc14f86b104ae) (w 0x121c07546618556 0xc00485df08fe 0x20d617d82068d17 0x20e62d683050509)) (q (w 0x20e2430c2fb117d 0xa7c358889d84ae 0x1ac245bc2ab0d5e 0x1984360829f10c2) (w 0x22b2430c2ab0d5e 0x14e443048ad887a 0x7c13a48618d8a 0x2bc14548bb803a)))) (q (q (q (w 0x77c00788bd8b62 0x23062d6828a917f 0x9bc01388bf0076 0x198445b886110f6) (w 0x1abc35882570a72 0x1acc36282ab053e 0x79400881e30d6a 0x19860d083268a73)) (q (w 0x1e7414f88c10e91 0x68419582251106 0x22de3f0888290c3 0x218401d87c90eda) (w 0x231a3b6c6610342 0x16c403881df040a 0x4e4145845b003e 0x21860d081e30276))) (q (q (w 0x220c43685330bd5 0x684140832b044a 0xcc43048bf85ba 0x95c13888bf0272) (w 0x1d2445b48618342 0x21860d0829f10c2 0x1db4430879d116d 0x76a330c1a10cc2)) (q (w 0x9bc09c82570066 0x1924479838a8edb 0x163c3e186590d1e 0x144402783e308e6) (w 0x17743d186a50f4e 0x81c1968211048e 0x16042c2825904d2 0x1ff405e879d1106)))))) (q (q (q (q (q (w 0x1e3406b86db04c6 0x9a60d0813f0892 0x1e74196820b05fd 0x1e74441826904da) (w 0xcc09f87d10342 0x6840f1876d0f92 0x8b43ce88830ee6 0x9fc01d81da8edb)) (q (w 0x17d43a541db845a 0x2184469874e90c3 0xa7c18281a10e92 0x78c33081db0eda) (w 0xa7c44e87408cc3 0x22743a1476d8f0a 0xfc445bc78d053e 0x1db622484530eda))) (q (q (w 0x1d2244ec6611139 0x28a45fc79d053e 0x22c12583b70126 0x1f2429f8477096e) (w 0x17742ef80db026e 0x81c12c82c104de 0xb8419682270c46 0x1cf40d088610e9e)) (q (w 0x206e113881a896f 0x9bc13a8259065a 0x12dc16f80d71187 0x12de0d081e3053e) (w 0x2f406b88d70db5 0xd427c48c98b1e 0x82c134826c91e3 0xbfc18482dd065a)))) (q (q (q (w 0x82e0d0812f026e 0xbfc0a2c2dd0289 0x12dc3e8820b04d3 0x4e2105c8bf0342) (w 0x13f41bd8035007a 0x17ac2f8857d0946 0x23ce22d84490b52 0xc9c19588830456)) (q (w 0xcaa47ac7730342 0x124c0bc48f78342 0x19943e688690dd6 0x14441c4864b0cfe) (w 0x1e8c02783e306ae 0x90c11486a50082 0x23e6441832690d3 0x4dc3e488f710d2))) (q (q (w 0x1e143a688f5025e 0x114c0d087730fa2 0x198444e820b117e 0x23d60d088f890d3) (w 0x23e6338864d0711 0x23ce39e81a111e5 0x1d3c325881f11ad 0xc9c1ab82e10712)) (q (w 0x4dc3e486cf0082 0x23cc05e80d7025e 0x1a743a5804f07c6 0x23d4121822b0452) (w 0x1d042c6873d0342 0x116c39f851308a6 0x82c434829f0656 0x22fc330876d0342))))) (q (q (q (q (w 0xb843a7420b913a 0x1d2c2fa83270453 0x12de0d0829f096e 0x10240d684c910c9) (w 0x19ec32e81ef09ce 0x192c338867f0c66 0x13c1f183890c9a 0x11cc35285290f46)) (q (w 0x1e9c36d82430b1e 0x78c17082df1106 0xc9c19587930a16 0x3f418586ea8c67) (w 0x71431982f703d2 0x1d341ae850b0b3a 0x12dc3e887850f26 0x68444e88bf0416))) (q (q (w 0x19843b6845b08a6 0x82e3308449116e 0x28a25bc0df0839 0x22c01b824b07ce) (w 0x84409687c9076e 0x230c2418477044e 0x177c2ee832d064e 0xde0d082e1102a)) (q (w 0xb0401b87ad0495 0x36c1138623040e 0xb8419388c3065a 0x68439e874f006f) (w 0x1dcc01b87a68a17 0x6840f1850b053e 0x79445f81250416 0x22ec43e4037863a)))) (q (q (q (w 0x2104018850b84de 0x1b6a2cec2df01ae 0x15f42f5463388e6 0x9b2325c5a909fa) (w 0x16a427c464d8b0a 0xe543df84c48ce3 0x15dc41d43958686 0x17ba39fc39d09ba)) (q (w 0xe543df84d90afa 0x131a39fc73f0686 0x1cfc2a383e90792 0xbfc195822b0c96) (w 0x1cfe16e888304d6 0x6f4108864d09b1 0xcb446c82ff072a 0xe2a1cac73f064e))) (q (q (w 0x220c1f188d9067a 0x19242a684ff0f46 0x133434784fd09f2 0x13c3c986590b52) (w 0xe543bd85bf0f86 0x1dcc2e887ef0d4a 0x1b6c239858f017a 0xbfc2a6864a809f)) (q (w 0x1e321cac2dd1106 0x20fc01d803d009e 0x3cc06d87fd0f92 0x98c09f88410282) (w 0xe2a027c7730342 0x82c027464b87c6 0xc740f288bf024a 0x1cfe2c28270809f))))))) (q (q (q (q (q (q (w 0x131a25bc3f9096d 0x13742a383c9077e 0x1db600f80210e7e 0x2132303c6070001) (w 0x27c1d381570032 0x156c1b183650c6e 0x17542b4842f0a7a 0x1844312866d0cca)) (q (w 0x18c4343867f0d22 0x1e4c0e281ef0c5e 0x131c1e484d70a2e 0x1efc1dc83e90686) (w 0x17ac2f885c30926 0x1c143b887730f36 0x18da00cc17f0b3e 0x5fc0ab815900ee))) (q (q (w 0xe9c2e2856880ef 0x430186850ca2 0xd8c1b28077018e 0x18943368665085e) (w 0x18bc31886870cfe 0x1efc0e283b903de 0x16a42f787930926 0x1dc43b9879b0aea)) (q (w 0xfc4239859f0e0a 0x17ac2be8018818f 0x163c23983f1018e 0x13342d484f48033) (w 0x6427f85050f26 0xbfc110832b0456 0x1ac25c86a50f0a 0x6602187730342)))) (q (q (q (w 0x1e8c00c87ef00e1 0x2ac12d8271035a 0x20fc00786eb0f1a 0xb24441876d0f96) (w 0x167428581450db6 0x3cc09680310cc2 0x22fc0d0812503c6 0x7943a687730ba2)) (q (w 0x10ca00cc04f063a 0x84426e406b893e 0xcb4113824b037a 0x1e4c2668395064e) (w 0xe2c1c4833d06ba 0x1f0c32c868f0c92 0x14441f1806b0f1a 0xcc01a877b0f46))) (q (q (w 0x1b6c3d9858f08e6 0x32c3fe87c90d4a 0x4ec3d680bd01ae 0x68413181e30032) (w 0xc740f28773117e 0x494105804f0086 0x218200cc31d03ca 0x6601b8019053e)) (q (w 0xde18087e10509 0xc740f281251139 0xc0444140198032 0xcaa027c32d0656) (w 0x8e40d08071860a 0x20c43ce40c78032 0xcb416e832b05fe 0x4b600c82390342))))) (q (q (q (q (w 0xcb419582dd05fd 0x684096845d0f3a 0x8a2096c0190472 0x8e40d0832d10c2) (w 0x64063812d053e 0x31e18a88228033 0x1e8a096c8af1089 0x71600c87630bf2)) (q (w 0x42c42287c9115d 0x82e118828483df 0x16b42e383150bd6 0xa2c11682888453) (w 0x8a4103422d84ae 0x1e741c5c2eb05b2 0x1d8c14b874d04ae 0xe560e287a70032))) (q (q (w 0x1ffa1dcc22d040d 0x8a414585dd061e 0x9b409585ad0b8e 0x95c3ce839504de) (w 0x643b182970e9a 0x19d20e2c1c50f4e 0x1eb406587b30b5a 0x18d4422813b027e)) (q (w 0x95c3b981e3038a 0x643b182970e9a 0x95c3a981ee838b 0x714158829f0e76) (w 0x16c414541ef8032 0xe564468270861f 0xd742df81710849 0x12e62fa8760885f)))) (q (q (q (w 0x216c17585058eca 0x16b414580c704ae 0x127c3e2450b8ebe 0xa7c285873a8a7b) (w 0x7bc00c81c50562 0x140018122838b 0x71641881c483df 0x1cea285c0db115d)) (q (w 0x1d322adc763053e 0x156e2ad82b1052e 0x4b612b812f0259 0x89414145698ea6) (w 0x180e063828a8b3b 0x9b43fa812f042e 0x95c114885104de 0x15a42ad46118b5a))) (q (q (w 0x15a600c81c508ba 0x5c40ab82c910b5 0x198c312842502de 0xd742df868f0d0e) (w 0x235c3ad86590cb6 0x1f2436881d908e6 0x31c1ca80bd01ae 0x1fac14582890dca)) (q (w 0x16b430887650ad2 0x1d642c683f10b2e 0x1d7c3b187f30eae 0x9dc22484530ea6) (w 0x71422e855b04ae 0x1dcc096416f8032 0x1e9c3ce8610825b 0x22d4453456988ba)))))) (q (q (q (q (q (w 0x17b43df84a300fa 0x156a03ec5ad050a 0x5bc1588019025a 0x180a096c1c508ba) (w 0x95c1ca86038b5a 0x10ba308c45d0f3a 0x6043c981570b36 0x1f9414486eb03b2)) (q (w 0x1a1c33186250b5a 0x196c16684730d1e 0x1f2446486db0cb2 0x4b430880bd01ae) (w 0x1e341f885690b1e 0xac43b987d10f0a 0x11242ad825702de 0x640e2845d08a6))) (q (q (w 0x8f43614019824a 0x5be0d1812d8d2e 0x13e3608239009e 0xc920e2c3051181) (w 0x95c18287451106 0x1acc02786b0859b 0x6429c82b5053e 0x10be28d88e0809f)) (q (w 0x146e02788070ec5 0xa1421782d70eb5 0xe2e12b838a85af 0x12c4259823d10d5) (w 0x8c411785f10ec2 0x169c11c81e303be 0x13b443685ea845f 0xe54445822f03ae)))) (q (q (q (w 0x14e413181e311c6 0x116400c86b304ae 0x13c3b185a70b76 0x8bc27685f0885f) (w 0x3c08f801d094a 0xec0ed842f015e 0x1d4c00c853903c6 0x169c2dd851b088e)) (q (w 0x7ac16b804f0ec6 0x1acc12b853903da 0x146c22c85a70032 0x18820edc04f0ec6) (w 0x1e320f6c3010502 0x8c40f685f1093e 0x16b441c83251106 0x95c362879d060a))) (q (q (w 0x114445882cc83db 0x7b42d38807088e 0x6429c823903b6 0x23720edc257009e) (w 0x1b9a0f6c28b061a 0x1d940be822f912a 0x216c3af8851110a 0x114405e88970eae)) (q (w 0x20142de83950eb2 0x8b43f586030dca 0x1acc3af87630b4e 0x13c00c853903d6) (w 0x7140ed825704ee 0x226435941db83b6 0x1b1414e874c8503 0x64417e832a859b))))) (q (q (q (q (w 0x1b043f7812c85af 0x3e40be88e8825b 0x30c37386e30cb2 0xb743a786cf05ae) (w 0x10be3a482e105be 0x68c34e823d0e95 0x11443a0842f065a 0x23bc2d082390b7a)) (q (w 0xa04166812d053a 0x14e40f5804f03b6 0x3aa027c01903c6 0xa12096c0090006) (w 0x7ae08f81db8076 0x1b0c1c585f90d8d 0xabc14b86b10d82 0x7aa140c019009e))) (q (q (w 0x180c06381eb815e 0x108c36081bd04ae 0x95c137887b0b4e 0x1b1414b86b10502) (w 0x6402782b1055e 0x44408a800e885f 0x146c11681ec8a37 0xa04444887b085e)) (q (w 0x1b142d386c10d6a 0x6414b86b10562 0x1aea0f6c04f055e 0xabc36281ed100a) (w 0x6600c804f0562 0x201a027c58b1195 0x11fc20d41ed88ba 0x8ac2d6889a8503)))) (q (q (q (w 0xb5410383010656 0xac4412872505ca 0xa5e00c82ab0e66 0x1cd2217c22b10d9) (w 0x14e639c851b8bea 0xa5e1558019052e 0x15a617282d5040d 0x1c94308c305064d)) (q (w 0x6415582b1104a 0x32446b4297852e 0x80c17a46218b26 0x8ac44d462583fe) (w 0x8ac405462f8ad2 0x18c6182832b006e 0x1f42f683eb0f7d 0x81c436824b04ba))) (q (q (w 0xc9c195820d0c62 0x6843ce81e3060a 0x6439b82a30ec6 0x1dcc422810b020e) (w 0x23ac195407d852e 0x18c61828631064e 0x1676180859d0655 0x18d6106825d05e9)) (q (w 0x18d2314c3f10c51 0xcac14388a90ad2 0x1e742ce8305064e 0x1cdc15187630342) (w 0x16b403e82970032 0xa5e1ae842480fb 0x1c8a03ec1ed00f9 0x1d3214fc737053e))))))))) (q (q (q (q (q (q (q (q (w 0x199c14f82ab0522 0x1cda03ec01900fa 0x1b1214fc6af056a 0xa7c155c2ab0552) (w 0x1a6c11e8734853f 0xabc39280110346 0x1c4391423d8032 0x1c940088239053a)) (q (w 0x6403e86af055e 0x6403e86af047a 0x1acc0b781e48023 0xaa400c829f0546) (w 0x8e4038807d0022 0x1acc14886b103ca 0xaa400c829f0546 0x1e92008c01100fa))) (q (q (w 0x1f62fb80198bf6 0x5be12b81070fc9 0x176c0f2c57d09b9 0x81c18885ec847b) (w 0x14c42ee42a390da 0xc9c13788c30b02 0x15d42f8463585c2 0x205c2ef45ef8bde)) (q (w 0xe445a45f18c46 0xe0619b83808073 0xde22a9c5330aa5 0xcdc1be4379866e) (w 0xdee19b837a86fb 0xd52202c3390809 0x111421c4355866a 0x151e29885468873)))) (q (q (q (w 0x16ea31bc5a70515 0x175c17946518b4e 0x12de22184b685e7 0x71a216c0d70859) (w 0x14b426541c7834e 0x19662c788d68997 0x21e2311c2eb0c45 0x3ec44b465b8b62)) (q (w 0x18762d6861c8cc3 0x2304c22d0c11 0x185405640018c0a 0x2b630b80ac8c0b) (w 0xe9a111c6390445 0x19541d346158ca6 0x11863358460874f 0x15ca265c6730995))) (q (q (w 0x1a4c30245738d06 0x118634784608c0b 0x189a2b9c68f0ae5 0x191430946178c8a) (w 0x2b632280ac8c27 0x132a111c6450445 0x19bc00044cb8d0a 0x185633786148003)) (q (w 0x3a1d7c3af001d 0xcd400743398672 0x189e37b800e866b 0x3a19bc337001d) (w 0xeac007433b8676 0xece1d9800e8757 0x3a31cc70f001d 0x1d4c00746458ece))))) (q (q (q (q (w 0x19563ba800e8ca7 0x3a335c76f001d 0x1cf4007466d8ed2 0x19ce3b5800e8cdf) (w 0x3a33ac6b5001d 0x341db400f8e4e 0x1e00383b6801b 0x132a005c00b076d)) (q (w 0x196c14143b78356 0x18be18f862e8997 0x194a025c5b30095 0x207232dc10b0202) (w 0x1e74003800b001a 0x42c080881c8cff 0x1a162d884f88d07 0x128c005468783a2))) (q (q (w 0x89c126468f8936 0x1a460638562849b 0x212c2f682350635 0x125430a431b8b8e) (w 0x6dc1384615892e 0x181234bc2570d27 0x18e2302c2550286 0x10ba34ec10b0202)) (q (w 0x1ad62f7842f841a 0xc2c19583270bda 0xcaa373c5ab0956 0x15a431786f78612) (w 0x90c12388348c5f 0xcaa387c32d064e 0x15a412187278602 0x18bc193473d8e1e)))) (q (q (q (w 0x1d4e013826c8c5f 0x1d9e2d284410b79 0x81a3b4c5c70bd9 0x1da23b5c2470486) (w 0x129c33f476d8b56 0x12ac185876c8edf 0x1dd61b5839c8ee7 0x194a3d6c3c90bbd)) (q (w 0x1ece003800b001a 0x17ca08bc1170fed 0x46c0fe47bf8b56 0x1f2612b826e83fb) (w 0x1f223e5c3170ed1 0xb8443d47e185c2 0x1fde1fc841e8fd7 0x1eca015c02b0669))) (q (q (w 0x3419b47b38ebe 0x1c005866c8ffb 0x10d23c4c789001a 0x211a3ffc5b303fa) (w 0x15f4279481781a6 0xf6c2f9481f8bd2 0x20d62c082709047 0x9d20b0c16101d5)) (q (w 0xdbc3fe483b85be 0x2c335436f86ce 0xcda3fec799001a 0x841cd483f81a6) (w 0x34c20e48418746 0x1d4e3a9826e908b 0x212c426c2350aa5 0x1eb43fa476d8eda)))))) (q (q (q (q (q (w 0x218620083388f5b 0x29232cc0c30cb1 0xa1200dc0a70036 0x163431448658392) (w 0x54e05a815290d3 0x16f2435c0b70809 0x1312226c5a5089a 0x58c045487987ca)) (q (w 0x29c10780230796 0x188c12540238146 0x22e170832d044e 0x28e03280db0281) (w 0x58e39085f50e39 0x95c34882170fe9 0x83e38d838b10f6 0x95c107850b0d39))) (q (q (w 0xc142d6862e841f 0x1c340d0871b0797 0x1c240f6871f054e 0xf9c011420f841e) (w 0x22c00580550126 0x32c06d83270c72 0x11dc38d863505c2 0x199c38f40238906)) (q (w 0x8c384829500ab 0x17c2011c20f0e16 0xb84193832d044e 0x199c38f82950e12) (w 0x83c385871b0046 0x1c343d480548047 0x8e107802300ab 0x83c01181a100a9)))) (q (q (q (w 0x199c2fa871e8047 0x8e38e80230e42 0x23c202ac8070e15 0x17c0a0408b8066) (w 0x43c41584368127 0x10de02d8338841f 0x17c609d80310281 0x1842317c57709b5)) (q (w 0x1ec231ac2e7032a 0x145438b47a98f6e 0x82e11a820a900f 0x1ec2415c0e7115d) (w 0xd1c210487d8b36 0x169c0ed86369113 0xe2c2ef41db84ae 0xf742a9488b8b8e))) (q (q (w 0x1da411484ed111b 0x20e42d683051136 0x1534405883889db 0xec0ef480b83ae) (w 0xb9c24687d2912b 0x2bc01d8638891b 0x106244bc287050a 0x82c436489d87f2)) (q (w 0x229e06385ef0bda 0x216a458c0e1115d 0x196439048b585ba 0x1f6c39046598d96) (w 0x1d4c44b87c8916f 0x30c31448bb84ae 0x2bc20d871308e6 0x165438a811f0afe))))) (q (q (q (q (w 0x124c257849f0bd6 0x82c0ea87170322 0x202c01b88a701e6 0x1d140e285ad1072) (w 0x162c16f86cb05ba 0xc0412b82e10e42 0x8c35682a10e16 0x228a0eac71b1106)) (q (w 0x113c444458b889e 0x1edc41488c48b2b 0x222622888308e8b 0x1c2a451c1d50e3e) (w 0x4a407980fb038a 0x1a643888185009a 0x21c441887ef08b2 0x163c1f8840d0cbe))) (q (q (w 0x228c38984730186 0x75438f88050e2a 0xb7c17086cb0e42 0x75601186ad0e36) (w 0x12cc451c22b0bdd 0x22fe1848327064a 0xe1e2c0838710d9 0x19f43e185d30abd)) (q (w 0x4a430d861f0fce 0x3ec0c180bd07c6 0x1c2c36f81450e3a 0xc2c17f83210a92) (w 0x163c2f685e9060a 0x1a6401186ad009a 0x16ec27f871b0fde 0x22fc1c382390b42)))) (q (q (q (w 0x18620a2c1d51062 0x1c2c094859f0f52 0xc1405e80f90306 0x129419382690dbe) (w 0x1340ea84930966 0x1fbc34c80230d5a 0x30c11742398e36 0x66c38586cb01f6)) (q (w 0xc94196830502f6 0x22ea117c0230d5a 0x512190c3050b5a 0x1a64026822f0472) (w 0x1c7c418871b0fde 0x754190870b0542 0x17720a2c0230d5a 0x1c842e3876911a2))) (q (q (w 0x168438d81450472 0x1c5441884590e22 0x1c2c150871f100a 0x8c35681d50642) (w 0x5142288712828b 0x1c2c150871f1062 0x75401186ad0642 0x172c10b83b8828b)) (q (w 0x21ec2ef85e30aea 0x21ec17d881a83ab 0x8e63238388845f 0x1c2a190c47f0bc5) (w 0x5143848293060a 0x1521c3c0230d5a 0x1c24156871f0526 0x15601186ad028a))))))) (q (q (q (q (q (q (w 0xa1c1dcc5810bd9 0x10ac21280f30926 0x5922afc59b0f6e 0xb4c3b58699009a) (w 0x1b2c0cd83270656 0x157c32386570c42 0x13fc28a871706ba 0x1c541f8871d0b76)) (q (w 0x15422c84470e22 0x169c46d87130e36 0xab438f82930e16 0x8c35681450e12) (w 0x68c39e4055870e 0xd742af82388b97 0x1341f188070473 0x13fc1f885cb0d32))) (q (q (w 0x16ec38887150e3a 0x1c842de8459088e 0x236c389838700aa 0xa4c38f870b0b4e) (w 0x1c6c0a28709055a 0x226202ac0230d5a 0x1c34159871f11da 0x51601186ad00aa)) (q (w 0x10ac07c83170dbd 0x8e41c486470f6e 0xfc432884ff07c6 0x166c02688db0e26) (w 0x1c440a2871706ba 0x22642d385bd08b2 0xacc38f88050e2a 0x8c35680550e1a)))) (q (q (q (w 0x12b442541458e3a 0x138c39085491116 0x166c38d85610b1e 0x1c4c22c871106ba) (w 0x1c542d385bd11b6 0x226432884ff100a 0xacc38f82a50e12 0x8c35680550e1a)) (q (w 0x229c05e83948473 0x95c23884ad0b7e 0x157e174887e870f 0x23941128073014d) (w 0x128c25881df0072 0x180c0ed8285094a 0x6642af80c7114e 0x51434c82570e36))) (q (q (w 0x169c2de845909c2 0x1c24159871f100a 0x15444c870d054a 0x196201cc0230d5a) (w 0x1c6c1c380391116 0x18b411c86630fce 0x1c441ae842b0cca 0x1c4c1f885bd08b2)) (q (w 0x166c44c85a711b6 0xa9438488050e2a 0x15438682b30e3e 0x3aa01cc0230d5a) (w 0x2400182070abe 0x1b7c0ef830d0c12 0x3e431b822d0512 0x1c6c270803901e6))))) (q (q (q (q (w 0x236c402871504ae 0xa9438488990b4e 0x15438682b30e3e 0x194440380230d5a) (w 0x226438682b30e3e 0x8e01186ad00aa 0xe624e83e5097d 0xcb419382bf1035)) (q (w 0x1064014841a80ab 0x3ae0d084c080e7 0x9d4137825b0055 0x17bc11b8178828b) (w 0x8e622987d483b7 0x16a42a5836909e5 0xe1e0dc827486d3 0x17ba040c08102b5))) (q (q (w 0xd2c1ce415b8946 0x15602a82748ba7 0x17ba2f1c5af0fd9 0xb942ee4609894a) (w 0xbfc30dc5410b8e 0x19662e388148c3f 0x170233ec5410fe9 0xf6c42546998a46)) (q (w 0x106c1e1841c8dbf 0x1c5622e85c08e27 0x10d238dc47d0841 0x10ca39ec431007a) (w 0x1694455437586ea 0x1f0e0dc82708f53 0x63434047d58af6 0x17a442685ec8d03)))) (q (q (q (w 0x119a3f7c5a10fdb 0x36440c446788d2 0x201e170838681b3 0xdc426681d30ce1) (w 0x45e25081168ce3 0xdd2426c4a50985 0x8742a34375821a 0x22661fe88469117)) (q (w 0x20b2455c4cd09b5 0x1734237482d8932 0xf542f748bb8936 0x1cf419b48bf87a6) (w 0x10642bf85da9183 0x16e629185b89187 0x1cf2462c21b0a8d 0x10042f148c987fe))) (q (q (w 0x232e1be84308bc7 0x23460ca80d702cd 0x10d244ec3471139 0x171c10448d787fe) (w 0x23760e881f691b3 0x2262471c1a10795 0x16c09f48e5819a 0xa32475c10b11d3)) (q (w 0xee43f248ed8b66 0xc1414143b9862e 0x23c623f841891df 0xa22479c47f0f81) (w 0x100429e48f583a2 0xcc01a820e91f7 0x32c138420f8b66 0x1b409f48fd8372)))))) (q (q (q (q (q (w 0x702480c45b11ff 0x6e44294903842a 0x1d5c2fc8786920b 0x1d8c2fc87a6920f) (w 0x3432249098f46 0x19163c0800b000e 0x10cc21a837710c1 0x96413647818b5e)) (q (w 0x8fc3fc48618372 0x242e2d882848ff3 0x1b4242ec5b110b9 0x1334343490d85da) (w 0x1774269887a921f 0x134e32885c70716 0x19d2373c1910dcd 0x1b04003800b001a))) (q (q (w 0xff406980ba9223 0x11dc1ff882c9227 0xafe15f8150905b 0x24561f283e90015) (w 0x176c10d82b7040d 0x1c3fe49178bbe 0x16ac0d747fd8f32 0x5d615f81749233)) (q (w 0x10ca15fc0db0729 0x243a48dc10f0892 0xf7c2a9490f8a32 0xc14448491d846e) (w 0x148c37748918b5a 0x2f42388628923f 0x40428586269243 0x134a491c2570216)))) (q (q (q (w 0x148c2dd44d38e02 0x139a493c5a7124b 0x1bfc2cd835d0fc6 0x1bec37c83f10a2a) (w 0x236c27f84590dfa 0x69c32885bd100a 0x69e07985a70356 0x1bba273c30110c9)) (q (w 0x220c37a8927055e 0x69c2d3822d0e02 0x1c1c2fc87028b7b 0x25437a44d389a6) (w 0x69c116863709a6 0x16f413687010b4e 0x7b4355409584ae 0x39c3494095812a))) (q (q (w 0x7b62fb86f4834f 0x1c0a269c49f1235 0x18de38285bd8bea 0x6e43f54651812a) (w 0x1c1c12b84ec8d27 0x17ec38144ed8ca2 0x1bd437cc0950e0a 0x36c34b44ed89da)) (q (w 0x42c08086268d2f 0x73c02c83068dff 0x13b406580db0c4e 0x36c3134307920a) (w 0xadc13647038196 0x7b438347e384ae 0x9b4175888303db 0x1c040dc87e3040e))))) (q (q (q (q (w 0x1c1412b828b045a 0x740fb42eb812a 0x6c406341b7836e 0x6dc313803103ee) (w 0x2bc276870104fe 0x1bd4441875289db 0xec0e486270566 0xbac05784ed050a)) (q (w 0x25438282570e02 0x2082175c3070d56 0x16b417543078602 0x73c05a811e85d7) (w 0xbae175890489db 0x1bba305c1d70c15 0x25438282eb056a 0x16b411689230d56))) (q (q (w 0x220c42881ec85d7 0xbac04a87050e02 0x177410b860283db 0x103432b860d0b86) (w 0x7542c683f108e2 0x2f406f86ff0df6 0x1c1c137826d0ea6 0x6ac38081a90b7a)) (q (w 0x1c142cb81ed04ae 0x233c30141a9812a 0x1f4c10b881508fe 0x9bc38087f50b8e) (w 0x95c0f6875304da 0x7562de87068357 0x25438281a90356 0x1124107813e812b)))) (q (q (q (w 0x1f8408781a10e06 0x1bf432887070356 0x25637c86f5012a 0x6a62d5849f0ed1) (w 0xa6c37a81a111a5 0x1c1404a86f30e02 0x9c20f6c8310357 0x11740d5420f8b0e)) (q (w 0xa8437941ab83da 0x7b60d586ab012a 0xbae0f687fb0e09 0x1aac04a829d0de5) (w 0x1c14175891f0356 0x148c3fd409583da 0x7b60de88928357 0xbae1fc843f108d))) (q (q (w 0xd5222ec5a91135 0x20a427245bd878a 0x148c00886ee89cb 0x16a42f6460d8ff6) (w 0x1c1404a81d48c4f 0xff440b40958c1a 0x1946168886083ab 0x1be627a83db06f5)) (q (w 0x1a1a37dc347083d 0x66c26346878df2 0x18de33386368dfb 0x1bba37fc5230e29) (w 0x25437881ab0552 0x1c12377c6370d56 0x18dc35586ef055a 0x1bc231bc0950de2)))))))) (q (q (q (q (q (q (q (w 0xf2a377c095055a 0x1bd414a86f30e02 0x68404a86f1054e 0x25437882a70dea) (w 0x1bbc35586370e0e 0xb1622d82c4812b 0x25630680950e09 0x3ac1e9c3d3098d)) (q (w 0x16c4305460d8342 0x178e08185e28c17 0x222a1dbc333076d 0x111408b4637879a) (w 0x10fe21f889c822f 0x178a355c45511c9 0xb7c46845e38896 0x2fe05f86048ddf))) (q (q (w 0xe2302c5c70f59 0x16ac3b64039888a 0x1bce2cb88688de3 0x1d1237ac5b11015) (w 0x65444847018b36 0x1c162d688a68e07 0x93e12781ff04a1 0x16076800501e1)) (q (w 0x3b627b857709f5 0x23f2078c2b10045 0xc5437a425184b6 0x1c7c02e881c8563) (w 0xc004816089ef 0x13ee24386d082c3 0x196a37ac5ad0f95 0x166c3c9470781b6)))) (q (q (q (w 0xd7427147158b2e 0x171c2d6858889c7 0x1d3c0b786ec8e8b 0x7da0b7c7390d8e) (w 0x3ba3b6c059039e 0x10aa3d6c0090006 0x20fa3e5c59b06ba 0x36c04947e381ce)) (q (w 0x40c065813a8127 0x114c0d081408ff7 0x205e31b802c9017 0x16662cb85990e85) (w 0x16643a6859f0f19 0x13f429988e68b33 0xf4c260483f8b52 0x21a618588de87a7))) (q (q (w 0x10ca445c1d11071 0x10ca448c03b007e 0x6ba44ec031006a 0x10a20d7c5af06da) (w 0x1a214c0f9092a 0x176a453c3eb07ce 0x160c20f48cf8a82 0x1de04a807691a3)) (q (w 0x181a2ffc0950bfd 0x2540004607812a 0x1b14221878c8003 0x110422b86ba812b) (w 0x18ac0e34095812a 0x146427a40018002 0x183a0e3c4cd03a2 0xe9a029c0530bfe))))) (q (q (q (q (w 0x22a42ab44418c0e 0xf2423b891088af 0x17fe17083248aaf 0x84410386510495) (w 0xc9c36081a30bfe 0x1fd42ab855105c2 0x24422abc7db05c2 0x155c2f784630946)) (q (w 0xb843fa87db0792 0x10d22abc6c10c3e 0x10d620085b30226 0x17fe0fc801f03e9) (w 0x8a307c5810bb5 0x86c0b5461f853e 0x22743ef421d843a 0x282315c10d1122))) (q (q (w 0x28602f876b00f6 0x1b060ff820305e1 0xa0c34881c910bd 0x17ce06385f28fbf) (w 0x217e2fd85f50ec9 0x23d2448c33f0881 0x14dc2ee48e58b62 0x17d43cc45318a62)) (q (w 0x16c40e348e78f3a 0x23d601a837a838f 0x5021dbc3b71101 0xa1a440c13f015e) (w 0x14c247ec285112a 0x81610287a1119a 0x95c14588950509 0x1e8606e880a8a63)))) (q (q (q (w 0xd741c2489580ca 0x246e0088022870b 0x130a1bfc03b06fd 0xfe4039491f8902) (w 0x17ec3cc492388fe 0x15ec136475f8ebe 0x24a60d5891a8f33 0x63408486790f01)) (q (w 0x14dc2d686008213 0x9c0e045338a66 0x180605e89048a6f 0x13a2450c0e31141) (w 0x1d7c3ce44e98386 0x24a4473475f9252 0x1e72102c75f040a 0x14cc3a48929052a))) (q (q (w 0x81610287330ebe 0x23fa010c02106a9 0x129437a45338896 0x1cce2d4884a8deb) (w 0x1f43a586f50dd1 0xb8448647498bf6 0x1b3c0e286d08ebf 0x1cec37a86e48f3b)) (q (w 0x196632c86ce91cf 0xcb2486c49711cd 0x1f6c3a7492b85c2 0x24be15a8022925b) (w 0x1ce23f2c7e50dc1 0x24c639186e10dea 0x180a499c5fb0e69 0x8143b2873b0fba)))))) (q (q (q (q (q (w 0x24de1028602926b 0x1a063f986810dc9 0x24e61a083590881 0x1b1a49dc5fb0f2d) (w 0xa1a2abc6af0aae 0x76427c493d860a 0xbec1808206927f 0x20ba4a0c205050e)) (q (w 0x17dc3a7894384ae 0x251e0d0892a928b 0x24f24a4c07d0ec9 0xd741db493d8b5a) (w 0x684263435986b2 0x252e1188282876f 0x1cea4a6c205018d 0x9ba4a1c7251286))) (q (q (w 0x1aca4a7c2570716 0x15a43e946818d02 0x13724a8c2050d8e 0x1e7436645d98bb2) (w 0x16b406387688f3b 0x171c2ed874b0a82 0xd7c49c40c7840a 0x634364433f867e)) (q (w 0x1d2c38186d886bf 0x1b2610286c30ec2 0x1374012c0251205 0x16b418287689207) (w 0x1e7c47187469273 0x1afe10286bf0eba 0x1b1c3a787030db9 0x17b23a3c2050eca)))) (q (q (q (w 0x1b22471c5ad060a 0x42c32a46c98bea 0xe54301810112a7 0x1b1c3a78257115e) (w 0x253a301c2050e72 0x25563a5894f840a 0x255e39189390e49 0x8140d08269064d)) (q (w 0x256e2a081c092b3 0x16a4425854b0ff9 0xbfe10282fe92bb 0xbf2103c205040d) (w 0x81426542fd840a 0x21ce10288728997 0x213a16dc20505b5 0x814441484f840a))) (q (q (w 0x22a610288a89107 0x1f5a469c20511a5 0x81440d47d7840a 0xb5e10282d69037) (w 0x21422b4c2050ad1 0x8141514851840a 0xe2e102838a8547 0x1a42463c205118d)) (q (w 0x8140034691840a 0x1c3e102870e800f 0x1daa46ac20511a9 0x814005476b840a) (w 0x36102800c8017 0x9a2347c2050d1d 0x8141e54269840a 0xdbe102836e8797))))) (q (q (q (q (w 0x152382c2050e09 0x8142e54055840a 0x8be102822e8b97 0x245a381c2050e05) (w 0x8143fc4917840a 0x245610289148ff3 0x115a453c205114d 0x8142f94457840a)) (q (w 0x28610280a08be7 0x1f7a0e6c2050399 0x8ac4414205840a 0x1f7e0d089590656) (w 0x5e24acc2df064d 0x23f24afc5ef123a 0x95c2d68305006e 0x9a43ef85ee806f))) (q (q (w 0x10c1c487f28fbf 0x1b0a1c4c1390276 0x255c39c48fd8bea 0x1c006866e92c3) (w 0x16b44a685ec92c7 0x259e2e387dd12cb 0x25a635786c70d62 0x19ca4b5c00d0ca9)) (q (w 0x2574003800d0016 0x1ab2339c4770906 0x2562356c011125e 0x1b74497c1890616) (w 0x21ea376c7650dda 0x95c38281b105ba 0x2b60a180ac92b3 0x1fe24b6c9590e95)))) (q (q (q (w 0x238c195896f8b9e 0x1c9415686b292e3 0x25d616e82fe92e7 0xc9a4bbc32b065a) (w 0x8fc122888305fe 0xc144b8497792ee 0x1cd414a874b12e3 0x1cec0e7894292f3)) (q (w 0x25b24a1c73b0216 0x1d3a4b6c6c30542 0x17d436382a112b2 0x724441496d92da) (w 0x1ab4249896c92f7 0x25f647e86c692db 0xc9c196824505fd 0x25f4156853892ff))) (q (q (w 0x440b1496d92da 0x26060d0897682c7 0x1ce441285f512f1 0x6844bc49839302) (w 0x25c24bcc4931302 0x25e42fa874f0342 0x58c2498983052a 0xee20b1c50512da)) (q (w 0x1ac2083c5ad020e 0x25b62ab83b9852a 0x6e417f87990ed1 0xa844b082e10c36) (w 0x171c471896d055a 0x1ab40b185d10926 0x1c006863892db 0xbfc3fc832a92e3))))))) (q (q (q (q (q (w 0x25fc17282d512f3 0x2612412c825130b 0xbfc19249878342 0xb84328861b0ff2) (w 0x262e4c3891a9313 0x1fe24b6c96d02c6 0x1fe2495c92b0ca2 0x2636196832705f6)) (q (w 0xb542b487f90e4d 0x6c43824727931a 0x1cec12b838b10f6 0x124c35989730542) (w 0x58c4b680110e1a 0x15ec12c831a8e0b 0x1da23e1c7c312e7 0x21443e183190faa))) (q (q (w 0x124c4a787c3870e 0x1f5605e80110e1a 0xbbc4b282950e75 0x32436884fb0fa6) (w 0x171c24987d50e4a 0x20064b988008fab 0x194c4a18277031a 0x98c1c380db0196)) (q (w 0x5e24c7c0110e1a 0x266082809902ea 0x250c13b898f1002 0x32c06d87b30ca6) (w 0x177c1c384770906 0x205413180110e1a 0x125c03b41758b8e 0x56434f86e500f2)))) (q (q (q (w 0x1d440bd819f031a 0x54423b868080ef 0x5dc07980ff0b7e 0x16a411b875b02f2) (w 0x5b418c87690bde 0x11dc0054237824a 0x1314260865307ca 0x1b42aa80a31102)) (q (w 0x1d6c1ae87550fe6 0xc6c07e85a90856 0x88403b82370dca 0xb641c588510e76) (w 0x205436881750592 0x4438684930b2e 0x1edc32f86170b8e 0x1c143ea840d0cae))) (q (q (w 0xfc42c6816312da 0x4f413f81f282eb 0x8863aa87f300da 0x16b42f6867d1299) (w 0xa5439d84930b8e 0xbc11d8222846f 0xe9c34a86070bfa 0x1d403c842b0c2a)) (q (w 0x1a7c04781710286 0x67c03b815702b2 0x125430b875102f6 0x3cc1f18388805f) (w 0x2942df835d0d3e 0x152c1ef87610eb6 0x11dc24187b307aa 0x4438682210bb6))))) (q (q (q (q (w 0x171c2f6865d111e 0xa5439d85ad1096 0x1de2c683f1081a 0x4dc1ae84e903e5) (w 0x152c262875b0fe6 0x11dc24187b307aa 0x1b4401780770bb6 0x83410d82190426)) (q (w 0x253411b82c905de 0x212c2f6854905ee 0x239c486873b0b5a 0x20a40ba8725052a) (w 0x103432f86570f6e 0x165c2c683f10faa 0x4438685d10926 0x25b40b187050b8e))) (q (q (w 0xa140b984ec805f 0x814103825d058e 0x146445540778b5a 0x1c005896a8287) (w 0x5d603e802e82c7 0xba110c53f1221 0xacc0174223907a 0xbb41c342238446)) (q (w 0x8ee18c8768846f 0x1d2a177c1cb03ed 0xc444af43898bf6 0xc4615182070b52) (w 0xe220edc31903b5 0x204a18cc02f0536 0x16408581dd123a 0x10144ae87450676)))) (q (w 0x212c4b384770906 0x16b44a780cb0bf6 0x1a5c12b8423080e 0x88c18c833b9236) (w 0x5d60ba802f0926 0x88e36180c50e69 0x21d435380c90d5d 0x633)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,252559716987521837668862312452),(2,954862087519273109),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,810728206269186100),(8,41),(12,138546787590209),(13,7674638256168252850309),(16,954875284611965065),(17,1376296),(18,98967322140813),(21,108312969494662),(23,299613529878632474078278754368),(27,8486371569251938271392),(28,120960709157065),(37,569517707998579924663146971289),(39,102763306898245296610058260),(40,12138489073091173990422),(41,178283314408939000453610389508),(42,7121289988698373578900),(53,118761685827734),(56,106115154444448),(57,990910679573217413),(59,41542715774407843679973139260615434392),(62,16912425025),(64,4462669916623847844076646281920645),(69,9076843046387410083975),(73,7969808679346279424133),(74,977398225181523992),(76,4503234736435614099234905578946695),(80,477901076598062975933941399685),(81,7969898762884168753285),(86,1072080858845255452864521863187),(88,837758051981418645),(93,7748447747163028619411),(95,124824616379946375282081811),(99,1139532766280286262),(108,9335025395928627650713),(117,999920078052401305),(118,1071984270166769830),(120,11275280449),(131,122058072907929),(132,8523395679932774604953),(139,118210990170247),(144,2109568691251538281200733216997384),(147,12654610563498200170504),(150,954848893111279751),(161,127006747730084),(162,887312492832915590),(169,981886983952621719),(173,15973605566),(176,8154415732221512163463),(177,1135026966690889852),(178,99136086640974748803276808),(183,9297717489193711812632),(186,448170868138529172266666352725),(211,959366238378991749),(212,16980304062),(213,2039977),(215,1040451924943102153),(219,8560104494653659848837),(226,106115154485398),(227,130857387352233),(230,1040433780048076967),(234,972894630990749843),(237,999895335282401430),(238,1107994922022486151),(242,138004548583588),(243,990910679036272800),(244,2109625640725028670359478737354774),(245,4990002658265853808802149428289685),(246,1139538264241643693),(247,963870386419851397),(254,9150553435095270719608),(258,855784546058444950),(259,12483674284),(260,137453383458999),(261,1108016912255041711),(263,116010624778388),(270,8744747577974843482260),(272,9335119974269313024024),(273,810731503327289365),(276,139100503294127),(278,1107986125795221654),(279,7121303503347090104497),(283,1139510222869733524),(284,990909030104211609),(285,1139545960554553503),(286,1139540462862368932),(294,864796143695265936),(295,105564995911824),(296,99517144965267),(306,940872213290279999756806357052),(308,869299743590973588),(320,1139529467276443796),(321,104465886920854),(325,1107989974220185750),(331,103367511472574634396368969),(335,136351522684969),(337,1108007565802176671),(341,136349642825769),(344,127006546518191),(351,815249400700018821),(353,1108009767241474203),(354,905316444572688532),(358,1116992773347541033),(363,106114684649631),(365,139100905914525),(373,118211795820692),(375,8560077473055761301639),(377,1130533811484336284),(382,106115691282591),(383,12953575596),(387,869295345141883030),(391,1040435979809628310),(392,8191138089630942093462),(396,810733705034899477),(397,76473634888614243275817118),(400,139104060350652),(410,108311694327940),(411,109411205955716),(412,116008275722372),(413,5131999330416349983941946667343937),(415,2150158273491421285300415744196626),(426,954875284611965060),(428,262473212563341868572330221634),(431,725165312181518364),(436,1044962122311262409),(439,8043748802220925706372),(442,8191327264457945718919),(444,1035945575865450695),(445,963883583378350214),(446,1035941177416278150),(447,972869339471618183),(448,1035945575865442438),(450,99135754595085519656919108),(451,103366241099924),(452,100063678832694),(453,139100905988277),(457,623988883226573580687424192668),(458,99517749108884),(467,15053020595190753755202),(469,112709740839044),(471,113809252466820),(473,120406322233476),(474,74960337616136971368841336),(475,990910679237533849),(476,819738703185747992),(485,139101174423712),(489,120960776265888),(514,981902380739747986),(517,1531274456545656852),(520,19275672131039408277628379748389519372),(521,106114684543129),(531,1540282755446259734),(532,103367511418527590241263641),(534,869294245831483545),(535,138004749852849),(537,999917878962077846),(538,999917878961954963),(539,7785431306752970793092),(540,118211393167510),(543,120960709206217),(544,262470492037476332790507159556),(550,16711868569),(555,106114684666013),(558,139104194715838),(560,126035018123768025208995866),(563,120411020066971),(582,139102516682909),(603,968391031027835033),(604,105561505865792),(613,1040435979809554582),(615,1116958685332824105),(617,118210789040281),(625,886400735498763035597200875593),(626,124825944802264998271008806),(627,9076667379610442653865),(635,74960817064825511073480744),(637,1139532214645030940),(642,138551350992960),(645,99517748945029),(653,98964436099124),(659,136903694819497),(664,74357424264358147300638888),(665,7933005268139679883414),(666,2040039),(667,810742502202318997),(668,138550545686580),(670,118761685926038),(675,138554371571884),(681,131407076245678),(683,869278299288141848),(685,136352328237097),(687,100617462063261),(689,104465887019158),(691,1540282755446104086),(692,139101174472878),(695,103065538357668497993728060),(697,126035018231867610875183154),(709,120960574963913),(714,120960574890132),(716,136353804632183),(718,869295345141809302),(721,16712122569),(732,136905708208297),(734,1067469673342738564),(735,287233222348656069942127542292),(741,139101174423697),(745,7969930299079226622085),(748,9335070436322008604836),(753,1040449724912705683),(759,15973728446),(760,972865490711117959),(761,9224480053219892322476),(767,1044931881915957381),(768,100617462030357),(769,9297825614067810074648),(770,16980222140),(771,1842008532686258180),(772,15973466271),(773,1071984270166646959),(774,990910679170424985),(775,139104060407987),(776,106115490046112),(777,3547409),(779,3547421),(781,16980123821),(782,9224421502574499651762),(783,136351522816152),(784,12544348966810663952413),(785,139100369068205),(786,1135011022027219100),(787,137454457438398),(788,292188911588520833979833827348),(789,67103352950436192794558599),(790,3481959),(791,135805256892580),(792,9076667379609771442320),(793,9150287690829337960533),(794,1139516820879024281),(795,16913375373),(796,756685010740740136),(797,19275672069133640936976286897315938316),(798,3547445),(800,986407080079655069),(801,3547447),(802,981901280825409620),(805,99136086640974748669059080),(806,124807187701924),(808,106115422920873),(809,864771401797632064),(810,1134987379439861884),(812,1139510773430009884),(813,7084373967159050666048),(816,7084351412871190749207),(819,2039961),(821,80273342496880),(822,963850593599782998),(823,819735405523927094),(824,1044962120633229447),(825,9335052421924169580646),(826,684627416702812184),(827,16711999704),(828,972865490711134341),(831,1117012568181407864),(833,9150409303414520447096),(834,8560329705973257527462),(835,40878466961410820634091620507504132230),(836,1044959372659425413),(837,9335178504568170520711),(838,3416445),(839,14966947975),(840,100617260728470),(841,1139516820879220905),(844,16711876777),(846,6752265019837868179496),(852,846776246755106969),(853,117111478493331),(854,11275534457),(858,1130525565012910257),(863,558505181961437208),(864,864795044384989340),(868,4612230989170295930904),(879,1139545960554815687),(883,14429986975),(886,9297974232856184209436),(887,8117436686676624883865),(888,1139537164461859022),(889,36573474445607390108893204),(890,16980041887),(891,106114684674208),(892,4990047236500344315685013342699654),(893,990909030104375444),(894,990910679237533853),(895,16711491737),(896,124825649627337670324174870),(897,106115154288793),(899,58035191665068833410031680),(903,869298094457749649),(905,972894631594926228),(906,136354877857879),(909,972894631259308180),(915,1139516820879122592),(921,139104194715870),(926,9076798002144061571207),(927,124806717800596),(930,1139534964633034930),(931,9297717494691404152856),(932,66524815999006),(937,103366241173637),(943,1139514621720789020),(947,16711868629),(948,139104731513022),(949,106115355779217),(950,8560113501852780404871),(951,9150589481488167305336),(953,139102650900639),(954,65289669037080275546341511),(960,8523395679932774531204),(964,981902380337037398),(972,135802303979684),(974,5756059726129482072092),(976,959372833770766469),(980,136904768675993),(981,1035927977974374454),(982,954862087519248519),(983,846776247090651269),(984,12618104422856248696854),(985,981897982156210240),(986,972895731106570438),(987,3383639),(988,2810185),(989,2352987320683521356116354364768264),(990,15973728467),(991,1126030763626258622),(992,16980476124),(993,76472749309785218502434964),(994,999917878962176150),(995,972895731106177177),(996,103366375415956),(997,12618036865013211799574),(998,12617964806318856790047),(999,972864940955320456),(1000,119305065267224),(1001,16980345020),(1003,869295345208918173),(1004,1116981226327506974),(1005,139102986444981),(1006,139102986346669),(1007,8191223662971664408724),(1008,1139516820879220884),(1009,959376134184804486),(1010,6752319076777224208414),(1011,3416405),(1012,1049444271125954600),(1013,1139516820879220900),(1014,1126035162209697998),(1015,1126036811477139662),(1016,2793757),(1017,977386682523910208),(1018,16980476092),(1019,990910129817288852),(1020,106115355779241),(1021,7969961813278951940243),(1022,119860593524848),(1023,614085362838499057492575682680),(1025,689132664120836148),(1026,2040023),(1027,1139516820744904852),(1028,117110606307475),(1029,959372833770864776),(1030,1139548159443738805),(1031,106113543618702),(1032,1107989974219931795),(1035,76171071275208273185276037),(1036,9335025395928627650708),(1037,105015844151461),(1038,1116972980930379896),(1039,9076870068535266361542),(1040,855784546259771542),(1041,9224480044422792798398),(1042,76471679344578599114506292),(1043,963858841211682880),(1044,3383655),(1045,117110136520837),(1046,139102919516314),(1047,100617260679318),(1048,2040024),(1049,16980287676),(1050,138000857333908),(1051,574462213420027480337833656456),(1052,106115154460838),(1053,869294244891959444),(1054,83571004416024),(1055,8523413684433733386406),(1056,8560262142083443769477),(1057,968374537145335958),(1058,7969952822025031950483),(1059,972894631594893460),(1060,1044959372659728548),(1061,139104731644126),(1062,120960239009951),(1063,1135034664614461636),(1064,139100905971886),(1065,100617461989524),(1066,12581147876616525348872),(1067,1139538264241840324),(1068,1139538264241840292),(1069,103366241173677),(1070,9224412492627606724791),(1071,138551350993009),(1072,103366643851433),(1073,9335160511064878760114),(1074,9076653868811560542377),(1075,16712007911),(1076,137455463833759),(1077,981902380739747991),(1078,16845750444),(1079,3514697),(1080,3547417),(1081,106114684543133),(1082,810733700538114069),(1083,106115489980583),(1084,999917878425231520),(1085,103366375415972),(1086,12618036868861838139414),(1087,103366375415981),(1088,972865490711109768),(1089,106115557138606),(1090,7084401004151520624668),(1091,1044959372122628260),(1092,2040021),(1093,1040437629077045417),(1094,131407076384942),(1095,3481929),(1096,17614096571487847391846150224063021060),(1097,1139538264241578148),(1098,959377234501771397),(1099,609123930057148854216512536616),(1100,972894630990479507),(1101,139104731644094),(1102,999917878961578119),(1103,7674638256168252850185),(1104,990910679572783237),(1105,122058542817455),(1106,8523260544995784310824),(1107,119860794368133),(1108,106115557081245),(1110,1108007568553975958),(1111,99517748904069),(1112,99517748977797),(1113,972895731307806868),(1114,106115020243117),(1115,8117436686677362835496),(1116,2040009),(1117,120960977617050),(1118,8523251546600475107475),(1119,14027448510),(1120,609133602681357536394053042308),(1121,9335115471769868869828),(1122,138554371571901),(1123,869299193835159697),(1124,9076798003793396162695),(1125,4990042282019735149658621567631494),(1126,869298644079460476),(1127,139104999932077),(1128,1022438075987951764),(1129,139101174407328),(1130,106115489857681),(1131,9076798003793396162710),(1132,139102650900663),(1133,16712122581),(1134,8560329682331811217544),(1135,137455463809183),(1136,136904701427878),(1137,137453853221047),(1138,1040432131183288470),(1139,1139516263136411678),(1140,7969898751338826875015),(1141,7969898763983680381063),(1142,7932955736241568268438),(1143,106115154362518),(1144,1139529467276443844),(1145,16980476117),(1146,963883583378350217),(1147,106115624206489),(1148,15827774833589406449672),(1149,118761685434515),(1150,83571273310232),(1151,7969898756287098986646),(1152,905316444572688534),(1153,8707881124070914588813),(1154,100617462030484),(1155,1135023667215736916),(1156,138555109671032),(1157,1040435979809603750),(1159,127006882062505),(1160,981897982155882520),(1161,959366236768223379),(1162,119860794826887),(1163,1139548159443722414),(1164,120411020517574),(1165,168),(1166,16040902799),(1167,999916229224562845),(1168,547214534204872797077285543958),(1169,1139529467410686085),(1170,16712122537),(1171,16711606441),(1172,249),(1173,1139516820744904864),(1174,8117436687227991064630),(1175,106115020087453),(1176,810716106271916062),(1177,98964167204916),(1178,66498004443762913324826678),(1179,100617462055062),(1180,139103120662711),(1181,8121049153),(1182,106115154460822),(1183,74357498236005667501957255),(1184,9076667379610442629270),(1186,76169005104756330500464694),(1187,1139516820744962201),(1188,138551351017593),(1189,1076464776828543126),(1190,12819292332),(1191,139100503318676),(1192,8117436682827998396440),(1193,76169078833186381616939132),(1194,1139510221460078646),(1195,9335052399374651277364),(1196,999905232430735529),(1197,9335119953376042066052),(1200,8191165084833983938612),(1201,8043708269823003770934),(1202,137453853139116),(1203,1139532766280868021),(1204,67103500240619668104445976),(1207,138001662746793),(1208,8043708269822064246824),(1209,76472749309785218502516894),(1210,106115691421877),(1211,106115020169376),(1212,869296994207998112),(1213,7121294493398921978023),(1214,138548666638360),(1215,106115489931424),(1216,106115020169369),(1217,623988882304024675378027561012),(1218,139101174309024),(1219,139101174309017),(1220,139101174407337),(1221,16980123801),(1222,869298094457823392)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612079,get4 s2612079 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612079 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7a188c1db0621 0x17ec38e435f832e 0x13b6153873489d3 0x13b216dc2db0fa5) (w 0xbe01781750bf6 0x1f6c3af83870e19 0xacc14d86b082eb 0x1b4406b817489db)) (q (w 0x6e443d41758fb6 0x1b8c497873a8aab 0x18560cd89768bfb 0x19f635684ed0e76) (w 0x19f633e82a111f9 0x19f436782a10d4d 0x1a0615086c68cfb 0x19f633e86958e9e))) (q (q (w 0xbc33e84730d29 0x1a5e3a488e68cfb 0x19f43ed84ed0e75 0x1aca276c02f08e2) (w 0x1c16150869f907a 0x11c433e87db09da 0x17dc2fe44ed805e 0x49432c86cf02de)) (q (w 0x24b434b416f89da 0x11c40b784730e9e 0x5d4376416f805e 0x1f7c38641758536) (w 0x1bbc16f80548bfb 0x11c425c805581ae 0x1b4234bc35f0cfb 0x4434b86cb12ee)))) (q (q (q (w 0x440ba85f706be 0x5bc276802f08e2 0x1b942fd86e882eb 0x1c321afc1a1031a) (w 0x260c3b24697916e 0x1ba43ed87c28dd3 0x1d92374c0110d2e 0x4140ed46ed92ee)) (q (w 0x177c372865310a2 0x36c37685c70fb6 0x4434b86e90196 0x5d4239835f0536) (w 0xbc238849302de 0x17dc2fe416f89da 0x4436580d7032e 0x1b420bac4730926))) (q (q (w 0x6840cb835f8bee 0x6e40a145fd88e6 0x17f42fb867c8dd3 0xd7a33ec02f09da) (w 0x5d42fe867d12ee 0x5d6276802f08e6 0x2c2fec227117d 0x22ec0e583bf03e6)) (q (w 0x2c433784bf0cfb 0x36c099813504d6 0x1f0c38546ed8196 0x19f2377c4930022) (w 0x19bc0a684c300b2 0x32c06d826b0dda 0x214418d85790dde 0x1f4c0aa85db05b2))))) (q (q (q (q (w 0x1d3c49685c70cb2 0x11c424980110e16 0x5bc0b684ed005e 0x13a434b465982ea) (w 0x13a601784710022 0x17f63d985fd03e5 0x12fc45d81cb077e 0x4cc09a80b10ca6)) (q (w 0x1f0c06580db04d6 0xb64428831b0af2 0x1d942e387d30bb6 0x11c4249829b0342) (w 0x4d6274816d005e 0x35c02a82370ec9 0x1b743ed86d080ab 0x156238829b00aa))) (q (q (w 0x194c45d81cb0bf9 0x9ac09b8579029a 0x1f0c18d80cb01b6 0x13041df82d910a2) (w 0x171c2ed87d30986 0x55414d89770eca 0x1964274813500aa 0x13b40b7816d02ea)) (q (w 0x15601784710926 0x157c49b88b10d39 0x95c00886ad0d96 0x22144a68864826b) (w 0x4de2d6825705d2 0x73c142855f1299 0x1f240b7c0cf0ca6 0x16b412b81370f5e)))) (q (q (q (w 0xbc239813502eb 0x8de2fb819b00aa 0x2d414281cf0ca5 0x9d410a8937129a) (w 0x16b412b816b02ce 0x1ebc0b781678f5e 0x8dc12b85ad026e 0x15409a895906be)) (q (w 0x124c017847108e6 0x4dc0b341358bee 0x59e0e7882e826f 0x259c390416f8216) (w 0xacc3b242158022 0xe2c3e9423792b2 0x25a44b3823685d3 0x4f211bc21504ee))) (q (q (w 0x180a1afc06d08b6 0x1952261c12504ee 0x130c06580db02de 0x4d410a823712ce) (w 0x11c4249805504ae 0xa843574055805e 0xb8c4bc413580aa 0x1c920b7c97f05a6)) (q (w 0x44384816f0bee 0x4d423986cd032e 0x1c9210ac055005e 0x443848933104a) (w 0x15409a82150e72 0x85602a851a826b 0x171c2f6831505b5 0xc5448b42378b5a)))))) (q (q (q (q (q (w 0xb6e2e382d38bda 0x1c8c2d682150e72 0x11c42498055026a 0x17ec0634055805e) (w 0x4d60b784b8818f 0x1acc10ac19b02dd 0xab402a42e38d4e 0x130c15382e28987)) (q (w 0x1b8a261c0550d5a 0x24e435944e98322 0x31c276c6b10d8e 0x130c23982ad0d8e) (w 0x15401784710926 0x1b3c0b7873a818f 0x1c0c38644c38e16 0x65c261451b8d96))) (q (q (w 0x65c368455f8d9e 0x23fc3aa45fd8342 0x4d428d46598fe6 0x4d62fe80110abe) (w 0x1894337c24510d9 0xc144c688e30656 0x174409a86d10cfb 0x146c249805504c6)) (q (w 0x31c2fe80110abe 0x24e411b86d0826b 0x442af81350e8e 0x49401784710926) (w 0x4d602a82a7018e 0x1cec2e385ad05a5 0x11cc23884930eca 0x31c0d0802f026a)))) (q (q (q (w 0x1d3a063c055054e 0x1c32169c73b130a 0x146e390870b1272 0xb6c33ec67d0ec9) (w 0x4428d82d30b5a 0x55413184710926 0xbc09a847300aa 0xa5402a82a7018e)) (q (w 0xc34103402f80aa 0x155c35940558626 0x4d60e28660818f 0x1da16dc88b0aa5) (w 0xc14192823f048a 0x1cec4a7872480ef 0xf6c2f4430d8eca 0x812189c38107b2))) (q (q (w 0x18d43654205929a 0x18d6385870d0e42 0x1060e580970081 0x55439d819b0985) (w 0x88c30a87608987 0x198610a87248447 0x88c36c80c30d85 0x88e01786f30d5a)) (q (w 0x85418c88070db9 0x17d4063830d0186 0xbc37980bd0446 0x95c09a42238d5a) (w 0xb8c330813581e6 0x13a234bc1550986 0x1cec391897701f2 0x4d435944e98d62))))) (q (q (q (q (w 0x237a09ac0f3038a 0xc143f286e10b02 0x4d4357872501f2 0x88c07984e90b5a) (w 0x25bc19242238d5a 0xc1416f898d00ee 0x130c0aa842302ea 0x1ab433080110d5a)) (q (w 0x1c8c239892c82eb 0x130e238873b0d9e 0x220c03b866f0649 0xc1441c81c912ee) (w 0xba43b2466184ae 0x11c433086d108e6 0xe7401e831285d3 0xb9439482b1040a))) (q (q (w 0x12cc021804d0ad2 0x4a403b869b096a 0x5f42e385cb130a 0x24c44b08739067a) (w 0xc64366804f081e 0x16b417486af0e4a 0x21c43f381750986 0x108c3d886690cc6)) (q (w 0x1ab42cb858d07e2 0x1abc07c8930809f 0x13a43ce813508e6 0x88c02780f30d2e) (w 0x13e356802f0022 0x13c15088fd018d 0x1cec4c08722809f 0x4d430086f2826b)))) (q (q (q (w 0x36c32941759236 0x7140e789050196 0x95c0ba80f3105e 0x14e20bac91b026a) (w 0x246c111c725104a 0x65c06b813685d3 0x1c1c49a413782aa 0x4dc3688473061a)) (q (w 0x5d423881351302 0x1eca09ac91b05d2 0x126c26e81378a7e 0x6e43e1873f0946) (w 0xcf44c084b90eca 0x198c05e87e70812 0x16341f887b10de6 0x94432941758b2e))) (q (q (w 0x63409c806300b2 0x7cc311850485d3 0x16a40e982a30362 0x1edc212835d0eb6) (w 0x1034329865700b2 0xba405e80cb01b6 0x12940c6865903b6 0x3cc07e89810dca)) (q (w 0x165c2c683f102ea 0x4dc2ed417584ee 0x1eca09bc4a30936 0x1f0c29f84a30936) (w 0x12e43b285c70bb6 0x1a3a0edc98108e2 0x93411585ef0a7e 0x9ac0e581f30482))))))) (q (q (q (q (q (q (w 0x1f742ed85df10a2 0x11cc02c87650b8e 0x32c06d86d10ca6 0x11c413b81db01ae) (w 0x246c01781751302 0x88c017804f026a 0x1b0a027c04f1236 0x35e02785fb0566)) (q (w 0x1f3a09ac5c508c1 0x24143a5417588b6 0x3c414d85fb017a 0x2c31c40f18de6) (w 0x128c24d84830196 0xcec3ee8395057e 0x1c2c3908257126e 0x253c03e41db8022))) (q (q (w 0x19aa111c5fb0e96 0x16b412b8289039e 0x32c06d85fb0e96 0x3c407981db0446) (w 0x13c06b85f70536 0x3c60278933005e 0x76e4aa81250c05 0x1ff2111c9530e9d)) (q (w 0x88c2e385db077e 0xf4c26084c70936 0x4ac06580db025e 0x73c32a422383b6) (w 0x1d2a120c74f128a 0x36c12087dd040a 0x17ec11181db0196 0x17dc07884711236)))) (q (q (q (w 0x13c14d80d7009e 0x2b2027c04f1266 0xb9419240ad84aa 0x3c629f860e81af) (w 0x244403b85690452 0x128c24d85c7130a 0x1bcc27686c708e2 0x1ac43f380c90c42)) (q (w 0xab433186b305c6 0x165c1f884230f62 0xd141e741db8d5a 0x12bc1ae89110d6e) (w 0x86425a84a30936 0x238c33a86bd0436 0x73c0e883250656 0xa0c122858104be))) (q (q (w 0x1ac418282050ac6 0x76c07982ad0d66 0x88e02786ad005e 0x814363824501ad) (w 0xb8c35883050c42 0x198c3f382ad0d66 0x76c0798223084a 0x13c017859707e2)) (q (w 0xa9c02782950d5a 0x49436440d7809e 0x35c02780c903b7 0x196a111c04f052a) (w 0x812040c1010102 0x1ecc04087c1043a 0x1b4411b84a30936 0x1d1c1e586f509f6))))) (q (q (q (q (w 0x17f409286350abe 0x32411182950103 0x35c0278011017a 0xc14122832a843b) (w 0x9060d087608447 0x1d843a582230409 0x1bcc07980230482 0x440ed84730bea)) (q (w 0xa5410e80d7005e 0x151410241db809e 0x126c32d87b30f82 0x1b4411b80d50946) (w 0x18d43a383cb09f6 0x4942fe855f0102 0x3560d083ca8103 0x906386870b0e42))) (q (q (w 0xb429f85410111 0x103c19e81bb0bb6 0x1bcc33184710fce 0x4c432d812b0f62) (w 0x165c2c683f101e6 0x2262e3819f0342 0xe8c2a084bb0bb5 0x68410285c70fd2)) (q (w 0x4ae22d806d0706 0xc4c452851f106d 0x1b41af87ad0256 0x67c0088423080e) (w 0x171c0d0873b0b5a 0x103423888ce8257 0x120c2a587b28263 0x161448b84fd08ee)))) (q (q (q (w 0x1d6c45288e50506 0x1edc212835706ba 0x1d54126c1310cae 0x22410281ff0256) (w 0x1cec3b285ad0b8e 0x165c2c683f10342 0x17aa044c0110482 0x21b4251825d05b6)) (q (w 0x88c33e862505ea 0x16b41e5897f060a 0x4dc3b4412b85a6 0x1d942e38131129a) (w 0x198c23887e70256 0x16341f887b10de6 0x90416985ad0b2e 0x171c126412b8022))) (q (q (w 0x7fc11187650cb2 0x16b409580f3040a 0x554120808905a6 0x165c2c683f10102) (w 0x8740ed82950022 0x35c0278263005e 0x2060058970805f 0xba044c00b12c5)) (q (w 0x81a017c04f054e 0xb1c103404f85f6 0x14943fc81fa81af 0x4e2095c1b90ca2) (w 0xbf2098c059020a 0x1fe416b4137848a 0x13e180804e82ab 0x22420edc45b11d5)))))) (q (q (q (q (q (w 0x89c0f9421d8682 0x14640fb424190a2 0x1b40ba41d383a6 0xbc2fa879682eb) (w 0x95649d802e849b 0x1e7c12a89890eb9 0x1cc40088719049a 0x121c11b424d805e)) (q (w 0x1f5c11f88a88567 0xb3c2b742bf931a 0x1afa163c62108e6 0x85436b82c7055a) (w 0x9543ae852f0a56 0x1c6412683f1052a 0xbe017858d0022 0x1b12126c6f909f1))) (q (q (w 0x149a061c6db0186 0x205c26f425588b2 0x7cc106894c858f 0xafa169c5ad050a) (w 0x139c44142bf8336 0x906135824085b7 0x32c34181671039 0x95c16d416781b6)) (q (w 0xb6e48e817684d7 0x59e482825702cd 0x89c27b80af0505 0x14940db81f503ee) (w 0x7240dc890503c6 0xb8e28e8866836f 0x1dec2aa81b710a1 0xba60da8892836f)))) (q (q (q (w 0x3fe07f81051039 0x19fa082c4790cfd 0x2072186c3e707d6 0x26606580db0132) (w 0x4c409c80631039 0x134095877a8263 0x120c07841398086 0x1f0c251849b0cfe)) (q (w 0x228a078c1b904e2 0x72c34781f30482 0x1f4c2ed88510a7e 0xe8a18cc5c70372) (w 0x1fe44a3433b8a4a 0xbb435443418ca2 0xde41ec817885db 0x72c04b80410482))) (q (q (w 0x26433f404190a2 0x177c23b8483095a 0x1f3c020826d0b02 0x36c40e805903a6) (w 0x9440ba818d0262 0x81a020c1b905da 0x3fc02040979126 0x218432680968083)) (q (w 0x7dc0fd822510a2 0x6e40368525012f 0x21442bd823a8133 0xbba07fc27504e2) (w 0xa419a820709ee 0x9b426d889304b6 0x78c43082750c9a 0x1dea098c5250372))))) (q (q (q (q (w 0x16432a41758132 0xf142a3417980c6 0xb8407f831a8397 0x9c42bd827505b2) (w 0x25e0dc809681ff 0x16f20e5c21b0395 0x8ee26d84d90052 0xbb62bb857b04e2)) (q (w 0x9d412c81b1040d 0xd0c46242ef84de 0xbc0b3431b89b2 0x59e017874d0d8a) (w 0x59c33389270d61 0x1744330890882cf 0xd1601781250846 0xd143d3838b0aa9))) (q (q (w 0x16ea1a2c02f0e9a 0x95429181b905da 0x59e2038167068a 0x1744017831d1211) (w 0x1a9409c87ba868b 0x11cc07e86c50186 0x5ec3ec81a10346 0x1d8c30a89770db6)) (q (w 0x59c1f8858f068a 0x152c3994139805e 0x152412085ee868b 0x25cc31684e304da) (w 0x1a3c33281c30ac2 0xd743e581e90b7e 0xc643c984710906 0x1640e980fd05f2)))) (q (q (q (w 0x36c020881d0dd6 0x6e412880f1017a 0x167c13b83f10846 0x1e9c0ba831d005e) (w 0xa643624041805e 0x19fa020c02f0082 0x17a423b84830a96 0x1e4c2d487db0b8e)) (q (w 0x1edc3d887cb0926 0xfc402681290c32 0x3c4098877a81e3 0x68c07d80c30d4a) (w 0xb84362817b0336 0x1043b183411256 0x59c2cf81390f4e 0x12140824041805e))) (q (q (w 0x126c251867e81e3 0xe1c326823a820b 0x1060d580408273 0x59e17081b90f31) (w 0x10401781ab0e6d 0xe941e883808083 0xfa433f41758742 0xd2c46e817483a7)) (q (w 0x1494341810b0376 0x77419b41e980da 0x78611281e08483 0x2422112c51911b9) (w 0x12940834251805e 0x17ac445888c820f 0xbd4436825d11c6 0x18942d683050446)))))))) (q (q (q (q (q (q (q (w 0x88e13182bf131a 0xaec15fc5a905b5 0x9143fc82a30bde 0x25fc209830b094a) (w 0x21b42f642a38342 0x1a9216dc245063e 0x7cc02180690c96 0xcac17b82790386)) (q (w 0x12542d4833f05b6 0x2b431487930926 0x1bac07e87cd0b7e 0x223c13381ad0546) (w 0x1974321863d0f6e 0x1884239865f0cae 0x1b6c31282c90192 0x1664129816f12fe))) (q (q (w 0x108c0d082230e9a 0x1dc42c9826307e2 0x1e9c12887a30d8a 0x48a164c02f0082) (w 0x25fc31287ad0546 0xb14111888102de 0x101c3e881a11202 0x1dec03682630846)) (q (w 0xbc02082c90d8a 0xafc434412384a2 0x22fc33f85cd08ce 0x64426084c5077a) (w 0x5be18584a50bde 0x88e14982230e99 0x48c12880410322 0x126c33f42a3805e)))) (q (q (q (w 0x147c0d688dc857f 0x18a42b3871504ce 0x1e40a383a7092e 0x55c3bd86070e9a) (w 0x114024829302b2 0x2b43db8043009a 0x195c3dd863d0c2e 0x188423982cf0cbe)) (q (w 0x66c0d186db0d4a 0x1bac07c822302f6 0x1dc42c983f10546 0x314128802f0f4e) (w 0xa22022c0410246 0x6ac02240498202 0x654454832c808b 0xd941b184408247))) (q (q (w 0x88e2928670835b 0x8da128c53f0cfd 0x19fa133c4870926 0x1d8a151c4770906) (w 0x151433f42c5930e 0x8dc3e084a30936 0x1d3211bc205090e 0x32436d8267051e)) (q (w 0xb2601780450082 0x9fc2a082d30fe9 0x16b43b4894d04f6 0x1d3434180630376) (w 0x1e4a13dc28f0926 0x120c2df867f0a96 0x7fc48b847108ee 0x16b4102884b0ed2))))) (q (q (q (q (w 0x124c480877b0b8e 0x6b2169c02f0e9a 0x564215807500f2 0x2b43db87150f26) (w 0x197c32b854b0c2e 0x11dc241840d0cfe 0x1da40ff891708e2 0x171c2d682051096)) (q (w 0x1a9437582cb092a 0x65c0cf818d0db6 0xfc43a682d302f6 0x1b143b880410b26) (w 0xa3c2498045005e 0x1b1402082c904f6 0x1b6a056c02f008a 0x10320c6c0c904ce))) (q (q (w 0x5c423881570fe2 0x1bac48b82cb0302 0x41c3b481ff0db6 0x171c2d682050566) (w 0x63407984930b26 0x41e01783f10e9a 0x41a0abc5c7119d 0x1b1402080ad051e)) (q (w 0x942056c02f008a 0x41e2ed84a30936 0x1b6c24385c70566 0x5c6017874d0192) (w 0x16b44a681050ed1 0xcf411e853f0a82 0xfc4314840f08e2 0x5c43d886630fce)))) (q (q (q (w 0x18c0dd82250e2a 0x1b143a685930d06 0x152c0e34171805e 0x120c314867f0e2a) (w 0x176c064847108ee 0x81411b85410db6 0x1d342c981710b8e 0x1b419d4171805e)) (q (w 0x10941ae877b0fa2 0x152c1ed87150f26 0x128c3db884b07aa 0x120c206867f0cae) (w 0x176c064847108ee 0x81411b85410db6 0x5c407985c70b5a 0x1b142c983f10e9a))) (q (q (w 0x104056828f005e 0x1b1402282c5008a 0x10415280ad805e 0x606249893882e3) (w 0x1d8c2e381071271 0x41e017804502e2 0x1c9c08384af1271 0xbc0b88763008a)) (q (w 0x41e149874c808b 0xbc02080ad008a 0x1c9c2e38076808b 0xcb409b832680ef) (w 0x11c43e940ad8322 0x63630d82fe826f 0xf743b4419f8bda 0x872112c5c70bd6)))))) (q (q (q (q (q (w 0x118c044421d865e 0x8f62cd84e28113 0x702128c2310aa5 0x118c33f42678426) (w 0x15a43fa87d30792 0x1da422e82250a9a 0x1e4c2d4861b05fe 0xace494802f04f7)) (q (w 0xb1626b895b09b5 0x136a13dc92904f5 0x8ea164c34b037e 0x1c7c26683870372) (w 0xb2e1c184ff0a22 0x15a423182210fe9 0x1174112854d12a2 0x16a430d82ff0ed2))) (q (q (w 0x242a110c5d10d7a 0x1fe40fc42d384ba 0xbe6287879085b7 0xcd416243198e2e) (w 0x118c005800d000e 0xf240c68769044a 0x13342d487d30fea 0x153422e432f89fe)) (q (w 0xcbc19dc18d0ad2 0xcfe2a684f4865f 0xd061318987065d 0xd0417c89870e2d) (w 0x88613d82b30442 0xba43fc81cd03e9 0xbe626686510372 0xcbc1a0c1a111a5)))) (q (q (q (w 0x88406389870632 0x31e13d82b30ba2 0x88638e89870d85 0xace1a581bb0285) (w 0x1e6c02282910e3d 0x226c115855286c7 0xc142d68325044a 0x8ae27083630e9a)) (q (w 0x1b1411583410e6d 0x1b140d0897e8457 0x31c11584cf0e3e 0x1404110422b9252) (w 0x8ac110c02f0a12 0x3543a6422b818e 0x1e6c022871f0522 0x8ac17087370d8a))) (q (q (w 0x261c38f422b9252 0x1b14063822b099e 0x31e06382211252 0xa7a110c5030f45) (w 0xa46063822b824a 0x8a4298429f9252 0xb3412b85ad060a 0x49449481e3053e)) (q (w 0x1cda14fc4e1018e 0x1dc3a682930262 0x494211829f0e3e 0x24a43bd8929018e) (w 0xb84148413184f6 0x21f2148c9290262 0x3cc0c08043024e 0x724410817b03f2))))) (q (q (q (q (w 0xa4c3a68727009e 0x1c7c02287f909fe 0xb9413d879b0522 0xb9c43a856905aa) (w 0x4c41708737018e 0xcbc18c41279252 0x7b402788968263 0x16c43f082570592)) (q (w 0x1c4418c870b099a 0xbe43d5417b89fe 0x2484403418189fe 0xa4c39a827b8fb6) (w 0x1c7403b874b01f6 0x16342cb81250846 0xa7e10a88748523 0x3ec14f81370de5))) (q (q (w 0xbc14885010262 0x8941e48088826f 0x6343e987f50bda 0x1dc3d585c70b52) (w 0x108c09881370113 0xbc1488501024a 0x8941e48080826f 0x16a43ed87f508ee)) (q (w 0x3ec13d8319031a 0xbc280858d0b2e 0x5ec03b81808103 0x49421181370102) (w 0xad401782910a02 0x1c24149851a8103 0x20424982b50ba2 0x49a09bc0c7024e)))) (q (q (q (w 0x108c04480c70542 0x31c093802f024a 0x189c18c4089826e 0x1c742e38501031a) (w 0x1dc1508180826f 0xbc0928423026e 0xad404080890926 0x1cd2040c0c7024e)) (q (w 0xa4c19d872f0a02 0x1c72044c2e1005e 0x1eaa098c1310a02 0x97c11441378676) (w 0x17fc01882ad001e 0x13c0e481f91042 0x22409887f9026e 0xad401784ff0ad2))) (q (q (w 0x20417082d505ca 0x4e2007c0c7024e 0x140c3c940818372 0x8843c940898596) (w 0x41c03b833b024f 0x1cdc115871f008a 0x1de3cd81250846 0x7141e581610769)) (q (w 0x4c63ed82e10fc2 0x1c7c02280890f45 0xb84098874d053a 0x24a4203879b00ee) (w 0x1de00780c7024a 0x143406382ad0e69 0x22603b802f001e 0x1c7404482e10101))))))) (q (q (q (q (q (q (w 0xbc289850d09fe 0x101c007838300ee 0x1de2878760801f 0x20623b84830f65) (w 0xcfa044c50d0ec1 0x31e2d48207039a 0x1ecc098c34310ad 0x31c13085890806)) (q (w 0xacc32982e906d2 0x1d6c11185a9099a 0x1d542e387610a02 0x13fc03b870d0112) (w 0x24a40078763005e 0x1de2a9889a801f 0x176a044c8b90ef1 0x1ca209bc53f091e))) (q (q (w 0x1da09cc5a10b46 0x166c14b4077844a 0x5ee15b82f082c3 0x6a0c0c2a5001d) (w 0x84c26e401b914e 0x8862a6860a839b 0x245c2f68225057d 0x1f4c2ed86c10a7e)) (q (w 0x11ac20242238b8e 0x11140d740b98172 0x69e12b81a6835f 0x248a114c2570a15) (w 0x112c315422b887a 0x8be18f822e84c3 0x17ca13dc3f70851 0x128408442918b5a)))) (q (q (q (w 0xa5e19983588213 0x17020d6c3310359 0x11442bc841909a2 0x236c2ba847f0bb6) (w 0x2860ce80a0853f 0xa5a084c4490211 0xf0c2ed42978a5a 0x15d42c0828c8567)) (q (w 0x1cdc0c086c4857f 0xf410241819252 0x237418983a28597 0x1eb40da82230976) (w 0xd7c10282371202 0x13fc036845b03d2 0x7a63a685ad0b8e 0xba42a582cb06f5))) (q (q (w 0x1e4c26681c7121e 0x1e8c0f4877b0a06 0x5c414784ff0e9a 0x108c39b891b0302) (w 0xc74494879b080e 0xf940034181801e 0x216401041e987d2 0x13340dc86e9012e)) (q (w 0x24dc428885a8043 0x25e12b85ad045a 0x1e4a04cc0990d89 0x8627f85030042) (w 0x24a438f80970ab5 0x25e0c0800f063a 0x95c362850b0d05 0x1c7c04b855b055e))))) (q (q (q (q (w 0x604007831d1252 0x1d3414c8098812f 0x25c0c0877b036e 0x8204cc929001e) (w 0x5c404c87a30706 0x101c0078181012e 0xa1a007c9290f36 0xba010c5770b0a)) (q (w 0x3e007802f8b6e 0x25e06883fd1031 0x81a04cc3050449 0x120c322417183ae) (w 0xd3426e418188ee 0x89c10341b78a7e 0x7442d886868447 0x253412e828c844f))) (q (q (w 0xb2e1128180846f 0xd34005800d0669 0xa943b142d586a6 0xaec17842e5855a) (w 0xeec1ea800a85cf 0xce419a88f085f3 0x132a18cc007001a 0x16b404c431f809e)) (q (w 0xcbe0c682248133 0x9b2198c0cd0cd5 0x1343bd41b18362 0x3a420f404d8d4a) (w 0x34003800b0672 0x107a199c53f05aa 0x56a19dc4dd0a6e 0x114c1db433f8612)))) (q (q (q (w 0x126c34783188683 0x14fc23f845301d6 0x364173431991e6 0x1f4c1fd88bb0472) (w 0x1eca06cc45308fe 0x1832173c7fd0bf6 0x154419f435988a6 0x11fc3e98569067f)) (q (w 0x1ef411c817a86bf 0x12fc0cb83d5117e 0x5ee251845307a6 0x17442ab829509d9) (w 0xab44ab4363863a 0xd8c3ed831d0542 0x1f6c18c83330936 0xd8e23f88f3091a))) (q (q (w 0x20340dc858104d9 0xd7c1b1436985c2 0xd8e1c4873a86bf 0x14fc17380d90e09) (w 0xd7c23f815711e6 0xd8e4b2836286f3 0x171c173849b06f2 0x23cc29f847f02ae)) (q (w 0x5ec38242e786be 0x11fc0ab87d305ce 0xb9c251836306be 0x11fc1af81570b8e) (w 0x126c49c810685cf 0xc6436288f30666 0x1cdc3e98569067e 0xb9c246847f0fb6)))))) (q (q (q (q (q (w 0xd7e05780e88633 0x1f4c06c817b0cfd 0x31a06cc47f02ae 0xa643b1417b8a32) (w 0x23cc29f80d90d8a 0x1da206cc2e70632 0x3643a685ad129a 0x23cc173853f020a)) (q (w 0x230a06cc47f02ae 0x55e23f82d50666 0x15fc09b800b0671 0x55c47880971142) (w 0x36204bc47f05aa 0x128c1a240d9853e 0x176c29f8644826f 0x26449c81810936))) (q (q (w 0x1d5c2fd878282af 0xda40b382ca8303 0xab43954167831a 0x3c4c386b902ce) (w 0x3c0c080d91236 0x24a43c2416781b2 0x36606c800f02ce 0x8920abc5c702ad)) (q (w 0x10620b3c5ad129a 0x242a0c0c34708aa 0x160c26e42cb83b2 0xc6606e833085cf) (w 0x115403685250749 0x19c3354331868e 0x1c19c433380ba 0xb6c17d82d2868b)))) (q (q (q (w 0x7360e6833a85a7 0xb6e0df835309b9 0x13c417dc3db0aa5 0x15fc15f843b0462) (w 0xcee2d685ed0bde 0xd8e24f84450861 0xda62d982090afe 0x10c21bcc20b0aa5)) (q (w 0x15521c3c3f9087a 0xb5420c426b84d6 0xaec0ae814c8713 0x177c05ac173016a) (w 0xe3c164881c874f 0xec41f743b5822e 0x11dc2c583bb875a 0x233c1da82f08797))) (q (q (w 0x235c21985770bbe 0x20b41d381490296 0x13040c881890b92 0xf2a1dac477097e) (w 0xfde3c283cb87f6 0x3c3c683b507dd 0x12fc1d683b107ee 0xed623b84c1031e)) (q (w 0x12fc1da88b90775 0xed623b84c1031e 0xeca1ddc5fb0f15 0xe3c46b862f037e) (w 0x45e08b8433071a 0x45c1c6c3bb0eb1 0x52425f83b501b2 0x6240a582f102e6))))) (q (q (q (q (w 0x176c10d84c10322 0xfbc2e484770bbe 0x13040c783ad0762 0xe3208bc477097e) (w 0xed406c8117105a 0x45e23b84c10322 0x177c0ae882d0775 0xfb40d2800f0b92)) (q (w 0x11dc260831d097e 0x2c409e4149822e 0x10cc1c885df0576 0x45c2e4882d074e) (w 0x52e23b84c1097e 0x52600781490776 0x11dc260814b104d 0x5ce156872c8297))) (q (q (w 0x17243ac86bb101a 0xee20c4c00f08ee 0x6bc378418f855a 0x5240a58189034b) (w 0xdf20a4c00f0762 0x2d40a684330012 0xe320a5c5df0576 0xe9c46b414d801e)) (q (w 0x20b40a5c14b0b5e 0xfbc0d18199029a 0x17241d683b10292 0x45c23b84c1097e) (w 0x17241d8814a8293 0x20b408b84770982 0x52c0cc83ee8297 0x12fc26083ad0762)))) (q (q (q (w 0x19dc3f7414b88ee 0x17241d8814b0f1a 0x1e320a6c149001e 0xec40a688b9034a) (w 0x1d620a4c149001e 0x3643bf414d81b2 0x11bc15d80b08313 0x11dc2e483fb0502)) (q (w 0x17240a585df0312 0x52408b84770982 0x36429e877e8163 0xf2c260846f016a) (w 0x12fc058814907da 0x2d62e484770bbe 0xf2c05a83ff0311 0x11dc25f80b107da))) (q (q (w 0x3c39640b18292 0x126c47140b58e56 0x19b20a4c5c9022f 0x15d42d980af0d16) (w 0x92c43b82850506 0xb840de804f064a 0x1f843f5802704ae 0x1dfa013c0d90b96)) (q (w 0x127404b414b91b2 0xfe421e822b0ffe 0x10d446041998f1a 0x8ac04b849d070e) (w 0x6962d983f9087a 0xc842be857f0399 0xb543c4853f0bb6 0x55c23f81a50132))))))))) (q (q (q (q (q (q (q (q (w 0x9e06c8149004e 0x69435d869302e5 0x3640a486930332 0x3640a5829f004e) (w 0xab4493878c804f 0x236435d86930e5a 0x9e48d8027001e 0x266266817109f9)) (q (w 0x526222849d10f1 0x212a013c0d5004d 0x127c26240d58b56 0x2c20a5c4490342) (w 0x16ac1b141578932 0x5ce281838482e3 0x1062053c1a3014d 0xb440aa419988fa))) (q (q (w 0x2b648d80ad05ba 0x5562bd85870861 0x69619b83390861 0x7363a1800f0e81) (w 0x81c43682b90c39 0xac41958327041a 0x22a4193424b860a 0x2bc08f42b98336)) (q (w 0xbbe44182ee85e3 0x352190c0d90e59 0x14fc26e40d5893e 0xf8c47c867a86c7) (w 0x79e23e81e6870b 0x20721c7c49f1159 0x111c21843918bf6 0x127c1c883a78b4a)))) (q (q (q (w 0x18e21c8c339066e 0x10f420c43b5924a 0xcdc24f83a68773 0x24e408e43a78672) (w 0x17d432a84490ee6 0x207424f84310876 0xe443d985ab074e 0xeac1d783370766)) (q (w 0x10bc193411d8672 0xed21c8c5ef0656 0x17d433f85a10022 0x4743c480d90caa) (w 0xe9e1d983ab075e 0x3204cc20b0131 0x13341b9858908da 0xbce17984dc8757))) (q (q (w 0xb0e48983fd0585 0xece007858f0f4d 0x7ca1dac0d90f4d 0x36448443bb839e) (w 0x70400f839e8797 0x213c26b8217077e 0xfb606e841c873f 0x95c0e2803b1071)) (q (w 0x1ff400383a6838b 0xfa448a800d07ef 0x90e12188a88807 0x10264a0825d040d) (w 0xf761ed83dd0865 0x235a207c3fd1089 0xd241f644258932 0xfb617088c48693))))) (q (q (q (q (w 0xdbe1b78367000d 0x1c6a214c0af05d5 0x104395442f869a 0x1ce43b383208863) (w 0x10d440280b4886b 0xc07440b58e72 0x10d61de83ee81d3 0x111c22884310e59)) (q (w 0x140c171872e8863 0x246c41884310e6a 0x4e639b81390e6e 0x48a218c8bf0989) (w 0x1242091c1950dee 0x90c3874195877a 0x23241be42438fae 0xd6c10e437d9232))) (q (q (w 0xf443de87b4843b 0x16ac197435b87aa 0x67e2d5819e865f 0x9f62c3827d0875) (w 0x10da21dc49f0de1 0xfcc10e443780ca 0x44c144421d87ea 0x1bea1f9c5b304be)) (q (w 0x3a21fac3fd01a2 0x17343f640e98012 0x11761a987f68883 0x17b448b82351095) (w 0x146417444618b8e 0x83411142e9899a 0x240c1e74223856e 0x11ae06c807c88cf)))) (q (q (q (w 0x11be1bd83d91045 0xdc62d88371127d 0xa3223cc07d0f4d 0x16c40eb860b046a) (w 0xade15b87c8890b 0x2cc15b80b7061d 0xb0445e87c8856f 0x16c415b8589057a)) (q (w 0x21ea15bc257099a 0x81c0de84d90436 0xb0615b84cd03ae 0x121e14685e50b11) (w 0x13d412b80af0166 0x2ce2d884cd0582 0x6f426c821b04e5 0x86c10582068437))) (q (q (w 0xadc16084f50166 0x2ce12b84cd0b62 0x9cc2a382d9040d 0x136411d83510436) (w 0xcdc0df82c909b6 0x13d4279860b03b2 0x2cc12b84cd0b62 0x2e442880d6856f)) (q (w 0x1d142e3854d129a 0xadc12b84cd03da 0xac1b883548173 0x151c42784d9037e) (w 0x21b42c48405075a 0x2cc12b84cd0b62 0xdc419a40b98172 0x86c26d80290476)))))) (q (q (q (q (q (w 0x2cc12b84cd037a 0xdea05cc0b901af 0x1a1401e83370592 0x2e40eb854f090a) (w 0xadc0598257099a 0x136c34483348173 0x76419b81bf03db 0x2cc26684f509e6)) (q (w 0x19aa15bc5b10172 0x7b40df82c1874e 0x86c20b84da83db 0x17944a68589037a) (w 0x764342803d051a 0x2cc12b84cd03da 0x2e615b85b10172 0x86e26680b303d9))) (q (q (w 0xade2d88377127d 0x9cc26c82d90a8d 0xcd4014802b06a2 0x474335402b899a) (w 0x81c01584db037e 0x16c427c81d701ae 0xadc10d80b304ae 0x151a015c4cd0172)) (q (w 0x1c1ff85890bae 0x136411d835104e6 0x35c19b81bf09b6 0x86c05982570b62) (w 0xdcc1b684cd056e 0x2532015c0b90056 0xfcc19b40b38a86 0x2e6015837709de)))) (q (q (q (w 0xac28a807d0f45 0x35c41c876081af 0x35e01584ef04ae 0xd8a0ebc3ff10c5) (w 0x75c10dc00706a2 0x16c405c81bf01ae 0x2e61b98257099a 0x47206bc1bf0435)) (q (w 0x16c40eb80d707e6 0xac2778257099a 0x35e05c837306ee 0x242a08ec85f1211) (w 0x75e01584ef04ae 0x35c01585150239 0x20c10f40b98172 0x90444181bd0a86))) (q (q (w 0xc04027822f07e6 0x16c40eb80b904ae 0x1372041c02b09de 0x22bc3a98029118a) (w 0x16c41f98241037e 0xac2778257099a 0x47a041c0d70106 0x242c0ee82890606)) (q (w 0x90205cc2570b62 0x12612b82290092 0x35e12b83951299 0x3843a9802905e5) (w 0x2bc05c8337037e 0xec4435858901ae 0x242c0ee828906f6 0x12428b8257099a))))) (q (q (q (q (w 0x20c2d8802b09de 0x1e342fd87588053 0xf408883368107 0x6fc0de8055051a) (w 0x11ac3d1405584ae 0x220a06bc02b0a2a 0x2e4404890b0602 0x35c3b040b984ae)) (q (w 0x12401480b90f16 0x35e01584ef0b62 0x2e428a85fb0795 0x13bc2d880490052) (w 0x145404180d70056 0x16c402480290172 0x20e06b802b09de 0x20c3b1814d10bd))) (q (q (w 0x12428a80b901ae 0xa42d8802b09de 0x11941e480068093 0x53a003c45d05b6) (w 0x107c26e848b00aa 0xeac236834d0166 0x44c48982c311da 0x1f8c2c48007066e)) (q (w 0x1241bb837307f2 0x13342d884ef0052 0x220a003c02b04ae 0x1f241ca82d10132) (w 0xa600382570b62 0x1782024c3cb0f19 0x220c43f40558912 0x1f43b04083809e)))) (q (q (q (w 0x82c041407d90be 0x76427e82570596 0x2ce00384cd0b62 0x245a05cc38d0f19) (w 0x2040d480d78a9a 0x171c2fd813701aa 0x127c33984608103 0x2062708081026e)) (q (w 0xa8c0d485c701ad 0x2e4040813701aa 0xb04057831e8103 0x1fac05981bf037a) (w 0x16c406c80810fc2 0x20a040c02b0a2a 0x35e2d8830f045a 0xb4444182dd0131))) (q (q (w 0x35c05782c10ea6 0x95c2d880290166 0x1f44844007800e 0xac28a80810053) (w 0x3841604007800e 0x3c35d402b819e 0x99c2ec40818d72 0x179c23085dd0786)) (q (w 0x15204cc53f0b8e 0xddc20281b704ce 0x2534174809909fa 0x13342d88745051a) (w 0x14fc2e381d9000e 0x13741e1891680ab 0x253417485dd04ce 0x171c00384cd062a))))))) (q (q (q (q (q (q (w 0x13ac44d40998a7e 0x2ce29f84cd09b2 0x1fd4133821302f5 0x13342d880990166) (w 0x137204cc53f000e 0x243c3fa82670566 0x133402a825d0132 0x2c29f85c7000e)) (q (w 0x145c479845e8133 0x42c08d84f911c2 0x16c429f8099007a 0x26600581d9099a) (w 0x107c2bf88e30051 0x12c40a9816906be 0x7041e78201097a 0x11f426e8267004a))) (q (q (w 0x46c08a845f05aa 0x243c00580070216 0x16c427c851711c2 0xa2012c1d9099a) (w 0x764059c283060a 0x26401281d911c2 0x97414240258582 0x942a18207129a)) (q (w 0x13342d884fd0a9a 0x96160800b03b2 0x81a067c2d509ad 0x8840da80d7846e) (w 0x3862d885190286 0x4564a682bf0bd5 0x76429a803d0165 0x9616080250132)))) (q (q (q (w 0x146410281b50ed9 0x2ce29a80288133 0x171c16283c30bc1 0x1c26682670166) (w 0x76401e88ef0132 0x2ce160800b0a86 0x2c05988590051 0x76401e88ef0a6a)) (q (w 0x88406b84cd0582 0xb0401e81d90b62 0xf42d881148167 0x2cc27582c103b2) (w 0x1e14007878c81af 0x57c127821e822b 0x4fc09e80ef0326 0xf1c160803d006a))) (q (q (w 0x26400384d5069a 0xb040ec803d11de 0x15401440998a86 0x76401e88ef0a6a) (w 0x65c07740558582 0x161c09f813d0332 0x2cc06b809900aa 0xd4012800b000e)) (q (w 0x187a02ac2c1007a 0x15401280070cee 0x9616a80e0800f 0x97426c81b5018d) (w 0x16c40708487078a 0x10140e38519099a 0xddc01e8007004a 0x1e160800b03b2))))) (q (q (q (q (w 0x107420c847b01d1 0x97440d402587f6 0x9bc12d83a680ab 0xe3a04cc275037e) (w 0x11f433f40b38b56 0x16341d940c788ea 0x2c624d80b081af 0x6c2050c2010141)) (q (w 0x173408b40e185ba 0x476254835a822f 0x4aa041c3010105 0xaec0bb411f80ce) (w 0x240018006826f 0xea4266890f044e 0x17d43bc4009875a 0x53602782848287))) (q (q (w 0x1d8c3ab802f0eb1 0x57e29187a882a7 0x5a62d5849f0e79 0x11243c3802f0f1d) (w 0xef4262417b88a6 0x1bfc39041938982 0x66612a8720832f 0x10449382930e9d)) (q (w 0x1e52020c77d0a06 0x1b1c390804105c6 0x1e3c3c381970332 0x114434c40418f4a) (w 0x16e2020c7210082 0x1c8402085a5088e 0x65e24084c08083 0x162a020c0110081)))) (q (q (q (w 0x7d20ccc3fb08ea 0x6c60dc86510ff2 0x36c0a081a11291 0xbc3d3417b82f6) (w 0x32c32a41b78082 0x233443d41bd81b6 0x43408186548383 0xfec23a823883af)) (q (w 0x114c06f842e83b3 0x7d6020802883bb 0x7d40d082690861 0x58c22980df0946) (w 0x19520b1c1d903ba 0x53a0bdc17902f6 0x1f1415d815d08d2 0x5ec08180bb0ff6))) (q (q (w 0x1e1c0db878f0f8e 0x1124107827502c6 0x58c3c381b70f1e 0x112409e40bb8372) (w 0x1e3c05d810d00b2 0x2ee0b18787036e 0x1e1c0db815f0f1d 0x2ec3d3814f82c6)) (q (w 0x1d940a784788177 0x112409f414f8342 0x32c0eb8179029e 0x6dc3c780bb01b6) (w 0x23a205dc1630f0e 0x210a065c10d0896 0x1fec32a414f84ae 0x1e3c22580a30196)))))) (q (q (q (q (q (w 0x5760b18787036e 0x57e224810311f5 0x24c13488bf0869 0x6f403e80eb0296) (w 0x127c224810d03ae 0x1e1c0ae81b70f1e 0x10b40ca409382c6 0x127c22480eb0296)) (q (w 0x109429e85870052 0x16d42d584490126 0x58c3c381b70f1e 0x57622687a68127) (w 0x1e1c0db878f0126 0x5743c7409382c6 0x640b18787036e 0x6604981a10eca))) (q (q (w 0xc1c32a80310775 0x5760e882d28127 0x108209cc5f50271 0x4e439a4163869e) (w 0x1ce205ac0b50273 0x21720bcc3210272 0x1c920bdc20710da 0x3e421341958bf6)) (q (w 0x8541218630837b 0x13740dd852883af 0xec422041d989ae 0x67e24f819e83bb) (w 0x4e439c85c702f2 0x2d439b8735032a 0x9c1508742816b 0x16d405c898b0d76)))) (q (q (q (w 0x2e63c585f50f1e 0x2d209cc49b01d5 0x120c3c441799106 0xb8405a419588ee) (w 0x126c251878883eb 0x70406980928403 0x19443fc8905034e 0x36405d86808127)) (q (w 0x2ec049874e8177 0x1b1a049c0d90372 0x663908019056a 0x6405dc0410f4d) (w 0x69e2e685ec8033 0xaf410341c18b52 0x82e254876e840b 0x1e1a0b1c47d02c5))) (q (q (w 0x772107c78f036e 0xa543d14215894e 0x67e2e3819e8437 0x65a10dc0890435) (w 0x32c16041978336 0xb0210fc0a30ff6 0x1e0c40181d50be2 0x28c10f878b005e)) (q (w 0x28e05a81a108b6 0x28c0eac2a10d85 0x2243d187790436 0x86e199812a8147) (w 0x6c20a2c1451165 0x100402541b192f6 0x19e4160825f0bc6 0x43c22580cb0a66))))) (q (q (q (q (w 0x23ac18c813a8097 0xcc1ce40cb88aa 0xf41ce403f807e 0x46c08982c08277) (w 0x2dc05788468227 0x225408082c0816f 0x1e2c01787830196 0x32e0d081db0096)) (q (w 0xb0205bc0b70435 0xa0c17781cf01a6 0x38402780b7060e 0x1e8c0178783089e) (w 0x16cc13540b784ae 0x2d408f80b70f16 0x32c361891b055a 0x1e8c3bc80a30e96))) (q (q (w 0xe1c24840898112 0xec41b3849d0072 0xbc36940398752 0xc414140a38daa) (w 0x6c42aa40338066 0x83c0498018816f 0x36405c40198f1e 0x32e00e83ae8127)) (q (w 0x20ea070c19b03ad 0xe8a08fc0b501ca 0x6c61d080ed05f2 0x56a0ebc10d0581) (w 0x75c3c0415b8a96 0x5160a280b483af 0x75e0eb81030f01 0x76e46a8975118d)))) (q (q (q (w 0xd120f4c1e91081 0x86e1f483e5122a 0xc6018803b0361 0xee006800b07ed) (w 0x6c62a584a91095 0xea005c00b0689 0x171c30285df08c6 0x118429f8200843f)) (q (w 0x126c01d42018f82 0xea41ea83928443 0x89e0ee87ed0bd2 0x162c1d283fd0435) (w 0x772117c3470332 0xb7c05a41dd8b56 0x12a436f87b4846f 0x1d4c05a42398b56))) (q (q (w 0x39607280b48483 0x90e1d884a706f9 0x58a127c25b0169 0x52a0b1c45301ba) (w 0x9b405a4255823a 0x9a613880b484b7 0x2d2135c26f0169 0x37c05a426d85ba)) (q (w 0x9be13a80b481bf 0x2d2077c26301dd 0x36c05a40d381a6 0x39e07380b481b7) (w 0xbd212bc2570169 0x96405a427184c6 0x6e60dc80b484b3 0x2d20dfc1bf0169)))))))) (q (q (q (q (q (q (q (w 0x214c05a427390f6 0xa3625b80b484eb 0x2d2151c3950169 0xe2c05a42b390a2) (w 0x8b611680b4856f 0x2d215dc8af0169 0x1cfc05a42bd8c9a 0xb0e1318624857f)) (q (w 0x2d2145c28b0169 0x1f6c05a42c98f92 0xb463f180b48597 0x12169c2630f59) (w 0x1e6405a400584c6 0x8a611480b485b3 0x2d201bc0370169 0x155405a412b8256))) (q (q (w 0xb764bb80b485b7 0x2d216fc2ed0169 0x98c16240ff81fe 0x25e1318096858b) (w 0xd7a056c0ad0169 0x98c1cf42e184c6 0xba61f680b485c7 0x2d2133c26304cd)) (q (w 0x202405a42ed881e 0x7160e280b485df 0x2d2041c0830169 0x98c23341ed83da) (w 0x96131802485e7 0x3a2015c02b0169 0x26405a40e984c6 0x98e41580b48133)))) (q (q (q (w 0x2d20a7c14f0169 0x2dc05a42f5906a 0x6600c80b4816f 0x2d20edc1db0169) (w 0x112412140b5916a 0xb4e16985f08487 0xbe623d848b0075 0x634112821f0bd9)) (q (w 0x65210fc5a10b8e 0x6560c68201044a 0x80625183050861 0x772112c3e50805) (w 0x127c2628225035e 0x19040e984c683bb 0x3c60a4844501e2 0x52621e83f90711))) (q (q (w 0xb440f68583108d 0xbb41cd83a5006a 0x107431b82e683a7 0x20740df80e7005a) (w 0x1ee40b9402d85da 0x2bc39e81a481cf 0x16ac1fc822b0502 0x5ce21e80b3093e)) (q (w 0xe6c074801d066d 0x8bc2ca83fd0436 0x6960cc858b068e 0x11d400684290871) (w 0x32a006c43f08fa 0xd1c423839d113a 0x2243b040cb87f2 0xdbc24e80ca8113))))) (q (q (q (q (w 0x11d4222803b044a 0x36006843f08fa 0x32e23b848306dd 0x1b6a0dbc00f036d) (w 0x2448d40a38146 0x45c0ad824b0076 0xe0c0b08793060a 0x195c3db81a10846)) (q (w 0x1c0c36d83f10c42 0xe444714009836e 0x6840048493060a 0x8a4341893c8013) (w 0x1c7a004c00904ae 0x152c47a41618552 0x1e4c0e3890f02ba 0x58402284ff0a06))) (q (q (w 0x24362879b0f46 0x2da004c3830846 0x246c3cd804509fe 0x26017874d0012) (w 0x1022022c25f1279 0x83403840b78b3a 0x43c2d980b70c22 0x243a6878d0342)) (q (w 0xec424883d28013 0xef407540718752 0x1e3205bc49f0296 0x7bc33c415d8cce) (w 0x6fe05c815c82c3 0xe9428b836b0625 0x1aac21b8347073a 0x11542bc857f07f2)))) (q (q (q (w 0xf406f813c838f 0x145c1fc81c70702 0x11541a3839d074a 0x4f20f7c6ab086e) (w 0xa2114c455082a 0xf4114422f863a 0xe9428b83f90702 0x10dc22a8347073a)) (q (w 0xa2114c6ab038e 0xbcc29f8455076e 0x71c00581ef0452 0xd1c19883a50a42) (w 0x10dc1fd858308aa 0xefc2a341c78d56 0xfec10d81c683df 0x1dd401d41c78d56))) (q (q (w 0xd1c0cc847d122a 0x1aac160805b0302 0x60622a81c70692 0x2a0e3c2ff0bdd) (w 0x17aa005c3fd07f6 0x113c1e9421b85fe 0x99c11b42298902 0xf3440e816b00ba)) (q (w 0x2c42484d7003e 0x108437d88d10732 0x8a417c83f5068e 0x4c41718848803f) (w 0xe642634131868e 0x17401a8131072e 0xbe41fa80e3103a 0xd600f80e50452)))))) (q (q (q (q (q (w 0x941cc82c5109d 0x6041a380350076 0x38c40e805d01ca 0x8a417c83f5003e) (w 0x7c2c1858a803f 0x1b1200fc22905f2 0x122012c18105ca 0x9601280e505d6)) (q (w 0x7e012819b003d 0x1312012c0830505 0xc140104035820a 0x1d3423e847f109e) (w 0xa4c0d28899015e 0x19c0e984f705ca 0x89448d80110a4a 0x60436283470332))) (q (q (w 0xb200fc44f003e 0x664112803f004e 0x7c1a38025089e 0x9c09d802c804b) (w 0xd1c2278199044a 0xb02012c025003e 0x94166402d81a6 0x7c0c0812b0e3e)) (q (w 0x940068048804b 0x8bc37e8762804b 0xbcc29f838101d2 0xf6425f403f8752) (w 0x16542c1803f0016 0x3401281810b16 0xe942928517073a 0x7c0cc8225089e)))) (q (q (q (w 0xc14083400b868e 0xf6c2fc87630bde 0x11fc06387a707b2 0x664112839d0016) (w 0x1b143d18347089e 0x2e012801f0302 0x127c0588225097d 0x3c05c401f888a)) (q (w 0x2be2d08194807f 0x106c1e882e10865 0xfe421e8197097e 0x36435d849d0456) (w 0x2c623f83590526 0x2c44c5832f0101 0x55c04b40818526 0x24c0408097887a))) (q (q (w 0x36414f878c8127 0x20604080970126 0x3c01f80af0f19 0x2040cf8189033e) (w 0xa8435c40819316 0x62440287851316 0x2040fa88328127 0xcbc01d40938126)) (q (w 0x204165848308ee 0x4540fa821e812f 0x24c2038081007e 0xb6c011403f812e) (w 0x1d0401787428103 0x25e1b681708127 0x1d0a057c1b90045 0x1d62058c03f004e))))) (q (q (q (q (w 0x57435d80b1055e 0x2c60d580230b6a 0x69a071c1fb0045 0x43440e40e58b56) (w 0x160413540e98206 0x4362dc80228207 0x246a095c5f50f05 0xda098c1a105ba)) (q (w 0x199c3d1403785ba 0x16602c80228277 0x26a0abc1ab0045 0x91c05080a907ae) (w 0x17e02f819d03fe 0x8a050c5230045 0x112412a416b83ee 0x140c286879282e3))) (q (q (w 0x1a9401786a08303 0x85c13941958d46 0x6a44a682b70fea 0x11d422981388333) (w 0x67e0c8884c833b 0x9f20d2c0d90161 0x16ac10a41a78af6 0x6e622781e68357)) (q (w 0x7720d8c5a90361 0x112405b41d3888a 0x53612b814c816f 0x17a0eec5ab0485) (w 0x16a412640038006 0x39617f80e480bf 0x160415182050205 0x79e12280228207)))) (q (q (q (w 0x8a0d9c1b30045 0x92401141f5847e 0x7ee28c802283ef 0x8a102c5250045) (w 0x7c401142158a3e 0x1a6034802283e3 0x8a036c06d0045 0x184011406380c6)) (q (w 0x15e02b802280c3 0x8a02ec05d0045 0x74401141c98392 0x6d60da802283a3) (w 0x8a0ddc1bb0045 0x73c011406780ce 0x7ce0f98022839f 0x77a011c1f90045))) (q (q (w 0x2bc26d41df83c6 0x7e615a82ad03c7 0x38a10fc1d109f1 0x16c410f41338266) (w 0x8a60e782c0843f 0x4c31d85710821 0x4e2c98015002e 0x560dd834b058d)) (q (w 0x1dec3c6835d0379 0x8ae0e88838802f 0x1df2117c3f90771 0x8bc3bb80d90286) (w 0x50e227847d069a 0x1e4436184cd03f1 0xd340a185070a1a 0x132a0a1c4ff08a6))))))) (q (q (q (w 0x87c027837b007a 0x11f411783a9020e 0x2bc2a184530d8a 0x1dec3d1851109b6) (w 0x13fc26684d7089e 0xa40a18451069a 0x13fc26684d70a7e 0x1dec0938451069a)) (q (w 0x49e228844f0286 0x50e11e85490435 0x1d3402781eb0041 0x15dc362829305ae) (w 0x1340b240218b0a 0x7dc437804f8d4a 0x6d40a180210cf6 0x15dc2be84c911a2))) (q (q (w 0xeb41d480cf09be 0xd7422986c5024e 0xd34117878d0f26 0x1e8c227877b08fa) (w 0xe120b2c451079a 0x7dc0a186a5009a 0x15dc3bd835d03ce 0xcb20a1c4c90afa)) (q (w 0xf8c09080f90fb2 0x1b6c352804d030a 0x84042807f0432 0x49c46880bd0286) (w 0x1e341ae84530d8a 0x1dec23e834d045e 0x11443d1831d089e 0x43)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,252559716987521837668862312452),(1,58337054081508224680427653),(2,954848893111279669),(3,69823509791011909131190404),(4,74960521948436180108910646),(5,136353737678968),(6,14430150857),(7,16979255381),(8,41),(9,1866192151478474986872263139205125),(10,76170886830276737328259112),(11,6937198167393267421107041014636569),(12,9298122889581065871412),(13,8043573137642443882629),(15,139102986625225),(16,37721246190705401611033054718170931240),(17,1044931881714384936),(18,1117009819066105908),(19,16980123831),(20,16913465536),(21,86321663098932),(22,959348643239854132),(23,8120885333),(24,574474001738252496559116836999),(25,104465886683271),(26,9150557952442350436472),(27,1035934029449527348),(28,9298267016869340323996),(29,14631420108),(31,16980123703),(32,16913473660),(34,106115154231443),(36,136353804714104),(37,968384433085481113),(38,9150485859658302169097),(39,54503378359982797874707006627441590297),(40,12138489073091173990422),(41,178283314408939000453610389508),(42,860288146155643045),(43,79723788034088),(44,84121834545192),(46,110510113611816),(47,70126220951341722898841734),(48,79723788017704),(49,84121834528808),(51,110510113595432),(52,84122371432488),(53,118761685827734),(54,110511187370024),(56,9298131907231251431580),(57,990910679573217413),(59,1139545961091547310),(62,16913006713),(64,103366374359080),(65,106115691372596),(68,7516782656),(69,9076843046387410083975),(73,963886880704634934),(74,977398225181523992),(75,127008023134409),(76,846758102799622196),(80,16712015912),(81,1117010369560412188),(83,7674714826158011170952),(86,12953313332),(87,11073388584),(88,139104932773974),(89,14430150806),(90,106114818875444),(91,118211258884249),(92,14362288214),(93,16912449656),(95,124824616379946375282081811),(97,9150287705672744869909),(99,1117014217918627960),(101,1139532216189657287),(103,8707908162163903733966),(105,117107988783156),(106,16980492503),(107,136347294294101),(108,2072663),(109,84122639835188),(111,117108257234996),(112,135252883726493),(113,1044931881580167208),(114,999919528229478572),(115,103669558460033705833996356),(116,9150553418602596302968),(117,999920078052401305),(118,1071984270166769830),(119,7822122130718134927413),(120,9150553444991479554168),(127,9335052400480874561588),(129,138000387440692),(130,136354408792184),(131,1116992771199508505),(132,127008022716569),(134,136905708208168),(137,118209782145156),(138,1139547059529613432),(139,14698422455),(142,118761685917903),(143,959372834509135924),(144,2109568691251538281200733216997384),(145,106114684526745),(147,119311307481193),(149,116556622143572),(150,954848893111279751),(152,12953264180),(153,70124191530241297738801192),(154,126035128804232467466305562),(155,67102393602643073474748558),(156,990912329041846425),(157,10268639344),(162,65289927318511755197464628),(164,990911779219087566),(165,118211460210841),(166,9076667379610039926836),(167,968374536339898420),(169,1117010369560707136),(170,999917878962077875),(171,2039848),(173,15503843518),(174,117658012811350),(175,14429659283),(176,65289890285396626838331525),(177,117111746928773),(178,38552277369301760112191773398320717864),(179,139102113947820),(180,118761685926023),(181,1044926384022028328),(183,1117011467796996216),(184,118211393101977),(185,16980304085),(186,574473699433001609407595872390),(188,106115557081140),(189,8523413691030601842860),(192,1117019159009239113),(196,139102583947348),(198,16980123839),(199,100065759666229),(201,122060287877280),(202,1117010369560313872),(203,999917878827819165),(204,139102650818612),(206,120410819010713),(207,120960239280287),(210,16980582614),(211,8191322751510859112615),(212,16980304062),(213,15436832983),(214,262474421489161483201370275844),(215,127008291610825),(216,139103724822735),(217,95118829854760),(218,11611185192),(219,8322211925),(220,117111747322016),(221,11074052136),(222,12617996332615759814681),(223,14362550358),(224,127008492970174),(226,106115154108468),(227,130856783454380),(228,100617059360808),(229,138554371514557),(230,1139528367697477686),(231,100616522227752),(232,127005875298344),(233,14430052512),(234,83571004801079),(235,8523395679932774555780),(236,74962108715261972272676997),(237,106113610686516),(238,1035948325248499865),(239,1035923583015108649),(240,1035927981732978822),(241,1044959371517657128),(242,138004548583588),(243,106114751766568),(244,8560271153680745021573),(246,8560307180824805031988),(247,138554371612844),(248,128104984256552),(249,792724804889280552),(250,106114751782952),(251,106114751537192),(253,15638257704),(254,9150553435095270719608),(256,972891331919012000),(258,15638011944),(259,12483674284),(260,137453383458999),(261,1117015317564457080),(263,138552828133500),(266,128108608430120),(270,262474421304676026416498253830),(271,8560329705973257527336),(272,14966964428),(273,12819341489),(274,14631444681),(275,623997346740391607112260288668),(276,824250550828695592),(277,1040437629077045288),(278,1107986125392363572),(279,120960709206212),(283,106115556941876),(284,1139529467410661583),(285,8560307180278673342613),(286,108202919607636519910301769),(288,103366039478324),(295,12013690932),(296,131407076245671),(299,12282388532),(300,12550823988),(301,103366039732276),(304,8191322753158112985223),(305,117109934825524),(306,940872213290279999756806357052),(308,97867541938228),(310,106115557072948),(311,103365100077108),(312,9298010295745312423989),(314,100616321007668),(317,12618104421206980812825),(321,104465886920854),(325,1107989974219931700),(326,968391031027605556),(328,1126030763625996460),(331,3652860698394811244615),(341,136349642825769),(344,127006546518191),(345,139100905914420),(348,106115624190109),(349,97866468073524),(350,124807187562548),(351,124805576818740),(352,9798992004),(353,1135011021691519029),(356,103366375145524),(360,959376132037197876),(361,65289816399338940839026741),(362,119861063303365),(364,135802303840308),(367,9113736524087724113972),(368,5756068781163868618805),(372,1067465274826399796),(375,117110606028852),(376,7895918115861831000198),(378,137999716352052),(381,131407076188334),(382,106115691282591),(383,12953575596),(390,1117012568382251128),(392,999893686014959766),(397,76170886942895869164757156),(407,139102651015361),(412,116008275722372),(413,999917327528419478),(415,13893116079),(416,990909029970092185),(436,968384434092384439),(442,8191327264457945718919),(444,9076874571033704063154),(447,972869339471618183),(451,1108007568553976006),(474,136347764326487),(485,136352327729239),(489,120960776265888),(494,1076479072627450006),(505,118209782268051),(517,1531274456545656852),(521,106114684543129),(535,118761551667348),(539,950370032562618505),(541,139103657713870),(555,106114684666013),(560,139104731513052),(567,75566940487878873294815366),(617,118210789040281),(626,124825944802264998271008806),(675,138554371571884),(689,104465887019158),(697,126035018231867610875183154),(716,136353804632183),(735,287233222348656069942127542292),(745,7969930299079226622085),(753,1040449724912705683),(759,15973728446),(772,15973466271),(777,3547409),(779,3547421),(784,12544348966810663952413),(788,292188911588520833979833827348),(791,135805256892580),(793,9150287690829337960533),(795,16913375373),(801,3547447),(805,99136086640974748669059080),(809,864771401797632064),(831,1117012568181407864),(838,3416445),(840,100617260728470),(842,1135007171857055865),(847,105563317805080),(858,1130525565012910257),(883,14429986975),(896,124825649627337670324174870),(905,972894631594926228),(947,16711868629),(949,106115355779217),(976,959372833770766469),(987,3383639),(989,2352987320683521356116354364768264),(991,1126030763626258622),(994,999917878962176150),(997,12618036865013211799574),(998,12617964806318856790047),(1003,869295345208918173),(1004,1116981226327506974),(1014,1126035162209697998),(1018,16980476092),(1026,2040023),(1029,959372833770864776),(1031,106113543618702),(1032,1107989974219931795),(1038,1116972980930379896),(1039,9076870068535266361542),(1044,3383655),(1048,2040024),(1052,106115154460838),(1055,8523413684433733386406),(1066,12581147876616525348872),(1076,137455463833759),(1078,16845750444),(1080,3547417),(1081,106114684543133),(1088,972865490711109768),(1091,1044959372122628260),(1092,2040021),(1095,3481929),(1103,7674638256168252850185),(1108,106115557081245),(1119,14027448510),(1125,4990042282019735149658621567631494),(1137,137453853221047),(1143,106115154362518),(1147,106115624206489),(1155,1135023667215736916),(1166,16040902799),(1167,999916229224562845),(1172,249),(1189,1076464776828543126),(1190,12819292332),(1214,138548666638360),(1221,16980123801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612079 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x21c0cd87d7020d 0x68c17f832a80ff 0x7640f881b500fe 0x114c362802109ba) (w 0xf34227834d0f26 0x1dea010c16508a2 0x67c375404f809e 0xb0c119832280ff)) (q (w 0x107c068819f0136 0x15c29f82c107fa 0x2a405283cf00c2 0xea40d181f707d6) (w 0x71a042c47d069a 0x6f438084930a92 0x26e3db835d01f2 0x1c02052c3bf033d))) (q (q (w 0x1824188854901e6 0xbf405283cf0962 0xd7404d87d90dd6 0x1fb2052c31d0f26) (w 0x13740f284b10aee 0x2942a181b5079e 0xd741d4804f0c8e 0x29a052c77b0f26)) (q (w 0x21c160809100ae 0x5e411b80d303ea 0xaf415f80b504c6 0x8405784dd0b0a) (w 0x861a6847d079e 0x8418683c10149 0x114c3628127075a 0x11f41a6822f0f1a)))) (q (q (q (w 0x8622887a3089e 0x13c323809b00fd 0x1fe3bd879306ba 0xb041fe80d3083d) (w 0x214054806100ae 0x150c03f81a303ee 0x841df853f0c6e 0x1e34093844f0f46)) (q (w 0x1b1423e834d045e 0x124008845108a6 0x114423e834d045e 0x15e18e80488043) (w 0xb02030c0630f41 0x1fe440813f0216 0x1fe03f80330581 0xa0a042c1b303e5))) (q (q (w 0x77a043c1cf0236 0x97c1f98563062a 0x1b402d82c10bc6 0x16e087813d00ca) (w 0x23ba032c3530519 0xb82048c10b039e 0x36c15d407380e6 0x38c0f0816a814b)) (q (w 0x2a605085ba814f 0xa0c14480550045 0xa0c0e4820680ab 0x346348894d04ba) (w 0x81a085c0af04e9 0x1ec001412783ea 0x79c03180848007 0x161c12f817b0582))))) (q (q (q (q (w 0x8ac04881d10b0a 0x13d410a846e80f7 0x15342c08585107e 0x2440e881ff0406) (w 0xc142d4807b0456 0x116080804480f7 0x9b40bc81c90299 0x21e1828086810b)) (q (w 0xa6c15381990e95 0x4062fd80d90172 0x98421b85d30581 0x11dc01d413d8802) (w 0x9c34f413f8906 0x1ac20a1c18f055a 0x53634f8305007e 0x1cec32982950149))) (q (q (w 0x1124269837502aa 0x40424f815f02e2 0x2e406a843b07b6 0x59c39d40a581b2) (w 0xacc3fa82a10a82 0x35411a832f0286 0x2e40d4814d0876 0x296052810101b2)) (q (w 0x6c4080c13f08c1 0x2e42d5849f014a 0x47409e40a581b2 0x35409f83df0472) (w 0x7c0658445093e 0x127c0b488ca803f 0x29403e40cb8b56 0x68c00e806e80fb)))) (q (q (q (w 0x8c4195812d03e6 0xbd42f781f5046e 0x2bc17f886d04b6 0x160403e818f016a) (w 0x6ac05b803a80df 0x83c017812a823b 0x1ba05cc0a50172 0x16ac3f6807d023a)) (q (w 0x17ba037c0b9093e 0x1bc182883904a2 0x16ac3f6858100fa 0x1d3a037c0b9093e) (w 0x1b0a095c6c7053a 0x4ac2fa874b053a 0x16041bc412b814a 0x4ac18285ef027b))) (q (q (w 0x127c2d587ed00de 0x1be03e80b9023a 0x1a5208ec2a10e9d 0x7543a5412b814a) (w 0x5c4095813f8bea 0x4ae037807d0172 0x1b0a0a1c2ad0d8d 0x5e40a185f5055a)) (q (w 0x238c43681e7064a 0xcfc24f812b060a 0x2e4052806f02e2 0x392037c01100fa) (w 0x75c01d83ef0006 0x11240a580b70212 0x81a001c49f02e2 0xca42e7854d03ce)))))) (q (q (q (q (q (w 0x76a072c5ed0bde 0xc34a41098346 0x1f405280b900de 0x1bc00181d48257) (w 0x17d43a5807d0172 0x6d4443412b8256 0x173c01d854d040e 0x13342f681c10bde)) (q (w 0x5e40f383248287 0x17bc2e7854d040e 0x1604115414b8bda 0x127c03e812b11c6) (w 0x25f2037c06f0172 0x44037412b814a 0x29414a874e80df 0x17d414a874a829b))) (q (q (w 0x40c2f4414d829a 0x5a41ed82d1067e 0xfe421e83870196 0x1d2a081c49f0b56) (w 0x40c00c85f50542 0x1f40a681310256 0x32a0aac06f014a 0x10f41c385ef07b6)) (q (w 0x1fa065c49f07f2 0x114c0d08061008a 0x6441784061860a 0xdc14581c50592) (w 0x18409582ad010a 0xde03e83050b5a 0x80403f81630075 0xc1422981a1008a)))) (q (q (q (w 0x4401b407f822e 0x5542d683050196 0x4aa01bc06f00fa 0xdc0018155855a) (w 0x9b40a2415f80fa 0x57c0a582d105fe 0xfe421e838702d2 0x16a4037807d093e)) (q (w 0x6841964145806e 0x4c409f80188297 0x29403e8145029a 0x1fc0aa413f8022) (w 0x1fe03e806f027e 0x5e417782410581 0x1fc0e282570562 0x1f40378037027e))) (q (q (w 0x5c40ee803a806f 0x214040406f816e 0x130423a822480ff 0x882042c44f098a) (w 0x2160dc80850946 0x2de01b81d30172 0x8242f7836d0279 0x16ac24f830506d2)) (q (w 0x4fe17b8142827b 0x16ac01c813d0239 0x22405c812b0bea 0xdc1c1831d014a) (w 0x1f405b81a10336 0x2dc0d081548173 0x17d404440b780fa 0x1f418e80a50032))))) (q (q (q (q (w 0x2e400680b70706 0x18c1604019806e 0x85c071403780b2 0x6cc11440598422) (w 0x46c0a7405580aa 0x46419d4063839e 0xea03ec4ab062e 0x1fa044c3eb07ce)) (q (w 0x81400a407f8b5a 0x9fc11181f2814b 0x7d41188022816f 0x171c0c680770bd6) (w 0xf0c10284d68047 0x89c24883c90afa 0x74c112819b097e 0x79c09940778356))) (q (q (w 0x12c02d80d100aa 0x1b4022844b021e 0x79c068404b8b5a 0x540718175025e) (w 0x8c16081bb0696 0x1b402280910096 0xae200ac5ad040a 0x8e0cd832b03ea)) (q (w 0x7a420080310671 0x6bc1b6809700d6 0x161410f4031888a 0xf402f40458456) (w 0x7441828283008a 0xf60fd822b0b0a 0x12e11585810411 0xb02018c2150061)))) (q (q (q (w 0x207a02ac05d00ce 0xba4137405b8b52 0x136426d823b078a 0x17e26681fb015e) (w 0x2d402c824f00a9 0x136426d83c50a8e 0x15610a84cd015e 0x392035c49f0201)) (q (w 0xc2c43484130d6a 0x3ba048c5a9094a 0x25e440814102c2 0x7fc18a894b0521) (w 0x1efc17d81a6816b 0x160405a82830ac6 0x68c3b5801a816b 0x6840e980028037))) (q (q (w 0x8dc01580988007 0x3541ee806a8057 0x2d4143406b8b56 0x37416040998b56) (w 0x44c40882c0816b 0x110c06f87128173 0x7ec26c40d187f2 0x3762d5846081ab)) (q (w 0xa2039c0730835 0x11c424f831d01ba 0x1cc05940dd900a 0x11cc3c283f9087a) (w 0x21c18280b880e7 0x9c3a640878b56 0x12740a44027807e 0x1cc36d40b38932))))))) (q (q (q (q (q (q (w 0x1d8c01387a708e2 0xa4c362407381ba 0x38406fc74d0173 0x3743b180730b56) (w 0x2cc2604073900a 0x1e140d0844908e2 0x1cc4c587a708e6 0x1d8a059c0dd0ec6)) (q (w 0x3c403980dd00de 0x1d8c05986db0342 0x1cc001807301ba 0x1ce40280dd0ec6) (w 0x1d3402583050195 0x2ce36285ab0526 0x18642b2856d09c9 0x70c02681290f76))) (q (q (w 0x152448e88390036 0x16042e7817d01e6 0x1e4c0c080990bde 0x45c10480870dd6) (w 0x1cc03e804b060a 0x1e1436d80c10b22 0x127c3bd86c50166 0x41c01387a70f46)) (q (w 0x384083401b8d8a 0x1d8c362801b0b56 0x19c052401b8556 0x127c01880768097) (w 0x11143b180270b56 0x36155801b001a 0x3600682a50d89 0x343b1800300de)))) (q (q (q (w 0xa200dc28f0007 0x6c3a6810f00d6 0xc18e800d0892 0x1d8c0d081d28007) (w 0x7c014401b801a 0xc00d831d001a 0x79c17e83268007 0x482006c873030e)) (q (w 0x6e1b080f5008e 0xa00fc8550815 0x20c40014047888e 0x6140944003808e) (w 0x452023c6a5009a 0x1e32033c7a70016 0x1ce001806f876a 0x1e4c06f82a90079))) (q (q (w 0xf636280030ec6 0x203c0bb811102a1 0x173c08b86eb0fb2 0x1d8c2d683050bda) (w 0x2243b5889e80ef 0x186402381290346 0x1dc07c817d0e02 0x1e341ae86db0182)) (q (w 0x173c08b877b0006 0x17bc2a485ad0bda 0xfba023c763060a 0x247c18688bf0042) (w 0x2474023819b032e 0x140c27086c50bde 0x45c182877b0f46 0x11e06f8763007a))))) (q (q (q (q (w 0x68c0448021098d 0x5c332888f009e 0x128c08286eb018e 0x45c0238493094a) (w 0x1e341ae84e10d8a 0x1e8c01e85030006 0x5e3b180df0ef6 0x16fc010c0e10c65)) (q (w 0x3140b786eb01f2 0x16b400b878508be 0x1cc2c8803d01be 0x1b14001878d0ef6) (w 0x85402240178ec6 0x2e0058016807b 0x1412f804b000d 0x16a4070822b007a))) (q (q (w 0xaac182815b022e 0x1e4c06c80df0016 0x5c3b180030f1a 0x2c0108784800b) (w 0xc00b876300ce 0x1e05c874d0b5a 0x1294304891d00ed 0x863b1830502da)) (q (w 0x4c02980790359 0x10ac094815906ca 0x9ec0be80bf0552 0xb3c01086eb01f2) (w 0x13843cd87710db6 0x185c43881b70b36 0x103432b87b70cbe 0x1e341f88593018a)))) (q (q (q (w 0x2c3c280e10006 0x2e43a685ad000e 0x1d8c00b8383000a 0xc02b40058d8a) (w 0x352002c005000f 0x7d4454400b899a 0x9c2006c873001a 0xc9c48e81e7026e)) (q (w 0x62c2f78413001a 0x1ec00a400d8616 0x5606680b48027 0x5401b837f03e5) (w 0x7c40674015819a 0x5e20c858309ba 0x52c00a821305fd 0x5622981a111ee))) (q (q (w 0x68404884a50019 0x8c0f382fe801b 0x4fc13c40218246 0x13e402d81c30a96) (w 0x13340fd87cd06ae 0x124c32187b70b52 0x18a432f86570f26 0x32423986210b7e)) (q (w 0x14229878507e2 0x3f42c882530b32 0xf6001878d0e9a 0x14ec325829700a1) (w 0x1a342b985d50ab2 0x13fc0768180808b 0x192413c864b0386 0x51c09a40478c7e)))))) (q (q (q (q (q (w 0x39c3e5404b892a 0x170c2f485a90f26 0x2022c04b008a 0x8f403a808d011e) (w 0x20a413c809f013a 0x193c32386430c26 0x9942ac855d0c96 0x1142b5856d0baa)) (q (w 0x3f43b880470d1a 0x1074238833d02fe 0x3ac1f083d507a2 0x19fc05583fd0d4a) (w 0xdc0348105006a 0x202c217819d0086 0x166447b801505ee 0x1d342c881a104a6))) (q (q (w 0xf416780030f1a 0x1e8c002800d0dd6 0x63b180270f4e 0xf4c0f782d5002d) (w 0x79c0d083410272 0x11f445f8034802b 0x79c17f8015018e 0x1bac01e81a10002)) (q (w 0x9c3d38005001a 0x1312000c77b0ec6 0x124c034819307de 0x11cc40e86291102) (w 0x1e1416980710192 0x1dec01e81610002 0x3f42c881a10b32 0x9c3d3800d0dd6)))) (q (q (q (w 0x1e343a680050ec6 0x25a000c6db0006 0x422d806d010a 0x9c00681a10006) (w 0x1401080050ec6 0xc02440018ec6 0x60038000801b 0x143c280610019)) (q (w 0x9dc00440078002 0x1c3bd80050002 0x12003c0030092 0xc00380010026) (w 0x151a000c011001a 0xe07184d903ce 0x2002c5a70151 0x57435d40019252))) (q (q (w 0x26058878e800f 0xbfc18481e708ad 0x64000400d8046 0x42c131802c8003) (w 0x4e000825700c6 0x5cc00c87670f4d 0x5400c806e802b 0x5c0d28041002f)) (q (w 0x6fc35d4015802a 0x8600c86c4802f 0x136a011c2bd09b1 0x17440fd800b0396) (w 0x9e00080af002a 0x19410580e90f89 0x1c04a83f901a2 0x4c400c83cb0002))))) (q (q (q (q (w 0x408440078002 0x1e0038020805b 0x8612780d304d1 0x8201ac001023d) (w 0x22c00140218002 0x78c0f683c505b2 0x13340fd800b004e 0x2bc01080150ba2)) (q (w 0x1d8c08180038002 0xa84012829d0532 0x9ba005c001000e 0x191c05e809b04da) (w 0x13402783e30242 0x2b408486eb0d4a 0x56000877b06ba 0x540c2802d0d49))) (q (q (w 0x1b6c005878d01f6 0xd43d181810f26 0x1dec3b180af0006 0xa8414c829d004a) (w 0x7ca001c001000e 0x20c0bc803303ea 0x40e78081015e 0x84131881d0092)) (q (w 0x1d3412b80af0026 0x4400080190006 0x16401140039112 0x405780e3041a) (w 0x17412c80e3024e 0x2bc11b802b04b6 0x22003c001040a 0x643c24009836e)))) (q (q (q (w 0x4e000826e8017 0x95a00ac00101b5 0x40bc40218002 0x9600082b28047) (w 0xb62013c0010459 0x416f402b8002 0xd600080fe8067 0x2ba01bc0010159)) (q (w 0x4098403d8002 0x116000807e8083 0x42a023c0010101 0x402f40498002) (w 0x600080548097 0x13e00c88050f45 0xae015831b0c5d 0x14636180190275))) (q (q (w 0x1e8c2d0829d0151 0x1e0c027878b005e 0xbe3a5800300a2 0xf408685770055) (w 0x2408a402b840a 0x11640154009841e 0x5c150878c8057 0x1b1402083ca802f)) (q (w 0xd400a80e8809f 0xa4224849f00d6 0x1e3401e86c50082 0xd0c26d40158032) (w 0x6ac113803b0afa 0xc410280070072 0x16ac01e8003088a 0x8740904007893e)))))))) (q (q (q (q (w 0x11cc3dd801b003e 0x1e4c00686db0186 0x12c02683e30302 0x3dc0c180070ef6) (w 0x2ec37586a50b1e 0x1d8c01f86e7005a 0x1e6c00a81250532 0x2c01780170032)) (q (w 0x6402740078006 0x8c0094015800e 0x38c05381f5025a 0x10c02682050002) (w 0x1bac0c184730f76 0xdc0ca80a30186 0x3ec0a9802d001a 0x35c00a81250532))) (q (q (w 0xfc400c81b7001e 0xc00580070846 0x60088157007a 0x400c88050e99) (w 0x28401985ba800f 0x1d340e6803d0056 0x400180070126 0x143d140018022)) (q (w 0x22003c0010032 0x7405b40098032 0x724013828503fa 0x8400c87a7004a) (w 0x16cc0248047007a 0x1400385f90002 0xc0c4800b8002 0xc740038003120e)))) (q (w 0x2c0018008801b 0x17e40034003801a 0x1143b140038006 0x1400180010032) (w 0x110002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h64 h81 h92 h112 h114 h120 h122 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612079 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1062 85),(R u121 Z2106 121),Z3318⟩,⟨Z291,Z1387,(R u112 Z2368 112),Z3833⟩,⟨Z541,Z1584,Z2652,Z4006⟩,⟨Z780,Z1817,(R u121 Z2941 121),Z4119⟩⟩,⟨⟨(R u65 Z65 65),Z1129,(R Z2169 u122 122),Z3437⟩,⟨Z400,(R u28 Z1404 28),(R u112 Z2415 112),Z3907⟩,⟨Z561,Z1640,(R u114 Z2687 114),Z4032⟩,⟨(R u112 Z822 112),Z1868,(R u127 (R u121 Z3026 121) 127),Z4159⟩⟩,⟨⟨Z139,Z1214,Z2252,Z3578⟩,⟨Z471,(R u85 Z1488 85),(R (R u112 Z2484 112) u128 128),Z3935⟩,⟨(R Z617 u92 92),Z1727,(R u114 Z2797 114),Z4054⟩,⟨(R Z930 u81 81),(R u101 Z1935 101),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z930 u81 81)⟩⟩,⟨⟨Z179,(R u121 Z1280 121),Z2299,Z3716⟩,⟨Z502,Z1539,Z2594,Z3964⟩,⟨Z710,Z1775,(R u57 Z2916 57),(R Z4075 u120 120)⟩,⟨(R Z988 u81 81),Z2011,(R Z3209 u122 122),(R Z988 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1082 21),(R Z2138 u44 44),Z3328⟩,⟨(R Z297 u69 69),(R Z1391 u92 92),Z2372,Z3866⟩,⟨Z545,(R u127 Z1588 127),Z2656,Z4017⟩,⟨(R u112 Z807 112),(R Z1843 u44 44),(R (R u121 Z2945 121) u122 122),Z4128⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1158 85),(R Z2193 u44 44),Z3488⟩,⟨Z405,(R u28 Z1408 28),(R u127 Z2425 127),Z3919⟩,⟨(R Z587 u44 44),(R Z1656 u128 128),(R Z2698 u120 120),Z4038⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u127 (R u121 Z3036 121) 127),(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨Z152,Z1225,(R u112 Z2256 112),Z3653⟩,⟨Z478,Z1500,Z2488,Z3940⟩,⟨Z657,Z1753,Z2806,Z4060⟩,⟨Z967,(R u101 Z1939 101),(R u121 Z3137 121),Z967⟩⟩,⟨⟨Z184,Z1322,(R u101 Z2317 101),Z3724⟩,⟨Z506,Z1543,Z2619,(R Z3977 u120 120)⟩,⟨Z721,Z1797,(R u57 Z2923 57),Z4084⟩,⟨(R u28 Z1003 28),(R u112 Z2048 112),(R (R u127 Z3258 127) u128 128),(R u28 Z1003 28)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1106 85),Z2142,Z3394⟩,⟨Z332,(R u28 Z1396 28),Z2380,Z3876⟩,⟨Z550,(R u127 Z1595 127),Z2666,Z4022⟩,⟨(R u112 Z813 112),Z1851,(R u57 Z2953 57),(R Z4150 u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),Z2217,Z3512⟩,⟨(R u65 Z437 65),(R u28 Z1412 28),(R u112 Z2466 112),Z3924⟩,⟨Z596,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z4044⟩,⟨Z920,(R u101 Z1895 101),(R u121 Z3040 121),Z920⟩⟩,⟨⟨Z161,(R Z1234 u120 120),(R u112 Z2261 112),Z3665⟩,⟨Z492,Z1527,(R u114 Z2579 114),Z3946⟩,⟨(R Z669 u69 69),(R u114 Z1757 114),(R u127 Z2852 127),Z4065⟩,⟨Z971,(R u101 Z1985 101),Z3158,Z971⟩⟩,⟨⟨Z190,(R (R Z1338 u92 92) u122 122),Z2329,Z3763⟩,⟨Z511,Z1547,Z2639,Z3983⟩,⟨Z737,Z1801,(R u57 Z2928 57),Z4097⟩,⟨Z1028,(R u57 Z2067 57),(R (R u127 Z3262 127) u128 128),Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u85 Z1110 85),(R Z2164 u122 122),Z3432⟩,⟨Z344,(R u28 Z1400 28),(R u112 Z2409 112),Z3900⟩,⟨Z557,(R u127 Z1599 127),(R u114 Z2677 114),Z4028⟩,⟨(R u112 Z818 112),Z1864,(R u57 Z3003 57),(R Z4155 u120 120)⟩⟩,⟨⟨(R u65 Z126 65),Z1182,Z2221,Z3543⟩,⟨(R u65 Z450 65),(R u85 Z1478 85),(R u112 Z2474 112),Z3929⟩,⟨(R Z612 u92 92),(R u101 (R u65 Z1703 65) 101),Z2753,Z4048⟩,⟨(R u114 Z924 114),Z1905,(R (R Z3099 u122 122) u128 128),(R u114 Z924 114)⟩⟩,⟨⟨Z175,(R u121 Z1268 121),(R u112 Z2266 112),Z3708⟩,⟨Z498,Z1533,(R (R u114 Z2589 114) u122 122),(R Z3957 u120 120)⟩,⟨Z697,Z1770,(R u64 Z2870 64),Z4069⟩,⟨Z982,(R u101 Z1995 101),Z3204,Z982⟩⟩,⟨⟨Z262,Z1367,(R u112 Z2359 112),Z3789⟩,⟨Z519,Z1559,Z2644,Z3993⟩,⟨Z775,Z1812,(R u121 Z2937 121),(R Z4110 u120 120)⟩,⟨(R Z1040 u92 92),(R u121 Z2093 121),(R u64 Z3279 64),(R Z1040 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1066 85),(R u121 Z2109 121),Z3321⟩,⟨Z292,(R Z1388 u92 92),(R u112 Z2369 112),Z3835⟩,⟨Z542,Z1585,Z2653,(R Z4009 u120 120)⟩,⟨Z782,Z1818,(R u121 Z2942 121),(R Z4120 u120 120)⟩⟩,⟨⟨(R u65 Z66 65),Z1154,Z2170,Z3439⟩,⟨Z401,(R u28 Z1405 28),(R u127 (R u112 Z2416 112) 127),Z3908⟩,⟨Z564,(R Z1653 u92 92),(R u114 Z2688 114),Z4034⟩,⟨(R u112 Z823 112),Z1869,(R u121 Z3027 121),(R Z4162 u120 120)⟩⟩,⟨⟨Z141,Z1216,Z2253,Z3579⟩,⟨Z472,(R u85 Z1490 85),(R (R u112 Z2485 112) u128 128),(R Z3936 u120 120)⟩,⟨Z619,(R u114 Z1750 114),(R u114 Z2798 114),Z4055⟩,⟨Z936,(R u101 Z1936 101),Z3105,Z936⟩⟩,⟨⟨Z181,Z1288,(R u101 Z2304 101),Z3718⟩,⟨Z503,Z1540,Z2615,Z3965⟩,⟨Z715,Z1782,(R u57 Z2917 57),Z4076⟩,⟨Z989,Z2030,(R (R Z3210 u122 122) u128 128),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1103 85),(R Z2139 u44 44),Z3339⟩,⟨(R Z298 u69 69),(R Z1392 u92 92),Z2373,Z3873⟩,⟨Z546,(R u127 Z1589 127),Z2657,Z4018⟩,⟨Z809,(R Z1844 u44 44),(R u57 Z2947 57),(R Z4129 u120 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1159 85),(R Z2194 u44 44),Z3505⟩,⟨Z406,(R u28 Z1409 28),(R u127 Z2427 127),Z3920⟩,⟨Z592,(R (R Z1657 u92 92) u128 128),(R u37 (R u21 Z2710 21) 37),Z4039⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1890 101),(R u127 (R u121 Z3037 121) 127),(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨Z158,(R Z1231 u120 120),Z2258,Z3656⟩,⟨Z488,Z1512,(R Z2511 u50 50),Z3943⟩,⟨Z660,(R u114 Z1754 114),(R u127 Z2849 127),(R Z4061 u120 120)⟩,⟨Z968,(R u101 Z1940 101),(R u121 Z3138 121),Z968⟩⟩,⟨⟨Z185,Z1331,(R u101 Z2320 101),Z3735⟩,⟨Z507,Z1544,Z2626,Z3978⟩,⟨Z723,Z1798,(R u57 Z2924 57),Z4090⟩,⟨(R u28 Z1006 28),(R u112 Z2052 112),(R (R u127 Z3259 127) u128 128),(R u28 Z1006 28)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1107 85),(R Z2143 u44 44),Z3399⟩,⟨Z333,(R u28 Z1397 28),Z2382,Z3881⟩,⟨Z554,Z1596,Z2667,Z4023⟩,⟨Z814,Z1852,(R u57 Z2956 57),Z4151⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1169 85),Z2218,Z3514⟩,⟨(R u65 Z441 65),(R u28 Z1413 28),(R u112 Z2468 112),Z3925⟩,⟨Z602,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2742 85) 101),Z4045⟩,⟨Z921,(R u101 Z1898 101),(R u121 Z3041 121),Z921⟩⟩,⟨⟨Z164,(R u57 Z1239 57),(R u112 Z2262 112),Z3668⟩,⟨Z495,Z1529,(R u114 Z2580 114),Z3950⟩,⟨(R Z670 u69 69),(R u114 Z1758 114),(R Z2855 u120 120),Z4066⟩,⟨Z972,(R u101 Z1986 101),(R u64 Z3172 64),Z972⟩⟩,⟨⟨Z191,(R Z1339 u122 122),Z2348,Z3769⟩,⟨Z512,Z1550,Z2641,Z3985⟩,⟨Z751,Z1808,(R u57 Z2929 57),Z4098⟩,⟨(R Z1036 u92 92),(R u57 Z2070 57),(R u127 Z3263 127),(R Z1036 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1111 85),(R Z2166 u122 122),Z3433⟩,⟨(R Z352 u69 69),(R u28 Z1401 28),(R u127 (R u112 Z2411 112) 127),Z3901⟩,⟨Z558,Z1600,Z2681,Z4029⟩,⟨(R u112 Z819 112),Z1865,(R u57 Z3013 57),Z4156⟩⟩,⟨⟨(R u65 Z128 65),Z1192,Z2222,Z3566⟩,⟨Z455,(R u85 Z1481 85),(R u112 Z2476 112),Z3930⟩,⟨(R Z614 u92 92),(R u101 (R u65 Z1704 65) 101),Z2767,Z4050⟩,⟨(R u114 Z925 114),(R u101 Z1932 101),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u114 Z925 114)⟩⟩,⟨⟨Z176,(R u121 Z1271 121),(R u112 Z2267 112),Z3710⟩,⟨Z499,Z1536,(R (R u114 Z2591 114) u122 122),Z3958⟩,⟨Z698,Z1771,(R u64 Z2873 64),Z4072⟩,⟨(R Z983 u81 81),(R u101 Z1996 101),(R (R Z3205 u122 122) u128 128),(R Z983 u81 81)⟩⟩,⟨⟨Z285,Z1379,Z2362,Z3791⟩,⟨Z522,Z1580,Z2645,Z3995⟩,⟨Z777,Z1813,(R u121 Z2938 121),Z4111⟩,⟨(R Z1041 u92 92),(R u121 Z2096 121),(R u64 Z3282 64),(R Z1041 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1068 85),Z2112,Z3325⟩,⟨Z293,(R Z1389 u92 92),(R u112 Z2370 112),Z3854⟩,⟨Z543,(R u127 Z1586 127),Z2654,Z4011⟩,⟨Z788,(R Z1839 u44 44),(R u121 Z2943 121),Z4121⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1156 85),(R Z2191 u44 44),Z3454⟩,⟨Z403,(R u28 Z1406 28),(R u127 (R u112 Z2418 112) 127),Z3915⟩,⟨Z565,(R (R Z1654 u92 92) u128 128),(R u114 Z2689 114),Z4035⟩,⟨Z824,Z1870,(R u121 Z3028 121),(R Z4163 u120 120)⟩⟩,⟨⟨Z146,Z1219,(R u112 Z2254 112),Z3620⟩,⟨Z475,(R u85 Z1493 85),(R (R u112 Z2486 112) u128 128),Z3937⟩,⟨Z621,Z1751,Z2799,Z4058⟩,⟨Z945,(R u101 Z1937 101),(R u57 Z3111 57),Z945⟩⟩,⟨⟨Z182,(R u28 Z1302 28),(R u101 Z2310 101),Z3721⟩,⟨Z504,Z1541,Z2616,Z3966⟩,⟨Z719,Z1785,(R u57 Z2921 57),Z4077⟩,⟨(R u28 Z991 28),(R u112 Z2042 112),(R u127 Z3252 127),(R u28 Z991 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1104 85),(R Z2140 u44 44),Z3341⟩,⟨Z305,Z1393,Z2374,Z3874⟩,⟨Z547,Z1591,Z2664,Z4019⟩,⟨(R u112 Z810 112),Z1845,(R u57 Z2949 57),Z4130⟩⟩,⟨⟨Z87,(R u85 Z1166 85),(R Z2195 u44 44),Z3508⟩,⟨Z429,(R u28 Z1410 28),(R u112 Z2462 112),Z3922⟩,⟨Z593,(R (R Z1658 u92 92) u128 128),(R u37 (R u21 Z2719 21) 37),Z4040⟩,⟨Z883,(R u101 Z1891 101),(R u127 (R u121 Z3038 121) 127),Z883⟩⟩,⟨⟨Z159,(R Z1232 u120 120),Z2259,Z3658⟩,⟨Z489,Z1516,(R u121 (R u114 Z2516 114) 121),Z3944⟩,⟨(R Z665 u69 69),(R u114 Z1755 114),(R u127 Z2850 127),Z4062⟩,⟨Z969,(R u101 Z1941 101),(R u127 (R u121 Z3143 121) 127),Z969⟩⟩,⟨⟨Z187,(R (R Z1336 u92 92) u122 122),(R u101 Z2322 101),Z3737⟩,⟨Z508,Z1545,Z2627,Z3979⟩,⟨Z724,Z1799,(R u57 Z2926 57),Z4094⟩,⟨(R u28 Z1007 28),(R u112 Z2055 112),(R (R u127 Z3260 127) u128 128),(R u28 Z1007 28)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1108 85),Z2150,Z3401⟩,⟨Z334,(R u28 Z1398 28),Z2395,Z3891⟩,⟨Z555,(R u127 Z1597 127),(R u114 Z2675 114),Z4024⟩,⟨Z815,Z1856,(R u57 Z3001 57),Z4152⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1170 85),Z2219,Z3517⟩,⟨(R u65 Z443 65),(R u28 Z1414 28),(R u112 Z2470 112),Z3927⟩,⟨Z604,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2745 85) 101),(R Z4046 u120 120)⟩,⟨(R u114 Z922 114),(R u101 Z1901 101),Z3052,(R u114 Z922 114)⟩⟩,⟨⟨Z172,(R u57 Z1245 57),Z2264,Z3670⟩,⟨Z496,Z1530,(R u114 Z2583 114),Z3951⟩,⟨Z671,Z1760,(R u64 Z2861 64),Z4067⟩,⟨Z979,(R u101 Z1987 101),Z3183,Z979⟩⟩,⟨⟨Z258,(R (R Z1340 u92 92) u122 122),(R u112 Z2356 112),Z3784⟩,⟨Z517,Z1551,Z2642,Z3987⟩,⟨Z772,Z1809,(R u121 Z2935 121),Z4100⟩,⟨(R Z1037 u92 92),(R u57 Z2074 57),(R u64 Z3275 64),(R Z1037 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1112 85),(R Z2167 u122 122),Z3434⟩,⟨Z378,(R u28 Z1402 28),(R u112 Z2413 112),Z3902⟩,⟨Z559,Z1606,Z2682,(R Z4030 u120 120)⟩,⟨Z820,Z1866,(R u57 Z3014 57),Z4157⟩⟩,⟨⟨(R u65 Z129 65),Z1201,(R u112 Z2250 112),Z3570⟩,⟨Z459,(R u85 Z1482 85),(R u112 Z2479 112),Z3933⟩,⟨(R Z615 u92 92),Z1712,Z2768,Z4052⟩,⟨(R u114 Z927 114),(R u101 Z1933 101),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u114 Z927 114)⟩⟩,⟨⟨Z177,(R u121 Z1274 121),(R u112 Z2268 112),Z3712⟩,⟨Z500,Z1537,(R (R u114 Z2592 114) u122 122),Z3959⟩,⟨Z700,Z1773,(R u64 Z2874 64),Z4073⟩,⟨(R Z984 u81 81),(R u101 Z1998 101),(R (R Z3206 u122 122) u128 128),(R Z984 u81 81)⟩⟩,⟨⟨Z286,Z1381,(R u112 Z2366 112),Z3829⟩,⟨Z531,Z1582,Z2646,Z3997⟩,⟨Z778,Z1814,(R u121 Z2939 121),Z4112⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2100 121),(R u64 (R (R Z3288 u48 48) u63 63) 64),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2117,Z3327⟩,⟨(R Z294 u69 69),(R Z1390 u92 92),(R u112 Z2371 112),Z3861⟩,⟨Z544,Z1587,Z2655,Z4013⟩,⟨Z806,(R Z1842 u44 44),(R u121 Z2944 121),Z4122⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1157 85),(R Z2192 u44 44),Z3458⟩,⟨Z404,(R u28 Z1407 28),(R u127 Z2420 127),Z3918⟩,⟨(R u28 Z568 28),(R (R Z1655 u92 92) u128 128),Z2693,Z4037⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z3029 121),Z4165⟩⟩,⟨⟨Z150,Z1222,(R u112 Z2255 112),Z3652⟩,⟨Z477,Z1496,(R (R u112 Z2487 112) u128 128),Z3938⟩,⟨Z622,(R u114 Z1752 114),(R Z2803 u120 120),Z4059⟩,⟨Z959,(R u101 Z1938 101),(R u127 (R u121 Z3132 121) 127),Z959⟩⟩,⟨⟨Z183,Z1313,(R u101 Z2311 101),Z3722⟩,⟨Z505,Z1542,Z2618,Z3971⟩,⟨Z720,Z1796,(R u57 Z2922 57),Z4082⟩,⟨(R u28 Z997 28),(R u112 Z2046 112),(R u127 Z3257 127),(R u28 Z997 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1105 85),(R Z2141 u44 44),Z3351⟩,⟨Z308,(R u28 Z1395 28),Z2375,Z3875⟩,⟨Z548,(R u127 Z1592 127),Z2665,Z4021⟩,⟨(R u112 Z812 112),Z1850,(R u57 Z2952 57),Z4131⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),Z2196,Z3510⟩,⟨(R u65 Z434 65),(R u28 Z1411 28),(R u112 Z2465 112),Z3923⟩,⟨Z595,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z4043⟩,⟨(R Z908 u50 50),(R u101 Z1894 101),(R u121 Z3039 121),(R Z908 u50 50)⟩⟩,⟨⟨Z160,(R Z1233 u120 120),(R u112 Z2260 112),Z3660⟩,⟨Z491,Z1519,(R u114 Z2571 114),Z3945⟩,⟨(R Z668 u69 69),Z1756,Z2851,Z4063⟩,⟨Z970,Z1957,(R u127 (R u121 Z3144 121) 127),Z970⟩⟩,⟨⟨Z189,(R (R Z1337 u92 92) u122 122),Z2325,Z3756⟩,⟨Z510,Z1546,Z2630,Z3981⟩,⟨Z731,Z1800,(R u57 Z2927 57),(R Z4096 u120 120)⟩,⟨Z1012,(R Z2060 u120 120),(R (R u127 Z3261 127) u128 128),Z1012⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1109 85),Z2152,Z3410⟩,⟨Z343,(R u28 Z1399 28),Z2400,Z3895⟩,⟨Z556,(R u127 Z1598 127),(R u114 Z2676 114),Z4027⟩,⟨(R u112 Z816 112),Z1863,(R u57 Z3002 57),(R Z4154 u120 120)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1171 85),Z2220,Z3524⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),(R u112 Z2472 112),Z3928⟩,⟨Z606,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2746 85) 101),Z4047⟩,⟨Z923,(R u101 (R Z1904 u69 69) 101),(R u64 (R u28 Z3070 28) 64),Z923⟩⟩,⟨⟨Z173,(R u121 Z1265 121),Z2265,Z3707⟩,⟨Z497,Z1532,(R (R u114 Z2588 114) u122 122),Z3955⟩,⟨Z694,Z1765,(R u64 Z2867 64),Z4068⟩,⟨Z980,(R u101 Z1988 101),Z3193,Z980⟩⟩,⟨⟨Z261,Z1341,(R u112 Z2358 112),Z3786⟩,⟨Z518,Z1553,Z2643,Z3990⟩,⟨Z774,Z1811,(R u121 Z2936 121),Z4104⟩,⟨(R Z1039 u92 92),(R u57 Z2076 57),(R u64 Z3277 64),(R Z1039 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1128,(R Z2168 u122 122),Z3436⟩,⟨Z379,(R u28 Z1403 28),(R u127 (R u112 Z2414 112) 127),Z3903⟩,⟨Z560,Z1634,Z2683,Z4031⟩,⟨(R u112 Z821 112),Z1867,(R u57 Z3015 57),Z4158⟩⟩,⟨⟨(R u65 Z130 65),Z1213,Z2251,Z3574⟩,⟨Z465,(R u85 Z1487 85),(R (R u112 Z2482 112) u128 128),Z3934⟩,⟨(R Z616 u92 92),Z1723,(R u114 Z2796 114),Z4053⟩,⟨(R u114 Z929 114),(R u101 Z1934 101),(R (R Z3102 u92 92) u122 122),(R u114 Z929 114)⟩⟩,⟨⟨Z178,(R u121 Z1277 121),Z2273,Z3715⟩,⟨Z501,Z1538,(R (R u114 Z2593 114) u122 122),Z3963⟩,⟨Z709,Z1774,Z2882,Z4074⟩,⟨(R Z985 u81 81),(R u101 Z2000 101),(R (R Z3207 u122 122) u128 128),(R Z985 u81 81)⟩⟩,⟨⟨Z289,Z1384,(R u112 Z2367 112),Z3830⟩,⟨Z539,(R u127 Z1583 127),Z2647,Z4003⟩,⟨Z779,Z1815,(R u121 Z2940 121),Z4114⟩,⟨(R u85 Z1060 85),(R u121 Z2102 121),Z3317,(R u85 Z1060 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

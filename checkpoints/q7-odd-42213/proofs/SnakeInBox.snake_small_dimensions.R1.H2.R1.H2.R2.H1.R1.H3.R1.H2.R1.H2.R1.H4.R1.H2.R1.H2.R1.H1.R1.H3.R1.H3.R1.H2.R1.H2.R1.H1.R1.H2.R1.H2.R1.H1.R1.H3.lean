import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2611504 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441021) (lf 57349) (lf 57349)) (lf 11342766245) (lf 5167947789) (lf 958547)) (node (node (lf 86321394720901) (lf 98966650126366) (lf 86321394720901) (lf 86321394720901)) (lf 11879686313) (lf 119311307530437) (lf 16980599003)) (node (node (lf 3691192327) (lf 117659824472116) (lf 3691192327) (lf 3691192327)) (lf 68723570860061) (lf 68725718556701) (lf 3375385)) (node (node (lf 10625756950164884652048) (lf 138552827412566) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 117111478853765) (lf 13208364209916567142438) (lf 3539273))) (node (node (node (lf 1409359877) (lf 109960827043856) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 7449862223) (lf 2023635)) (node (node (lf 927837191354318991) (lf 11275624488) (lf 927837191354318991) (lf 927837191354318991)) (lf 11363464594523139899412) (lf 1108004270019068102) (lf 139105000128700)) (node (node (lf 1269787) (lf 15772074038) (lf 1269787) (lf 1269787)) (lf 103915996946589) (lf 140202833862875) (lf 3326247)) (node (node (lf 15100813457) (lf 16643981419) (lf 15100813457) (lf 15100813457)) (lf 127008023060679) (lf 66528037642313) (lf 3490135))) (node (node (node (lf 73735) (lf 10201096216) (lf 73735) (lf 73735)) (lf 15906218149) (lf 62127843418185) (lf 16712114357)) (node (node (lf 1220629) (lf 15435874339) (lf 1220629) (lf 1220629)) (lf 12819292327) (lf 136903762026697) (lf 8523849841)) (node (node (lf 33537319477269) (lf 917571) (lf 33537319477269) (lf 33537319477269)) (lf 12819226783) (lf 1843297) (lf 3309875)) (node (lf 11342749829) (lf 12101532526851584983048) (lf 1007723) (lf 3228003))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 14430150867) (lf 16577650871)) (node (node (lf 117110136283283) (lf 13087604776) (lf 117110136283283) (lf 117110136283283)) (lf 4228358203) (lf 8255168603) (lf 3293443)) (node (node (lf 6375612447) (lf 139651399532616) (lf 6375612447) (lf 6375612447)) (lf 565315) (lf 15906709669) (lf 3277117)) (node (lf 127005338443943) (lf 745551) (lf 69826438291535) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (lf 483373) (lf 15906513101) (lf 1007667)) (node (node (lf 112711552966797) (lf 109961766567966) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 1098997070630109332) (lf 9372081034554964132026)) (node (node (lf 5838921747) (lf 12080513076) (lf 5838921747) (lf 5838921747)) (lf 11658900734477227884572) (lf 69825498701915) (lf 3522841)) (node (node (lf 10805829785) (lf 15772418144) (lf 10805829785) (lf 10805829785)) (lf 7822338331541218279556) (lf 131407143297191) (lf 3260747))) (node (node (node (lf 4630683653) (lf 15771762704) (lf 4630683653) (lf 4630683653)) (lf 4094042157) (lf 16040730831) (lf 1859795)) (node (node (lf 82209907356971112272592904) (lf 12215148598) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11363716799950764670996) (lf 119311441764553) (lf 8523833439)) (node (node (lf 87421711769747) (lf 139650191573046) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 123710025162911) (lf 3506473)) (node (node (lf 417827) (lf 17046683755) (lf 417827) (lf 417827)) (lf 118211393151111) (lf 16712016103) (lf 3277149))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 8707709976289488437388) (lf 101553901350691461298487312) (lf 2007253)) (node (node (lf 29139004497941) (lf 1925283) (lf 29139004497941) (lf 29139004497941)) (lf 1499289) (lf 123709622395033) (lf 8523751521)) (node (node (lf 85837127663781805736280084) (lf 16912449603) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866527) (lf 12986944728738600452128) (lf 3473717)) (node (lf 12148056197) (lf 119310502125765) (lf 2056427) (lf 3408231))) (node (node (node (lf 79790579942186610048679940) (lf 13087506460) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040583343) (lf 14430134419) (lf 16712114393)) (node (node (lf 117110136316053) (lf 123156577386536) (lf 117110136316053) (lf 117110136316053)) (lf 8254906427) (lf 14698569883) (lf 3514795)) (node (node (lf 8191210140627843104910) (lf 14227955796) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1614019) (lf 1099008067021586596) (lf 3350935)) (node (lf 127005338427527) (lf 1695949) (lf 110621361574202983892762670) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 1204359) (lf 1204359)) (lf 483363) (lf 15906480269) (lf 13651140117477859147826)) (node (node (lf 9961593105864873598982) (lf 126454441230366) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 92484965266054652776169490) (lf 1761367) (lf 68727731888189)) (node (node (lf 10256777044239291924486) (lf 12214362166) (lf 10256777044239291924486) (lf 10256777044239291924486)) (lf 139100906021045) (lf 69825498701903) (lf 3178785)) (node (node (lf 15100813471) (lf 139653010145376) (lf 15100813471) (lf 15100813471)) (lf 56630687899719) (lf 9076870067985174806694) (lf 3375445))) (node (node (node (lf 11074084997) (lf 139647641436176) (lf 11074084997) (lf 11074084997)) (lf 4094009357) (lf 13893165199) (lf 8121131093)) (node (node (lf 7674638247921714299016) (lf 13422362659) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148056213) (lf 136904298930391) (lf 140204578824383)) (node (node (lf 120409073901723) (lf 14228676692) (lf 120409073901723) (lf 120409073901723)) (lf 11732412989545260630046) (lf 140202699612375) (lf 3244331)) (node (node (lf 1466531) (lf 17046683760) (lf 1466531) (lf 1466531)) (lf 8486466157489704943750) (lf 136904835915945) (lf 3277151))) (node (node (node (lf 13356032135) (lf 15771828248) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 123709085556881) (lf 16712130791)) (node (node (lf 46732801155093) (lf 16644333688) (lf 46732801155093) (lf 46732801155093)) (lf 1482905) (lf 8265118743802991411352) (lf 8121098337)) (node (node (lf 103914654638229) (lf 116561655005256) (lf 103914654638229) (lf 103914654638229)) (lf 140200551768223) (lf 123709958062240) (lf 3408183)) (node (lf 56628003282983) (lf 8560262142083443769540) (lf 16980484269) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 123155772080156) (lf 92918464454789) (lf 92918464454789)) (lf 26941189333009) (lf 51132995625029) (lf 8523849851)) (node (node (lf 6641530511650192507012) (lf 136350717116456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685107379) (lf 68725718605909) (lf 3211529)) (node (node (lf 18144022470681) (lf 138552693194836) (lf 18144022470681) (lf 18144022470681)) (lf 1613893) (lf 1099008067021340836) (lf 3293509)) (node (lf 26940786663461) (lf 1794255) (lf 140203773255855) (lf 3506553)))) (node (node (node (node (lf 1597587) (lf 98965710602256) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 6376005711) (lf 2007251)) (node (node (lf 113810124972175) (lf 136350046027806) (lf 113810124972175) (lf 113810124972175)) (lf 6863008549520194945170) (lf 122610110881991) (lf 114852565098911132447113276)) (node (node (lf 1261025489527668744) (lf 117659958689846) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16980091061) (lf 52232641437727) (lf 3260709)) (node (node (lf 15100813469) (lf 138553901154406) (lf 15100813469) (lf 15100813469)) (lf 98531217785703672605851654) (lf 62129454243881) (lf 3490133))) (node (node (node (lf 11074183301) (lf 10939990040) (lf 11074183301) (lf 11074183301)) (lf 11879686285) (lf 1712209) (lf 7852433461)) (node (node (lf 221203) (lf 14362001443) (lf 221203) (lf 221203)) (lf 3691405351) (lf 136903762043033) (lf 1148555359906676926)) (node (node (lf 981886983952629915) (lf 15033983072) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325179) (lf 122609976598687) (lf 3522861)) (node (lf 29139809902597) (lf 44535120453641) (lf 1117020816129196200) (lf 3490145))) (node (node (node (lf 40134925950983) (lf 139648178307096) (lf 40134925950983) (lf 40134925950983)) (lf 91277957943850287122137102) (lf 1728595) (lf 17114783959)) (node (node (lf 83417800140907063963435012) (lf 17046986878) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 2039977) (lf 6376104027) (lf 3195139)) (node (node (lf 846764701413228684) (lf 13422649416) (lf 846764701413228684) (lf 846764701413228684)) (lf 1548465) (lf 1859683) (lf 3359035)) (node (lf 56628540203047) (lf 8560262142083443753096) (lf 1957999) (lf 3457393))) (node (node (node (lf 7379454317793767399558) (lf 139648446742556) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 62125695639569) (lf 12544308438262509879316) (lf 8523833403)) (node (node (lf 3691192339) (lf 12080144436) (lf 3691192339) (lf 3691192339)) (lf 16845856923) (lf 53332555767837) (lf 3244303)) (node (node (lf 53328528777241) (lf 14362173526) (lf 53328528777241) (lf 53328528777241)) (lf 11953868503918561476612) (lf 61029808136231) (lf 3375433)) (node (lf 10920940892388331929636) (lf 5436448837) (lf 7584210993) (lf 3277179))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 286725) (lf 286725)) (lf 11879653543) (lf 7315628109) (lf 958515)) (node (node (lf 112709673787525) (lf 100066161770526) (lf 112709673787525) (lf 112709673787525)) (lf 11879686289) (lf 119311307415701) (lf 16980598971)) (node (node (lf 5838675975) (lf 123157382692916) (lf 5838675975) (lf 5838675975)) (lf 33538661785629) (lf 105181121531399715726917660) (lf 3408153)) (node (node (lf 10625756950164884619280) (lf 139652339056726) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 14295867589) (lf 131407277777095) (lf 3162443))) (node (node (node (lf 2483101701) (lf 116557896908816) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 6375989263) (lf 2056419)) (node (node (lf 927837191354310790) (lf 12080021539) (lf 927837191354310790) (lf 927837191354310790)) (lf 11363716799950764785700) (lf 1108007568621101254) (lf 139105000063164)) (node (node (lf 32437673631771) (lf 12214730806) (lf 32437673631771) (lf 32437673631771)) (lf 139100905971885) (lf 123710025195679) (lf 3375401)) (node (node (lf 1335331) (lf 16644923512) (lf 1335331) (lf 1335331)) (lf 118210990497927) (lf 66528037642281) (lf 3539287))) (node (node (node (lf 4764803079) (lf 13087473688) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 62128917192777) (lf 2072821)) (node (node (lf 46730922074131) (lf 15436374118) (lf 46730922074131) (lf 46730922074131)) (lf 1107989974220161190) (lf 119311307448473) (lf 8523849825)) (node (node (lf 51129505521685) (lf 1597552) (lf 51129505521685) (lf 51129505521685)) (lf 17114325167) (lf 6510338141) (lf 3375413)) (node (lf 99517413499013) (lf 12101532530700077023240) (lf 1941739) (lf 3309923))) (node (node (node (lf 40133852274697) (lf 98966515908636) (lf 40133852274697) (lf 40133852274697)) (lf 11745419407) (lf 14698586323) (lf 2039929)) (node (node (lf 86321931657349) (lf 109962437656616) (lf 86321931657349) (lf 86321931657349)) (lf 4094124083) (lf 8255135771) (lf 3326211)) (node (node (lf 855771900802187406) (lf 117661971955796) (lf 855771900802187406) (lf 855771900802187406)) (lf 581699) (lf 15637979301) (lf 3309885)) (node (lf 127005875314855) (lf 745539) (lf 69826438291503) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 1204357) (lf 1204357)) (lf 876589) (lf 14027432077) (lf 811091)) (node (node (lf 918828891648401540) (lf 116558836432926) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 9002984002601856041108) (lf 2072701)) (node (node (lf 5838725127) (lf 136351522422836) (lf 5838725127) (lf 5838725127)) (lf 12685107381) (lf 53332690001999) (lf 3277083)) (node (node (lf 123705863954585) (lf 15033303136) (lf 123705863954585) (lf 123705863954585)) (lf 1630279) (lf 9076870068535266394310) (lf 3293515))) (node (node (node (lf 4630814725) (lf 9664593936) (lf 4630814725) (lf 4630814725)) (lf 4094009381) (lf 14027448463) (lf 1728691)) (node (node (lf 82209907429028706310520840) (lf 1597475) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 12148170917) (lf 136903762043093) (lf 69827243532351)) (node (node (lf 102815008792731) (lf 13422362691) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705591) (lf 140202833862863) (lf 3522857)) (node (node (lf 811043) (lf 17047576702) (lf 811043) (lf 811043)) (lf 127008023044231) (lf 15638257865) (lf 3293533))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 123709085573321) (lf 2007221)) (node (node (lf 46731190542357) (lf 917539) (lf 46731190542357) (lf 46731190542357)) (lf 2039991) (lf 136904298930329) (lf 8389599345)) (node (node (lf 85837127663781805736280076) (lf 16913031292) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 105015642808479) (lf 123710025179297) (lf 3506485)) (node (lf 6641602578041397330052) (lf 119311039013063) (lf 1941613) (lf 3457383))) (node (node (node (lf 79791760533807327459983364) (lf 109961632350236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040452239) (lf 14698569875) (lf 16712016089)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (lf 8254873627) (lf 16846119067) (lf 3547567)) (node (node (lf 999903581619609742) (lf 15772319828) (lf 999903581619609742) (lf 999903581619609742)) (lf 1630403) (lf 1062977070576468132) (lf 3547567)) (node (lf 127005875298439) (lf 1679555) (lf 140203773452495) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 86871082516496) (lf 1335431) (lf 1335431)) (lf 876603) (lf 1062963875027648652) (lf 2023669)) (node (node (lf 87420906365063) (lf 10604077086) (lf 87420906365063) (lf 87420906365063)) (lf 12550856883) (lf 6376054855) (lf 8389501021)) (node (node (lf 1253401) (lf 13087719478) (lf 1253401) (lf 1253401)) (lf 139100906021021) (lf 69825364451415) (lf 3211553)) (node (node (lf 10805813401) (lf 15435915366) (lf 10805813401) (lf 10805813401)) (lf 47833655336967) (lf 1908841) (lf 3391829))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 7315234829) (lf 16040845519) (lf 8121131061)) (node (node (lf 7674638256168252850316) (lf 13423108168) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 103915996881045) (lf 123709622509721) (lf 1148555360443678942)) (node (node (lf 120409073868947) (lf 14362001475) (lf 120409073868947) (lf 120409073868947)) (lf 11732696719070832476190) (lf 122610245099679) (lf 3260715)) (node (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (lf 1646665) (lf 16712016073) (lf 3318163))) (node (node (node (lf 891803995215036551) (lf 10201464856) (lf 891803995215036551) (lf 891803995215036551)) (lf 3154436111) (lf 123709085524113) (lf 16712130775)) (node (node (lf 46731190509573) (lf 16912449571) (lf 46731190509573) (lf 46731190509573)) (lf 2039989) (lf 9150562459341049888920) (lf 1729451534465237088)) (node (node (lf 6936696433977169445004) (lf 117661166649416) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1564861) (lf 123709957996704) (lf 3473719)) (node (lf 30239321546759) (lf 7969930299079227113608) (lf 15906480301) (lf 3285391))) (node (node (node (lf 92919001325701) (lf 10469900316) (lf 92919001325701) (lf 92919001325701)) (lf 62125695688745) (lf 51132995510293) (lf 8389615707)) (node (node (lf 7822230220957885309074) (lf 138549740404776) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12685107355) (lf 51133398294557) (lf 3178765)) (node (node (lf 18144022437905) (lf 139652204838996) (lf 18144022437905) (lf 18144022437905)) (lf 46734412161093) (lf 1892455) (lf 3342661)) (node (lf 22542605918217) (lf 1794243) (lf 1076488969238724782) (lf 3539321)))) (node (node (node (node (lf 873787397950718084) (lf 100065222246416) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 6375989319) (lf 2007219)) (node (node (lf 96217938911367) (lf 138549069316126) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 9076798002144061571270) (lf 139105067180221)) (node (node (lf 14563877013) (lf 123157516910646) (lf 14563877013) (lf 14563877013)) (lf 12684992669) (lf 69825364418591) (lf 3309861)) (node (node (lf 10805780625) (lf 139653412798566) (lf 10805780625) (lf 10805780625)) (lf 118211393167559) (lf 66527500755017) (lf 3539285))) (node (node (node (lf 13221666949) (lf 92369177608216) (lf 13221666949) (lf 13221666949)) (lf 15906250925) (lf 53331750412361) (lf 16980582645)) (node (node (lf 10403094675) (lf 14362632278) (lf 10403094675) (lf 10403094675)) (lf 4228309031) (lf 123709622493385) (lf 1148553160883421374)) (node (node (lf 981886983818403986) (lf 15435874371) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819292335) (lf 140202699579551) (lf 3522863)) (node (lf 10773096719422698307588) (lf 44535120437257) (lf 893035) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 86871887822876) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 5839167571) (lf 17114783927)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 2039961) (lf 8255152219) (lf 3227907)) (node (node (lf 846763051944411276) (lf 13422690376) (lf 846763051944411276) (lf 846763051944411276)) (lf 1548449) (lf 13060772241828601151522) (lf 3522875)) (node (lf 56628540137479) (lf 647245) (lf 69826572574823) (lf 3482023))) (node (node (node (lf 7379454317793767399556) (lf 10603487262) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 11216124826914795126800) (lf 12544308434414017740820) (lf 8255135803)) (node (node (lf 5838675987) (lf 13087703092) (lf 5838675987) (lf 5838675987)) (lf 1548349) (lf 68725987057693) (lf 3522833)) (node (node (lf 53328528777233) (lf 15772336214) (lf 53328528777233) (lf 53328528777233)) (lf 117111747322053) (lf 13208364209916567371846) (lf 3408201)) (node (lf 10920940888539839889416) (lf 6241787981) (lf 7583965233) (lf 3342715))))) (node (node (node (node (node (lf 548869) (lf 3359103) (lf 548869) (lf 548869)) (lf 8560081976655523119240) (lf 7315496973) (lf 1007715)) (node (node (lf 95118293082253) (lf 10603749406) (lf 95118293082253) (lf 95118293082253)) (lf 797232803100295312) (lf 1098997070630109380) (lf 17114816731)) (node (node (lf 5838921753) (lf 126455917625396) (lf 5838921753) (lf 5838921753)) (lf 68723570810925) (lf 1826911) (lf 3473689)) (node (node (lf 88521357631641) (lf 126458870415456) (lf 88521357631641) (lf 88521357631641)) (lf 117111747289221) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 4630585349) (lf 117657408552976) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 14027448519) (lf 2056403)) (node (node (lf 1187857) (lf 12080930868) (lf 1187857) (lf 1187857)) (lf 11363716799950764785684) (lf 1108007568553951430) (lf 139104597409980)) (node (node (lf 10404368998033204142098) (lf 136351656640566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100905971869) (lf 123710025162959) (lf 3408169)) (node (node (lf 303139) (lf 16912449643) (lf 303139) (lf 303139)) (lf 127007083520135) (lf 62129453998121) (lf 3178845))) (node (node (node (lf 319495) (lf 109961363914776) (lf 319495) (lf 319495)) (lf 15906349229) (lf 53331750363153) (lf 16980549845)) (node (node (lf 46731190509587) (lf 1925155) (lf 46731190509587) (lf 46731190509587)) (lf 1499317) (lf 136903762026649) (lf 8523817073)) (node (node (lf 51131384602653) (lf 16643981379) (lf 51131384602653) (lf 51131384602653)) (lf 17114325151) (lf 53332690051105) (lf 3391797)) (node (lf 12148121765) (lf 12101532530700077006856) (lf 1958123) (lf 3342691))) (node (node (node (lf 40134926016521) (lf 100066027552796) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 14295916691) (lf 206716307144808)) (node (node (lf 117108525703317) (lf 116559507521576) (lf 117108525703317) (lf 117108525703317)) (lf 8254890043) (lf 14967070931) (lf 3350935)) (node (node (lf 999887088878043278) (lf 123159530176596) (lf 999887088878043278) (lf 999887088878043278)) (lf 680003) (lf 15906414757) (lf 3211583)) (node (lf 127004935774343) (lf 876635) (lf 110620845065368920025317422) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 3342721) (lf 1335429) (lf 1335429)) (lf 483375) (lf 15906480325) (lf 811059)) (node (node (lf 918828892453732493) (lf 117658348077086) (lf 918828892453732493) (lf 918828892453732493)) (lf 3557187603) (lf 1098995421161226388) (lf 8389615709)) (node (node (lf 5838921759) (lf 138550545711156) (lf 5838921759) (lf 5838921759)) (lf 12685107357) (lf 69825498701911) (lf 3490077)) (node (node (lf 10805829777) (lf 136354475212896) (lf 10805829777) (lf 10805829777)) (lf 47834058006599) (lf 9076870068535266394278) (lf 3342667))) (node (node (node (lf 9463472261) (lf 136349106503696) (lf 9463472261) (lf 9463472261)) (lf 3020201997) (lf 14966972615) (lf 9224480056518695862450)) (node (node (lf 82209907429036952849072140) (lf 1335363) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058213) (lf 119311441764505) (lf 69826438225983)) (node (node (lf 120407194837147) (lf 13423370312) (lf 120407194837147) (lf 120407194837147)) (lf 69823216672815) (lf 123710025097375) (lf 3162411)) (node (node (lf 1351843) (lf 16643981424) (lf 1351843) (lf 1351843)) (lf 7896134315035445444742) (lf 15638257833) (lf 3342685))) (node (node (node (lf 11208351879) (lf 126454038577176) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 123709085573265) (lf 16443416757)) (node (node (lf 29138736029701) (lf 1335408) (lf 29138736029701) (lf 29138736029701)) (lf 16711606425) (lf 136903761928345) (lf 8389599329)) (node (node (lf 85837127663780156267462668) (lf 17046683715) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 140200551833775) (lf 123709958062288) (lf 3522869)) (node (lf 1368103) (lf 114912455614601) (lf 13429788191944845393964) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 116558702215196) (lf 84122371432583) (lf 84122371432583)) (lf 8781505959783715618958) (lf 8043744303020015894674) (lf 1121531563521933528)) (node (node (lf 117108525670533) (lf 11275165736) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558541550665754) (lf 1126021967331868826) (lf 3383707)) (node (node (lf 999903581552459918) (lf 14227996756) (lf 999903581552459918) (lf 999903581552459918)) (lf 1728707) (lf 1099005867595432100) (lf 3178821)) (node (lf 6715398561535624495238) (lf 1794253) (lf 140203773452463) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 10939924496) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 1695823) (lf 2056437)) (node (node (lf 96216999387271) (lf 15771877406) (lf 96216999387271) (lf 96216999387271)) (lf 12282388627) (lf 1540282755446358086) (lf 8389500989)) (node (node (lf 2214797333) (lf 109963377180726) (lf 2214797333) (lf 2214797333)) (lf 12685058221) (lf 52232909938719) (lf 3244321)) (node (node (lf 123705863938201) (lf 15435956326) (lf 123705863938201) (lf 123705863938201)) (lf 56629748359175) (lf 66528037642343) (lf 3424597))) (node (node (node (lf 11074117765) (lf 86871619387416) (lf 11074117765) (lf 11074117765)) (lf 90673421238059478307602444) (lf 14966972559) (lf 8389566549)) (node (node (lf 7674638256168252850312) (lf 14227767331) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857884217955877012) (lf 136903762043081) (lf 1148555360443678910)) (node (node (lf 837756402579759250) (lf 14362894422) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325111) (lf 140202699612319) (lf 3309867)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (lf 44535120453701) (lf 16712016041) (lf 3342687))) (node (node (node (lf 1122313) (lf 136349643374616) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 1008921229322191048) (lf 16712130743)) (node (node (lf 46732801187861) (lf 16912769148) (lf 46732801187861) (lf 46732801187861)) (lf 16711590057) (lf 9150593986187708924056) (lf 3162371)) (node (node (lf 720662262378037388) (lf 123158724870216) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819341473) (lf 1013431976446263456) (lf 3506487)) (node (lf 56628540153895) (lf 8560262138234951729288) (lf 139104127393965) (lf 3342703))) (node (node (node (lf 110511187370117) (lf 136349911810076) (lf 110511187370117) (lf 110511187370117)) (lf 26941055115281) (lf 12544308438262509879364) (lf 8389615675)) (node (node (lf 7822230218758660702340) (lf 139649252048936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819325107) (lf 53332555767885) (lf 3244301)) (node (node (lf 53328528793625) (lf 123159664394326) (lf 53328528793625) (lf 53328528793625)) (lf 46734143692805) (lf 61029808365639) (lf 3293511)) (node (lf 26940786663433) (lf 1053962173398220994) (lf 1144045712696787118) (lf 3187075)))) (node (node (node (node (lf 1089541) (lf 9664225296) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 7449731143) (lf 2056439)) (node (node (lf 113811198828687) (lf 139648580960286) (lf 113811198828687) (lf 113811198828687)) (lf 29140480991253) (lf 999917878962176198) (lf 139105000128748)) (node (node (lf 14563877001) (lf 126456051843126) (lf 14563877001) (lf 14563877001)) (lf 16980091053) (lf 105785658228184424664121374) (lf 3211559)) (node (node (lf 123705863905425) (lf 917611) (lf 123705863905425) (lf 123705863905425)) (lf 127007486189767) (lf 66527500754985) (lf 3359063))) (node (node (node (lf 13221798021) (lf 98966247473176) (lf 13221798021) (lf 13221798021)) (lf 12684992677) (lf 62127843434569) (lf 2040053)) (node (node (lf 12013756563) (lf 15033172003) (lf 12013756563) (lf 12013756563)) (lf 1396149973036711974) (lf 136904298930389) (lf 9408965512754617893054)) (node (node (lf 981886983952621714) (lf 15436636262) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819292319) (lf 140202699514015) (lf 3211569)) (node (lf 10773132750418740527108) (lf 12101532530700077023300) (lf 909419) (lf 3539297))) (node (node (node (lf 40133852209157) (lf 10469269532) (lf 40133852209157) (lf 40133852209157)) (lf 11879702671) (lf 6107603027) (lf 16577781975)) (node (node (lf 117108257235091) (lf 100066832859176) (lf 117108257235091) (lf 117108257235091)) (lf 16711491737) (lf 6241869851) (lf 3252619)) (node (node (lf 846764701413179532) (lf 136352864600136) (lf 846764701413179532) (lf 846764701413179532)) (lf 104466222547104) (lf 1892579) (lf 3178813)) (node (lf 88858040197222780681601030) (lf 745549) (lf 62129856897103) (lf 3539313))) (node (node (node (lf 9887797121270329483268) (lf 10940039198) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702697) (lf 102762974726246480931749908) (lf 114248139091603012690067514)) (node (node (lf 3691241497) (lf 109963242962996) (lf 3691241497) (lf 3691241497)) (lf 33539064504349) (lf 68725718556749) (lf 3178773)) (node (node (lf 53328528744465) (lf 14362214486) (lf 53328528744465) (lf 53328528744465)) (lf 13758963909) (lf 13208364209916567371814) (lf 3457353)) (node (lf 10920940892388331929608) (lf 6241755205) (lf 111225344864161882050265136) (lf 3391869))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3383707) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 14027432133) (lf 1007699)) (node (node (lf 112711552868493) (lf 13087522846) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 972894631594852500) (lf 17114816699)) (node (node (lf 5838725139) (lf 12080472116) (lf 5838725139) (lf 5838725139)) (lf 68723570810909) (lf 53332690034775) (lf 3490073)) (node (node (lf 10805829789) (lf 15033262176) (lf 10805829789) (lf 10805829789)) (lf 14295801989) (lf 127008828350631) (lf 3244363))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 3288703013) (lf 14966989007) (lf 2056371)) (node (node (lf 44531361898505) (lf 12214255651) (lf 44531361898505) (lf 44531361898505)) (lf 11363716796102272647188) (lf 123709622509781) (lf 2089087)) (node (node (lf 10404369013426501148690) (lf 138550679928886) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100905906333) (lf 140202833862871) (lf 3457321)) (node (node (lf 319523) (lf 16913358972) (lf 319523) (lf 319523)) (lf 127008023109831) (lf 66527500509225) (lf 3244381))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (lf 15906218125) (lf 62127843385361) (lf 16980549813)) (node (node (lf 46732801122323) (lf 1335403) (lf 46732801122323) (lf 46732801122323)) (lf 1499305) (lf 136904298930377) (lf 8523817057)) (node (node (lf 85835946946058649289785356) (lf 16644595832) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 140200551866551) (lf 6510321697) (lf 3424565)) (node (lf 11611185285) (lf 114912455614661) (lf 1925347) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 10469531676) (lf 40134926082057) (lf 40134926082057)) (lf 12819226767) (lf 14698602707) (lf 16712130793)) (node (node (lf 117108257235077) (lf 117659019165736) (lf 117108257235077) (lf 117108257235077)) (lf 4228341787) (lf 14967070875) (lf 3416479)) (node (node (lf 999903581619609754) (lf 126458065109076) (lf 999903581619609754) (lf 999903581619609754)) (lf 811075) (lf 1099008067021586628) (lf 3277119)) (node (lf 127005875364007) (lf 12175328519692063703106) (lf 110621361578709332567638062) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 83572547584016) (lf 1597573) (lf 1597573)) (lf 876591) (lf 13758931085) (lf 679987)) (node (node (lf 918828892453707908) (lf 123155906297886) (lf 918828892453707908) (lf 918828892453707908)) (lf 3959873587) (lf 1098997070629994644) (lf 8389615677)) (node (node (lf 5838921735) (lf 139650057355316) (lf 5838921735) (lf 5838921735)) (lf 16980091067) (lf 53332690001951) (lf 3522845)) (node (node (lf 123705863954577) (lf 138553498501216) (lf 123705863954577) (lf 123705863954577)) (lf 56630151028807) (lf 9076843046387410583718) (lf 3211601))) (node (node (node (lf 10000343173) (lf 138548129792016) (lf 10000343173) (lf 10000343173)) (lf 7315234853) (lf 16040714439) (lf 8389599349)) (node (node (lf 6493974569610265067656) (lf 1597603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685058197) (lf 123709622509769) (lf 14093884496544365527102)) (node (node (lf 120407060603027) (lf 14227767363) (lf 120407060603027) (lf 120407060603027)) (lf 69823216672799) (lf 140202833862815) (lf 3195179)) (node (node (lf 1368227) (lf 16912449648) (lf 1368227) (lf 1368227)) (lf 8486430125394151096454) (lf 136904835915977) (lf 3211615))) (node (node (node (lf 13355835527) (lf 10201423896) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 123709085556937) (lf 17114800375)) (node (node (lf 46730922074117) (lf 16643981347) (lf 46730922074117) (lf 46730922074117)) (lf 1482921) (lf 9150593986187843240136) (lf 8389533793)) (node (node (lf 85837127663781805736230924) (lf 17047249022) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 140200551833759) (lf 1013431976446263456) (lf 3359031)) (node (lf 30239724216359) (lf 128107668971721) (lf 16980484301) (lf 3539303))) (node (node (node (lf 110511187370119) (lf 117658213859356) (lf 110511187370119) (lf 110511187370119)) (lf 1450033) (lf 1744981) (lf 2056315)) (node (node (lf 117110136348821) (lf 11275206696) (lf 117110136348821) (lf 117110136348821)) (lf 12819341499) (lf 53332555817045) (lf 3178761)) (node (node (lf 1318945) (lf 136353669906516) (lf 1318945) (lf 1318945)) (lf 1859779) (lf 1099008066618687652) (lf 3260741)) (node (lf 1384489) (lf 1695939) (lf 131407143362735) (lf 3473785)))) (node (node (node (node (lf 1335443) (lf 92368640737296) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 5436465223) (lf 2007267)) (node (node (lf 96217938927759) (lf 10604118046) (lf 96217938927759) (lf 96217938927759)) (lf 12550824083) (lf 119311441748167) (lf 8389369917)) (node (node (lf 1677893641) (lf 116560447045686) (lf 1677893641) (lf 1677893641)) (lf 12685058205) (lf 69825364418639) (lf 3178789)) (node (node (lf 10805813393) (lf 136354877866086) (lf 10805813393) (lf 10805813393)) (lf 56630687948871) (lf 62129454243913) (lf 3473749))) (node (node (node (lf 13221601413) (lf 10200834072) (lf 13221601413) (lf 13221601413)) (lf 11879686309) (lf 16040714383) (lf 8389566517)) (node (node (lf 172051) (lf 14228414548) (lf 172051) (lf 172051)) (lf 1499191) (lf 119311441666201) (lf 1148555360443547838)) (node (node (lf 981871590655615122) (lf 15033172035) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325087) (lf 140202699579599) (lf 3326251)) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (lf 40136939708425) (lf 15638012073) (lf 3408225))) (node (node (node (lf 22541666164743) (lf 138548666662936) (lf 22541666164743) (lf 22541666164743)) (lf 7449600047) (lf 941365585509941392) (lf 17114783975)) (node (node (lf 46732801122309) (lf 17046683683) (lf 46732801122309) (lf 46732801122309)) (lf 1384601) (lf 1794139) (lf 3187075)) (node (node (lf 846764701413228692) (lf 126457259802696) (lf 846764701413228692) (lf 846764701413228692)) (lf 1564833) (lf 123709555343520) (lf 3522871)) (node (lf 56627600613383) (lf 8560262142083443769480) (lf 1135037413930401964) (lf 3375473))) (node (node (node (lf 110512261243017) (lf 138548935098396) (lf 110512261243017) (lf 110512261243017)) (lf 62125695672361) (lf 12544200348022960848916) (lf 8523833435)) (node (node (lf 7822230220957885309060) (lf 100067638165556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12550824091) (lf 68725987057749) (lf 3211535)) (node (node (lf 18143888220177) (lf 126458199326806) (lf 18143888220177) (lf 18143888220177)) (lf 11953832472922519257092) (lf 56631493189671) (lf 3342663)) (node (lf 26940786647049) (lf 1679437) (lf 7584211025) (lf 3219847)))) (node (node (node (node (lf 872488965) (lf 13087408144) (lf 872488965) (lf 872488965)) (lf 1433763) (lf 5302181903) (lf 2023651)) (node (node (lf 927837190414786694) (lf 11274616867) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661720085) (lf 1108007568621101266) (lf 1139548161054703804)) (node (node (lf 972865490711117960) (lf 12214689846) (lf 972865490711117960) (lf 972865490711117960)) (lf 16980091037) (lf 123710025195735) (lf 3227943)) (node (node (lf 15100813465) (lf 1925232) (lf 15100813465) (lf 15100813465)) (lf 113812943986823) (lf 57731273269289) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 100065759117336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11611185293) (lf 62128917192783) (lf 16712114389)) (node (node (lf 14161240211) (lf 15033720928) (lf 14161240211) (lf 14161240211)) (lf 12282388647) (lf 123709622493337) (lf 8523849849)) (node (node (lf 1286173) (lf 1925187) (lf 1286173) (lf 1286173)) (lf 17114325175) (lf 8265145767599913156766) (lf 3277107)) (node (lf 11611218085) (lf 99135754491495030974873608) (lf 876643) (lf 3162467))) (node (node (node (lf 40134925950981) (lf 10940022812) (lf 40134925950981) (lf 40134925950981)) (lf 16040468655) (lf 5704933395) (lf 16577781943)) (node (node (lf 117108525670547) (lf 11274838056) (lf 117108525670547) (lf 117108525670547)) (lf 1116992775226982552) (lf 6376087635) (lf 3260675)) (node (node (lf 1302559) (lf 138551887888456) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 15906709701) (lf 3244349)) (node (lf 88859811120685952352403462) (lf 876621) (lf 62129856897071) (lf 3359091))) (node (node (node (lf 9887797121271134789636) (lf 92369580261406) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702673) (lf 12544308438262509764628) (lf 17114833147)) (node (node (lf 5838725145) (lf 116560312827956) (lf 5838725145) (lf 5838725145)) (lf 68723570860085) (lf 51132995575837) (lf 3277079)) (node (node (lf 10625756950164884652056) (lf 136353804124246) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14295834821) (lf 13208337187768711561254) (lf 3490121)) (node (lf 10920940892388331913224) (lf 7315497029) (lf 958563) (lf 3416479))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125233ec5c10cf9 0x165449149b98722 0xd0c11249bb923a 0x103c04549bd8672) (w 0x1a9430a86a2937f 0x1a9606882a48d47 0x126a4e0c2890c72 0x1e724e1c6590a6e)) (q (w 0x201c3a749c5900e 0x1ff63ff87fc938f 0x15ae2b586170ae1 0x85419681cf0579) (w 0x1b7438b87310376 0x1c36a86db0dae 0x2726135809e8ae3 0x272e31086250d65))) (q (q (w 0x5540ae82f30279 0x123c30c8486939b 0x1a743128488890f 0x19fc34e448f8c8a) (w 0x11e24e8c645139f 0x196424f49d388b6 0x2016403880493ab 0x127624e86210945)) (q (w 0xa92251c5250736 0xa4c09d49d78192 0x18ec4e74295852a 0x2766486890f139f) (w 0x226a4edc61d0d39 0x8924eec98f0322 0x255219bc3370682 0x25724efc4cd0996)))) (q (q (q (w 0x277e4ef898d0992 0x215442284c71095 0x19fc35049df93be 0x1e74403879093c3) (w 0x26340c8889893c7 0xb6c16b88f093cb 0x67c0c4888e93cf 0xc6432389e093d3)) (q (w 0x12544f1847a93d7 0x18424f1c45b0c62 0x19b23efc6ed0fbe 0x18fc33649ed8c76) (w 0x27c6297855093df 0x130c4b249f38322 0x12fc4a849f592aa 0x1d1a4fac9f50992))) (q (q (w 0x12dc4ba47478fda 0x13244a949f792aa 0x1ada4fbc9f70966 0x1d0a4fcc53b068a) (w 0x1ffc3c949fb938e 0x21524ffc7b713fb 0x159a500c8450b66 0xb5c46e4a038b6e)) (q (w 0xb1c41d4a058592 0x1ee2503ca05107e 0xbac09347b98f76 0x1d14153412789c6) (w 0xe8425042eb8dce 0x20ec16c885489c7 0x1fb43ca49e793ce 0x1fb6294849e8f2b))))) (q (q (q (q (w 0x20ea4ffc9ff0a91 0x1212504c2d1059e 0x13244c84a0b86f6 0x13244474a0d92c2) (w 0x19fc34f4a0f9112 0x284e1d1849c9423 0xa041124a158a4e 0x286616b887e942f)) (q (w 0x59250dc37b090d 0x13244384a1d830a 0xa241534a1f90d6 0xaa430182a09443) (w 0x193c32989828543 0x1f1c40387d68553 0x190431d890c8c07 0x1c36374870c8c83))) (q (q (w 0x1f5e31d864512dd 0xb44511c2d711b5 0x243c0748972944b 0x1cd43d9878a944f) (w 0x1a82514c21507ce 0x11fa515c6470632 0x1cda23bc4770c02 0x128223fc2150dca)) (q (w 0x1ffc3f546018c32 0x118424447378e8a 0x28be1a2816a945b 0x28c619286470d41) (w 0x2752519c6830449 0x19142444a358a76 0xf5420383d6946f 0x28ee3ff87449473)))) (q (q (q (w 0x251e46889470035 0x28f63cc87bb0e95 0x89251fc47b054e 0x1eec3cc4347868e) (w 0x290e31c8a3e9483 0x25d2522c4f710ad 0x27f43f54a47833e 0x292e40387c69493)) (q (w 0x11ea526c68109d9 0x1cd410a4a4f8c1e 0x294632289e08e6b 0x13b2529c61b0d39) (w 0x28ba097c46b025e 0x1a82235c1910a5e 0x6a517c66d0c3a 0x53a443c87d110e))) (q (q (w 0xe744a94a5589f6 0x88414c4a57874e 0x6bc16c82d303da 0x1d1e3a3880094b3) (w 0x19b252dc37f0915 0x297e2c28a5d8ca2 0x298620384090acd 0xe0c242445588aa)) (q (w 0x1d143ff872494c7 0x299e1bf856c94cb 0x19b2534c60f0549 0x18fc2c286510982) (w 0x297e31f8a5e94d7 0x214a536c67f0d65 0x29c642c8a6f8d92 0xb2c0f682610d76)))))) (q (q (q (q (q (w 0x194433189e703de 0x1944074a73835e 0x29de3f386da94eb 0x175a53cc0070e62) (w 0x29ee2b3856d0482 0xc4618883230449 0xf9c0038a770f0d 0xeb42168a728647)) (q (w 0xdac5358a5f0956 0x125252fc58900a2 0x1ffc3bd4a6b8a1a 0x173c2b447938f26) (w 0x29de14482bc94e7 0x89253ec16f02d5 0x1de2189c313064e 0x1b943714327938e))) (q (q (w 0x1b963dd87a08dc7 0x29fe36b876d06ed 0x18b2540c3e70f06 0x35423c4a838d02) (w 0x892542c63909f2 0x1a0434183f50baa 0x2a1e18986a30d42 0x29da544c6cf10a5)) (q (w 0x12543d086e90eaa 0xb5441e47a18652 0x20fc0f6845b0f42 0xb0428282611092) (w 0x19b435986b50932 0x6bc1c5863b0cfe 0x215a3d0c051039a 0x29c43d08a899512)))) (q (q (q (w 0x16143288a5f108e 0xb640f647a18b12 0x1440d78a5f84c2 0x2a2e1a2888294e3) (w 0x25f2546c63d0cd9 0x2a4622d8a8f8d9e 0xa9c36782891245 0x11e43cc86e90e96)) (q (w 0x18d42b681b51522 0x24223ccc0d109ee 0x2a4e1698a918d9e 0x2a4a54ac45b0929) (w 0x126426883c90f32 0x29c435a86150cda 0x16242c285410ca2 0x1e6623787a10b0e))) (q (q (w 0x19443cc8a5f0d75 0xb2c2c48051035e 0x297e24c86b28f33 0x1ad424c86150cd9) (w 0x12ac3364a938d76 0x13044b64a978c7e 0x96c10181ec9533 0xeb454c866c8407)) (q (w 0x1aec35a842d0c2a 0x1441b58a711533 0xdac54c4a718922 0x19442488a710582) (w 0x1b3c2c4858500a2 0x2a5c4b64a718f32 0x2a6e34382249533 0x1b3c5388a9912f9))))) (q (q (q (q (w 0x1e662c286510f32 0x1c22538c7bb0efd 0x32c43147098dd6 0x1e563ca88009533) (w 0x1b6e36e86db000d 0x26c236ec63d0acd 0x1e663cc88018d9e 0x11e254ec26103d9)) (q (w 0xd7254fc2a70c1e 0x1e6212dc26104b6 0x1bac39547998d86 0x1d5e37587568e57) (w 0xf0a0f0c1e10449 0x19c550c4430b4a 0x2a960688a209547 0x852375c6eb0e99))) (q (q (w 0x110c1de474d94f2 0x1cc6398821494f3 0xf02553c60d0579 0x1e1c1f34aa980ce) (w 0xc2e18582248f0f 0x19b23ecc7db0fb1 0x297e31d867f14be 0x96a555c96112be)) (q (w 0x5e443c8a87063e 0x2a1e4d581af02de 0x894556c5d30ad1 0x1a14343820107ea) (w 0x98416086b303da 0xdac3368a930932 0x26dc31e8051035e 0x16242c28651134e)))) (q (q (q (w 0x2962557c3a70b0e 0x1a04005862d0596 0x15b42e783f50712 0x18f4028836b0ad2) (w 0x1ffc3814ab19356 0x2a9408c8ab38e8a 0x243c494863901a2 0x2ac40da82d30596)) (q (w 0x2a1c16c88f500ce 0x2aac3368a5f092e 0x19441b5863d155e 0x11bc2c385890b0a) (w 0x72a52fc3a70742 0xf435182ad047a 0xab610081af0dba 0xaac0e5800b14b1))) (q (q (w 0xfd4340862d057e 0xab42e182410b9e 0x80402881af06d6 0x194433684970c76) (w 0x18ec1d385870b0a 0x18e406882a68557 0x1df63ed877c855b 0xa6252cc0d11531)) (q (w 0x29cc1fa4a87817a 0x2aae3c9847a9533 0x205e0338063102d 0x2a62557c31f10b5) (w 0x17442b44a998d02 0x1e643648a5e9563 0xe844ad4ab58f42 0x18b42e48a98956f))))))) (q (q (q (q (q (q (w 0x194431d836b057e 0xafe1d385870b0a 0xafc31d84970cd9 0x15c215fc5850ca2) (w 0x4040db8a998372 0xab415282fd01f2 0x61c3a7874510e6 0x1c0c0b586ed0dce)) (q (w 0x3f408c88970e02 0x18e4465899d1282 0x225a373c28901a2 0x1b9c0b7817502d6) (w 0x23bc03382d31212 0x98413184991246 0xafc02881af03da 0xaac16c8ab5156e))) (q (q (w 0x19b43d0879914be 0xaae31d85850ca2 0x1a15fc9fd0e05 0x59a36bc6d70daa) (w 0x1b244d746e78252 0x1e843cc82ab14be 0x1c9e3ed87268557 0x29fc36a47458e0a)) (q (w 0xb2c49346d5800e 0x29fe4c0810514bf 0x2a6a55ac7a10556 0x6a41564a9b8b92) (w 0x1e6455a4ab7834a 0x2ae633f86b4956b 0x29aa101c1af0405 0xb4c4874abb88b6)))) (q (q (q (w 0xb6454e8ab8957b 0x6bc15b81051306 0x2afe1658918953b 0x7b449482611571) (w 0x2a740d782d90596 0x2b0607f8882953b 0x219418f825b030e 0xb2c0f688f7150a)) (q (w 0x1bb43c882d905a6 0x2afc22d8abb0f3a 0x1442c48a9d035e 0x96a3cec38b0ca2) (w 0x25f255dc31f030e 0x2a743ce81050d92 0x14432882ab156a 0xeb2155c7a10b12))) (q (q (w 0x414491479d8982 0xe842608962953b 0x2b0e54e897c956b 0x40419582771531) (w 0xaf40fe81fb01f2 0x1bb4374874f0e52 0x169455087790efe 0x260c374c28900ce)) (q (w 0x239c48c890112a6 0x1bb649988b912f2 0x1b24394c1051251 0x2a6636488f48e9f) (w 0x1304561874f0dd9 0x18ec336838b0956 0x1ba44b646ed9572 0x25cc0828ab512a2))))) (q (q (q (q (w 0x25a4472891711fe 0x2ae437688b5125e 0xb4c16581ed04c2 0x19441c5866d05b2) (w 0x161402881cd035e 0x18ec15587a10b12 0x1bb61c3856c8dd3 0x25c23a7c4ab1459)) (q (w 0x33408c4a2d8f32 0x1ba41558a2c9543 0x28b608289268557 0x121255ac387090d) (w 0x1e6453f4ac386fe 0x1ba637487a1074e 0xdac3368a970f39 0x194415586e90c7e))) (q (q (w 0xaae16d858500a2 0x1c8a374c8070ef1 0x12e43364799900e 0x133626683ac8f3b) (w 0x18b23d0c461093d 0x27a53fc2f905ee 0xc541854ac584c6 0xb7616e81ec8617)) (q (w 0x185421684cd0cd9 0xdac54986b50d76 0x26442658a8c899b 0x98416682dc958f) (w 0x1440d78ac7099a 0x246c0828974859b 0x19b41d684c71096 0x1ad435d8615085a)))) (q (q (q (w 0x6bc0f682611526 0x194416c805106d6 0x98615585890b0a 0xeb41e485d30db9) (w 0x2a6c216866d07ea 0x1aec2e486150d0a 0x79c1608a930d6a 0xdac32881af04c2)) (q (w 0x16242c3858500a2 0xb063288a8c84c3 0x12c416ec1051305 0x21644c889290582) (w 0x162415582cd04c2 0x98616586510b0a 0x15b4160c40d0ad1 0x133613180a2859b))) (q (q (w 0x7f42c2c7450231 0x13422c3c0670b4a 0x7f23a2c3a7073a 0x1aba549c5a500ce) (w 0x274a563c57b0c0a 0x111c1e14ac98a02 0x26cc36089ac9597 0x2b3e2808478959b)) (q (w 0x16a4568c55d0b1d 0x1e4c1e24ad38ca2 0x119c28f849a95ab 0xcfc29386b695af) (w 0x1844104ad98cc2 0x1eec3e64adb80ce 0xc3418d822495bb 0x2b8629786b695bf)))))) (q (q (q (q (q (w 0x24523bfcadd0efd 0x10bc2fa4add8b66 0x17842f18a2895c7 0x2b96305857e8bc3) (w 0x2b9e2c085db10a5 0x1a62574c44f0aad 0x1f6c3e547958f2a 0x1f6e29485548f97)) (q (w 0x22023ccc7990f8d 0x158c2454aeb868a 0x2bbe1c5859095db 0x1fa223eca3d08f9) (w 0x129c3d04af1938a 0x292652484788f43 0x24a4579c6c51245 0x25f41c8895a95eb))) (q (q (w 0x12e025858e95ef 0x5aa57cc6c11369 0x1b044d94afb8136 0x2bfe2c885b895fb) (w 0xf12580c6570b1d 0x10242ab4b03888e 0x1b8e3718006960b 0x1272583c1d5132d)) (q (w 0x8ec2b74b098a4e 0x26c413c88309617 0x2c3e360896c961b 0x248c588c10d112d) (w 0xd1e1a683469627 0xf024eac52713a9 0x9e44294aab9556 0xe441e0480f901e)))) (q (q (q (w 0x20bc13c89ae962b 0x208c13c896c962f 0x256c13c88209633 0x216436088529637) (w 0x1f1c37483c0963b 0x1f1e3178ac88dd3 0x2434564c6cb1211 0x2c8635f890e963f)) (q (w 0x2c8e18e830f0449 0x2b3a592c6bf1219 0x162a593c63901aa 0x157c34e4b298aba) (w 0x169c2d1895a9657 0x226c0868926965b 0x1a74311856e965f 0x8941a486b69663))) (q (q (w 0x1b144db4b339536 0x187435d4b358d96 0x2b3c4d746b98d72 0x10dc4e446bb90e6) (w 0x26fe01b89be9393 0x2b12266c04d0999 0x6c414c4ac5809a 0x1a262e486888533)) (q (w 0x17ca1d8c36b0761 0xdac1d745f38b8a 0xeb61b583ac875f 0xe22236c36d08d9) (w 0x12bc251438986d2 0x7b60d781ec966f 0x175a2fac5c50be9 0x6b40e545d78b86))))) (q (q (q (q (w 0x2a5e3298a968397 0x2b8a17bc2f7150d 0x16ec2e64a878b8a 0x7760d381dc8b77) (w 0xa420efc1a703bd 0xd841bc42918352 0xdde1b0837686f3 0x179a1ccc3630731)) (q (w 0x16f42f445cd8b7a 0x17962de85e48bcf 0x6ea2adc5bf0ab5 0x6940de41bb834a) (w 0x17a63198a20837b 0x2a9250ac4af1429 0x190c5394a218c72 0x299e3248a6694e7))) (q (q (w 0x1bb2552c6431561 0x190c59846ed8c92 0x2b3e31a8ace9563 0x15c22f0c5bd0bc1) (w 0x1b840034571834a 0x1b6636c80068dc3 0x852003c6df000d 0x1cbc10a46df8e5a)) (q (w 0x85639982148e5b 0x96211ac7390469 0x1cfc14842598e76 0xa463a082908e5f) (w 0xbb2399c75905d9 0x1e0c1f342ed8eb6 0x1cee3c283e68e73 0xf9a39fc78907cd)))) (q (q (q (w 0x1e341f347418f16 0x1d663e0855a87cf 0x156a3adc7c50ab5 0x1efc2ad47838f86) (w 0x1e163f086108ab7 0x18423c4c7e50c21 0x1fe433e46118fc6 0x19f63fd867c8f17)) (q (w 0x1e12399c8070e65 0x1eec38347858ffe 0x1c3e3b5870e8e0f 0x8d237dc76b0df5) (w 0x1dac12c42358ed6 0xbb63b582ec84b3 0x1ce236fc7f50dbd 0x1fd42ad47398fea))) (q (q (w 0x1b663fb86d88ab7 0x1cea396c7f70e59 0x1f9c38f473b8fee 0x1d663f387588e3f) (w 0x1dba38cc7d30e31 0x1f4c003476b8fa6 0x8563e98214800f 0x1dc239fc7d30e7d)) (q (w 0x1ecc3ba476f8f66 0x1dd63d987aa8ee3 0x1d02370c7b30dc1 0x1da439047418f66) (w 0xfbe1f7801a8e43 0x6a1b6c36d0035 0x22ac00d436986d2 0xd7e1af801a8ed3)))))))) (q (q (q (q (q (q (q (w 0x6a1b5c36b0035 0xfac00d436f86de 0xfce1f9801a87d7 0x6a3c6c8e10035) (w 0x24c400d47ab925a 0x1eee4a5801a8f67 0x6a3dfc94f0035 0x24d400d47c19286)) (q (w 0x1f16489801a8f87 0x6a3e9c93d0035 0x24e400d47e19086 0x1f9647d801a8fc7) (w 0x6a3f3c81f0035 0x641fa401b90d2 0x1fd645783f48033 0xfd2007c00f07e9))) (q (q (w 0x23243fa4015802a 0xbde0d882f687eb 0xd7a3b4c1a30ed1 0x6cc1b7435f915a) (w 0x1d6e0d5875a86df 0x156a3c1c1ab0f05 0x6ac3ac455b8356 0x1e36450878c8eb3)) (q (w 0x1eca3d5c8b30f55 0x23543dd47b3916e 0x1efe46c87be8f77 0x1f0a3e0c8cd0f81) (w 0x22a43e247c39176 0x1f4e46187d28f8b 0x1f8a3f0c8390fc1 0x22943f247e3917e)))) (q (q (q (w 0x1f9e40a87e68fcb 0x1d3200dc85f0035 0x6e43fac28d0516 0x251a3fbc2a1054a) (w 0x268c00780150032 0x78c32f858e8ff3 0x148429580148ff7 0x201e12286a08fff)) (q (w 0x241239bc7370549 0x123240ac8fd0722 0x1174191481f86e2 0x110c1e2432388be) (w 0x46415f84769087 0x21a627c80cb057f 0x28ec4fe8a4f0549 0x1a8411d8a329157))) (q (q (w 0x75c3a648af8d46 0x19fc35b474d83a2 0xa0c13f82249193 0x23ee07c86da91c3) (w 0x7e2489c6250941 0x1bfa496c1a7034a 0x1fba088c111000e 0x14ec46446ff8e4e)) (q (w 0x196446449318cb2 0x24e65458928926b 0x24e419e833f1139 0x24f61a288989273) (w 0x1a824a1c5310ff1 0xd1449a494b8d06 0x103c047494f8a76 0x293e0ea857e9467))))) (q (q (q (q (w 0x1efa545c39f07a5 0x2b8e4d5800f002a 0x23ea598c34506b9 0x61c40948fb8202) (w 0x12a42444197832e 0xd941b084749673 0x2cc60c38b309677 0x5259ec33706b9)) (q (w 0xcac15e4b3f8752 0xd3c4644b41851e 0x69c0d281fa9687 0x2d1e18c82b4968b) (w 0x2d2602d80cf0231 0x2d2e18c831710ed 0x226a5a6c7090fe5 0x2cf25a7c9b70a76))) (q (q (w 0x26ac418889d031a 0xca415e4b3d91b2 0x2d4e03381fa96a3 0x1a8259cc4611671) (w 0xc6415a8b558c4e 0x27ac46b4b578c8e 0x27ac4a64b5991a6 0x19c1e14b5b9292)) (q (w 0x2d7e0f382c296bb 0x138a5b0c02703f5 0x7f2271c4610952 0x29c43f84b638e4e) (w 0x2d9e0c3813c96cb 0x3be23080ef0919 0x1f0a5b4c01906d5 0x25ec00c800f002a)))) (q (q (q (w 0x2dae330849e92f7 0x11d25b6c1d70afd 0x16445834b6f88ba 0x2dc60ea81fa960f) (w 0x12725b9c6810ff1 0x1a0c34f4b758716 0x1444284878696ef 0x26ac00c8ae28a13)) (q (w 0x253429d88848a23 0x2de61c584a495c7 0x2da25bdc4f7124d 0x1f025b4c39b0746) (w 0x2df64cf8019002a 0x7b20a9c12d02a5 0x2dfe2c7858b04ca 0xce1eb803307a1))) (q (q (w 0x29b41e8c2690be5 0x11a41b64b81926a 0x2e16327866c9707 0x2b3a5c3c0fd1119) (w 0x2cec4974b898196 0x2e3647d87309717 0xd8c1b083bd1255 0x2e46298849a971f)) (q (w 0x9862c582610b19 0x23ba5c9c64f0d4e 0xb40474b958d9e 0x25c016c0b3016a) (w 0x2e5e2258554816b 0x99c04f4b998a5a 0x23ba0b2c16702ca 0x2ae25cdc8f30d96)))))) (q (q (q (q (q (w 0x141424a4b9d8cb6 0x2e8636288ee973f 0x23ba025c0490095 0x17443514ba38da2) (w 0x2e9e5d188f0974b 0xeba5d4c06f06d9 0x15ea5d5c49f085a 0x26e25d6c5dd071e)) (q (w 0x16844774ae595ca 0x2ec65ca88e8975f 0xaae2c582ab0b19 0x2ece2d4855d0db9) (w 0x11842504bb58b96 0x2ee61bf8486976f 0x27825ddc4330be5 0x15741554bbd863e))) (q (q (w 0x1b8a5dfc6510b52 0x2f061f380fb0206 0x23225e1c4610909 0x12ec5614bc58c9e) (w 0x2f1e25d8bb89587 0x15325e4c0631605 0x137c23c4bcb8896 0x6a415e44df89b2)) (q (w 0x15743164bcd834e 0x24ea5e8c63d179f 0x1df41e0859f0aba 0x18e4068847b0f2e) (w 0x24ac497862d00ce 0xd8c25a84ab0cd2 0x19a6329836106ca 0x2f4e242803b0911)))) (q (q (q (w 0x19a424f4bd58c7e 0xb6c16c884111be 0x13a4275829b05ee 0x19b2334c65309ce) (w 0xb4c47c4bd78b66 0x21a2334c66917b3 0x67c2a8486982f2 0x13dc31a8b3a97b7)) (q (w 0xbec4e088f897bb 0x2f7e31d86a105a6 0x24ca5f0c2d511bd 0x5bc2a84be3820a) (w 0x2f9e05d835e97cb 0x164c1de84431281 0x2fa63be836106c6 0x2f8c5f5c2db1081))) (q (q (w 0x19a6488866917db 0x22125f7c1051081 0x132c5ed4bf1821a 0x2fd651e82a497e7) (w 0x5aa5fbc6d11281 0x2f9a5fcc6b904d6 0xb5c46f4be781ce 0x2ff6324848897f7)) (q (w 0x1ae432b826b0be5 0x2534235834515c2 0x2a5408686a9110a 0xd941b189c50fbe) (w 0x169c5fd46a986ce 0x10e43548779077a 0x24cc497892b0aa6 0x154425984bf0992))))) (q (q (q (q (w 0xd841b182890c66 0x24dc0cf84eb07e2 0x139c334894517ee 0x16844a046a99222) (w 0x300616888f897ff 0x1b2c4a046a98d52 0x3f44424c039292 0x253432c86b7068a)) (q (w 0x2522603c6bf180b 0x139c2758c071456 0x2f8a603c1051266 0x129c4ea4c09894e) (w 0x1aa44208be309d2 0x251435f894d1222 0x1a3c4e04c0b8cd2 0x1e6c3c886eb0fbe))) (q (q (w 0x302c49780d108f6 0xa241b3836106ca 0x210460388f90c66 0x19a44a289110d52) (w 0x303632186a09817 0x1e6c37589c105f6 0xd841b280d108f6 0xec0784c0f8c66)) (q (w 0x13a424484850176 0x1914350831f1812 0x302c4a48c0f125e 0x210460388f909d6) (w 0x19a44a289110d52 0xd8c2d08a788d53 0x19c46024c0786c2 0x302e5fb8936980b)))) (q (q (q (w 0x19a633489450d52 0x162a354c37f1255 0xe7632b85eb073a 0x2502608c09d02d5) (w 0x12b451a4c138b46 0x62c09b4a3588c2 0x14a42a84c15832a 0x30662928b96982f)) (q (w 0x1cc1e085a711bd 0x1ce1b0836300aa 0x1ae260dc6430d39 0x3c1af4c1d8a56) (w 0x10ac0b54c1f8032 0x3541524c218aaa 0x301e60389409847 0x30960c98189026d))) (q (q (w 0x169c0398b650cc9 0x309408f80751256 0x169c1e0407386be 0x12825b2c36106c6) (w 0x15745bf4c258cba 0x24ac49d865d0742 0x237c2c985a70b3a 0x30a612081ca984f)) (q (w 0x1542458b650d51 0x624039811f017e 0x29c408688850c92 0x23e43198be70fe2) (w 0x301c495448b85a2 0x29c425f84c3126e 0x14142a946a98fe2 0xd8c49984cf092a))))))) (q (q (q (q (q (q (w 0xd943f489c50cc6 0x2d9618f86a2899f 0x133c2598c07126d 0x10e4032881d0336) (w 0xecc2d383bd0782 0x1fc4538836106c6 0x184c35044cf8d52 0xd14464831f180f)) (q (w 0x219c44285050cfe 0x43424a8949129a 0x24cc5ee8a6b09f2 0x24ac26484b7126e) (w 0x1aa44978b8b099e 0x1fac4fe836506c6 0x133e5fd87e9138a 0x2ff2245c48b17f5))) (q (q (w 0x122c49986a988c2 0x2e2a245c4cf17ce 0x64c49b886709f2 0x219a5c5c92f033e) (w 0x1cc44280d50252 0xd841b2810d08f6 0xd9c1b18a4e97cf 0x2ff6293855097f7)) (q (w 0x190c615c31f0d41 0x2a144a48867185b 0xd945fe893717ba 0x11a40394bfd8cde) (w 0x19c44a486430c5a 0x157432e8bfd129a 0x24cc6138bfb1276 0xa243c2866f17ce)))) (q (q (q (w 0xb5c47c82f711be 0x292c1b3836505a2 0x2e2c49784cf0fd2 0x27f448886690916) (w 0x30423d40738fd6 0x27f4245892f00e6 0x24441b083650fd6 0x304c46f40738cd2)) (q (w 0x1ce039866505ae 0x1ce03986331801 0x1ae2245c52d1821 0xc7434f4b8b8a5e) (w 0x1a7e2e886430cfe 0x196429386b7137a 0x1b144a4894d0cfe 0x2fdc49b89410d96))) (q (q (w 0x21045f1893f115a 0xd7a039c91100e6 0x28c25f3c0bb01da 0x19bc3ef4bfd8cfe) (w 0x28c2609c36706ca 0x1e4423d4c278c4e 0xd9431c80d11826 0x1232609c28906c2)) (q (w 0x2f9e5f3815d006e 0x61c5f38c13125d 0x1a843128683027a 0x210418f835f0c76) (w 0x244416988f905b6 0xd7e03989450cd2 0x1a825f3c44d0aa9 0xd7c09d82f305f2))))) (q (q (q (q (w 0x1cc4a2863b0cd2 0x127c21684a085f3 0x30be255849e86bf 0x18ec3504c318ca6) (w 0x30d60b7815c9867 0x30de3ef87430549 0x2fba61cc5cf0d45 0x12c43f64c3b85b6)) (q (w 0x304c3a7892e8fdb 0x24cc31d82db1082 0x2ec16988f91876 0x16d446f4c3d9866) (w 0x35423e82a4987f 0x11f61b083650c72 0x1222620c63b0e9d 0x11f2621c63b097a))) (q (q (w 0x3104497447d89f2 0x194c3f6893708fa 0x23e414481051266 0xc7c18c88670272) (w 0xbec17982db1082 0xbe405d80bf187a 0x1cc4a286691222 0x24dc36789408273)) (q (w 0x24ea17cc1391292 0x14dc618447d95a6 0x1fb62cf8bfa8cd3 0x2502618c5971281) (w 0x31064a68c3d8d82 0x311603982db1289 0x2fec49d85a914b9 0xa2431b87850f92)))) (q (q (q (w 0xb6416988df11f2 0x19c431e836706ca 0x16a43364a5d9292 0x4e461e8948988f) (w 0x312e0cc85529893 0x19b430c89d517c5 0x193c62288411222 0x251417c8c49129a)) (q (w 0x12c45f14c4d80e6 0x31462d4893a989f 0x1f243c2866f1809 0xd942da88df17f6) (w 0x24cc293859306ce 0xa244a48637020a 0x1e16488884111f2 0x313c62685a91276))) (q (q (w 0x311442081391222 0x251417c8c49129a 0x1cc4a282d300e6 0x4e60c7855480e7) (w 0x31420c7cbe90f2d 0xf043bc8a4b17f6 0xd8c2d9892b00ce 0x30fc2c9891106c2)) (q (w 0x13dc0c78b3a85f3 0x30542a8418f8c6a 0xe8c495818f126e 0x4424f849d08ce) (w 0x2cee49784b90ca6 0x24da5f4c5271881 0x16cc4958be9031e 0x63e4a4892f1676)))))) (q (q (q (q (q (w 0x4dc0af8c3d15c5 0x127c273848901ca 0x12e40c7863f08c2 0x444a482f91082) (w 0x520c7c65300e6 0x18ec25083a914c6 0x12ac230849f09ce 0x24fc039818f0ca6)) (q (w 0xd841b18a7885f3 0xb4c60988f88753 0x1bac16d884117be 0x164c46f8bfb0f9e) (w 0x24bc2d4893b0b6a 0x63e488818f05f2 0xbe63298461185d 0x237a374c6e90fd9))) (q (q (w 0x292c3f68a6385b2 0x29e64958bdd0f22 0x2a32571c6190cd9 0x29e44974b3b8ca6) (w 0x12c425584b5126e 0xea44a04a799676 0x34423d87970efa 0x12d449b892f1256)) (q (w 0xd841b284b10956 0xea631d86530cda 0x18ec59dc6530cd9 0x12d4618892a97bf) (w 0xea647c83a917be 0xea431c8a97125d 0x167c5f043a991f2 0x2fa625a866c97c3)))) (q (q (q (w 0x18ec3298be11256 0x24ac03386e897c3 0x19b416a84b511be 0xd841b183a917c2) (w 0xb5631d86531222 0x18ec16a879d1081 0x194c4888a791292 0x109c00a42d5831e)) (q (w 0x1ba61d58ad28753 0x1694495863d17d1 0x250437481e511be 0x119c00a46e98ca6) (w 0x28e4250849d084e 0x12432984b507ae 0x194c258866c8093 0x12c4250861907af))) (q (q (w 0x12823cec6530756 0xe242b64a3995c6 0x2f740da894914e6 0x1cac4fe863d03f6) (w 0x21043c0877b00ce 0x12ac25c8b8f125e 0x25042218a391256 0x237c495879d126e)) (q (w 0x163c0e681e50092 0x24ec1d586e90aba 0x2449f818f05aa 0x311a024c65300e6) (w 0x11ea0c7c6510c7a 0xd841b2863901a2 0x1ba64fe8bd905ab 0x126488804917d9))))) (q (q (q (q (w 0x121c310855f0cd9 0x1ada247cc43091e 0x15421e8c6b307a2 0x192452d479d89ce) (w 0x12a43228a0a9473 0x2bec1124a5b88c2 0x29e649f88ad066e 0x2b8e34184eb0275)) (q (w 0x251257dc3070549 0x12225eec04917ee 0x169c3324be189d2 0x2fde143862c97db) (w 0x139c602c19102d5 0x4ec09a83410136 0x191435082f31646 0x2f7449b893f115a))) (q (q (w 0x26e039801115c6 0x13244958bff171d 0x67c2a985510872 0x278c3cb85050efa) (w 0xd841b2836308f6 0x304e31881051082 0x210460980d51801 0x26c4978867020a)) (q (w 0x24dc4888049128a 0x2e7c2a8409b97ba 0xd8c3f484cf138a 0x7945804b9f86ca) (w 0x24ec46f83a50aba 0x16542d1894d1256 0x199436285930b42 0x1cc3188b9f1282)))) (q (q (q (w 0x6544888049128a 0x2e7e5ee89370136 0x155c2a8840d0751 0x122424386250d3a) (w 0x191425f80e517c2 0x24fc0ca8b9f125e 0x2f7449b809b00e6 0x253436289408137)) (q (w 0x244404d8bee8753 0x12942048b3e8137 0x13ac09e85290aa6 0x4430e86250d06) (w 0x1914607892e967f 0x2cfc51886a111f2 0x24fc0cc831f0d46 0x14a409b4b3f9082))) (q (q (w 0xbcc606413789ce 0x2f86571813b173f 0x24bc3238c0f11f1 0xc7425386a11803) (w 0x6440988a790aa2 0x1a843228c0094f3 0x2f8453c813505e6 0x2cfc008813715c6)) (q (w 0x251404d89331082 0x24dc48880730092 0x189424f413797ba 0x2c143514a798c3a) (w 0x4f400a82f315c7 0x139c2948525182a 0x2f6c2598011127e 0x26c49981370966))))))))) (q (q (q (q (q (q (q (q (w 0x1ce5ee893700e6 0x300a04dc2890549 0x126024894500e6 0x1ce0cc831702ad) (w 0x4de48884af17c5 0x219a09ec52f0aa5 0x30406588f900e6 0xd841b2847b05aa)) (q (w 0x2ffc3324073925e 0x24ac4fe87eb09cf 0x2c146048072960b 0x1ce09b89110092) (w 0x252447c89eb0751 0x1ce039862f0c66 0x4de4978631099d 0x18c426484e71255))) (q (q (w 0x210425f8137125e 0x2ee2039c91100e6 0x62c44240e981d2 0x4de082810d1082) (w 0x307a1d4c4650911 0x47a267c93f002a 0x91c2eb44e78182 0x2cfe3658948960b)) (q (w 0x28e25dcc6310cc9 0x1b145ad4bdd88ca 0x15b25adc9410d96 0x147c5264be18aba) (w 0x6ec38c878a949b 0xf8c00285a30d8a 0x8ac347894107c7 0x17a4152866505ca)))) (q (q (q (w 0x27f437587df0fd6 0x30423d879b0f22 0xa241b3836106ca 0x1c6649788f90c66) (w 0xd945ffcbf508f5 0x14942674c0186c2 0xc7c59f4c038a3e 0x2d6c38c804902ae)) (q (w 0x199238cc9411222 0x1f7c3f585e907c6 0xc1c17e83030dd6 0x30043cd879113fa) (w 0xd841b280d508f6 0xf8e319828906ce 0xf8c43381990e31 0x23e4488892f1282))) (q (q (w 0x19145de43e396b6 0x148434284ec8e33 0x149c09b893290cf 0x1ae209bc5570a9a) (w 0x219a59fc4270852 0x2cfc267886788c6 0x9144de81370812 0x253432289d113c2)) (q (w 0x250436586c51292 0x1cc024893f115a 0x2ba2039c3e31222 0x189434e4137833e) (w 0x101c20483e3890a 0x67c2ab493f8c8a 0x300661d891096b7 0x18f433686531266))))) (q (q (q (q (w 0x4e2604c073128a 0x2b8444241398a5e 0x21043c280fd0cfe 0x1d5c53b832905b6) (w 0x193c0ea8bfb0f9e 0x30242c982d311f2 0x30fc4888073128a 0x1cc4a28c09129a)) (q (w 0x1cc2da89448f0b 0x1f6c49948f99812 0x210444281050322 0x75453b82db065e) (w 0x1cc4a288f911be 0x176c2bd87cf0eae 0xd8c60485930f0a 0x25145ec83671222))) (q (q (w 0x25146048c5100e6 0x148c5f8478580e6 0x1e163c28940910b 0x2f8c47cc467093d) (w 0x2fcc4a24bd99222 0x2f665ec884100e6 0x7f43f681cd08f9 0x1e043bc872b1496)) (q (w 0x169413c8065077e 0x10944a0892b103a 0xd8c267844b089a 0x1e145ec843906c2) (w 0x11f64888073128a 0x24ec4a0859914b9 0x24443278651129a 0x11f43458073128a)))) (q (q (q (w 0x2f661ad86a094bb 0x176c3f686030bf9 0x24ac40e85a504f2 0x133c225844d1282) (w 0x244434e84ed0b96 0x251431d84390092 0x19444a6893b00e6 0x11f430e86210c9e)) (q (w 0x1cc4a28a5d1292 0x19445e8447d8f0a 0x221644284ce8c07 0x11f460184271266) (w 0x2a3223ec7851222 0x1cc4a28a5d8b6a 0x2e3a23ec47d11be 0x165c2bd87cd14e2))) (q (q (w 0x176c1b383630766 0x194449d864f129a 0x112c27684ce971f 0x10e40248b8f1256) (w 0x11f4310861d0f0a 0x1264a08073128a 0x24cc02484271109 0x2514488847d0ca6)) (q (w 0x24ea024c78500e6 0x1de452587ed1766 0xd841b18065077e 0x25045c78a5c877f) (w 0x237c2d283be88fb 0x1cc4a2891108fa 0x24ac20484070872 0x114440e8941089e)))))) (q (q (q (q (q (w 0x24ca024c7850092 0x12425884cb17de 0x1264888073128a 0x1f345388aa317d5) (w 0x16cc49583630fda 0x31444888049126e 0x1ba43bd4073987e 0x12e442083631546)) (q (w 0x12449b84b51256 0x2a5c336892f14c6 0x1cc60089330ca6 0x302a039c9410c7a) (w 0x12603989450092 0x2f0a039c4c301d1 0x19fc56c40e986fe 0x15b46148566877f))) (q (q (w 0x2f7223ec6190c52 0x191424244cf81ba 0x1ba616480488c33 0xb0a11fc23f0395) (w 0x1223bcc65b069e 0x643d94785858a 0x1f364b58015001e 0x127424f83ab1705)) (q (w 0x38c3d947ed8cba 0x97c2fa481d81b6 0x244613e8a16910b 0x138a495c6570b15) (w 0xcb451444e38cba 0x12f44f7493b8656 0x27be01e81ca92d7 0x15ec2bf825503b9)))) (q (q (q (w 0x285e2ae87fa83bb 0x1b8a52ec5971759 0x1f82531c0c701ae 0x214400780150032) (w 0x29362338a4c9707 0x2e3e225844f0029 0x2eb62cd85a11329 0x19925cec3471739)) (q (w 0xbbc1124bc38c66 0x1a8434e824505df 0x267c0078b7c97a3 0x1fd63fa82a496fb) (w 0x2e42074c64901d1 0x2b425c8c65908ce 0x2cb42ce89950742 0x16b450b4ad18b26))) (q (q (w 0x1cd408786e0942f 0x9ac21b85f297bb 0x2fae20b839897c7 0x15f25f7c5b31161) (w 0x176c2be4bf18f32 0x6940d38b5297e7 0x2fee36588ca96a7 0x1b444654c01919e)) (q (w 0x232a604c8cf1807 0x303e46b8c0b8d8a 0x233a5a6cb4d0231 0x168c4654c139816) (w 0x307e0308118982b 0x1da2614cbfb11a5 0x30be3ff8019001e 0x30c632c85271191))))) (q (q (q (q (w 0x3c00a80190ed1 0x1a2c6058b588ed3 0x2d6416988ce96b3 0x2fa63298be896b3) (w 0x24c2601cc031179 0x3f45e6887b0652 0x302e32b8ab89263 0x30ee2ec85050d71)) (q (w 0x129261ec40d0711 0x310635e8c3f8c4a 0x19c2ed8bf11689 0x16d42d4889f1182) (w 0x2d162c981ab034e 0x31160d581a717e5 0x30a2624c6570d6d 0x2d6616988cf16b2))) (q (q (w 0xeb2614c1770231 0x313e2c68c4d885e 0x1232628c26f06b9 0x1fea629c37f0c92) (w 0x41445347fb989e 0x18fc2608b8498ab 0xb2c62a883698af 0x30066008c5585b6)) (q (w 0x1e2a622cc451181 0x168436283770ed6 0x199410880031196 0xff426d8a3b0fd6) (w 0x34423c847b156e 0x6ac0d487df1802 0x116c5ac88a30c72 0x229c1948bcc8007)))) (q (q (q (w 0x21740c982c906ba 0xa9c13782fb01aa 0x1cac375892d0546 0x69460a8bb90fe6) (w 0x228c31c81a9138e 0x6ae001883716b2 0x6ac108c2d7113d 0xe4678003106e)) (q (w 0x199441b8c150421 0x1d0c3f481ab956e 0x2d6445186390006 0x18e40d54003919e) (w 0x1bac3f58b591146 0x233c001879b13fa 0x6ae16d88368007 0x41441b82db0005))) (q (q (w 0x84416588a68423 0x189424640038006 0x217617587248423 0x24fc29685230ed1) (w 0x231425f85570aa2 0x43443d81891806 0x30044698003116a 0x1da641b8c55119e)) (q (w 0x155a43dcc551811 0x67c5ed892d884e 0x14844628c2e979b 0x2e7446484330b9e) (w 0x27844e88245068e 0x191446281a30cb6 0x229c16488368347 0x315460947698ed2))))))) (q (q (q (q (q (q (w 0x4140d188a6918b 0x30044698003116a 0xe46288d70ed2 0xe001887b1179) (w 0x68e5ac8ab71145 0x18fc23080c10911 0x1da600188b90956 0x1c8c46b89c71261)) (q (w 0x16cc4588b53168a 0x1da4153863711a6 0x6940d48a970b26 0x228c46580031172) (w 0x1da616588a716b2 0xf5446b83a11889 0x22c42d9837f18ae 0x69c0fd8b5300aa))) (q (q (w 0x22e425588cb034a 0x1c9c3a18a4b0006 0x23020d3c7690e92 0x16942cc88b109c6) (w 0x232c00188b9034e 0xc54b88b8834f 0x6ac0d3889f0b6a 0xc59d88b8834f)) (q (w 0x22c42d28b528357 0x22e425c84b5106e 0x1d2439388cb0006 0x18f40d582d9113e) (w 0x20dc5a98bee8357 0x227c3a4872705b6 0x6ae0d5859305b2 0x22d416d81a3106d)))) (q (q (q (w 0x233a0d1c1ab034e 0x2f6a0d3c1a30da2 0x1b1446b81ab8a4e 0xc45c81a7117a) (w 0x69e46581a3119e 0x12cc45e81a31811 0x69e00188b9034e 0xbec45a86450d41)) (q (w 0x6940d482a3156e 0x228c0d188cf0c66 0x2b6445e41a596b2 0x233c00188b90da2) (w 0x303c33f88cb0346 0x304a0d4c1a3119e 0x27ec0d243d58346 0xf5446b867f1262))) (q (q (w 0xc45c81a9114e 0x2fec46981a7106e 0x18b2001c1a3119e 0x29fc17b812d0d12) (w 0x69637488408347 0x1d620d3c3670f05 0xd9c3ad41a986ce 0xd9e1b3855a87ab)) (q (w 0x1d3a271c4111609 0xb540d2455b8c7e 0x3a625480e885ab 0x3ba267c4c3099d) (w 0x194415540ef8c9a 0x19a623086688557 0x1ada374c6491585 0x168c568474f8c9e))))) (q (q (q (q (w 0x1d6e31c88aa8eb3 0x1ea3b4c6591701 0x3da03cc0790012 0x56203dc0f30016) (w 0x13d41f340f3881e 0x29d442240f789de 0x1d6c3f5415995b6 0x1cdc5e147839786)) (q (w 0xc36a47378c66 0x20de51e82a08dab 0x1a8a420c6811461 0x196c5a1487b881a) (w 0xb8417182bc913f 0x228e553857c85c7 0x15ea128c251049e 0x1afc4d848a78722))) (q (q (w 0x3122455cb35135e 0x1b444d848b18cfe 0x1cec3d7851c916b 0x5b40c2813a9173) (w 0x13c423a413b82d6 0x1b8c36a818587ce 0x9542f348bd8006 0x1b5c37e80d89183)) (q (w 0x89c0de40d98006 0x9dc13a8448844f 0x1bf65788bb88893 0x231636686d1135d) (w 0x5400780190fcd 0x24b42a847e79052 0x42408780d89053 0x149c25248cb820a)))) (q (q (q (w 0x129c30c48cf8cb2 0x112c295855291a7 0x24b61a28ae091af 0x1544574852112f5) (w 0x254c4ba89f7033e 0x99c12182ee9263 0x59c50e815502ae 0x19741d08ad684cf)) (q (w 0x27de3bb839885df 0x3a352c28b0d49 0x1a724fdc451089a 0xc2f04a1d8ba2) (w 0x1fde00187f68bc3 0x1b5a3a6c0030e99 0xc00346d78006 0x1b6600186d8800f))) (q (q (w 0x1b8a191c0030645 0xc36d46e38006 0x1b8600186e08db7 0x11fa39ac0030e69) (w 0xc398447f8006 0x1b7e00186de8e63 0x852396c0030e59 0xc08842158006)) (q (w 0x28a60018a288223 0x2e3247dc00311f5 0xc5e04a3d8006 0x24ee001893a94eb) (w 0x298a3fac0030fe9 0xc5ee4a638006 0x2154256897e8007 0x12ac2628848954f)))))) (q (q (q (q (q (w 0x16cc5ef44c5954e 0x1bbe36b86ee954f 0x6ee0dd86e10e35 0x2ade32786511335) (w 0x6400780150fc5 0x1b8c1f349899312 0x2b4636888529587 0x20fc56bc10d1069)) (q (w 0x2daa56dc33f068a 0x1b144294af188d2 0x294e3138a52960b 0x2cd648a80fd1111) (w 0x2cee06880c910d9 0x2d0e0cf84b30aad 0x2d16123824502b9 0x12720f0c1af03c1))) (q (q (w 0xd725a9c7ed075e 0xf525acc2450476 0x2e061c8839314c6 0x19740f283ab0b1d) (w 0x2f0605b80d8971b 0x2f7628585070f0d 0x3145efc3731585 0x18bc3e3847501a6)) (q (w 0x2fbe1c9838d08b6 0x39c5fdc4c3090d 0xbc1e94c018702 0x2bba017c381090e) (w 0x27f454f4381839a 0x2a7e3f987eb0dd6 0x162a577c1cd0b19 0x1e1a601c58d00a2)))) (q (q (q (w 0xeac2524c098352 0x199437f81fc981f 0x304e36589a68dff 0x262260ac1d514ed) (w 0x18344534c2f8da2 0x31263648988988b 0x7f262ac64f0d69 0x29941514c5783aa)) (q (w 0x316632b86b494cb 0xb0a4fbc6e313ed 0x27bc2b34c5b8cbe 0x170c10e89ef8ad2) (w 0x2ec1b5421d8b8e 0x131c1d645c78076 0x11844694c5d8962 0x19142308bd291a7))) (q (q (w 0xa2c146874c98bf 0x318e36d850898c3 0x1aa572c39115c9 0xd3c570406b8dde) (w 0x139c23c46ef8cb6 0x19c0ff44e788b6 0x27145258ae495c3 0x87631e821c95cb)) (q (w 0x18ec2e485c30d39 0xb6410e49a7934e 0x6d4150421d85a6 0x319e0da81fe98cb) (w 0x2252634c04f075d 0x26ac35a834501fa 0x87433385c50b92 0x269a10ec2cb1242))))) (q (q (q (q (w 0x21444cf821d0d82 0xe40e5421d85b6 0x214607c85708b8b 0x2ce244ac28d0221) (w 0x3443c149218c8a 0x170c2e48c1a8f07 0x172603383c48b87 0x1a924d3c4530a9d)) (q (w 0x170c60949ab85c2 0x87610e89a3133e 0x170e07d81030dc5 0x154c2a8845309a5) (w 0x3b60768ab4933f 0x2f024d1c6050af9 0x271422d8495008e 0x2ce60d28bb90fd2))) (q (q (w 0x11d25e0c52f113d 0x13645b74c138daa 0x2dbe3b983e706ee 0x1704109872f0fbd) (w 0x1dcc1bb81848427 0x1cbe26d87de830b 0x306e39f87a90a05 0x140a635c65714d9)) (q (w 0x16fc1094c6d87c2 0x31be16289268427 0x24a2638c2c510c9 0x2e3c4e44c73858a) (w 0x154c35c812d08a6 0x644297846b02ce 0x9340ef4c75843a 0x154a63bc1fb03fe)))) (q (q (q (w 0x245440d891b08a6 0x21945fe89289037 0x1840ff4c79858a 0x142c2e180f698f7) (w 0x27f422d863108f2 0x31e263ecbb90fd6 0x309c15a4c798a26 0x191c162831910ca)) (q (w 0x22c61a288b0984f 0x1f7c0de82090521 0x1c7438d84db18ee 0xf54033838d14ea) (w 0x170c36a86d90dc2 0xd8c08180fb020a 0xa461fe89c5092a 0xa4263fc9e11361))) (q (q (w 0x3ec08280070426 0x271424a83630206 0x7f410381de8523 0x320663b8227037a) (w 0x27ac63982c515e5 0x1b52642c1051907 0x40c07d82910722 0xff44e2849506c6)) (q (w 0x24e418b835c8523 0x31bc35f8c8798e2 0x322e3908c769913 0x9bc63787c71911) (w 0xac5a481ff02de 0x11ec6428291004a 0x1c2414d863108f2 0x1fac4fe87f30e56)))))))) (q (q (q (q (q (q (q (w 0x1fa422d80ff020a 0x17f44914c859772 0x89c0fe82c50af2 0x65c1ae45798536) (w 0x93413780910152 0xc5c2bc81fb03fe 0x100435f8c711272 0x13f423a83f907fe)) (q (w 0xe5c6418c6f117a 0x1c6c1098c810722 0x1b8400386f70e3a 0x33c08a81170db2) (w 0x3fc1b18c850196 0x125408280fb0206 0x1cac14d845b0c62 0x1fac4fe87f30df6))) (q (q (w 0x1fbc3ec87e9138a 0x10641f340a99772 0x1c36a821316ba 0x3ec08283610b86) (w 0x145c39c43178926 0x140c639891f0f4a 0x15e634589eb058a 0x1cfc3d886bf0a39)) (q (w 0xb1448f473f8a8a 0x31bc64385170e7e 0x9bc2a2816f0af2 0x2ee43f9872b03fe) (w 0x5dc162881a8af3 0x2d240b785450af2 0xc5c1ba80250056 0x1fa414d810501fe)))) (q (q (q (w 0x137c28287f114e2 0x1fcc38481030152 0x11e423d83fd06c2 0x1fac4fe845b0c62) (w 0x66444745799772 0xb1449147b1830e 0x6f411785fd1037 0x1ec4643826f03fe)) (q (w 0x1064210851718e2 0x22f614d84d907ce 0x6f4117822b0d31 0x1ec4643826f03fe) (w 0x144c63c8c7118de 0x22f423a831709c2 0x41414d845b17ba 0x314218bc0ff0206))) (q (q (w 0x7140c381ff066e 0x220c43281ad036a 0x2d2c63782c5184e 0x1cac28e86bf043a) (w 0xf741ed8bb90fe6 0x22f4368881a917b 0x1ebc38d8213062e 0x1b8400386e30db6)) (q (w 0xa6c22d86310db2 0x27f43f9872b0fd2 0x1fc453887eb0ffa 0x2a45dc87ef0fb2) (w 0x30c06780cb0182 0x45c07f8103020a 0x7ea054c7850af2 0x1c6c0ea8c57044e))))) (q (q (q (q (w 0x2672061c6e113ee 0x27ac49442138d8a 0x153c4c34317924e 0xc5e16283168a9f) (w 0x15e60fd822703f9 0x1e1601283b70da9 0x31f42a280250231 0x11ec23c87f30e12)) (q (w 0x2ee43f589fd08b6 0xb1446e45458c62 0x1542054c0a9020a 0x2f0448748bd89a6) (w 0x23dc440890d1206 0xc2410a8760984f 0x1d8634b82a0842b 0x2aa628c0190fc9))) (q (q (w 0x1cd413881fd04a6 0xf9426d87df0516 0x94e281807f0302 0xcc45e086af1351) (w 0x261c449891f134a 0x1a942e0820f0b7a 0x94c279814514ea 0xe340d38c77036e)) (q (w 0x1b5408c8391076a 0x1cac38482910f0a 0x20143f986fb0dd6 0x1eb437080ff020a) (w 0x1d9438e87130b86 0x3ec36b86f30db2 0x1fa44e2849506c6 0x11e423d83fd0206)))) (q (q (q (w 0x1fac4fe845b0c62 0x27c44d4420f9772 0x134c4c388930d7e 0xecc1c68a7502de) (w 0x13c43c286d50232 0x11e423d83fd041e 0x1244318846f0cc6 0x27f43f987090226)) (q (w 0x3fc08180fb0fd6 0x271422d849506c6 0x2422107cbb90fd2 0xcc661382538d8a) (w 0x1de2352cc75121d 0x196c3b2c92d0c4e 0x15e40e686bf121e 0x23dc44089030662))) (q (q (w 0x1c6c10780d1022e 0x4143f9872b0dc2 0xd8c07f810301f6 0x1fa44e2845b092a) (w 0x148c628420f9772 0xb42a984350126 0x2ac440c85cf08a6 0xc7443181cb02ee)) (q (w 0x243419e835d063e 0x23dc440890311fa 0x140a016c21d02de 0x1d8c36f877507ca) (w 0x51411483090eba 0xb415682a10516 0x31d4590433184de 0x240c47e8863067a)))))) (q (q (q (q (q (w 0x1f1c3b088f71102 0x7ec0ff824d0662 0xdc41fe83750056 0x16c5a4847908f6) (w 0x3fc107801d019e 0x1c2422d8631020a 0x27f43f986eb0e56 0x83e0548bb90fd6)) (q (w 0x10640b7854f07cd 0x2d7426981190872 0x170c36a83b300ce 0x44c24880fb0926) (w 0x11bc1b081030a0a 0x11e423d83fd09be 0x145c352433188b6 0x1c24318833087cb))) (q (q (w 0x29c43f589fd0fe6 0x83c3318bb90fe2 0x114c007808a8663 0x173c34084d30896) (w 0x154c0ae8551048e 0x2d9418f86430d42 0x2c7c2a7c21d0332 0x124428280c114b2)) (q (w 0x198c089820f08de 0x2a419880d11206 0x218c1f2873e8663 0x23f4016833d0f8e) (w 0x241c48188f71102 0x41426f8005003a 0xdc41078b4902c2 0x1c241ba847907fa)))) (q (q (q (w 0x11ec01581ff04de 0x1fac4fe845b019e 0x2ee43f9872b0c62 0xb6198805b0152) (w 0x108438e857b18ed 0x7fc1268a290e5a 0x316c4c943e583f6 0x247c449857b067a)) (q (w 0xa2c11483e50b7a 0xab415082870c1a 0x7ec0ff81cd005a 0x5841fe802b0926) (w 0x11e423d84df020a 0x4067805b1692 0x18c41078331000a 0x1bac395870908b6))) (q (q (w 0x292c3f589fd0fe6 0xa42002cbb90fd2 0x11ec3f487f30e56 0x27f422d863108f2) (w 0x2d22016cbb90fd6 0x18c423c802d0a8e 0x1fac4fe87f30e12 0x1b52016cbb908b6)) (q (w 0x3dc23a854907f2 0x1c6c6408391072e 0x170c36c86e10e3a 0xb40678115022e) (w 0x1fcc3958631120e 0x1fc43dc87eb13fa 0xd8c08180fb020a 0x1fa44e2845b092a))))) (q (q (q (q (w 0xe341f3402d9772 0x40c07d85c30daa 0x151c08c40cf86c6 0x11ec27a81158f0a) (w 0xd8c01680d108f2 0x18c424a80fb0206 0x27f43f9870908b6 0x2ee43f489c50fd6)) (q (w 0x45e44f82de805b 0x243c08b86cd1219 0x143428785051102 0x2a43318113005a) (w 0x45c4d44161800a 0x151427b89a51126 0x58416a80d108f2 0xb4282850f0a1a))) (q (q (w 0x27f422d8631000a 0x44c0548bb90fd6 0x2b8c22b40058cc6 0x2942ab8829005b) (w 0x60447984d3063e 0x13c438983b310c2 0x33c36c86d509e6 0x237c089849108de)) (q (w 0x40c07d83fd11da 0x23a407f887f0322 0x22bc12d82c2814b 0x190c350835d0c3a) (w 0x1a5c47940cf843a 0xa8414382fb019e 0x464052802b055a 0x21fc0c8833d0f0a)))) (q (q (q (w 0x3ec08180ff11ba 0x1bac3848495020a 0x237c3f489c50fe6 0x11e423d83fd1142) (w 0x116c31888db01a2 0x2a45dc87eb13fa 0x29600288e90cc6 0x197c3c6804d0585)) (q (w 0x77443088eb0252 0xa84143860d028a 0x940158aa1055a 0x237c39085c3003a) (w 0x41446e810301a2 0x29ea026c0ff10fe 0x188c269844f079e 0x1adc2a885530c2a))) (q (q (w 0x145c47a865b1782 0x59c0b5804d07ce 0x237443f8191067a 0x137c08280ff0926) (w 0x11bc47480a50a0a 0x1fcc37587090922 0x23b446f87e91496 0x11e423d83fd06e2)) (q (w 0x18c400288db01a2 0x2ee43f589fd08b6 0x87433181130152 0x3ec0818114809b) (w 0xff40268545092a 0x23b4068847908f6 0x271400288db11be 0x1fac3f4870913fa))))))) (q (q (q (q (q (q (w 0x18c40548bb90fe6 0x2ff442b404d88b6 0x29641e88591066 0x31d2054c44f16f9) (w 0x43441a8115868a 0x20cc42c82c5107e 0x45e422883d1096 0xd140c88c751179)) (q (w 0x20d4419852f02c3 0x20fc42b810d0f8e 0x2c1442c82c513d6 0x11bc331883d1096) (w 0x2ee43f589fd0922 0x1f7c15c857883bb 0x83e1ea871b09b6 0x7ec2bb8c8b07a9))) (q (q (w 0x1f7c3b881a68523 0xb561f084db0732 0x75436a802b03f5 0x2b0a198c7850722) (w 0x24221ccc375071a 0xf9636283cf85a2 0x83a27ac2c911ed 0xdd41cc86e30dc2)) (q (w 0x424198878508b6 0x13d2107c3fd008e 0x14bc5ed454585a2 0x23f448788810992) (w 0x43410782d11206 0x69431883e50a8a 0x271424a87f30e56 0x83e22d8bb90fd2)))) (q (q (q (w 0xf962d5855d1601 0x218c440811511f9 0x4561688903121e 0x11ec026820f03b9) (w 0x18c43f589fd08f2 0x241a0eec45b1772 0x774107c84f05a2 0x74451441dd809a)) (q (w 0xb943ef4545872e 0x256c1f289948a8f 0x215c4f5885887cb 0x19fc61645c3907a) (w 0x243448788630d4b 0x13436385c305a2 0x11e40ee84f909ee 0x18c45dc87eb13fa))) (q (q (w 0x13fc56141dd88b6 0x2d8227fc0d309e6 0x9c0ff47218042 0x16fc3ef472d8042) (w 0xb4458245bf8b82 0x179239fc04d0b83 0xf8433b86af0d8a 0xb14168883e8ec3)) (q (w 0x1dc60268b048ec7 0x2692138c2710e61 0x8a415047758d7e 0xcac3b04779836e) (w 0xcc42b88399041a 0x1b8c0db87d50daa 0x1d5c14481090bd2 0x20143f986eb0e56))))) (q (q (q (q (w 0x1fa44e28495008e 0x18c423c847b07fa 0x2ee43f589fd08b6 0x2e0433b87de8663) (w 0x31c22d83730732 0x1f1e5c087de8ec3 0x179227ac4f51079 0xaf435781d5083a)) (q (w 0x834195828f0cf2 0x206639f82528bcb 0x224e067864316a9 0x17a4198c1b90661) (w 0x237e1648922917b 0x16fc19849938d8a 0x18c44c982890bd2 0x1bac3f481a508b6))) (q (q (w 0x21ca198cbb90fe6 0xe4463b49f1863e 0x2b40354aa1876e 0x8c4580c1ff015b) (w 0x1aba118c1a50452 0x8c4184832b0cf2 0x2fac4fb841d083e 0x107e0d286db0ebe)) (q (w 0x2440db82310545 0x3054196832b0e62 0xddc1ed83f913ee 0x1be453187730ec2) (w 0x69406380d70db6 0x1d8622d82890b7e 0x15c22f2c6c50bc9 0x3032590c289036e)))) (q (q (q (w 0x7541ea87df0cde 0xbec184822903f2 0x16fc2f28b210546 0x1f543af89930512) (w 0x35c0638a630db6 0x18c43b8833101aa 0x1cac3ab804d034a 0x11c40287f30dd6)) (q (w 0x2ee43f489c5092a 0xcc640c868b08b6 0x2c923b8c6e307a9 0x249a39fc3310e7e) (w 0x1afc40cc8570592 0x2c9627983089327 0x2ee43f986eb1179 0x1eec0498052917b))) (q (q (w 0x55c0ae81290102 0x75420f8065105e 0x7fc0fc8055039a 0x67c0bf83090452) (w 0x263c42b889b10ee 0x2c8415182fb0d7e 0x1f5438a875f0bca 0x35c53186db0eee)) (q (w 0x42445e80c101aa 0x1dd44c9810d0512 0xe2c02383310e7e 0x1bec4e28805092a) (w 0x1fa43ab872b0dd6 0x116c3188bb90fe6 0x31da040c04d034a 0x7ec39885450e3e)))))) (q (q (q (q (w 0xc2411481f88127 0x1b1c04042bb8576 0x7f412a85fc8103 0x1cd4369825584e6) (w 0x13c43ef85bb0516 0xe641da81a709b6 0x6dc3c286d50722 0x1cac3f4845b0c62)) (q (w 0x2ee43f787d90fe6 0x20343e886e107fa 0x2a8436a43318dc6 0x69436c871d0662) (w 0x11ec1fe87f30e56 0x18c43f589fd08f2 0x1fa44e28495008e 0x33a198c45b1772))) (q (q (w 0x23644948939033e 0x189c33f88591322 0x1a5c40c86430d42 0xa3408382a505f6) (w 0x24c3ae8b24883f 0x1a5c3bc824d0dbe 0xa840fd81ff0516 0xcc40dc8025054e)) (q (w 0x107c02383fd034a 0x11ec3f489c5092a 0x116c3f589fd08f2 0x2ee43f9872b0dd6) (w 0xb2448f40938c62 0x24e0498331909e 0x1ce43b5838d06ed 0xff428187a50f52)))) (q (q (w 0xe341c88c08883f 0x1db41cb83668a8b 0x1f7c2a283771502 0xd9e1fe841f0d22) (w 0x204026809303b9 0x179c0fb85fc8127 0x100c1fd820d078a 0x136c36985030cfa)) (w 0xe445c087df0d1a 0x1eb406a845b071a 0xa74239880d0faa 0x83f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150150839503328814783444000325636),(2,50779349004302458756079641),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(22,5132006768031256964446632226848912),(23,7969952820925856006277),(25,8560262142083443769477),(36,1491011),(37,9076843046387410083975),(38,6198651001501764984857),(53,178283313818643190094904737796),(57,117111478722713),(60,900812294652559497),(61,954862087519273109),(64,415986241059241028724246356009),(73,27916242340565821042510839920348962836),(77,11363716799950899027988),(82,5608377720133963186200),(84,8302016732800856170608),(86,24846419962445579612218703010324568835690304946180),(90,4219246330294769081509776649846929),(97,27038940035552090550680900675133361399526603145220),(103,76471568700150652136079520),(108,163423802254450952530827460612),(116,14430150857),(118,118761551274117),(119,968391031027835037),(121,7564052382712339865754),(123,123314344747336099095494722),(136,25994340335143130677428228),(138,46246061612151290875592732),(139,376371856648240179294060642328),(147,1270082716897075218),(151,1126021967331434643),(155,1013428677173125273),(156,9408852906269245431953),(157,549711270910478344306996428942),(158,1148541613997555871),(169,66195625320336024197562508),(172,900803498021822473),(176,5172628535200930178301396323115160),(178,67102983767833649421090950),(194,4549814825290800053305911852762315944169586692),(199,16711999704),(203,88521222373392),(209,345768760463617649278324521429855204778139),(210,548888),(211,27112816739),(212,26643054691),(213,1148541614534877337),(221,19948899517284195091136516),(222,1315079681447600132),(229,810742502202318980),(238,3407744426338527382975780057587732),(239,10847144912193109417990),(240,8634116660276118233255),(246,819750800968704134),(257,100067437764742),(263,7181074456),(264,1130537661184376980),(265,8523817067),(266,37480611392548597035008028),(270,235),(275,1315079681783144452),(280,1814678264449886429630551740868213905272207024698354089988),(282,130870204740245898366582796),(287,810740302977540228),(296,886458763716739078921877053478),(297,98964570316852),(298,7464659628803211030386869069488136),(300,130870278536229392593764366),(301,103365838430368),(304,75264709141079201391853694),(307,4746633541599332956700443394908308),(312,119687567112827634096349201),(328,6003850764132599520923026511167494),(330,981885336094474395),(332,837769598330101906),(336,1387141674136010772),(340,136905774579798),(341,9187550532977523703905),(342,11363577184513824161817),(349,430166095739186561128813859268043345264668),(351,27808430103891370167140360),(352,9003056067342384013476),(358,1099005867595505828),(362,68623748294478184429628589747621740550),(366,1144031961552445465),(369,1396149423549374502),(373,15385107004170954899476),(374,130870721258093759498174490),(375,8523409192380991725769),(379,100067639189659),(380,136904097587413),(389,1053946228801650850),(392,9335106447525834768546),(393,9335106447525364908189),(395,99514259046454),(401,262468981064678267941168398340),(403,2695479),(408,7181090840),(411,1053947327709200543),(419,9408893424920318804130),(431,1108004270019068111),(435,2531769444699211660680864619426469045104619717059626106884),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(443,1459208065542299652),(444,1459212463857246212),(448,9076870067985173766183),(452,954875284611965060),(460,144294679154210597108698960016868626284550),(462,9408884439714182586569),(468,1098997070629601427),(470,963883583378350214),(471,1035941177416278150),(472,1035945575865442438),(479,1148557008301646007),(487,10268573748),(488,9408965512754081022158),(490,27381252195),(491,1121530463204942039),(497,9335151509362980856004),(498,9408731281585072816200),(499,15053020595190753755202),(501,923326993851793540),(503,932334193106534532),(505,986377388634980484),(506,119860593524899),(527,1391975106638296779838979349770031808344384434620435427797464839921685),(548,831924723608170158329017245737),(554,73753035303679256004509896),(565,140202833338510),(566,981902380739747986),(571,1531274456545656852),(574,8560239617486827618436),(575,1842030525603495980),(579,118761551593620),(581,8301967182757513920671),(583,76473745668176021290655892),(590,122060287959238),(593,1013428677844263113),(610,977398225181523992),(614,113260906135695),(615,117111478493331),(623,12544308439912179998740),(625,16913375373),(627,6896554103701217329245871141478485),(634,98959670804504),(639,2150165700526935801809428260470790),(644,119688342092277903713206338),(648,1144034165945630846),(675,124825870961233410457559090),(679,5132063715993626837453501686284436),(685,136903627808916),(693,129757942939812),(696,3456788386828252150479121184780894575161032708),(700,732948758678933967724783665156),(706,1337586683192967176),(707,279796513545776008663348224020),(733,1639378441399271468),(735,1860050424959746098),(736,99514326130712),(737,684616420914790424),(738,810742502202318997),(739,7342691439533838475398),(740,99135754491495030840434713),(742,13503584177088541343790),(747,138554371571884),(752,314470321470415540720478142508),(755,13503584176538181550126),(756,11363739315200122454036),(761,131407076245678),(762,139654017433774),(768,1108020213004820678),(769,1126036811544150194),(776,15790962430028167135282),(780,1139529467276443844),(800,136905640345652),(820,1148554808607285455),(830,15053110685878018850874),(836,1144052860663316666),(847,17114833069),(849,16980476092),(850,17114833053),(852,118761685950612),(860,140203706269886),(861,841875394796600938701922123796),(874,22972247214609227875139588),(875,1751936540138848260),(876,1769950938648330244),(877,1787965337157812228),(878,1121526065158439108),(880,1823994134176776196),(881,1842008532686258180),(882,3514711),(883,8191210140627843129491),(884,123709354033353),(885,3547445),(886,1044959372659425413),(887,1148555359033942175),(893,3547409),(894,188574365188181),(895,36574286156368385428209672),(899,3514649),(900,3547417),(902,3514653),(903,3547421),(908,140204712829085),(911,3252519),(912,10920940888539839766533),(915,3481897),(916,1144014369366663193),(917,3547433),(918,10920940892388331790341),(919,124825870961239459784966194),(920,1783483730447679532),(921,124826092160020613624643610),(922,1819512527466643500),(923,4464580473187864035348),(925,14499618272979467206722),(928,14942340130748496445506),(930,69823731201487537983512728),(931,3121461),(934,2150190453584585897409895756611588),(935,1148555360644874430),(939,3547447),(940,9076766449452570189865),(941,15384967400829514850324),(944,93411162435994257180481230265525605346514924216515786791209412988613920202758),(945,12147146776),(946,9408947486807544873119),(948,9408979014756333183182),(951,3318085),(952,3763581683684949934084),(958,3481929),(959,2941257),(961,36573843348953219870400537),(963,14610298737421724516418),(964,15938536382617843548210),(965,14757962780698666025018),(966,756685010740740136),(969,2793801),(970,103065538357668497993728060),(972,2941225),(974,1013430327178428571),(976,1108009218291196117),(981,900800198816596040),(984,88521222914078),(985,954843394345042004),(988,3514721),(989,1134987379439861884),(991,1143994578694602878),(992,80273342496880),(993,963850593599782998),(994,819735405523927094),(995,4605269960567201815688686153903572392310358037),(997,3481959),(998,981901280825409620),(1001,1035908187637710950),(1003,139104663568468),(1004,3481969),(1005,8302007728900270194847),(1007,15237560107816880586802),(1008,684627416702812184),(1009,1008886589873487968),(1010,810728206269186100),(1011,981897982155816976),(1014,8523395679932774629508),(1018,419247152002633912475140212974032112369668),(1019,419247152002633912475140212974033521770502),(1020,1117012568181407864),(1021,40878466961410820634091620507504132230),(1022,3416445),(1023,9408893443614701092999),(1024,139646433468513),(1027,1139548161054711981),(1031,684626311486185496),(1034,8486403092793753395252),(1035,756683907134595081),(1036,138546787041304),(1037,12147621942),(1038,7822126636516986896468),(1039,1098995421160833093),(1044,123709555335328),(1051,1535760461839237140),(1056,139102919237789),(1057,99136086640987943144554504),(1064,3456788386828252150479121184780894575630794756),(1070,10957888426480662511636),(1075,1148541614736187546),(1076,3579051193653321211912),(1085,139101979844796),(1090,139654017433777),(1091,711649014467035166),(1097,9334908288592608772256),(1098,212945636025596127444474052612),(1103,1148557008100057247),(1105,886458763938104537795170590758),(1107,108202919607636519910301769),(1109,17047715961),(1111,76473561155678944338755746),(1112,1148557008704356511),(1114,139646433435745),(1116,2555846082366163931527589801771038),(1120,13503584176538181550119),(1122,16912425057),(1124,1148557009710989502),(1125,26296571794562482897592324),(1127,1148541614467727558),(1129,1139534415213011140),(1131,1148541613930782880),(1135,10268573750),(1136,1053944579265675409),(1148,1108007568822436055),(1149,1787965339640995844),(1160,1053944579265732770),(1161,1130538760897487046),(1168,1139528917520556180),(1173,9408911461862038323398),(1174,1148555360443572383),(1176,77076917134721799896612936),(1178,1148557008100319422),(1180,105011816611870),(1181,2576128490155799620174094440783916),(1182,1148554257240096798),(1183,1139529467276435661),(1185,77078171589914098054824056),(1187,1116972980930379896),(1189,139104597016763),(1191,140204712845471),(1205,1121531562716569813),(1213,981902380337037398),(1220,1008926177124515936),(1231,614086269754220194847312248977),(1233,13208422760010325221414),(1235,8302034751047320469649),(1237,93091568137792153970974745),(1244,12618036868861838114889),(1245,1035927977974374454),(1246,1148546560659128482),(1247,108313439240333),(1248,11363577188362450542617),(1249,9408812373322977894598),(1250,3383639),(1251,3383607),(1252,131401304367238),(1253,140203706269907),(1254,65892360838755939798630540),(1255,140204713124076),(1256,140204713017557),(1257,12544308438262644121620),(1258,1148541614534877394),(1259,93091568025196665124397081),(1260,9187541497183919374388),(1261,139104798802156),(1262,1134995625105686558),(1263,977347096280104984),(1264,140204713083068),(1265,36573474423088291454156820),(1266,1116981226327769118),(1267,8053391384),(1268,88520954478622),(1269,17114833077),(1270,1139547611433074904),(1271,73753182904654541010337960),(1272,139100905406492),(1273,140202833805471),(1274,977365238222061640),(1275,252563344724350999821138575364),(1276,1148555360443490463),(1277,8634089656273022886021),(1278,3416405),(1279,12581116359116990316576),(1280,1049422284114690072),(1281,9003074081740625051817),(1282,10268098600),(1283,3624206360),(1284,12147032088),(1285,9002984002601856114889),(1286,9371923354684687646792),(1287,8006598580850152505374),(1288,1148557009576886460),(1289,999917878962102407),(1290,1148541614467653767),(1291,127006882062505),(1292,86871686578206),(1293,972894631259349140),(1294,139105000128685),(1295,8006589573650897764380),(1296,11363577185613537116185),(1297,98966314582056),(1298,10268082216),(1299,9371635122109512581172),(1300,262470492037476332793191841836),(1301,16980590773),(1302,1135007169977704473),(1303,9335174031760237985980),(1304,139104999612573),(1305,887303695062114436),(1306,1148536116774953113),(1307,1139529467276443796),(1308,972894631594893460),(1309,3416373),(1310,262463237744594295481530785796),(1311,287227781813447336650000859156),(1312,3514709),(1313,25692699239112873404039188),(1314,9297843613625530097688),(1315,963858841211764822),(1316,13909367499717016698900),(1317,3383655),(1318,1139534415481462938),(1319,108202698242201285109932073),(1320,140204712829116),(1321,16980476083),(1322,703187724824897537175839735820),(1323,1040445326731427912),(1324,810733700538114069),(1325,1139528917520589001),(1326,13208377720165357969481),(1327,138555176222774),(1328,1099005867595538637),(1329,15089819494550180372486),(1330,10957888430329154650148),(1331,1044959372659728548),(1332,11363716812595618291732),(1333,12618144956902162448454),(1334,1148557009711120606),(1335,83571407331352),(1336,3514697),(1337,1139538264241840292),(1338,262470492369526738817313349636),(1339,1396149973036736550),(1340,138003609223383),(1341,76171329700799479589470404),(1342,999903581552361505),(1343,9076897086833086128283),(1344,262470492037476336092465086468),(1345,76473634987712128990462130),(1346,12544222866021097578525),(1347,139654017376430),(1348,138548666441752),(1349,65289669037080275546341511),(1350,136905708339416),(1351,117656133574742),(1352,98964435902516),(1353,89464679944432381115809817),(1354,1540282755446382662),(1355,136904768676053),(1356,1144006671912935464),(1357,1148555905367113890),(1358,100063075033113),(1359,113945538557681798851362836),(1360,402943173672822258811090086770538495377414),(1361,99136086609449551411879961),(1362,1139538264241578148),(1363,1139547609419669705),(1364,99135754459968184181399577),(1365,2353017031244464389915278764572680),(1366,9003056067342383816868),(1367,1139514620177006620),(1368,139104060211364),(1369,2531609),(1370,118761551200389),(1371,136905774579814),(1372,1148557009711120574),(1373,1139506924200648861),(1374,139654687866932),(1375,136903559659574),(1376,819741999438938137),(1377,262470492037476332790507159556),(1378,113260906021007),(1379,7748766872050519959116362566647870),(1380,98964436099124),(1381,99136086640974748803276808),(1382,138555109138552),(1383,12544348966810663755796),(1384,83571004678168),(1385,136904701427878),(1386,12581147876616525348872),(1387,711652309847171096),(1388,1148555359034204343),(1389,1148522918541189144),(1390,1121524412534292534),(1391,1053946228331790493),(1392,89464347903039054343864345),(1393,9335065929974206136480),(1394,124825428261900238379884582),(1395,886411011995419058449431183384),(1396,1013428677173125280),(1397,1148522920419950622),(1398,73753072152125359902728340),(1399,9076870068535266394151),(1400,999917878961954963),(1401,100064081944630),(1402,139650191532086),(1403,963880278937100359),(1404,1144050653183541361),(1405,93091900318791571029073940),(1406,1135043454063018097),(1407,5030646720144626139966433471561894),(1408,14865844342373469631540286006991325500602639777405200077209604),(1409,99136086640974748669059080),(1410,83571407527960),(1411,41211057931422660685249863994376003623),(1412,1148541614534877382),(1413,9003029029250066129060),(1414,1143993478645424169),(1415,116556756394068),(1416,86868935499831),(1417,100066162245719),(1418,99135754595085519187116040),(1419,1134986279256465449),(1420,954842291477291049),(1421,900799095143538729),(1422,139648178298904),(1423,138550545686580),(1424,3456788386828252150479121295447848218536230916),(1425,1139539361270186146),(1427,12544348966810663952413),(1428,1108016365787996358),(1429,1139548161054679237),(1430,109959283810345),(1431,1135007172259709015),(1432,1148521270884950173),(1433,631423777607526361175199858847),(1434,900819991636017177),(1435,123709488226505),(1436,20106683039604657009802977272479784964),(1437,954848886466486293),(1438,76773726314028768258408464),(1439,140201759989950),(1440,1396185707433091110),(1441,123709488234649),(1442,1067448230181314708),(1443,9335151479123860553876),(1444,10330559509787811454981),(1445,103915996545052),(1446,1697874653382606856),(1447,9298163434072474353694),(1448,1396220891536703526),(1449,549710667369995835211026317444),(1451,139100368961684),(1452,130304879992992),(1453,123709555343513),(1454,99135754491495030974652441),(1455,9076838520244908998831),(1457,15680200863405396246536),(1458,16980476061),(1459,8043618174189278814354),(1460,579421832775745762476176982148),(1461,999917878962176183),(1462,108202698242201285109817351),(1463,555397317357814417323872554587398131433476),(1464,89464348038150891455676424),(1465,9335183041156771053688),(1466,122060287959111),(1467,1139544861982556347),(1468,1108007568553951303),(1469,9297978721614351212598),(1470,119860593524848),(1471,609136625549358428175966994566),(1472,245138425051357206955090681877),(1473,981897982155882520),(1474,1148554810553598168),(1475,963857187447693337),(1476,12544348966810663755801),(1477,1148548761964232863),(1478,8560329705974398263431),(1479,8634089656273023344775),(1480,1148538315999994054),(1481,9408961004756541432034),(1482,92367366135848),(1483,8302034751047723458720),(1484,8302007724501753921695),(1485,138549740380200),(1486,77078356124919273377595554),(1487,139104999661723),(1488,92367500550184),(1489,92367097700392),(1490,16980082861),(1491,136350716928040),(1492,63778253305456582278062212),(1493,609136020532996765652469997702),(1494,126451958227017),(1495,756671264898752552),(1496,123156577624104),(1497,136905037242564),(1498,136904701411437),(1499,1108004270019092678),(1500,206716307046485),(1501,131407076384942),(1502,140204713083037),(1503,136905171460193),(1504,1148557008301383839),(1505,206716307046453),(1506,1148557009912316094),(1507,123709353959572),(1508,99136086640974748669124625),(1509,1013431976446255305),(1510,123709555335321),(1511,9224480056519031406770),(1512,76473782561669114834043042),(1513,1098997070630109317),(1514,1121515068766961797),(1515,1121531563521802441),(1516,139105000128673),(1517,123709958062233),(1518,119687567288493311217205314),(1519,17614096571487847391846150224063021060),(1520,1099005867930976420),(1521,16040902799),(1522,123709958062113),(1523,8302034751047723122833),(1524,1121530463204860105),(1525,12027736547755672788998),(1526,1693419988130013225),(1527,3791296845040390002765814717956572204096831517),(1528,10957861432924002074662),(1529,108203546837467972772839462),(1530,12581201908815595192340),(1531,9224480056518695862323),(1532,9408839381174497575071),(1533,959377234703098004),(1535,287227781813447340498492997652),(1536,117111478493317),(1537,9076870068535266394247),(1538,1013431974701031566),(1539,139105000153276),(1541,1148557009174192318),(1542,16980590780),(1543,9076838537839242788999),(1544,8191286718315256610975),(1545,462803294684607349718762296454018997731332),(1546,11437445230550093045801),(1547,1013428677843878047),(1548,8302007728900203421856),(1549,2515281263158786803703400460992540),(1550,1148548761964372158),(1551,10330361346455935025169),(1552,68010268680582949835636895),(1553,93091568137790504300855325),(1554,1040450275608510662),(1556,10330307299411780313096),(1557,139105000128669),(1558,16980590749),(1559,8265123243004034752625),(1560,1148557008301646014),(1561,139105000169660),(1562,846763051541692449),(1563,302092432050332777926875299860),(1564,16980222140),(1565,140200484135007),(1566,1067469673342738564),(1567,1130538761300140230),(1568,77078097870495646521802942),(1569,9335174021313602404500),(1570,108202919607636519171989555),(1571,1121531563521925336),(1572,8265123243004034801777),(1573,123709957996701),(1574,1076477972109123718),(1575,4990047236500344315685013342699654),(1577,117112082866324),(1578,1148555360645005502),(1579,89464348038150891925479432),(1580,1148555359906750654),(1582,9187491977934352736390),(1583,1139529467410686085),(1584,2150190453584401461496005454520324),(1585,2576128492272046993798198600974340),(1586,1387199398966370324),(1587,10921215642752396894216),(1588,1035941177416278159),(1589,1148557009174192350),(1590,105181121531399714988720156),(1594,9408852898021700264093),(1595,6004321182859828938078344638955526),(1597,89464347790445215033270289),(1599,1139544858760822896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611504,get4 s2611504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6143ef8397034d 0x151622d84fd0d1a 0x21922f2c65b0585 0x2eec55c468d863e) (w 0x1a84346865b0d6e 0x28345ad46df8cfe 0xca436f88591322 0x1ac21c80a704b2)) (q (w 0x92c13981fd0bfa 0x2e0a053c72b034a 0x173c5ce85f10592 0x1a7410b821f0d1a) (w 0x190c33f86df0d42 0xb2449446df843a 0xbb4398473990b2 0x190c36f80a70652))) (q (q (w 0x15d42bb81a50db6 0x137416a87df0ae6 0x1a742e584d709b6 0x2ae2053c6430cfe) (w 0x21c216ac65b067e 0x1b7c4648521063e 0xf6c4fb8573067e 0x1a3432d80a70a06)) (q (w 0x2064321867f0d42 0x107c2a286d30e72 0x18c40db829d053e 0x1fa43f980d508b6) (w 0x1fc453887eb13fa 0x1b845dc87ef0fb2 0x20343d680d7018e 0x1cc2053c1a514c6)))) (q (q (q (w 0x16ea176c27704e6 0x81c2fe84038806 0xbb40fc81df1182 0x13c43c341df8da6) (w 0x151c15144dd89fa 0x13740ef828b0e7f 0xe445c08c770772 0x1f4436d845b071a)) (q (w 0x1c74531880d0faa 0x77e06380d70db2 0x1a341dcc33f0bc9 0x19fc0fc86a1039a) (w 0x1b4c40c82ed0c86 0x7341f2475f8e72 0x9c21f2c72b03f2 0x1ac1f2827184ea))) (q (q (w 0x1b2c0c2839718ee 0xa1c145875f09fa 0x1fac4fe80d508b6 0x298c40686db0716) (w 0x31c06b86d90e3a 0x1f6405381df0e72 0x1fcc39586eb0fde 0x18c40d28bb90fd2)) (q (w 0x9d632189e0830b 0xa8c2a282fb1032 0x29c0ef8739030a 0x1bac39587e90c62) (w 0x1f643f589fd0fe6 0x31c3708bb90fde 0xcc40d28a6301ae 0x95439840a7808e))))) (q (q (q (q (w 0x19cc33d86d30b76 0x2e041b987870fbe 0x116c1c683b7076a 0x214a0c2c29d036e) (w 0x177c2fe41df91be 0x1a3212ac2ed0e62 0x190c33f86a105aa 0x1484164884a853b)) (q (w 0x196c19f88c90dbe 0x19fc32186a10d1a 0x15cc0ef86cb1032 0x1b5439c83db13ee) (w 0x1f643f9872b030a 0x35c06386db0fde 0x11c531880d0fa2 0x12540538475034a))) (q (q (w 0x1fac4fe87e9138a 0xcc4318845b1772 0xa4439f439781aa 0x9e4176806b0516) (w 0x206414e85d90bfa 0xfe41ff81df0d96 0xe5c55086d50e72 0x1f643f986eb0e56)) (q (w 0x1b6438e86db0fde 0x69406380d7008e 0x271424a80a708ea 0x2ee43f589fd0fd2) (w 0x354198863108b6 0x93403581fa808f 0x69436d873104e2 0x2040268046814f)))) (q (q (q (w 0x1d8c27a40478126 0x19d418086988127 0x24e0268092849b 0xf6c6364047808e) (w 0x2b605681fc8523 0x6943a680a703f1 0x2b60d280ac853b 0xff41cc81a70e5d)) (q (w 0xa242df847908f6 0xc061c8863108b6 0x11e423d83fd0da9 0xf6c1488c12872f) (w 0x19f227ac9f707cb 0x1f1c26d86df85ca 0x69426e841f0546 0x29c43f986eb009a))) (q (q (w 0x16fc3f787d90fe2 0x116c5dc87e90512 0x1cc220fc38d0c62 0x1f7c0e7822905ca) (w 0x69c0fd81ff0546 0x107c23a83b7030a 0x1bac39583910602 0x1f643f589fd0fe6)) (q (w 0x1fa414485bf0fde 0x1b6c318845b1772 0x1b8c40687d10dc2 0xe5a0c2c04d034a) (w 0x14bc507441f8c62 0x1c760cf811f0aa6 0x215c397cb2304e9 0x263a39fc21d1072)))))) (q (q (q (q (q (w 0x1cfc38e88bf0e5e 0x67c08f472f843a 0x1d7e42c8991141a 0x95412584390e5d) (w 0xb7a397c1a50006 0x1a94438471d8e3a 0x17f421c871d131e 0x1cbc17487df0aea)) (q (w 0x198c62b80550ebe 0xa242df829b056e 0x257a2bacc15036e 0xd742648a1f063e) (w 0x226a38ec19f023e 0x4742a8852f155e 0x1cbe0cf871d06ba 0x21c40c4831f06b9))) (q (q (w 0x21e23afc88f131e 0x1cbc1ae89b7063e 0x9bc16f875f033e 0x305419484030aea) (w 0x1514369829113ee 0x1cac3ab82b70cc6 0x16fc14d87ef0fb2 0x1b6c31887e90512)) (q (w 0x20343e887ad0dc2 0x107c06a80c10dc6 0x1fcc3f589fd030a 0x116c02681a51772) (w 0x148c2884403836e 0x1cbc2a88829113a 0x1d7c0cf871d023a 0x244056826f05be)))) (q (q (q (w 0x198c3698255041a 0x1be4371880d0b7e 0x69436d871502fe 0x95c001411d8652) (w 0x1a6430286750afa 0x27dc0ea8c15023a 0xfdc1fc83ff0802 0x100c23a86d507b6)) (q (w 0x43415b81b7053e 0x1ff437d872b0eae 0xa6c3f787d91496 0x18c43f482890b7e) (w 0x61420f80d50182 0x2ee43f987eb13fa 0x1340d28109021e 0xbb40fc411d88b6))) (q (q (w 0x75427a425585c6 0x1eb436d86d304aa 0x69a12ac6e3101a 0xbfc18287df053a) (w 0xa242df82550d1e 0x47415181a50dc2 0x6940c2841f01aa 0x1d5c0878109009a)) (q (w 0x27f43f986eb0e56 0x2ee43f482890fd6 0x17a208ec63108b6 0xf920c2c0d70372) (w 0x2c0212ac6e30f5a 0x61408e429d834a 0x4765dc87f30dd6 0xed41f2c5fd0da5))))) (q (q (q (q (w 0x8bc2f384ff08ea 0x6f411382070416 0x1fac4fe845b0c62 0x1f545dc87ef0fb2) (w 0xe3438d86e3101a 0xe4408781090dc2 0x11d42df84fe8807 0x7fc0fc83b70572)) (q (w 0x1f7c33d83e6883f 0x1cc423a828f06e6 0x1b4c139820f09fe 0x69c371880d0db6) (w 0x100c20f83910dc2 0x4740ee8b39071a 0x27f44e284950102 0x43c3f9872b0fd6))) (q (q (w 0x11c5dc87e90212 0x18c422d804d034a 0x13d413b86d289eb 0x1cac3188403083e) (w 0x2ce43f589fd0fe6 0x2034040811d03ba 0x1340d2810f0dc6 0x271424a838d0212)) (q (w 0x116c0238bb90fd2 0x1f7c3398bee8807 0xedc2bc82b90b7e 0x69c201850108ea) (w 0x27f43f9872b0c62 0x4740ee8b390fd6 0x424370871b0102 0xe44087804d034a)))) (q (q (q (w 0x2ee43f489c5092a 0xf921dbc45b008e 0x2fac1ed841d0b76 0x6f40fc81d513ee) (w 0x1b8c40687d10eee 0x43c08486e10e36 0x240c264881487cb 0x5bc2e184e705a2)) (q (w 0x11d436a83f9015a 0x13fc2b981d500aa 0x18c44fb80c30122 0x1fcc37d872b021a) (w 0x271424a87eb13fa 0x2ce422d8bb90fd2 0x43c08486db0df2 0x10742fe4403834a))) (q (q (w 0x8b43698403082e 0x43c371880d045e 0xf9410582070212 0x1f6422d89c5092a) (w 0x1fa43f9872b0fde 0x1f7a105c1a51772 0x27dc0d383e10cfa 0x82c0fc81d50572)) (q (w 0x1cac31883e50412 0x12543f787d90fe6 0x116c5dc87e9138a 0x69408486e10dc6) (w 0x9e4369420b821e 0x241432b892c845f 0xb4448789031102 0x69c3ef866f0b86))))))) (q (q (q (q (q (q (w 0x1ac2bc81d50572 0x434318820b045e 0x4740ee87f30e56 0x2ee43f489c5092a) (w 0x1b8c406808108b6 0x69408486e10e36 0xedc023810f009a 0x1a642e689a28417)) (q (w 0x7e40de822b040e 0x9340ea806b04e2 0xf7c1ff89f70186 0x140423a86d507b6) (w 0x1cac318820b0d96 0x1fac3fe89fd0fe6 0x4740ee8b391496 0x2ee43f489c5092a))) (q (q (w 0x1f5436d808108b6 0x424370871b0dc6 0x11c087804d034a 0x27ac4c740c3876e) (w 0x1f7a105c9911206 0x240a117c2bd05d2 0x52a126c84b05a2 0x4f444043b78306)) (q (w 0x9344f482d1121e 0x34c086804d014a 0x125408e81dd0186 0x2ee404087e9138a) (w 0x11fa052c45b008e 0x1f7c3c786750892 0x13c40d483e70e76 0x10e41fd80a509ba)))) (q (q (q (w 0x1340d2838d078a 0x11d439687f114e2 0x73c3f589fd0052 0x7ec15c85bf03aa) (w 0x9c3f9872b0042 0x125408e81dd0186 0x2ee43f48081138a 0x9e318845b008e)) (q (w 0x1340138115022d 0x77406180d3021a 0x1fa44e28495023a 0x116c0238bb90102) (w 0x11e1648852804f 0x190c33f8c2b10e5 0x1b4454289af1362 0x2ee422d87eb13fa))) (q (q (w 0x9c3668081004e 0x30e5158908814b 0x29404083cf0b85 0x9c36886cd009a) (w 0x2066328ab0804f 0x2961b983930731 0x34e48d889f111d 0x456022804103f5)) (q (w 0x77a08bc54f1065 0x34c4c8411d809a 0x77601a823e81a7 0xcfc464423f8ade) (w 0x42c371424d8cb6 0xa8415281b9051a 0x9d439c410b87ce 0x146408582fb1032))))) (q (q (q (q (w 0x15f2085c3fd034a 0x1834146828b0e9a 0xa9448e81b9036e 0x196c32b85d90542) (w 0x9d446486b905f6 0x14140d289390e72 0x137c525810b1032 0xcc422d847908f6)) (q (w 0x93434682748217 0x42c06a88190e72 0x9c02686310a0a 0x27f43f986eb0fd2) (w 0xa82085cbb90fd6 0x212a146c1b70606 0x1b140854117822e 0x42436b410b823a))) (q (q (w 0x4761fe85030f4a 0x1f7c2108581034d 0x1e2c18083e7039e 0xe5c3718b210006) (w 0xbf408480070dc2 0x16fc0c28a4b0eae 0xa9426f810f0fd2 0x11e423d83fd0512)) (q (w 0x1fac4fe845b0c62 0x1fcc37585e9036e 0x42436d43019772 0xc0408e8bdd0663) (w 0x11e423d84df07fa 0x1bac0c287eb13fa 0x18c43f485bf0fe6 0x116c5dc8289021e)))) (q (q (q (w 0x160412b85cc823b 0x2e040d381d5182a 0xf742708b6f0fbe 0xa242df8a4b07c2) (w 0x19f2180c7d508b6 0x16041ea87df05d2 0xe4e1448a4b14ee 0xf5415186df0fbd)) (q (w 0xf0c1c981d503e6 0x106c20c842104aa 0x9563da82890a3a 0x26da1c9c6430ad9) (w 0xa8c0da83930d72 0x17642ef833305c6 0x30542dc85810652 0x15640d3857303aa))) (q (q (w 0x2dbc3ef83b31702 0xf841ee84e10602 0x354525850504aa 0x1c3b386e114c6) (w 0x16fc0868371018e 0x1cca199c45b0512 0xa7c2b8832b0cf2 0x16021c9c289036e)) (q (w 0xf760ea8c150d5a 0xc2410380910461 0xf741ea87df05ca 0xfe41c982a3040f) (w 0x145c09283e706e6 0x5fc19987610a26 0xa242df8a4b021a 0x1c4453180d508b6)))))) (q (q (q (q (q (w 0x1c38586d70eba 0x69406386d90dee 0x116c08682548463 0x9560638a6301aa) (w 0xa8c24983bd040d 0x146c0bf81250726 0x140c14883fb04aa 0x198c118847509b2)) (q (w 0x27f437d872b0eae 0x1fc45388a4b0fd6 0x35431887e90b7e 0x1d743888a630f5a) (w 0x1bdc003870b0dae 0x9c08e80c70db2 0x43c3f986eb030a 0x42c22d8bb90512))) (q (q (w 0x2652092c04d034a 0x26bc58989b11162 0xa8c53b81f10bfa 0x83417282e90bce) (w 0xadc1ea87df0cfa 0x17320f8c7d50512 0x30542c082570da2 0xffc24981f103aa)) (q (w 0x2f7407b847507f2 0x494285850d0a0e 0x31c53186db0faa 0x141402681a5023a) (w 0x1fac4fe8757004e 0x6143f787d91496 0x1fa42df87f30dd6 0x2ee4144810f0c62)))) (q (q (q (w 0x1ada07bc10b08b6 0x1602085c67f180e 0x41c0e8851d0bc2 0x28a437181a90f5e) (w 0x4761f387870e76 0xddc2c081f30785 0x1fa4525877307aa 0x1ada092c7f114e2)) (q (w 0x77a0d4c65b067e 0x74602680f70d96 0x106421086e30249 0xd9c3ef811d0212) (w 0x13f40db82ff0d22 0x17a426f82a509ee 0x2c9c525847908f6 0x1bac0c287eb13fa))) (q (q (w 0x18c43f485bf0fe6 0x116c5dc8289021e 0x4960ea8580823b 0x73c53b824f0159) (w 0x1bcc0db807f0006 0xa8a03fc1a50dae 0x1f7c33a807f0d22 0xef40bf812507aa)) (q (w 0x106421184210a32 0x11cc27e84dd0836 0x1bec395875709ee 0x2c9c3f88a711496) (w 0x1fa42df87eb13fa 0x1c4436d8a630c62 0x43c08e80c70dae 0x6140d2845b0512))))) (q (q (q (q (w 0x1fe5dc87f30dd6 0x27f43ab86cb0601 0x1bac0c280c70dc2 0x47453186bf0fe6) (w 0x1fac31887e9021e 0x1b3428e40ad9772 0x195c4ca417f8f6a 0xca436589b10d6e)) (q (w 0x7dc0f9800304b2 0x14140d282a3036e 0x108421182890dd6 0x29dc12781f883bf) (w 0xa7c1828735039e 0x1f7c337867503be 0xddc1e1812507aa 0xf6c20d84190842))) (q (q (w 0x11d408680ad02fe 0x1b843b986bf00fe 0x69408e80c714c6 0x1cac3ab8027009a) (w 0x3dc3f88a711496 0x1bac0c287eb13fa 0x18c43f485bf0fe6 0x116c5dc8289021e)) (q (w 0xf3c429407f83a2 0xddc3b7871a815b 0x10402283c30af2 0x31e000841b0832) (w 0x1c6c02c80450af1 0x406387411502 0x1162a184788003 0x145428c80011585)))) (q (q (q (w 0x243c12688f680b3 0x3de3118566818f 0x24a062c0c509fd 0x41c02c409380fe) (w 0x1764092405994e2 0x195c35c8905102a 0x41e33f892d068a 0x145c1f381090dc5)) (q (w 0x1644408107121e 0x2f6c26488fd06ea 0x240c41e89070002 0x1fcc3958505034a) (w 0x1fc453887e91496 0x11e423d83fd09be 0x1fac4fe845b0c62 0xb4442c40599772))) (q (q (w 0x7ea08ec9eb020f 0x1b8c01580250572 0x116c0d381090fbe 0xac01281fa82ff) (w 0x28aa0c2c1090dc6 0x6140ea817f0cde 0x694000874107ce 0xb4442740018a2e)) (q (w 0x16408e800102ff 0x29c43f487f30e56 0x11ec1fe84df0fe2 0x27f422d863108f2) (w 0x215a000cbb90fd6 0x402cc90d05a2 0x8601083c48003 0x72a08ec10f0db1)))))))) (q (q (q (q (q (q (q (w 0x2d4435c41a78ba2 0x4942bf85d90c1a 0x17ac5be41d183aa 0x195c18c890483bf) (w 0x243a085c8c90216 0x19fc0614107820e 0x7c610e89bc8187 0xcda0fbc21d0449)) (q (w 0x8741894207843a 0x89610e8a7a841b 0x2b7a118c21d0615 0x8741a3424f843a) (w 0x96610e8b2284ab 0x2cca14fc21d0621 0x87400742e9843a 0xc0610e88ae801f))) (q (q (w 0x52185c21d11c1 0x87400c4015843a 0xc4610e87fe8033 0x2f42189c21d16d1) (w 0x8745ce4333843a 0xd1e10e8910866f 0x27ea1b3c21d171d 0x8741334377843a)) (q (w 0x78610e81e084cf 0x141408589eb15d5 0x14013810d020e 0x42e0f7807f0126) (w 0x41c085849303a1 0x292c3f987570a0a 0x1fc0498bb90fd2 0x41e0f78005004e)))) (q (q (q (w 0x232c47e83fb0041 0x2f6c27f84c91836 0x694481883d120e 0x170408780b70d16) (w 0x43f88a710a0a 0x145c289800500fe 0x27f423a8027020e 0x1a2c0498bb90fd6)) (q (w 0x86318845b03de 0x1ac0fa8b4104e1 0xeda085c1a50db6 0x49c05382710452) (w 0x15e415c87df0cf2 0x1c2c36d82270216 0x69436b8717000e 0xa740a08234814f))) (q (q (w 0x73c0f980910e6a 0x1f7c33c86ab057a 0x1b8437d872b0eae 0x6d45a34141834a) (w 0x191c14382b903f2 0x52c055818283a3 0x15c40e7822b0122 0x19e409381ff03fa)) (q (w 0x29c0e887df0282 0xfe41b983ff0802 0x1d5c318817f07ce 0x30437d870f0e56) (w 0x1c38586e308e6 0x94c0d28029016e 0x1b8c37b871307aa 0x2dc08788cb023a))))) (q (q (q (q (w 0x69422d80210052 0x45dc87e90fe6 0x1403f8093021a 0x41c28b85130d16) (w 0x492010c1ef004e 0xa1c24982bd0d5a 0x7e40da8319056a 0x5fc1f383730216)) (q (w 0x145c28980c10c8e 0x1c5c2bc8185020e 0x1fa4525810f0dae 0x7543ab8109034a) (w 0x1fc00080290042 0x1fcc3958005004e 0x7bc34580931772 0x7bc083807f04a6))) (q (q (w 0x36410780c48123 0x43c04884750e42 0x145c01081d50212 0x18c422d8001020e) (w 0x140d2807f004e 0x1fac4fe87f30e56 0x7bc34580931772 0x86147822e8003)) (q (w 0x19f413881d10fbd 0x1a2c2bc806b0042 0x1b5c38b86db0dc6 0x9ec0ff4021834a) (w 0x6f40a5817b00d6 0x19f4093820905ca 0x840e782b90fbe 0x1c38586e30d16)))) (q (q (q (w 0x1b440d286d70e2e 0xf541f383730802 0x1d5c31880d90dc6 0x1434285850f0e1e) (w 0x30401380010a0e 0xa408e873d08e6 0x2ee43f9872b0fd2 0x140d2807f0126)) (q (w 0x24c087845b03de 0x7bc002817f03de 0x243c45889048043 0x42401040299102) (w 0x24c282807f0052 0x9c000850d0a1e 0x95c15e402183de 0x4942bf85cd0c1a))) (q (q (w 0x142c368849303aa 0x1f5401380010a1a 0x1fa4525810f030a 0x75400281a50eae) (w 0x24c5dc87f30e56 0x11d2010c02103de 0x18c422d80210a86 0x45dc87eb13fa)) (q (w 0x116c02281ef004e 0x2ee43f589fd0c62 0x60f780270002 0x2b2010c28f0a8d) (w 0x7bc03f80050d96 0x7bc002807f00b2 0x64441a40018002 0x5aa002c9e91096)))))) (q (q (q (q (q (w 0x262a013c6b917c6 0x1b2c42940298d96 0x16600787e4808b 0x11ea035c2c90f89) (w 0x643e2407f818a 0x13441d4091801e 0x61c439404d8002 0x6340c388108127)) (q (w 0x3445248bc2814f 0x106c20c83bc8157 0x2de0878a62815b 0x1ec4438819110b5) (w 0x366167804c818b 0x11e44fe87eb1771 0x4760228856820f 0x16600c801500b1))) (q (q (w 0x36408e80d1163d 0x1fac5e18b1e8283 0x3640a0847913fa 0x2e6a0a0c63108b6) (w 0x7c435b414b8002 0x50416b814a82f7 0x4c36587ba8283 0x24220a5c017001a)) (q (w 0x344167817f8da2 0x116c083804d15a2 0x3542e141838c62 0x304345846f022e) (w 0x240c2a78a58822f 0xb3c06880c108de 0x12440c18107022e 0x1414318866308b6)))) (q (q (q (w 0x1e32083c04d0282 0x2e8a08bc00f0032 0x2ef443041838002 0x11e416888db01aa) (w 0x2ee432187eb13fa 0xb5c000863108b6 0x23d20a0c1070282 0x4083814105ae)) (q (w 0x23dc068883e820f 0x212c06889028283 0x23242f68332830b 0x19fc41c865714da) (w 0x195c1a48026837b 0x2fe20e8c2e903ee 0x35441e41f386a2 0x1ae20faca591066))) (q (q (w 0x7cc0e842098bb2 0x83e2a1810683a3 0x36410ec0011449 0x364082883c81b3) (w 0x89c0008a22844f 0x364564422781b2 0xd3432183328453 0x8a4486867f0d6e)) (q (w 0x229411388f70cb6 0xa206cc50501b2 0xcc2113c10709ee 0x2dc153847b0056) (w 0x18c422d810f0512 0x1fac4fe87f30dd6 0x263c28280d2816f 0x83c425810501fe))))) (q (q (q (q (w 0x4ac0fb40d3844e 0x1ed4531847a844f 0x136445c851d07fa 0x1eb405b87a68453) (w 0x43c31882290522 0x2de3f589fd08b6 0x83c117c2d711d1 0x2192069c00101a6)) (q (w 0x1320b0c88302c2 0x12442378161058e 0x58606985050cc6 0x3fc107c2c7107d) (w 0x220a0b0c04d02c2 0x195c5f142358322 0xd1423588c90d72 0x95e1638883124e))) (q (q (w 0x140402680d30a0a 0x215a138c10702c2 0x3fc13dc83f049a 0x14140b0850104e2) (w 0x45024161820e 0x8a20b0c16104e3 0x2b41e283bd0086 0x1fc453887eb13fa)) (q (w 0x2b626489a68087 0x10c23986970549 0x238c08687f30dd6 0x15442a984c90872) (w 0xa2422d85410002 0x1140cf86310cca 0x58415b8049020a 0x34c282810701b2)))) (q (q (q (w 0x41416b80448087 0x2da021c04302c2 0x15040838043021a 0x199415b804901a6) (w 0x10e06c863102c2 0xac18181090375 0x3542f482a508f6 0x1fac37589fd0086)) (q (w 0x43c14480490fe6 0x3640b082b70cca 0x10e000863108b6 0x24a400082c711e9) (w 0x41442c40b78086 0xb5c05b804301a7 0x10e000804311ea 0x13416782c711ed))) (q (q (w 0x281c31880aa816f 0x249a055c00108b6 0x13e416388650d4a 0x2dc02680ab09ee) (w 0x2ac0828ad08157 0x10b421786b28157 0x10cc29f40d98762 0xe5a083c8c91572)) (q (w 0xb5c05541618056 0x5400d40ab8306 0x1a8a0c1c00f0032 0x32c4294229847a) (w 0x1142e1428f90e6 0x263a022c0b7020a 0x4a413340298052 0x11610e8044816f))))))) (q (q (q (q (q (q (w 0x116c1c680a500fd 0x23a203fc4f30c62 0x41448d8001058e 0x8ba094c0ab1096) (w 0x584153421d8002 0x874094422f88f6 0x34410741298156 0x220c49c8c74843b)) (q (w 0x2f8c35c426790ca 0x99e16382668523 0x29413382c71229 0x13c410780ff01f6) (w 0x11ec23c8363164e 0x116c5dc87eb13fa 0x114094804d043a 0xb1c441421d8c62))) (q (q (w 0x83c07f82570a5e 0x83e094804d043a 0x116c10786fd0929 0xd1c1ae420f8086) (w 0x11e210ec24f0256 0x20cc0fa822f00fe 0x14bc0b381f3043a 0x20d40028adb092a)) (q (w 0x42437589fd138a 0x1fcc3f587e9021a 0x199408780491072 0x83c15b81050512) (w 0x2ac021863108b6 0x13409480450536 0x7dc11c815c8087 0x59c127812b06ba)))) (q (q (q (w 0x2184297834503e6 0x43416b88a110fe 0x30406a819f140a 0x10c09480450002) (w 0x1fe3218a1c809b 0x11ec015822b0375 0x1bac4fe85e9054a 0x43c3f987eb0212)) (q (w 0x13413882890cca 0x114000863108b6 0xae0218113034a 0x45a021c1610541) (w 0x540484045802a 0x24619a81f6809b 0x414055c2c71251 0xac00088f510b2))) (q (q (w 0x4a627c8878822f 0x447a82d7022d 0x8d448d402b8056 0x24619d8090822f) (w 0x2f7a05bc18b016d 0x344429412b86ea 0x6ee362895a82c3 0xaa107c6c71315)) (q (w 0x45d082c715e6 0xb5c477421d8056 0x1b14000823590a6 0xae10e81050056) (w 0x241c00082cf11d9 0x16fc3f4421d8056 0x1e5211cc2890cca 0x95e5938501060e))))) (q (q (q (q (w 0x87411c82c7123d 0x18c4000802b11da 0x313c2c7400188b6 0x215210ec5b10057) (w 0x20d211cc8750196 0x2a92133c85b0196 0x11443fc4271837e 0x14b43fc429d889a)) (q (w 0xb9629a87f88573 0x2e4a198c5d103ed 0xe2219ac5b10bda 0xec61e434994e6) (w 0x8721a6c56d0ad2 0xd143a7404b8096 0xe4e012847a871b 0x8921d8c5f10d79))) (q (q (w 0x9a419943b78712 0xcd619a82e88667 0x26d41e7c6c91359 0xf7e367892287b7) (w 0xb921f0c5eb18d5 0x1b044ad42e58a7a 0x1b044c543e592be 0x26ba1fcc98f07cf)) (q (w 0xffe36483fb8d86 0x240a200c801136d 0xe2c24a44039522 0x5ac5f186bc882f) (w 0x106e31c8bfe8833 0x20b4542844513fd 0x5bc0c9819b10ea 0x10760f789e68337)))) (q (q (q (w 0x1b3c4c6441f8002 0x108e0c885508843 0x2262222c5210ff1 0x2acc4e0444981fe) (w 0x876328821c88e7 0x18e451d89fd045d 0x11d627780a4845f 0xf04220805d14e9)) (q (w 0x11ec3cb877d077a 0x11fe07d845b0256 0x2ba226cc9df0aa1 0x13764c6895d13be) (w 0x137e5cc85230ff1 0x263442a818b09b1 0x136426e84de89b3 0x21540c5895d13be))) (q (q (w 0x10c3ad418b931a 0x1a72021ca3b13fa 0x190c2e7837d01ee 0x10e31c804281ef) (w 0x249210ac22b0429 0x137e16384d9820a 0x1dc220fc001083e 0x18e420d8c3706ea)) (q (w 0x139e17d89e089c3 0xcce35983330d6d 0x1252278c1b91641 0x271c4e28a4b07ba) (w 0x27140528a6a87bb 0x106c27087430cee 0x13d631c845b054a 0x29ac23c847508f5)))))) (q (q (q (q (q (w 0x1d0c3a589c51482 0x84278447588b6 0x863cd87910eae 0x29430886e50929) (w 0x11ec18484ef0cf2 0x1d740108a8508f2 0x6e437186d707aa 0x13d423a82a70456)) (q (w 0x143431c8109021e 0x82184c45b0512 0xa9415381b90ee2 0x86144879b0dd6) (w 0x16bc3368a6f13bd 0x2134328863b108a 0x311a1eac66305b6 0x1244237854109a2))) (q (q (w 0x163223ac3b30ca2 0x96c41485ef0cd6 0x1a0c20881f71706 0x2d140ae86230d02) (w 0x6140cc8b650d42 0x3040fa831f08ea 0x194441c829b0c76 0x11d61ea82db109a)) (q (w 0x13be21684250aa5 0x72c0048b7f18ba 0xdc436e856d0ba2 0x43c010800508f6) (w 0x15743368109021a 0x11d4184884b0b52 0x116c426865107aa 0x69416c863b0d16)))) (q (q (q (w 0x279c15b86390536 0xa8a184c2db0cc6 0x305419584f10576 0xa243ab872b0dd6) (w 0x29bc4ef8a2e8577 0x198c0fa831f1402 0xe4a1eac29b0c76 0x7ec3a5810b1482)) (q (w 0xcac27882a703f2 0x8bc3a88725182a 0x7541448639034a 0x116c08783d50212) (w 0xaec3e78ae68217 0x35406b86d70eba 0x43c31c81a50d16 0x8be1c881d50212))) (q (q (w 0x212c002866b1051 0x1a04364856d1706 0x1a842e788530c46 0xbec0da83711562) (w 0x8bc15282a708f6 0xf7408687430f22 0xb6c184810b0722 0x18ec331845b13ce)) (q (w 0x20fa085c2890c72 0x1b244ad422f8596 0xc2632a89228577 0x42e08582db045d) (w 0x19fc35a834515ad 0xe4e34f81f0845f 0x2ef40fa43d58d6e 0x13d614d84758c76))))) (q (q (q (q (w 0x13f65428bbd1065 0x1e6c37584e70549 0x16bc33689df09fa 0x18e431d866308b6) (w 0x20fc14488450c9e 0x92c2f944ff8596 0x6dc0dc84330006 0xa9435a88c905c2)) (q (w 0x2b6c60a8109054e 0x19fc0d287570dd6 0x2e12001c84d0512 0x1e6c27e89df0b66) (w 0xb2c41f84ff0006 0x18e431d866308b6 0x1cfa27ec8450c9e 0x1e8c24a44ff8bda))) (q (q (w 0x13fc42680030722 0x1a7c0f888c90a0a 0x116c165883f045e 0x193c41c86390d16) (w 0x20ec42c84f509fa 0x1ad2001c10b05b2 0xb6c001410b8bda 0x1ad421988c88007)) (q (w 0x19fc619422f8cfe 0xb6c169883c89eb 0x31345bf40038006 0x1b2454e80028a07) (w 0x1b2454e45078596 0x14560be8c1e8a17 0x2b4a28cc1051235 0x12540fd838b039a)))) (q (q (q (w 0x1d0c3a489c50e4e 0x7fc38f82ec8a37 0x17642fe451d98ee 0x162c2e582ed0a7f) (w 0xe2c1da86a30db6 0x1f7423d849506ea 0x1c8c39589fd138a 0xa2c17d851d0e4a)) (q (w 0x116c28d82ad0542 0x4142ae85730c72 0x34403380fb0206 0x2dfc4e284168a37) (w 0xe2423d80090f22 0x6d42b68a7306e2 0x41448a89230a36 0x11bc2ae8519098e))) (q (q (w 0x124068863908b6 0x146220bc63b0cda 0x124c23f451b898e 0x41448a89230206) (w 0x105c28b85130a36 0x34431c863b0cda 0x237220bc5a90092 0xb2c20b847f820a)) (q (w 0xab414582ec882f 0x124e39586eb03fe 0x2f5a28dc1170aa1 0x146431d8543898e) (w 0x2b1c4d5874c8a8b 0x20242ed81b70b02 0x248c37584930f96 0x12543d1879f0dca))))))))) (q (q (q (q (q (q (q (q (w 0xe4455583750db6 0x19c07d81030c72 0x3440248105122a 0x144c095449388b6) (w 0x3ec55584930a2e 0x24541c880670206 0x1514082891d0927 0x105c068863908b6)) (q (w 0x4aa20bc47f0092 0xb2c20b451386c2 0xb4c08288f6882f 0x141c16584170a8b) (w 0x220a20bc00305b2 0x1322a3c1171732 0x220c2a3851b0a46 0x116c249451b95d2))) (q (q (w 0x12408280d10c72 0x45c263851a8927 0x41448e80ff0926 0x105c32a86510a32) (w 0xb6423f80030a0e 0x45e20b86550006 0x105c00186550a89 0xa343fb4117822e)) (q (w 0x40c3cd86eb082f 0x964542824b0927 0x22a427a82fb0d1a 0x18e422d80491252) (w 0xb2c283c10501a2 0x237228cc003022e 0xb6428c81050596 0x19fc55e45198006)))) (q (q (q (w 0x414001451b9866 0x151e16588f68a8b 0x45c2a2851b0632 0xb2c49445198a32) (w 0x246c4968ac08a37 0x151428d867f0596 0x146628c81170006 0x151a2a2c63b1855)) (q (w 0x1954394454785a6 0x45c00185190c9e 0x45e2e7869c8007 0x41428cc2cb123d) (w 0x153c16d884e8a9f 0x214a001c0030a9f 0xb6c53745718b32 0x16be27882a68aeb))) (q (q (w 0x142e2ba82cb0a15 0x170c42c847509f9 0x11d61d9868b1076 0x11d4165850708fd) (w 0x11bc33684d10a16 0xb6416d85410922 0xc2c982d30c76 0x13f4082854689fb)) (q (w 0xb6c268850b08ea 0x11bc169866d05b2 0xc2c9863b0922 0x169442944758a82) (w 0x13f633189df13ce 0x141e48d84c71229 0x131c48a85a51245 0x13f423f81051236))))) (q (q (q (q (w 0xb2c16d82d90cda 0xc2c9863b08ea 0x13f616d884c88eb 0x198c16d857113cd) (w 0x11d4328800309fa 0x15c60c8887e89fb 0x195432881051239 0x166408283088b63)) (q (w 0x195416c847f0b62 0xe23a800309fa 0xa184c23d0395 0x41e740038a9e) (w 0x9644f044758006 0x1a7c0f88c0b0bda 0x153e32188d109fb 0x265c2a784751369))) (q (q (w 0x4ea23ac0030002 0x20a4296811b016e 0x7dc3fc835d04ba 0x17443408683040e) (w 0xc7c5b286a10b9e 0x2de0cf864311a2 0x1a8420a85cf16e5 0x11ec279812b0d46)) (q (w 0x43c084802108f2 0x354321863908b6 0x43444c80b710ea 0xb4448582c9124a) (w 0x4ac28b8a948043 0x11e42798109014a 0x1d2c4e28a41021e 0xbec20d82a50e86)))) (q (q (q (w 0x2dc43a80d50042 0x26d408688990316 0x116c23a898d0a9e 0x107c4788997034a) (w 0xb4448582890c72 0x442a82c9124a 0x13e443a40218006 0x15b2052c19b0326)) (q (w 0xf3a095c567034e 0x190c095413b8006 0xb2408689248257 0x62c0cdc8990327) (w 0x4ee00188550276 0x265c09d854f1369 0x16944d6413b8006 0x4ec00189e7034f))) (q (q (w 0x168c429413b8042 0x9641ae44759076 0x153e582813a8a2f 0x1a7c0f884ff1815) (w 0x20e4426854f10b2 0x1a0435044ff8d16 0x2ba45cc8b7d0a9f 0x262c08684c9112e)) (q (w 0x153c02245b19246 0x132450c8ae91732 0x168c50288e9021a 0x238a2a7c6430b62) (w 0x43448d45b1965a 0xb242a7819f000a 0x4ec2d884ff0d8e 0x168c439454f8042)))))) (q (q (q (q (q (w 0x741cb45bb90c2 0x290408781090256 0xa9420d874b06e2 0xa6c22d89230512) (w 0x18c42c982c90d8a 0xc7c2dd80d505f6 0x840d2855d0a9e 0x13fc16b84ff0276)) (q (w 0x16fe2d189948a9f 0x173616b85c191d6 0x13fc09d80210a9e 0x168c4f088f48a9f) (w 0x26c22f0c64318fe 0x23322f3c8f50b46 0x184645086058b46 0xe4c12c85ed1815))) (q (q (w 0x17842f386110ce7 0x19d62f6858c8bc3 0x17362e682d70bc1 0x4ec01084ff0a9e) (w 0x24242d188da89ff 0x8423a82d10a9f 0x94a33bc4ff0276 0x20e233cc1ef1412)) (q (w 0x19e409d467b85ae 0x170233bc67709fe 0x17342e146798bc2 0x8434584ff0cee) (w 0x168411a44ff8276 0x4ec01084ff0b4e 0x4ee2d1899c8043 0x213c09d82d711d9)))) (q (q (q (w 0x8400189a10002 0x4ee09d88ec8043 0x64c44c86c90315 0xb940e844ff90aa) (w 0x43444c88d10312 0x190c34f8a110b9e 0xb2449284ff136a 0x13fe00189ad10aa)) (q (w 0x42ce85950469 0x13fe01084ff046b 0x2a14086818b1131 0xa24152874b1482) (w 0x215422d82c9124a 0x21d417d863901aa 0x13fc18c890b063e 0xf6c4c6418b8006))) (q (q (w 0x8411a818a89ff 0x35419585ae8317 0x2dc3ab8875182a 0x1b242c0898d0f9e) (w 0x226431c89a10bb6 0x754084810f0326 0x24941ee87430512 0x167c22d83910592)) (q (w 0x143c05240b7935a 0x67c0c4898d1132 0x9d44da40a588b6 0x165c4d640b7816e) (w 0x2dc11ac8f1083e 0x21540c58021034a 0xb4448540b78006 0x2de0018855016e))))) (q (q (q (q (w 0x12544da850503e5 0x1d0c44c89c507ba 0x249414482a5021a 0xe4422d859f0592) (w 0x242c052863901aa 0xc6412c8875046a 0x8405b82fb063e 0xc46888550316)) (q (w 0x2942cd8000814b 0x1122010c0210316 0x1c2428a40a5830e 0x634542882d0f36) (w 0x21d407f889913ca 0x296068845b014a 0x23c4010800309bd 0x62e0088b7e816f))) (q (q (w 0x136211ac27f0601 0x43444c4301858a 0x107e180802087bb 0x137c478450f8006) (w 0x145619e889289bf 0x29446880ff1132 0x44c0f7890b05be 0x143c2d7c0030042)) (q (w 0xf3e1e7898c8a1f 0x143e001850f016d 0x18e422d84931509 0x173c22980b48927) (w 0x72c0bb8ab1105a 0x11ec00e8b4906e2 0x105c3a58a41072e 0x3ec1ac80430e06)))) (q (q (q (w 0xc744ae845b0206 0x124c4c681ef0c72 0x242c46882590496 0x22644d0894505f6) (w 0xc7c43a8a5901fe 0xc6448580a50632 0x2dc001850f0042 0x64428a40438006)) (q (w 0x278a05ac5a3112e 0x262a1b1c36306c2 0x16fc2f086c7016a 0x7bc08280ff1246) (w 0x4302859d0b46 0x72c3218be0816b 0x11ec1cb8371003a 0x3ec20b874b1482))) (q (q (w 0x116c2e0813b0206 0x92c0f785930c62 0x2424000859d06c6 0x163a00ec0010b46) (w 0x79c2a985510796 0x4140c889230cbe 0x170444b898b0aba 0x407f82590b26)) (q (w 0x19e400e85050a1a 0x9645968a5913e2 0xbec18e831f0632 0x168c2ce8605016a) (w 0x2a7200ec00103de 0x4ee47780b5858e 0xb3c4774363803a 0xd8e3628362872f))))))) (q (q (q (q (q (q (w 0x41416382751251 0x409d85950cf2 0xb7a09dc01d06c6 0x4ec02143cb849a) (w 0xb1c491413b8042 0x145608288a88a1f 0xa822dfc2c715e5 0x165447745c39566)) (q (w 0x19cc4dd45cd8cf2 0x4142e682c71252 0x4ec1b1801d0002 0x22a209dc0210086) (w 0x22840828363858e 0x10c010801d0276 0x10e1258416803b 0x14b4610413b8dd6))) (q (q (w 0x178646888928b9b 0x274c1b984db0731 0x290420d84e1092a 0x1d0c3a58287138a) (w 0x92c0f384170586 0xbec18f825910ea 0x23444a289a108b6 0x17844cb865f0c72)) (q (w 0xcf4052810301f6 0x3fc44c8105124a 0xc010890b01a2 0x15444c640fb803a) (w 0xecc26985050a1a 0xe66089849108de 0x9643d1813b10e9 0x16bc24a82fb063e)))) (q (q (q (w 0xe6407d81030722 0x268400e845b014a 0x34431c88d1128a 0x2dc01080031216) (w 0x143c47740a58006 0x41400085a10b4e 0x29600e8021014a 0xe5a05bc003083e)) (q (w 0x2dc00085a10b4e 0x2632052c01d014a 0x2f0443a824b0926 0x226417d831f04b2) (w 0x41407f892504ea 0x34446889451342 0x26d418084df1216 0xe05280210006))) (q (q (w 0x169c47780b50041 0xc000801d0b42 0x7dc0f086748007 0x2243fc401d8cae) (w 0x860ab815d025a 0x15a2044c0090395 0x452052c9ef046e 0x14f45be40b58e4a)) (q (w 0xcc205bc89f0a6a 0x188c4f740fb8d06 0x193c2a141158d3a 0x1a8407d86a2825b) (w 0xd2409540fb841a 0x4aa09dc00d035a 0x55e004812b8712 0x8362e882291549))))) (q (q (q (q (w 0xa8a114c23d0add 0x13742224301836e 0x11b2198c5511052 0x28ca05fc0bf09d2) (w 0x39440e4349806e 0xbbe25782ee872f 0x2b21ccc4a718bd 0x18f42a140ad833a)) (q (w 0x26e319809a833b 0xc8a20dc643022d 0xd8436a432386ca 0xd963198bec86c3) (w 0x2a7a07dc64301f5 0x18dc12b441f8c72 0x7660ec825084af 0x17e220805f1585))) (q (q (w 0x9462d2859f1329 0xb0a220c2db1095 0xae2222c61d0c4e 0x112c00742b98a46) (w 0x17c1e0446d889e 0xa9a02fc5a5077a 0x14841b344938372 0x136e2958b96892b)) (q (w 0xec2198c3311319 0x2e4a1a8c53d06a2 0xec62ae85a90bd6 0x23ba26ec44d0aa5) (w 0x262a270c5950b3a 0x21fa274c8e90b46 0x16c2286c8970b46 0xe22287cb2d175e)))) (q (q (q (w 0x248a1e3c3c7080e 0x15422a1c8dd0b46 0x252c0fb45af8a46 0x1a8214fc647053e) (w 0x2df22d8c6230c2e 0x16544ab45e18a42 0x118c3fc460592b6 0x37c2328a368c2f)) (q (w 0x19de16589168ceb 0x121a33cc33f045d 0x19f61c386ed0072 0x274211ac23506b9) (w 0x1a36322867f100e 0x962347c8cd09f9 0xa2c15340438086 0x79c0fb451d8a3a))) (q (q (w 0x1bac395851c83cf 0x26604c816a8a3b 0x19142e783830add 0x78c32f87fa8d23) (w 0x1aae2e789d083c7 0x1ab62ae81c10dd9 0x5a2145c28b0549 0x10a4213826d044e)) (q (w 0x89e25e818e82d3 0x20a42ab893f1705 0x150441a80050b5e 0x5400c83688b5f) (w 0xe1e1c3838307ea 0x2d144df80910469 0x1a84108831f02ba 0x1ace18f819916ca)))))) (q (q (q (q (q (w 0x2b0235ec5a50b91 0x73c53b46d3820a 0x25405741cf865a 0xdb41b48618812b) (w 0xcb6007801907ea 0x2a2a33cc65b0cf1 0x28e4073894700de 0xdfc59f822f0c42)) (q (w 0x118c00a46d5899e 0x274424289470b9e 0xdfc26786d51802 0xb6c42946d58726) (w 0x1b7e16d88588db7 0x1b8e48486c9121d 0x1b5646886450da9 0x1b9632284630909))) (q (q (w 0x1244083865b1625 0x1aac5be41078a82 0x41c0c481d10a7a 0xe4c34f837f0dca) (w 0xe4c1174107919a 0x1be627e89948def 0x41e36a86d1020d 0xf6c36ac6c71169)) (q (w 0xb9635582e487b7 0x1a7c0cd818903a2 0x1f020cdc3db11a2 0x30ec57246fb81ba) (w 0x248c0ea86fd824a 0x23341c883930592 0x1be41b287e91496 0x256c16b88ef0a1e)))) (q (q (q (w 0x41c0cd86d1119a 0x2942083c3db0c8a 0x112442a419b8ce6 0x249412682e5020e) (w 0xf6c0838855020a 0x1c4607f88528df3 0x41449186ab016d 0x2de4298711112e)) (q (w 0xf6c08386f90da2 0x1aae33d88a0820f 0x105a37cc0ff10a9 0x64c37c47118206) (w 0xd6c0b141939132 0x2f8c13285e5052a 0x249412683370a6a 0xc741a28855020a))) (q (q (w 0x7ca0b1c8d104b2 0x1c640b1818905ca 0x294446882590326 0x58c468819a82c7) (w 0x2dc1648b1282c7 0x66e33982748327 0x7543f48a4b0df9 0x256c57b89230cca)) (q (w 0x130c16488ef09c2 0x12444ca80b705ae 0x64c34783450c66 0x41c32281630da2) (w 0x1b4406140b787b6 0x2572061c3db016e 0x2942083c82d00c6 0x2dc061890b0632))))) (q (q (q (q (w 0x118c31640b787b6 0x6c40d983f50187 0x434082883482c7 0x220c07f883e8327) (w 0x2dc16d82cb0326 0xdb4078848c85cb 0xfd400c800f002a 0xcde32285cf070e)) (q (w 0x8bc16d871913a2 0xd145e285350c9e 0x462172c0b705ca 0x191461545c38b86) (w 0xb9436f80b68bcb 0x19cc082851a8ce7 0x1b6a172c2e5016e 0xb2c4914673820a))) (q (q (w 0x2dc28582e48d1f 0xb9416980b685cb 0x3243598878816f 0x6407842e58182) (w 0x1fcc37587108a17 0x142e007850a8df3 0x123237ec6250909 0x30722e2c56f0b8a)) (q (w 0x32404d47118686 0x1c5e14487368e27 0x212c48d871d8192 0x17a38fc2d7058e) (w 0x42406085dd103e 0x1bac087809b024a 0x29c43f48a4b0fe6 0xe4431986650fe2)))) (q (q (q (w 0x26e430588a680bf 0x93416a85050bb2 0x261c49b805f1236 0xbec45f84fd130a) (w 0x292c4e2864513c2 0x17e31986650fd2 0x27d420b81031095 0xdfc62986e50182)) (q (w 0x1fcc375805f12aa 0x261c49b80030cca 0xbec319871910e2 0x19144f082590496) (w 0x262423184d7117e 0x1a2c10589d10b9e 0x74202fc8e91322 0x43444780050a7a))) (q (q (w 0x19e448d88bf020a 0x1a7c4c584e900be 0x165438f40059322 0x13f44f0898505f6) (w 0x22fc322868b0416 0x264438c88711316 0x26344c586c5000a 0xc441964005816e)) (q (w 0x173c25f8bdb0a42 0x14841e5405f93a2 0x1c644f5805f066e 0x2162081c00513a2) (w 0x1b404a420b960a 0xc2c04ac3f300db 0xc3c12c845701ba 0x1ba45e984890692)))))))) (q (q (q (q (q (q (w 0x1b9435085e5143a 0x2df416ac68108c6 0x155c49f8645119a 0x1442188c4bf033e) (w 0xc4436288d905aa 0x12fc0cf8557127e 0x1be45e142d58c8a 0xc4612580c90c66)) (q (w 0x96443989090a1e 0x179451586e905f6 0x191434084630d42 0x23344ce894111de) (w 0x188c31285c4865b 0x1a8c34e831d0632 0x2df41c385cf0797 0xcb63228853065a))) (q (q (w 0x96443c8311121d 0x179451582fb0623 0x25344d486450d42 0xacc184441791b2) (w 0x173c34880390d46 0x1a041c38511091a 0x216420b86230c4a 0xcb436288f50bce)) (q (w 0x14322810305aa 0xace25f8bcc8207 0x1cfa196c5f10e21 0x19e419682590a2a) (w 0x19144f0868b0566 0x304226bc103000a 0x225c0c8852d040e 0x233418e825901fe)))) (q (q (q (w 0x145615b82de89d3 0x33e08c816f019d 0x30406486b310e5 0x14544918091019e) (w 0x24245e187f30e12 0x189c35185d1119a 0x1ba44ad80670a1e 0x23bc32286a10c4a)) (q (w 0x41440d45f190a6 0xacc42984e90be2 0xc7c18c831089d3 0x23644a689a905f6) (w 0x24417280ce8623 0x1fcc38485151252 0x2364322890f1786 0xc4435185d10c4e))) (q (q (w 0x1894374896100ce 0x33e47a8859082e 0x21640678105062d 0xacc27486c50bce) (w 0x14345810309ae 0x4342358834819f 0x9ec1a186b917c6 0x40e345873f037a)) (q (w 0x1cdc2ec8a4b1889 0x32448e86b90fd2 0x219427e81f11786 0x4141b180c7122a) (w 0x1c6434686a70c8a 0x1812063c24d13d6 0x58c27e41bd975a 0x40c06381bd0cae))))) (q (q (q (q (w 0xcdc23185210dd2 0x27ac17d805f0b9e 0x19fc4e889e10e32 0x16fc055405f8c8a) (w 0x31e36288d88157 0x2ae10581050155 0x14067805f05aa 0x217c2ca871c80bf)) (q (w 0x230c46688a506c6 0xbec1f082590e7e 0x14ac38c89eb065a 0xacc322868b13c2) (w 0x33c02f82b30156 0x12ec5e5405f800a 0x33e23186e88157 0x40e37480ab0c2d))) (q (q (w 0x58e25d844f0a99 0x37413f806d06d1 0x12245e982590692 0x1b943508a1d0bca) (w 0x115c3fc868108c6 0x67c1598557127e 0x1b64688645097e 0x115a13dc2b90891)) (q (w 0x224c2158259012e 0x22642a9833d02d6 0x9ec07f88d113ca 0x140368855016e) (w 0x2154082892500be 0x9ee02f800500da 0x9ec2e783830795 0x41442a427b8c8a)))) (q (q (q (w 0xb1c492806d04ff 0x1b602f800504f6 0x10b4159802f01e1 0x173c08187f9084e) (w 0x119434e85e51456 0x1ba41bf86e50c4a 0x191403684bb178e 0x56a002c05f000a)) (q (w 0xb2c48d405f96ce 0x1104081c10500db 0x72a05bc0b7000a 0x189430c415b85b2) (w 0xae630e896a84f7 0xb5625e8645091d 0x16ba172c2db0009 0x12f4165883f021a))) (q (q (w 0x6429182cb0da6 0x173c07885511052 0x1a742a2867d06b6 0x25ac30e861f0d42) (w 0xc4632284bd05aa 0x19143408b2b0dc9 0x1a842af827a862f 0x142a13dc6450d46)) (q (w 0xd6c2ab8829127e 0xc4418b827b063e 0xf8a188c2d5097a 0xcde3228387066e) (w 0x541a1c3f506d9 0x19d407686250836 0x3b61c383370c32 0x1405b82e50621)))))) (q (q (w 0x1a8413d82b885cb 0xb9213dc4bd0c8a 0x2dc16a827b055e 0x16644ab4005800a) (w 0x23aa05bc25112b6 0x2dc47788e30b2e 0x211a157c2d904a3 0xae600182db020a)) (q (w 0xc00286d112d9 0xb9600282b885ab 0x259416a867712dd 0x25bc1728003000a) (w 0xc002896505aa 0x5ab 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,16980287575),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,631419546256495266526410383522),(16,5030547669827696657812613565153400),(19,9408875427564709216415),(20,138553498476640),(21,609136625549358436973267959942),(22,5132006768031256964446632226848912),(23,7969952820925856006277),(25,8560262142083443769477),(33,28136727820167883911414437484299584897203130499078),(34,981897982156013608),(35,12281839640),(36,1491011),(37,41377211416042006888446679762555158665),(38,981897982156128310),(44,981897982156111924),(47,539798683504861648708785291404),(53,689131016330182710),(54,136904230830134),(57,117111478722713),(60,900812294652559497),(61,954862087519273109),(63,16980590765),(64,93096623225785011711418388),(68,810742502202318983),(72,105015642783906),(73,88521357262876),(74,36391186522030295863961056291794813060),(76,8191286718314249969809),(77,11363739317949035880468),(82,73753182904654541010378920),(83,88521356574736),(84,8302016732800856170608),(85,1013431976244928713),(86,1013431975439179921),(90,1873554622342529031),(91,126457259827241),(95,117661972979867),(97,75566940623001157109457074),(98,88517128732700),(99,139648916463729),(103,123709756711113),(105,1143997876692246583),(108,77078245480481431196590214),(116,14430150857),(118,76472601843936063990956184),(119,968391031027835037),(121,7564052382712339865754),(123,139103791849673),(125,139099899183261),(129,1121519458960728089),(131,9150485859658302169097),(133,9408965512754147868847),(136,25994340335143130677428228),(138,76473561164710333050618024),(139,139105000128717),(142,138548666638360),(146,108202919607636518030991401),(147,1270082716897075218),(148,9371648620262064889941),(149,5132024102214232180264296217116804),(150,1148554810553540809),(151,1126021967331434643),(155,1013428677173125273),(156,9408852906269245431953),(157,626467785914823261992053440675),(158,1148541613997555871),(160,6715425574331791884309),(165,138549404835953),(169,66195625320336024197562508),(171,5132024102214232180264296217116807),(172,900803498021822473),(173,1121495274805829764),(176,684608721716158485),(177,1013431976244912329),(178,67102983767833649421090950),(180,284510456374389121731173684360022534103182),(189,9408965512753543741602),(191,98964167467060),(193,981897982155915292),(194,8264952076524132671509),(197,609136625549358428175966994579),(199,16711999704),(201,86871619854391),(203,88521222373392),(205,140204712976546),(206,136905708282057),(209,345768760463617649278324521429855204778139),(210,548888),(211,1116958685332578345),(212,140204511576247),(213,1148541614534877337),(221,109959686594632),(222,126457259958377),(229,810742502202318980),(231,11437553313092724973609),(232,9408839371278020509855),(236,108210298305266000844955695),(238,98967322140813),(239,9408915964911037284464),(240,1040433780048076967),(241,574474002033391393988452622470),(243,8523233532201361793186),(246,819750800968704134),(248,140200551743650),(249,1148539962515521695),(250,810733705034899477),(251,102266259734690),(257,100067437764742),(259,105014904504479),(260,140202632265839),(261,139648178266136),(262,139103792021677),(263,123153826127984),(264,1130537661184376980),(265,8523817067),(266,37480611392548597034950684),(270,616563963369094323334083297414),(274,9298258019017209512132),(275,136904701649109),(276,9003074081740289450157),(279,1148557009710866622),(280,103915996954786),(282,76473560957520559727706257),(284,9150287705672744869909),(287,73753182877616450571665549),(294,140204712902839),(295,103915527094429),(296,126457260343401),(297,98964570316852),(298,1148522920622260386),(299,37783433354946641343717405),(300,139100905914530),(301,103365838430368),(304,75264709141079201391853694),(307,5829873772402676318229),(312,1139538264241578153),(314,17114833084),(317,1139547610023633084),(319,1116976278525370423),(325,11363716799951167463444),(326,11363433064927097757716),(327,702645112270397461),(328,1148544363716395151),(330,981885336094474395),(332,837769598330101906),(334,9150598490336890331256),(335,1139510223205400738),(336,1387141674136010772),(340,136905774579798),(341,9187550532977523703905),(342,11363577184513824161817),(343,136904634335337),(345,123709354008729),(348,1139547609150185527),(349,109959686398024),(351,27808430103891370167140360),(352,9003056067342384013476),(358,1099005867595505828),(362,16980377687),(366,1144031961552445465),(369,1396149423549374502),(372,77078097798411661318832287),(373,15385107004170954899476),(374,14610330271413866733609),(375,1040455223679312073),(379,100067639189659),(380,136904097587413),(384,93091568025196665124528169),(388,851279296895164548),(389,102266460979345),(393,65894390187793823386845316),(395,1139538813527982293),(401,32039670540121858879045636),(403,2695479),(406,140202833731759),(408,631424381406074128967431421976),(409,77078356178969070069858466),(410,42374193294771825848162468000550895775),(417,65894242622850078675615876),(419,102266461036706),(422,73753035303672658330419349),(424,9408965512752537133215),(431,1108004270019068111),(432,2804229396311381688324),(434,1693419985244168233),(435,1013429776953188487),(436,887298196832829572),(437,896305396087570564),(438,950348591616016516),(439,124804368744580),(443,1013429776952729733),(444,1459212463857246212),(448,9076870067985173766183),(451,119861063303365),(452,954875284611965060),(454,1148555360644874399),(457,140204712648866),(459,707149264137011284),(460,1139534415213011077),(462,9408884439714182586569),(468,1098997070629601427),(470,963883583378350214),(471,1035941177416278150),(472,140204444541135),(475,623995532835135331207757758596),(476,140200014921894),(479,1148557008301646007),(483,954878033323925636),(487,136354475270264),(488,9408965512754081022158),(490,9408979025753060130978),(491,1121530463204942039),(493,17047683169),(494,1116979577060253751),(495,100063947530294),(498,138551887913032),(499,123153826160736),(501,923326993851793540),(503,932334193106534532),(505,986377388634980484),(506,119860593524899),(508,138553498525792),(509,138546988843105),(511,16912474209),(512,139654889193569),(513,123157382930484),(524,631424986976103888759909777567),(525,16980590797),(526,11342381080),(527,13909259409475521249300),(528,1117015861279785073),(529,123709958062239),(544,136904230830104),(546,138001461469350),(548,1116979577060253721),(554,73753035303679256004509896),(565,140202833338510),(566,1013429776953188485),(569,10367453008382134755353),(570,756688308402987032),(571,1531274456545656852),(574,8560239617486827618436),(575,819747496996962329),(579,118761551593620),(581,8301967182757513920671),(585,93091567993669817861308421),(586,9408852910117603582087),(590,122060287959238),(593,1013428677844263113),(610,977398225181523992),(614,113260906135695),(615,117111478493331),(620,1116992771199787033),(621,9408852906269178667168),(622,1013431975841890449),(623,1116958684124348441),(624,92367097765991),(625,16913375373),(627,140204713082941),(631,123708951290016),(632,421971238626495623837783361260723659489286),(634,140204713124028),(638,1148557009576845474),(639,139654621560952),(641,40878608940755437874414784485063458950),(643,9187455929888497270838),(644,119688342092277903713206338),(646,756691606937870366),(647,109962438058089),(648,1144034165945630846),(649,262470492295739760873408970758),(650,1116991674909917239),(651,9334908281994935025824),(652,16710983734),(653,139654687866934),(654,39553181657314319228860920348047566830391867277318),(671,111229993457179255739383856),(673,819747499279196214),(675,16710549556),(679,810740300024455220),(685,136903627808916),(693,129757942939812),(696,1013402285939949598),(698,136897721278488),(700,732948758678933967724783665156),(706,1337586683192967176),(707,279796513545776008663348224020),(728,16980402364),(733,756690507426242588),(736,1035920281392980070),(737,18135842811238431282331656),(738,4949492319301718349998516308639912),(739,7342691439533838475398),(740,99135754491495030840434713),(742,8302007724501015724191),(747,138554371571884),(752,9408852910117402280048),(754,139104999874717),(756,11363739315200122454036),(761,131407076245678),(762,139654017433774),(768,1108020213004820678),(769,1126036811544150194),(776,92369916469353),(800,136905640345652),(820,1148554808607285455),(825,136896714563639),(827,136903425425462),(828,140204712779959),(829,11342733336),(836,1144052860663316666),(839,16711024694),(847,17114833069),(849,16980476092),(850,17114833053),(852,118761685950612),(853,10939072536),(854,1044962121438535813),(860,140203706269886),(861,841875394796600938701922123796),(862,99136086532888357612363801),(873,100066162040857),(874,17046642785),(875,1751936540138848260),(876,1769950938648330244),(877,16711024664),(878,1121526065158439108),(879,139654687866904),(880,1823994134176776196),(881,139650057117748),(883,8191210140627843129491),(884,123709354033353),(885,3547445),(886,1044959372659425413),(887,1148555359033942175),(891,1148557009710866594),(893,7859002108065866612848),(894,1130537661385842884),(895,36574286156368385428209672),(899,3514649),(900,3547417),(902,3514653),(903,3547421),(905,93091752492638501932867609),(907,4464580473187998277652),(908,140204712829085),(915,3481897),(916,1144014369366663193),(917,3547433),(922,1819512527466643500),(923,4464580473187864035348),(930,69823731201487537983512728),(931,3121461),(939,3547447),(940,9076766449452570189865),(941,15384967400829514850324),(946,9408947486807544873119),(948,9408979014756333183182),(952,3763581683684949934084),(958,3481929),(959,2941257),(961,36573843348953219870400537),(964,15938536382617843548210),(966,756685010740740136),(969,2793801),(972,2941225),(974,1013430327178428571),(976,1108009218291196117),(981,900800198816596040),(984,88521222914078),(985,954843394345042004),(988,3514721),(989,1134987379439861884),(991,1143994578694602878),(992,80273342496880),(993,963850593599782998),(994,819735405523927094),(997,3481959),(998,981901280825409620),(1001,1035908187637710950),(1003,139104663568468),(1004,3481969),(1005,8302007728900270194847),(1008,684627416702812184),(1009,1008886589873487968),(1010,810728206269186100),(1011,981897982155816976),(1014,8523395679932774629508),(1018,419247152002633912475140212974032112369668),(1020,1117012568181407864),(1024,139646433468513),(1031,684626311486185496),(1035,756683907134595081),(1044,123709555335328),(1051,1535760461839237140),(1056,139102919237789),(1057,99136086640987943144554504),(1064,3456788386828252150479121184780894575630794756),(1070,10957888426480662511636),(1075,1148541614736187546),(1076,3579051193653321211912),(1085,139101979844796),(1090,139654017433777),(1091,711649014467035166),(1097,9334908288592608772256),(1098,212945636025596127444474052612),(1105,886458763938104537795170590758),(1109,17047715961),(1122,16912425057),(1127,1148541614467727558),(1129,1139534415213011140),(1131,1148541613930782880),(1148,1108007568822436055),(1149,1787965339640995844),(1161,1130538760897487046),(1168,1139528917520556180),(1173,9408911461862038323398),(1174,1148555360443572383),(1176,77076917134721799896612936),(1178,1148557008100319422),(1180,105011816611870),(1181,2576128490155799620174094440783916),(1182,1148554257240096798),(1183,1139529467276435661),(1185,77078171589914098054824056),(1187,1116972980930379896),(1191,140204712845471),(1205,1121531562716569813),(1213,981902380337037398),(1220,1008926177124515936),(1231,614086269754220194847312248977),(1248,11363577188362450542617),(1249,9408812373322977894598),(1251,3383607),(1252,131401304367238),(1253,140203706269907),(1254,65892360838755939798630540),(1255,140204713124076),(1256,140204713017557),(1258,1148541614534877394),(1259,93091568025196665124397081),(1260,9187541497183919374388),(1261,139104798802156),(1262,1134995625105686558),(1263,977347096280104984),(1264,140204713083068),(1266,1116981226327769118),(1267,8053391384),(1269,17114833077),(1270,1139547611433074904),(1271,73753182904654541010337960),(1273,140202833805471),(1276,1148555360443490463),(1278,3416405),(1281,9003074081740625051817),(1285,9002984002601856114889),(1288,1148557009576886460),(1289,999917878962102407),(1290,1148541614467653767),(1291,127006882062505),(1293,972894631259349140),(1294,139105000128685),(1296,11363577185613537116185),(1299,9371635122109512581172),(1301,16980590773),(1302,1135007169977704473),(1304,139104999612573),(1306,1148536116774953113),(1307,1139529467276443796),(1309,3416373),(1310,262463237744594295481530785796),(1311,287227781813447336650000859156),(1312,3514709),(1313,25692699239112873404039188),(1314,9297843613625530097688),(1315,963858841211764822),(1317,3383655),(1318,1139534415481462938),(1319,108202698242201285109932073),(1320,140204712829116),(1321,16980476083),(1322,703187724824897537175839735820),(1323,1040445326731427912),(1325,1139528917520589001),(1326,13208377720165357969481),(1327,138555176222774),(1328,1099005867595538637),(1330,10957888430329154650148),(1331,1044959372659728548),(1332,11363716812595618291732),(1334,1148557009711120606),(1335,83571407331352),(1336,3514697),(1339,1396149973036736550),(1340,138003609223383),(1342,999903581552361505),(1343,9076897086833086128283),(1345,76473634987712128990462130),(1346,12544222866021097578525),(1347,139654017376430),(1348,138548666441752),(1350,136905708339416),(1351,117656133574742),(1353,89464679944432381115809817),(1355,136904768676053),(1356,1144006671912935464),(1357,1148555905367113890),(1358,100063075033113),(1361,99136086609449551411879961),(1362,1139538264241578148),(1363,1139547609419669705),(1364,99135754459968184181399577),(1366,9003056067342383816868),(1368,139104060211364),(1369,2531609),(1370,118761551200389),(1371,136905774579814),(1372,1148557009711120574),(1373,1139506924200648861),(1374,139654687866932),(1375,136903559659574),(1378,113260906021007),(1381,99136086640974748803276808),(1382,138555109138552),(1383,12544348966810663755796),(1385,136904701427878),(1386,12581147876616525348872),(1388,1148555359034204343),(1390,1121524412534292534),(1392,89464347903039054343864345),(1393,9335065929974206136480),(1396,1013428677173125280),(1398,73753072152125359902728340),(1399,9076870068535266394151),(1400,999917878961954963),(1402,139650191532086),(1403,963880278937100359),(1404,1144050653183541361),(1405,93091900318791571029073940),(1406,1135043454063018097),(1407,5030646720144626139966433471561894),(1409,99136086640974748669059080),(1411,41211057931422660685249863994376003623),(1412,1148541614534877382),(1413,9003029029250066129060),(1414,1143993478645424169),(1415,116556756394068),(1416,86868935499831),(1417,100066162245719),(1418,99135754595085519187116040),(1419,1134986279256465449),(1420,954842291477291049),(1421,900799095143538729),(1422,139648178298904),(1427,12544348966810663952413),(1428,1108016365787996358),(1430,109959283810345),(1431,1135007172259709015),(1432,1148521270884950173),(1434,900819991636017177),(1435,123709488226505),(1437,954848886466486293),(1438,76773726314028768258408464),(1439,140201759989950),(1441,123709488234649),(1445,103915996545052),(1446,1697874653382606856),(1447,9298163434072474353694),(1449,549710667369995835211026317444),(1451,139100368961684),(1452,130304879992992),(1453,123709555343513),(1454,99135754491495030974652441),(1455,9076838520244908998831),(1457,15680200863405396246536),(1458,16980476061),(1461,999917878962176183),(1462,108202698242201285109817351),(1464,89464348038150891455676424),(1466,122060287959111),(1467,1139544861982556347),(1468,1108007568553951303),(1469,9297978721614351212598),(1470,119860593524848),(1471,609136625549358428175966994566),(1473,981897982155882520),(1475,963857187447693337),(1476,12544348966810663755801),(1477,1148548761964232863),(1478,8560329705974398263431),(1480,1148538315999994054),(1481,9408961004756541432034),(1482,92367366135848),(1483,8302034751047723458720),(1487,139104999661723),(1488,92367500550184),(1490,16980082861),(1491,136350716928040),(1492,63778253305456582278062212),(1493,609136020532996765652469997702),(1496,123156577624104),(1497,136905037242564),(1498,136904701411437),(1499,1108004270019092678),(1500,206716307046485),(1502,140204713083037),(1503,136905171460193),(1505,206716307046453),(1506,1148557009912316094),(1507,123709353959572),(1508,99136086640974748669124625),(1511,9224480056519031406770),(1514,1121515068766961797),(1516,139105000128673),(1517,123709958062233),(1521,16040902799),(1522,123709958062113),(1523,8302034751047723122833),(1524,1121530463204860105),(1528,10957861432924002074662),(1529,108203546837467972772839462),(1530,12581201908815595192340),(1531,9224480056518695862323),(1533,959377234703098004),(1537,9076870068535266394247),(1538,1013431974701031566),(1542,16980590780),(1543,9076838537839242788999),(1546,11437445230550093045801),(1547,1013428677843878047),(1548,8302007728900203421856),(1550,1148548761964372158),(1553,93091568137790504300855325),(1554,1040450275608510662),(1556,10330307299411780313096),(1557,139105000128669),(1558,16980590749),(1559,8265123243004034752625),(1560,1148557008301646014),(1562,846763051541692449),(1564,16980222140),(1567,1130538761300140230),(1568,77078097870495646521802942),(1569,9335174021313602404500),(1572,8265123243004034801777),(1573,123709957996701),(1578,1148555360645005502),(1580,1148555359906750654),(1582,9187491977934352736390),(1584,2150190453584401461496005454520324),(1585,2576128492272046993798198600974340),(1587,10921215642752396894216),(1588,1035941177416278159),(1597,89464347790445215033270289)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25cc172c6c912d9 0x222c29781d08623 0x211c0cf88b7021a 0x173c3e64337820a) (w 0x19e412685210d3a 0x19fc34f8337122e 0x190c4b686c512e6 0x14001896f05aa)) (q (w 0x93415c8676849b 0x1212002c003000a 0x1a82126c37f0986 0xae61bf86450dfa) (w 0x50e0a281430541 0x1bea0a2c37f17f5 0x16dc1ec42d581ce 0x1de1bf84c300ee))) (q (q (w 0x1a437881090db1 0x43c1de83c3004a 0x299a034c1a50722 0x16844b041098b6e) (w 0x248c2d08914821f 0x43e08789b0834b 0x258219bc00f06d9 0x2aa21a4c99b0b36)) (q (w 0x8a42e243638722 0xef6073847c8453 0x2ac201ac0350395 0x14ac2f043cb86e2) (w 0xf8e13c8c7a87c3 0x17ca102c25f0409 0x12941328589085e 0x1adc35c8625088a)))) (q (q (q (w 0x12bc24d44178cb6 0xefc4d244278a4e 0x123e36886cb130e 0x198456c8625084d) (w 0x26a4247899c89af 0x14644d0891f12f2 0x84e10989a0891f 0x84a274cb4d0cc9)) (q (w 0x16a42c542138596 0x14660cc85508a17 0x123a2a2c3870909 0x11e2109c91f0426) (w 0xef4242448f94d2 0x101403e43bd890e 0x162c02881ec880b 0x1d1c34c45898b1a))) (q (q (w 0x18dc06a8501054a 0x2fd459345af860e 0x28fa2dbc63501aa 0x4d22dfc1b906ea) (w 0x1b144c145c58446 0x179e07e89188bc3 0xd6c2f8c6811819 0x227230bc5510c0b)) (q (w 0x258a30cc8970d8a 0x3fc4b1461f800a 0x30b233ac88b108e 0x16844b646778d02) (w 0xb1c473467d92a2 0x16842f384e900ce 0x21bc446817112fa 0xa2444a45e792a6))))) (q (q (q (q (w 0x13a439b804100ba 0x16844be468d8c66 0x1a7e04b816a8d23 0x1a443468177104a) (w 0x179c0af81910682 0xbec179824503ee 0x1a8434e895309da 0x12ec23180c90c66)) (q (w 0x21bc42489010c8a 0x1a0445d89631266 0x28ac00286770c2e 0x8b40a342458d02) (w 0x1bac38787f50542 0x13a43f9804100ba 0x92c06486330cca 0x23fc60682fb04b2))) (q (q (w 0x22dc4b489511456 0x24b20a3c67d125e 0x1b144b945e78cb2 0x222c4b685e70cfb) (w 0x211c436814702e2 0x12bc52684a70242 0x185c3408677048a 0x12fc259861e8243)) (q (w 0x3012090c6170242 0x51e1a582c304c6 0x6c60d881b30c59 0x13a403382c711b5) (w 0x23f4440886302e2 0x98e00b85c4848b 0xd2e3408b9f0269 0x17160488b5f03ed)))) (q (q (q (w 0x17122f3c06109d1 0x2f425283af00fe 0x98c1a580110266 0x29341f881910332) (w 0x12bc23386810cc2 0x1a8a131c51f0c2e 0x17141d7434b863a 0xfc40088133017a)) (q (w 0x4d41798892817b 0x198403f8091017a 0x293430b84af0d02 0x119c33084a50a3e) (w 0xc2c28b407f8a3e 0xcf40b58457012e 0x25e1f683f10262 0x1a0404b8c2d00fd))) (q (q (w 0x154c30b84af149a 0x190c0d8407f8a3e 0x119c330868100fe 0xc480407f84c6) (w 0xc3eb409791fe 0x14840d440bd92fe 0x4ce13c85868263 0x4d6411806312a1)) (q (w 0x1a84021c2fb0085 0x1fcc02b86eb0c86 0x24cc45d866509d2 0x28ac48086330192) (w 0x98e2d1897c80af 0x20944468523133d 0x11bc02b817702e2 0x1a044bf82631092)))))) (q (q (q (q (q (w 0x22340b8805685e7 0x98c17981210a46 0xb24165884912fe 0x239c34082b70426) (w 0x1fc437807f058e 0x1a0461680050c0a 0x1fe216802e80af 0x28da179c39b0935)) (q (w 0x1184253839901e2 0x21ec41483f4885b 0x234c216831f0332 0x5c45d88b7094e) (w 0x1816362896c885b 0x173c33bc35b0d45 0x2ac418e80348d1b 0xdf42e784130d46))) (q (q (w 0x18144b94035889e 0x25ba348c3bf0c0b 0x144b186910596 0x2dac29280ec8d23) (w 0x25fc359c461094e 0x1b96292849e8db3 0x19e44c186c512f9 0x1acc16586d90de3)) (q (w 0x189411446d980ae 0x173c34e86a30c46 0x1acc36c838712f6 0x15c16286430d22) (w 0x13a2114c2c7000a 0x25fa348c5a100c6 0xb1448046b38596 0x25da36cc00301a2)))) (q (q (q (w 0x98c33246f98336 0x18e447387070fe2 0xc2a37dc0031202 0x17821acc35916ee) (w 0x1fcc37580431422 0x22ec5b2886f0cca 0x239c13189011266 0x1782021c97d0c86)) (q (w 0x10c2e7897b0cf2 0xadc109805712fa 0x46402089010c72 0xb2c4bf82c50df6) (w 0xc16388490db2 0x50c20f40438452 0x1d6a0a1c7f30dd6 0xd641ae82fb0796))) (q (q (w 0x1fac0a181b50c86 0x5bc31c88bb0cca 0x98c0018177104a 0x223419e82cb12fe) (w 0x239c5b2886f02e2 0x240442486d9058e 0x10c1148003058a 0x173c378897a8087)) (q (w 0x8a400180570086 0x50e2e7897a8087 0x8a400180430d65 0x9645d280908087) (w 0x12bc17942638676 0x176457f42f38a4a 0x2d742fe856d0716 0x734581844706e2))))) (q (q (q (q (w 0x9e459b81fd12ba 0x172c2e789ad0ff2 0xbec0da86a30b62 0x18e403082a5055a) (w 0x1df439380d11476 0x111c29f433b8fb2 0x2cdc1d3895d0b22 0x172c2e7855d0ff2)) (q (w 0x7346308ab1132e 0x7f40da81b70372 0xdc44d6827907c6 0x1f6419d860f08f6) (w 0x18e403089450e4e 0x224a19dc0d113fa 0x5bc0bb8875063e 0x15c19d87050232))) (q (q (w 0x242c068826300c2 0x10c33082cb058a 0xadc0018213058e 0x2b1422242138452) (w 0x5ac350842b0677 0x21d4294831f0aa6 0x5bc0b981771132 0x34410987030232)) (q (w 0x18411482c51216 0x10c165882d04c6 0x16e408a42138c86 0x294c187831d0b8a) (w 0x1fe432185cf0d46 0x154c2ab8525095e 0xa740d08661058e 0x234410982c500ae)))) (q (q (q (w 0xb1c47880430596 0x128c3fc42138596 0x16944ae84af01ee 0x98e2c988f1135a) (w 0x284c578803306d9 0x12bc225839b05e6 0x25721acc5250cc2 0x15c13141a7834e)) (q (w 0xb2c16388550426 0x14a42a942138086 0xfd40488892883f 0x17442e7819900ae) (w 0x12922e2c31f16ca 0x14942f0c553084a 0x1a8431285c50cf3 0x10c330831f0332))) (q (q (w 0x30fc35045c58c86 0x6bc0f346b38cc2 0x12920f3c55d0b22 0xdc40da803f08fa) (w 0x1fac375875b0542 0x79c2dc86650fe6 0xbec187831d011a 0x10a421280790d66)) (q (w 0x19842a9850f089a 0x1ec10986310596 0xb142e281f508de 0xfa411482c70c86) (w 0x238a046c0430a4a 0x82c274881702b2 0x5bc0d081e78a1e 0x18c402183bf011a))))))) (q (q (q (q (q (q (w 0xb142e281f50426 0xf2a046c229058e 0xbec150875b036a 0x1fcc3f586a30dd6) (w 0x21145c183650b9e 0x1bac04043cb9076 0x19943c187f306e2 0xbec18e81150b26)) (q (w 0x20632186310d46 0x60c3f3817703cd 0x18c41e580810b9e 0x2fdc39b411583ea) (w 0xdbc11a82fb0d36 0x3c048850f06da 0x17441fa80150032 0x6841e580810b9e))) (q (q (w 0x198402b808d022a 0x7d41098043077e 0xb1c32182c50b8a 0x51c12c40818452) (w 0xcf40b38893052a 0x169c12285290322 0x20f445288db11fa 0x15c2e281f50102)) (q (w 0x84c31880430cc2 0x20611482c7058a 0x1f9a046c1bb12c1 0xd459b80450bce) (w 0xb1c02b82c503ea 0x8a404086310086 0x6640d0816f0426 0x2462578c18806b)))) (q (q (q (w 0x3c189836d0941 0x2441fa80150032 0x198402b803515d2 0xd60218081095e) (w 0x164c2d180f716f9 0x45407b8044822b 0x15c2c9861106b2 0x10c0408213058e)) (q (w 0x11401a820a808b 0xd602183bf0426 0x10e4bd80030f99 0x249201ac2c90069) (w 0x18cc532404595ea 0xb6c0da896f03fe 0x25b458c85a51562 0x101c032828905f6))) (q (q (w 0x23fc48b8ae30812 0x25443e688e51046 0x147c4148b43006a 0x15e0cf84b30aa2) (w 0x60c20484071561 0x26c15180d5036a 0xbec18f82890c72 0x2f0c3f986eb005a)) (q (w 0x98a016c50f1052 0x12cc2a8851f05b6 0x1c9c6334081833e 0x35415287491562) (w 0xc7c4d6887504f2 0x1024203806505f6 0x1fe4416895d15c6 0xa24016808111e2))))) (q (q (q (q (w 0x147c4148b4305b6 0x18e40cf84b30aa2 0xb6c01a804500ae 0x67c25985510a4e) (w 0x243c129890a805b 0x67c2a88527005a 0x16422882db0966 0x154428f88291686)) (q (w 0x1442022c19f0966 0xa742288b7d0d8a 0x147c2938045005a 0x67c5a185511052) (w 0xb623782db0966 0x641fa836911a5 0x11441bb87cd002a 0x15c49f8456808b))) (q (q (w 0x1544414851f008a 0x12cc0cf802d1686 0x1162928be6805b 0x276a016c2d10059) (w 0x147c30b40578c26 0xb616b802c8103 0x20457486c50ff1 0x67c01680910966)) (q (w 0x2ba42888b7d05b6 0xb404884b30102 0x196421340f7833e 0xdb418980f7022b) (w 0x3c00a801907ea 0x244259808115d2 0x1272016c19f005a 0x12bc07e88870a52)))) (q (q (q (w 0xd43e2802d0fc2 0x51e07e888681ef 0x12bc040831301ed 0x3dc251801481ef) (w 0xfd207bc4af0102 0x12bc04080f7166e 0x60e30e891281ef 0x60c02b86010d39)) (q (w 0x12bc1d185cf00af 0x1f840a387c483cf 0x2ba40c881e703ff 0x12bc016803501ee) (w 0x26ca07bc019001e 0x24aa0f3c0050d86 0x1c4a109c5eb074e 0x15742854229860e))) (q (q (w 0xb6c48542458ca2 0x98e324854484a7 0xc8a14ac3050601 0x11dc23c8041004a) (w 0x12c40c742a38232 0x246400189168603 0x4862918120860b 0x25c218ec5a90ad9)) (q (w 0x14c402c43238d9e 0x1448040598a6e 0x118432281b0867b 0xdde259855486b3) (w 0x6cc0d780130055 0xd6633f83588057 0x164c2cd8a671165 0x106a1e5c1b3035a)))))) (q (q (q (q (q (w 0x10dc62044278cfe 0x5ac251c6590862 0x76c1ca85808a17 0x171636888cc8a47) (w 0x10c404f80ad075d 0x12cc294816b093a 0x234204fc21f0026 0x22fc2e280ad85b6)) (q (w 0x6242b98329013e 0x4c00b87c310fa 0x22fa04fc839001a 0xb5c450421f8d8e) (w 0x27e41c809f182a 0x19922e2c2db1071 0x171446845e78b3a 0x1fa433d878d0bce))) (q (q (w 0x5c31c809f138e 0x1f0204fc00d0026 0x5c1c581250bb6 0x1512300c013001a) (w 0x180424e85330a72 0x118432482d70f1a 0xf2c51a88d9095a 0x3441c82db128e)) (q (w 0x1fa45258013002e 0xb6c4a383cb0cca 0x4c00b800d1072 0x1ecc16d89470c66) (w 0x3400b87c3013e 0x27e43e88390026 0x3041cb8afb0035 0x6e009800d002e)))) (q (q (q (w 0x1541b88b150f55 0x12fc08f8487028a 0x156009800d002e 0x6c02a86cd117d) (w 0x1fcc3f886eb14e2 0x141e588d50cca 0x20e443e81890512 0x1446a401b88de)) (q (w 0x20e400d80ac80ab 0x20e431980ac8037 0x1aaa00dc09f0036 0x2b40a2c0010b3a) (w 0x20e404f801b116e 0x27e08688ba8037 0x1f0432c83590295 0x27c009800d002e))) (q (q (w 0x4c00b800d0f66 0x2354016821e815b 0x2b446c88390d7e 0x17144a3801b013e) (w 0x6e0098017001a 0x20e401686d1117d 0x6c0a287c30296 0x5c00685c5128e)) (q (w 0x5c03588cd0026 0x6e41c8013001a 0x20e400d82d11149 0x1ae36088d88037) (w 0xb3204fc52706ed 0x15a42eb81b3035a 0x5163688946815b 0x5120c4c5a9152d))))) (q (q (q (q (w 0x4c00680170596 0x87e002814a828b 0x3400b81450f89 0x1b3c02a41458026) (w 0x6b410c80ac80ab 0x253c0a340ad8366 0x1b2436788d911aa 0x1f0c36888d10b8a)) (q (w 0x4c00b800d00aa 0xc7c43d4055828a 0x16cc31e80ac828b 0xc5f487c2828f) (w 0x3400b8a67116e 0x18ec0d981ad0026 0x1e820a3c1470b66 0x147c34441ad8a4e))) (q (q (w 0x11840d8822305f2 0x149c17c41b18ca6 0x6c4040842c8433 0x4143e182d30432) (w 0x1f4c3e2801b0226 0x11bc25e818f0596 0x3431e8055117e 0x45a0d8c0170026)) (q (w 0x14941d783f50306 0x15420c1c0810026 0x6443ed421997b2 0xb840ec8a3c8447) (w 0x127c312821883b3 0x1f0c33586670306 0xb4c00182d90276 0x18f402a88bf0366)))) (q (q (q (w 0x5c009800d028e 0x76209dc1b1116e 0x305454989c1052a 0x1d5c39586eb1496) (w 0x231c456879b0f22 0x75431a801b0b2e 0x146442f41838512 0x11642df8183159e)) (q (w 0x18d40a387ab093e 0x2b42da878d11aa 0xa2425886530276 0x1f9406882cb0f8a) (w 0x18f402a88bf05a6 0x1f4c00d81b1116e 0x2b6009800d002e 0x22fc056852700d5))) (q (q (w 0x1ae09d88d500aa 0x2b608282cb0f89 0x1f4c00d806b1176 0x6e00b8013001a) (w 0x63c01583a718b9 0x6c32885a915a6 0x22fc0d78013028e 0x13bc1d6401b80aa)) (q (w 0x6c10f89468057 0x1ae00b800d0026 0xb41df894f03fd 0x251c02a88bf0296) (w 0x3403587c30036 0x251c0638013002e 0x4c00b800d0036 0x194c258849a801b)))))))) (q (q (q (q (q (q (q (w 0x5e36289468027 0x163c2c582650be9 0xdac25884a08037 0x3124329800d06da) (w 0x341f983eb07de 0x1ae253848480ab 0x30ba00bc055002d 0xfbc00b87bf0a4e)) (q (w 0x15600683f307d6 0x17cc5bf866b0941 0xa64110833918aa 0x196416982d90596) (w 0xdb41b5836f0c5a 0x1efc32c800d07de 0x1b3c3dd40c7802e 0x1efc063867f0277))) (q (q (w 0x18ec09d40c7802e 0x149c00940c7818e 0x4c06389888027 0xfcc1f7836d06d6) (w 0x5c3df800d07d6 0x4c02a89468027 0x5c3df8659094a 0x4e006836d06d6)) (q (w 0x1b2c3fc80ad0fc1 0x4c4bd80050f76 0x341f583f307de 0x1eec36587f905b6) (w 0xfbc009897b000a 0x4e00683f307d6 0x30a00bc2371615 0x144d940558d0a)))) (q (q (q (w 0x242c068896e815b 0x3c00940c390aa 0xd9c00c80c796fa 0x1ca4154413b889e) (w 0xc1c2db41478caa 0x60e27b89b68297 0x26da0d7c5a51361 0x158c33641b18d9e)) (q (w 0x76655e89b48367 0xb720ffc1050551 0x18fc4b58aed08c2 0x217210fc1ff097a) (w 0x7544db81fb0c6e 0x158411e899b0d46 0x30401c81cb0b52 0x7fc4b5821f0b26))) (q (q (w 0x19c14d81b50512 0x1ba20ffc51b11ea 0xe42d9837f08fa 0xa6c0ff8961178e) (w 0x6cc24241ff90b2 0x51c16e863f08c2 0x26d428d8859136a 0x26dc4008990828f)) (q (w 0x12ac4c1800503fe 0x23e20a3c9b5028e 0xb6c0a341b38a66 0xb644da4147936a) (w 0x51e4b981d9028e 0x1efa0ecc0051305 0x2e3447a41c18382 0x164c1a485a70aba))))) (q (q (q (q (w 0x147c2a241ff92c2 0x87e32484610a4a 0x169c0ff81c111e9 0x3a44b941c192c2) (w 0x8de1ed899083ff 0x12142b286a31155 0x118436a8991094e 0x10945a9423d8c92)) (q (w 0x5440788011093a 0x129c10f85510a9a 0x8f4331823711b2 0x51c4b982b10072) (w 0x1fac5e1415183fe 0x24a410fc5e91476 0x37451381c10592 0x6d44b980c102a2))) (q (q (w 0x51a0a8c1ff028e 0x12720e0c9910daa 0x25ca0ffc42f0866 0x2dc20a8c1510d52) (w 0x129c0e0423780ce 0x22aa0a8c97302a2 0x51c4c181c1800a 0x169c570414782a2)) (q (w 0x8f628f88f882a3 0xb3631e855d0639 0x193423280e10911 0x1824307825681c3) (w 0x52c30385ae84af 0x2adc13042dd84ae 0xe6c00742618aba 0x198c12943138626)))) (q (q (q (w 0x28e13580a284a7 0x8bc18ec5310a89 0x24343278641178a 0x22941c984610956) (w 0xce6486833d121a 0x2f121a4c6a713b1 0x173c02c83598726 0x243419c8097114a)) (q (w 0xe4c61840598692 0xd5c2148554812f 0x16602c86e28673 0x2d921a4c00901e1) (w 0x22021b7ca970abe 0x20f40c8837781fa 0xefe19e890c872f 0xe5c2a8852906ed))) (q (q (w 0xefc258883d0a8e 0x16602c890304a6 0x94e35c83570aa1 0x1b0402c43578a4e) (w 0x149c2588a7886ef 0xf4419c86b6872f 0x149c2588653072e 0x12c419cc357031e)) (q (w 0x243c1bb890886af 0x2a8c3bf858086ef 0x41448043978b3e 0x242c16d883d0a8e) (w 0xefc1ab8402877f 0x242c1bb890b00b2 0x1634028802a86ef 0x6742d4855d048a)))))) (q (q (q (q (q (w 0x2fc0d1402b8ca2 0xefe01c848c80a3 0x2ca2051c4370145 0xe3c28943cb8cba) (w 0x272c4e143eb872a 0xfd6327819c87e7 0x100e214842507e5 0xf52216c6590ded)) (q (w 0x114c09c43d58cb2 0x114e29387688273 0x23a23ec0751751 0x16b45c6408f8486) (w 0x12545ed42438aba 0xeac612448d8aae 0xd260088348892b 0x127e24285c709d9))) (q (q (w 0xcca250c68507a1 0x29a454243338cfe 0x27f43de86eb01aa 0x131424444ad8f6e) (w 0x9a613485f4898b 0x9c62ae85ad04e1 0xde01b840f0711 0x21ba11fc23f0825)) (q (w 0x2404276c8490192 0xe14041841289df 0x3600688cc8107 0x2a0a009c0130f81) (w 0x1b2c479438588ce 0x17ac02a801488cf 0x211c001884880ab 0x151e21380148a37)))) (q (q (q (w 0x1e402987650141 0xa2029c41308a2 0x10844d94079918a 0x14c03c80a1935a) (w 0x17b42c785ab15a6 0x7740f5865f0b22 0xb14324855d0ade 0x541c382c9142e)) (q (w 0x1352029c0130a8e 0x18ac16484d3119e 0x2b4c029833f0586 0x157432f858f0b56) (w 0x2602029c01303d6 0x10864be81dd8d96 0x7dc12a82930585 0x16442f680530ba6))) (q (q (w 0x540f5855d0cbe 0x159a029c00d0026 0x134c2e98255870e 0xb2c2c185ed03ee) (w 0xb0c35a861b0526 0x157432f833f088a 0x151e22d814a89ab 0x25b44d7887312fa)) (q (w 0x540f584d48ac3 0x14c1d283ab001a 0x69c47840538026 0xb2402941a78a1e) (w 0x242c000890080a7 0x192412a44d591fe 0x25bc001897e84ab 0x103c205823e8a1f))))) (q (q (q (q (w 0x160c62c440b8822 0x15962ae80a50ac7 0x19d42b0800103b9 0x25fc22d8a4283bb) (w 0x2772061c96f0186 0x7742b0815f0d96 0xd74061805f118a 0x160c2b481b50612)) (q (w 0xa1c07a855d18b2 0xe940d384d50526 0x11142b283ab0596 0x186c00684fd058a) (w 0x197c0f5833f0586 0x102c11f83710026 0x174c2ae82c50c36 0xa4c222810b03ee))) (q (q (w 0x197c0f5833f0586 0x159a02fc00d0026 0x174c02f83c70ac6 0x186c149810b03ee) (w 0x197c19f84450586 0x540f5800d0aba 0x121202fc2c90026 0xcfc16140c38c56)) (q (w 0x17c32483870186 0x4c02981eb0cbe 0x25b40fa86ba80a7 0x14e163805280bf) (w 0x30e208840f1765 0x42e06e80e707dd 0x5aa022c1a10089 0x30a20afc28504ba)))) (q (q (q (w 0x17541a541dd8192 0x188c343801c83d7 0x7d62d48260803b 0x2f3a130c00d03e1) (w 0x19640d642858c92 0xa4e41b847a835b 0x170205ec63b0179 0x16b4356434b89c2)) (q (w 0x8ce1198404878f 0x185a0fac57303e9 0x192412643ef8a42 0x101625d8a0a849b) (w 0x4c204fc19f013d 0x10d425141318d0a 0x100e29b84028817 0xa52207c53d0a15))) (q (q (w 0x167c1b142958c6e 0xfce29b83f286c7 0xcc20e8c00d03a1 0x167c11b433193be) (w 0xef632483bc846f 0xa4a21ac63109d1 0x10ac0b442938c72 0x35e06b85be82d3)) (q (w 0x111647985a3135d 0x36c08f83cd0aad 0x67c26483a50026 0xa240a585bb0696) (w 0x111422d82c90a86 0xb5c000854f0006 0x2dfc32b88aa81b7 0xd2c2ae85930022))))))) (q (q (q (q (q (q (w 0x22aa1d2c0010006 0x36c1d28013091a 0xc164819f0992 0x38c08f40db85ae) (w 0x52c2dd80db00ea 0x111416485430512 0x116c00182d70a9e 0xb440cf84c90002)) (q (w 0x36e0018a2c80eb 0x36c071c6cb1539 0x215c068890c81b7 0xb1c06d811c823f) (w 0x150a06dc0750006 0x36c03a8475020a 0x2d642b343a58002 0x1bbc29781d10c2a))) (q (q (w 0x164c07f850d0322 0xdf419f834b0aba 0x1b2c1ce813116fa 0xc22285931156) (w 0x11d41a583a50aba 0x1d603a800101b6 0x134a06dc2570295 0x240294257833e)) (q (w 0x157450b81e30022 0x26ba029c3ed07d2 0x5ea0f1c95f0b42 0x15ac2b381bf0c2a) (w 0x174c00e817a8697 0x195c2ae800d0696 0x198c0d381bd0b26 0x256a00ec00100ea)))) (q (q (q (w 0x95c2a6417b8d96 0x11bc00e84070aa6 0x7624880750cc6 0x225a12bc6cb1621) (w 0x95a1a5c8890b42 0x14c0d2801d0a5e 0x198c0d385930922 0xc03a81e3037a)) (q (w 0x1a140ef401d8002 0x1b2c1a2892d0d72 0x694086834b0a5e 0x195c33181a7058e) (w 0xc03a81e3037a 0x22aa000c01d0002 0x1fb2000c0010006 0x12bc111852908da))) (q (q (w 0x18dc152401d85de 0xc940ae40538512 0x18dc18389d6821b 0x37e06f83a8834b) (w 0x23ca0efc31f15c5 0xb644794257800a 0x226c4ee8c16864b 0x2604258854101fa)) (q (w 0x297c16d8857020a 0x4e626381388697 0x26ca1bec8c5131d 0x26cc1be834b0002) (w 0xeda1cec2db06fb 0x2dfc1f483a58012 0x215a1d4c55d0036 0x2dfa1cec39d020a))))) (q (q (q (q (w 0xb2c1be43cd875a 0x1ada1bec39d124e 0x22aa1cec6850a6a 0x117c2894445942a) (w 0x11b623b847908ba 0xdde48486cb06ed 0x10242b5405980b2 0x12362d98a8c88eb)) (q (w 0x2fe05f82f70c59 0x2432251c5a716b9 0x220219ec33d06ee 0x149c297890101fe) (w 0x182c5bc857e89ab 0x5fc48544e188b2 0x233a0bfc90300b2 0x1741e2450b8716))) (q (q (w 0xfc61f884a0878b 0xcf429388a507a9 0x2434487867f02fe 0x16ac019417f86ee) (w 0x2424362817e8067 0x31a202cc0591216 0x24fc210417f8862 0xcf62ab82b312f6)) (q (w 0xdde1f784db0085 0xfbc4bd44a195d2 0x12ec2ab88290812 0x184c27344db93a2) (w 0x15cc2ca83f10e6e 0xa2406886f90a42 0x235c4bd89eb00b2 0x22ec1bb84c91092)))) (q (q (q (w 0x258c01a891912fa 0x14bc5c3437789b6 0x113c49885531092 0x24641d9837707d2) (w 0x13521bbc975006a 0x15444f582fb1382 0xfbc375804315c6 0x11bc5dc84d30fe6)) (q (w 0xbec38b44d58cc6 0x27ac4f084ef00b2 0x13544b186450e32 0x135642480351232) (w 0x134c2aa8393167d 0x14ac196825914a2 0xe4e33188bb09aa 0x21bc17d80d50135))) (q (q (w 0x1643218bbd13c2 0x2ee43f986eb13d6 0x254c2d080351232 0x2604362898306ee) (w 0x25f436889750d96 0x12fc1f7833c8137 0x25d41c9809b12c6 0x260c1bb89530b42)) (q (w 0x1b4436589810d8a 0xd145c3409b92fa 0x8c6118805881ab 0x84632282110bc9) (w 0x223452380fd1091 0xd448c809b0322 0x26e4be86d112ea 0x1082167c2cf00b1)))))) (q (q (q (q (q (w 0xc6402c433d8136 0x1484295897a8633 0x8f4372801486ef 0xc54141835c8727) (w 0x195c34286b68507 0x108627c8970862b 0x250a26ac00512a5 0xb1402c44e78a6e)) (q (w 0x26041be897089df 0x144e16980588a1b 0x2df229ac2cb1539 0x2a22a1c3e1172e) (w 0x2442a885570a3e 0x153e29883f08153 0x25f22b0c6530919 0x214c2b085638a6a))) (q (q (w 0x159425a85628acb 0x158e16d895b10a6 0x7721c6c53b0719 0x239a2b2c1a51566) (w 0x3f444b447f88fe 0x158625a85608aff 0x1456089829b0a29 0x296c2c1cb3716f9)) (q (w 0x2ba42c145918102 0x160e25780810322 0x225a2cac1910afd 0x144be80fd0b06) (w 0x26c445586c71316 0x160e2b1895b135a 0x19fc006852707a9 0x25f44a7857e8b3b)))) (q (q (q (w 0x24844b6459f800a 0xc4a2dbc0c101a2 0x149c08a854f02c6 0x118432c800d1316) (w 0x6640544115918a 0x188c5014163895e 0x11dc1e883710c2a 0x172c22c8a4105e6)) (q (w 0x140416e814b0e96 0x149c0b188730452 0x25b406888c51316 0x26bc1448659022a) (w 0x4144be41158b3e 0x14542c181150453 0x4562b189ad12b6 0x158c4d6859f1189))) (q (q (w 0xe842578b0885bb 0xb744c582290b07 0x25f2114c11512b6 0xb7645580050b22) (w 0x1d44be801d0afd 0x7600682dd12da 0x12ec4be807512d9 0x83c00e82dd895e)) (q (w 0x256c08a82291362 0x26b200ec563135a 0xfca08ac563118a 0x345be831303fe) (w 0x196429888f883ff 0x83c21381fe841f 0x7442984b707b6 0x158c08a800512fa))))) (q (q (q (q (w 0x153c5be41ff92b6 0x262c04f8659089e 0xb41d0839b1156 0xf845ed42299316) (w 0x8a44be81c115d2 0x7064c584c9033e 0x25f40168b911155 0x1324067896d00ea)) (q (w 0x113c2a1422990a6 0x25f401688ab013e 0x8a4264819f00ea 0x1d64c588530382) (w 0xe6e4c58ae90a85 0xf860cf84c91051 0xf4c243806f05a9 0xf845be844f06f6))) (q (q (w 0x704114807512da 0x214c0ff898b0992 0x256c2b189ad003a 0x1be1688058803b) (w 0x219a03ac9d51155 0x22ac2a0839b0f3a 0x14000896d0383 0x26b44ad80a912fa)) (q (w 0x1bc42985950ac6 0x158c4d682dd003a 0x27ac1ed40a992b6 0x2a44c589ad118a) (w 0x7600e80590ac6 0x2a618f827507b5 0x4541ed835b04e9 0x262a0ffc98b0ac6)))) (q (q (q (w 0x96413a4115822a 0xbec39b4229801a 0xee41ae8759050e 0x23bc114825f04ca) (w 0x25f43308ab9058e 0x26c4491833f000a 0x25f42db801d0d8e 0x256c2b189ad000a)) (q (w 0x11c0ff898b022a 0x248c277801d1246 0x6440e04047803a 0x25b425d80ff112e) (w 0x45649180350002 0x26b20e0c0ff112d 0x10145be4115822a 0x118417980cf0c92))) (q (q (w 0x183c0d241ff8cc2 0x1640b1887300be 0x1fac37589fd058a 0x18bc4ca85e70fe6) (w 0x17e0898035135e 0x113c02f83a10065 0x135c4554033895e 0x8f401a800d0626)) (q (w 0x7fc33084af0066 0x11a403a4033935a 0x4a02fc4af006a 0x25f4019805f088a) (w 0x26b44918035022a 0xcc16388ee8067 0x11c16488531246 0x158c4ad801d1246))))))))) (q (q (q (q (q (q (q (q (w 0xce25d8a1a803b 0x11e27b84fb10d9 0x25d202fc0050135 0x4462e4075800a) (w 0xac401c815a8137 0x120c5d982cd0482 0x10bc1e483ac822b 0x442c486dd16fe)) (q (w 0x72c07a82170482 0x16a42ae86510072 0xf240c580f482b7 0x56c166834d0076) (w 0x157431e865105b2 0xb4c08a811b0b52 0x5bc079403b8922 0x1b741b88389057e))) (q (q (w 0x72c18480670482 0x3d405d82d911ba 0xac401c84f700f6 0x12c448a834d1236) (w 0x245c01d8919096a 0x30408d883f022a 0xe62d4855d0c7a 0x63c25580051231)) (q (w 0x1ee14c83848077 0x1d14543804d0442 0x4ac005800916fe 0x27ba026c3050aba) (w 0xfa42e785f5042e 0x13f2026c55d009a 0x13445480bb8c7a 0x18f432882d905a6)))) (q (q (q (w 0x16a42ae82ab0a82 0x63c01d83050972 0x130425a83048077 0x12f42588304809b) (w 0x63c026803b1236 0x15a40e489ee8077 0xfa411285d70712 0x162c10b81e9075a)) (q (w 0x1362ae85890b1a 0x1e6c4fe80b50a39 0x15a41b881b508f6 0x2d622d863d0dba) (w 0xc3427585ed0d11 0x5540ae80bf049e 0x138c06d88650332 0x1640a080b50b96))) (q (q (w 0x22a42ae857305a6 0x246422d8635123e 0x132c41f8067122e 0x141c46e89230b4a) (w 0x12f426384b1009a 0x194431e85a91236 0xec493818f0072 0x1e4c23b403985b2)) (q (w 0x36e1ef8926816b 0x17d201cc0390076 0xf410b838907d2 0xee31e86dd13de) (w 0x27ba01cc2cb0071 0xfe44c8403d8bae 0x456258808081e7 0xc520a0c34b131d))))) (q (q (q (q (w 0x1b240d841638a42 0x6c626a895e8317 0x260a0f4c3710599 0x34e16d803901a6) (w 0x4620ffc3a50a05 0xf043c08709186a 0xedc0048b7f0716 0xd341b88037081a)) (q (w 0x6d443c82cd0ad2 0x270451081a505f6 0xadc32880d100ce 0x7bc144896108de) (w 0x157431e868b0072 0x12e40c742258b52 0x892114c0d310b2 0x6be4b08229035e))) (q (q (w 0x2c3441884470bf9 0xb340e580310162 0x30c2e5840d0812 0x97c135803d13de) (w 0xea454385a5042e 0x6bc3a487d91362 0x15742d481f50bb2 0xadc328868b0c7a)) (q (w 0xa6c4b0846f0072 0x2c03d403183de 0x173c09585110017 0x85c11085ef13de) (w 0xfa40ab403d8aba 0x157454385f516fe 0x16a40fa803d00f7 0x11bc01c82b70ca2)))) (q (q (q (w 0xc44db863b01a6 0x23d2018c29b03de 0xc6289803105b2 0x34c01884b50919) (w 0x147c1c340318ca2 0xc41138972807b 0x2644002818a8163 0x25ca058c9b10162)) (q (w 0x2c44c180310312 0x118425584848063 0x1442440b18c7e 0x55e361803081a7) (w 0x14c41c282f51789 0x173c4e741af8c76 0x1a0c14b860283eb 0x7dc102858c844b))) (q (q (w 0x198c20e420583c2 0x12e4258884a8453 0x17b4028425f831e 0x5540ae89cd049e) (w 0xfb406188330332 0xa2407a83b70296 0x140c02c80110012 0x15742d4804d05a6)) (q (w 0x131c424845b0c7a 0xe415b86510996 0x34114846f0d16 0x146220825f031e) (w 0x110416d896b108d 0x194402881558b52 0x11bc180851a80a3 0x50416d884b02aa)))))) (q (q (q (q (q (w 0x1622028c65100a2 0x17ac60e41558bea 0x97e36785628453 0x1ea132c6cf10ad) (w 0xadc32883b10bde 0x14203dc5a90072 0x992143c0310aea 0x214c41c828709fa)) (q (w 0x14602882db0c7a 0xb32052c23b0149 0x9ac059423b8582 0x2e1a059c8850bea) (w 0xd9c19b426b820a 0xd0a143c44f0896 0x54063400f801e 0x7fc02640198032))) (q (q (w 0x157411d40c78aba 0x5400741ff8b52 0x256c25a897c801f 0x143425a895e802b) (w 0x130425589528477 0x254425a8962852f 0x13044af4297852e 0x3405d423b8476)) (q (w 0x131c4ba40bb8062 0x6c6002868b0362 0x12d44aa82bb0175 0x2c09542ab8962) (w 0x5636480148017 0x29dc446832902d9 0x5405d412b81fa 0x5615581b1000a)))) (q (q (q (w 0x273c19985cf06ed 0xa6205dc8bb0c76 0x180c00d82f10136 0x10c34084e50d42) (w 0xadc2a5802b0866 0x16a42ae863b0072 0x541d984d10176 0x44c289829b000a)) (q (w 0x2e1a04dc65100a2 0x300c027826902da 0x1a0405f801b18ba 0x18ec01c82b70086) (w 0x134405d85a90aba 0xa6c00280150766 0x194402881130a26 0x2bbc09540438136))) (q (q (w 0x4aa027c431085e 0x2b4c2c581cd086e 0x27043a189c7009e 0x194405f86a105f6) (w 0x157431d8039056e 0xa6c00289630b52 0x2232027c0510a26 0x17bc01580fd0322)) (q (w 0x10c027868303ee 0x83445d80390136 0xecc26885a90aba 0x1440898005002a) (w 0x173c16c89ee8057 0x157431d820d0056 0xae289829b0b52 0x2b4c100808903d9))))) (q (q (q (q (w 0xe415b842f0bde 0xf32021c5130536 0x13e2ae8009078e 0x13d42e782f100a9) (w 0x19440fb85f5139e 0x16a42ae820d0c76 0x118c340828480ab 0x2240a182548113)) (q (w 0x4402a82210532 0x13c0e58201043a 0xadc328820d0086 0xa6c00288bb0072) (w 0xecc2d4855d0a26 0x12f44ba8bbf002a 0x239a021c0050056 0x1d4c0f2877d0d7a))) (q (q (w 0x29fc112812b06d2 0x17bc56981f7039a 0x1944219842f086e 0x2efc45d863b0072) (w 0x25d400a897d0886 0x1442898005097a 0x15742d48aa50dda 0x10c166848106e2)) (q (w 0xc3c350404f8056 0x19441e680110532 0xa6c31d8039056e 0x16a42ae83b30a26) (w 0xbc427a85f48023 0x12c10240558442 0x224008805503c2 0x2a94027897b0d02)))) (q (q (q (w 0x25d45df804303fe 0x15742d4802b097a 0x1431d86511176 0x62008c0150766) (w 0x2c00c402b822e 0x85c4e781548017 0xb6400585cf13de 0xa6c01c82b70ca2)) (q (w 0x541d9863b0a26 0x16a42ae80110956 0x17d40d780188017 0x19444f785890b9e) (w 0x144c14d8039056e 0x86c2d4855d0c76 0x4400582d90442 0x162c16c807a8017))) (q (q (w 0x14408984b10e8a 0xecc2d4855d0ca2 0x144c14d84ab002a 0x2e0c780110016) (w 0x4615b80491479 0x25d200ac191182d 0x8ec25a84c704be 0x10e1d9800b031e)) (q (w 0xe2025c2d911c9 0x10c027c051020a 0x8cc03185628087 0x1bcc09386990d9e) (w 0x7c00386d70e16 0x52407e80f90202 0x1c34401811914aa 0x13ec3a586eb0e0e))))))) (q (q (q (q (q (q (w 0x12431b81a5060e 0x32401c8289056e 0x1e02881790a26 0x141412083350061) (w 0x15745d982cd0a12 0x23cc47d85491136 0xeec07e837106e6 0x46423b806700ba)) (q (w 0x19443838a410f72 0x14401c82b70092 0x2694021895f11aa 0x19c19240558016) (w 0x2c021895f00a2 0x1740f4886880bb 0x1543a58a21036a 0x5e4003897109f2))) (q (q (w 0x144064800b0072 0x12c460b40558a26 0x25944b1888b00bb 0xdc45da85ae80f7) (w 0x14040a584770c0e 0x3f40b7807b0113 0x290438380c90232 0x1540a081a50e96)) (q (w 0xe428982890016 0x324044407b80a2 0xa240d2874b1482 0x22602880390a26) (w 0x2244a880670095 0x1540a0804300f6 0x25d2025c0510016 0x12c0c784bd0956)))) (q (q (q (w 0x2c003898080ab 0x1e025818900aa 0x12e23084ab17a9 0x126413481a302cd) (w 0x15741d48745092e 0x1ee052835c80ab 0x14ec1a282e9049e 0x61c16c80550bda)) (q (w 0x44c01c82b70ca2 0x10c289829b00a2 0x157431e800b11aa 0x3f444d40898b52) (w 0x150401c80890137 0x6240c780510016 0x2260058877177e 0x216a052c4550165))) (q (q (w 0x3f40318197014e 0x2a6a053c16f0232 0xe341a2824f00f6 0x18f4289829b0bda) (w 0x1ee0c385a90aba 0x144c14d803b0ad1 0x16a42ae863d0086 0x138c1d380a48077)) (q (w 0xe415b86510752 0x157431e80430016 0x1ec01d81870b52 0x21cc03d857e8077) (w 0x7bc3678157001a 0x2efc02880890072 0x22416c8b94814b 0x2552044c007014a))))) (q (q (q (q (w 0x1622052c0430602 0x59c0b283410076 0x157401c82b70ca2 0x1ec5c9403b8b52) (w 0x1e2203dc5a90aba 0x152059c0d70ee2 0x44c01c82b70ca2 0x2c289829b00a2)) (q (w 0x63c2d4863d0086 0x126401d405580f6 0x1541228c03074e 0x19c405984590346) (w 0x404447807b0062 0x1c1c05380fd01f2 0x19442b9874b0dd6 0xa2414d82b70092))) (q (q (w 0x2c0a086370072 0x16a42ae863d08de 0x21c40c788e9117e 0x14406880a505b2) (w 0x61c0a940318a26 0xec07e888e8077 0x245bf83a71312 0xb340ff8037076e)) (q (w 0x27040da82fb069a 0x194443880311442 0x10c0058039056e 0x18f4289805108de) (w 0xc0416c85a90aba 0x125406f87e28063 0x21c425584610096 0xc431e830112ca)))) (q (q (q (w 0x572018c0070112 0x140c0ad80090612 0x31c02681ff0186 0x1440898039056e) (w 0x10c00585130536 0x1c018886f0332 0x16a42ae863d044e 0x1e32882d9031e)) (q (w 0x2c01cca8f1301 0x1e018800712ea 0x1a005c5210031 0x29e435b4007809e) (w 0xee36081408063 0x1222021c65907e1 0x12e3408645093e 0x1244165847f13cd))) (q (q (w 0x174473404d8cc6 0xba026c191009a 0x3f44f3402f81b2 0x21fc33182cb11ba) (w 0x14473404d809a 0x1460268bb0809f 0x23744a780fd10fd 0x23cc16d883b0596)) (q (w 0xe1c058405580a2 0x23bc02a8a9880bb 0x23cc027804d11d2 0x10bc536404d80a2) (w 0x14632c85371386 0x1184028831d0665 0x1432288e70cb2 0x1345d340519142)))))) (q (q (q (q (q (w 0xd1429d86e680ab 0x253c027407b830e 0x22629e8098809f 0x119a04cc03508cd) (w 0x95a027c87f009e 0x2372052c8e70d96 0x13447880fd0132 0x13c04cc05511d2)) (q (w 0x149c2a884b31076 0x134478800111ce 0x13e47a805511d2 0x13447884a70149) (w 0x13c472805511d2 0x2940288466814b 0x134478804f11ca 0x2642b8404f91ea))) (q (q (w 0x23a4027819f1076 0xef2027c8ef00aa 0x13a028c4c306fe 0x13602688f11742) (w 0x27a027cc390031 0xc8402c40558806 0x27e0e180588133 0x3c2052c2b500b1)) (q (w 0xa6c07a40b38536 0x2fe32580588177 0x162061c0eb00b1 0x71402c40c78c8e) (w 0x37e0e4805881af 0x72a075c29b05bd 0x28c402c40f18536 0x49e14d82f681eb)))) (q (q (q (w 0x162077c0ef00b1 0x2d2c02c412b93d6 0x54e5ab80588287 0x162039c07300b1) (w 0x210402c41559456 0x56e14d818482af 0x3b20b2c29f00b1 0x38402c40ed8536)) (q (w 0x59e14d830881c3 0x8fa08fc29b023d 0xa6c1a4416d8536 0x4360868058830b) (w 0x14202cc28300b1 0x183c15640518536 0x8e012802308f6 0x964b7800712cd))) (q (q (w 0xf0a0c4c2891845 0x7720c7c1fd0702 0x1b044c1419780c6 0x6be25e81a393e6) (w 0x6c628989c1157d 0x25d20e1c6cf1301 0x73c51e41c58d9e 0x72e305857c8393)) (q (w 0x254c54988fb05d9 0x15f42ac856d0b66 0x6e44be85990bb6 0x7544998979036a) (w 0x25dc16c88e7157e 0xbf433180bd000e 0x1d4c3e587270a26 0x17fc2cc8bf2839b))))) (q (q (q (q (w 0x73411b82a70ac6 0xa24003897703aa 0xb644738513157e 0x7363a987cb0e4e) (w 0x7ea0e7c4f51305 0x7862cc85db17e2 0x16c15385ff12fa 0x1c4bb81d50372)) (q (w 0x144c55f8289039e 0x7220f2c2d911ce 0x24cc4bc82fd039a 0x144c55f81cf051a) (w 0x7360f282d911ce 0x7220f2c6c912e9 0x72c23c41e985c6 0x25d428285188397))) (q (q (w 0xb8433586c90d5e 0xa9c0da82150ada 0x202c2be85ff054a 0x25e43a987570f96) (w 0x4fc34581d50512 0x92c350866f0b62 0x176c2cc88bb01f6 0xb64473851312fa)) (q (w 0x260c0038977157e 0x198c05e831f13c2 0x61c24581e4827f 0x29dc07e8329111a) (w 0x79618f89e11306 0x304068821112c5 0x25f44bd81e5027e 0x1a8434080fb0b9e)))) (q (q (q (w 0x75428988bb0d46 0x25dc16c88e7157e 0xc7c33180bd000e 0x7941938842827f) (w 0x3ec128806712fa 0x25ec4ba84c1052e 0x18943408c430912 0x13b44b181450bca)) (q (w 0x44c45d80c101a2 0x239c55f81d50a26 0x2f4003897705b2 0x25d20a2c3710cc6) (w 0x9ec03381ed9086 0x182c23d8963052e 0x16642ed857d0bfe 0x157c30e897d0cda))) (q (q (w 0x1c4bb86a30d42 0xdc433180bd11ce 0x1f2c3be875113fa 0x5140ea81cf0ea6) (w 0x25dc16c88e7157e 0xaa455c41ff800e 0x15f42ec85db1306 0xbec1a982a50bfe)) (q (w 0x1f2c4be859903fe 0x7543a887531476 0x2afc2898289028a 0x1c4bb82d911ce) (w 0xe74206801883ff 0xaa44e7867f06a2 0x16c0e442019306 0x8160fc81fb04ee)))))))) (q (q (q (q (q (q (w 0x13c415087490e4e 0xbec12c82010656 0xca449988bb12f2 0x3e407e888d14ee) (w 0x16640ea81ff0202 0x2afc289814512fa 0xb64473800712ee 0x182c14982968403)) (q (w 0x292c393857d046e 0x75415087430e92 0x1c942ff82ea841b 0x7a402d81fb03c2) (w 0x794437820d0606 0x1a0c0fb866d12f6 0x17442af861d0d02 0x1a842ed832b09e2))) (q (q (w 0x80443d81cf0d46 0x22ec4bc897d0b32 0x51433180bd1266 0x40407c8a7706e2) (w 0x754289828903fe 0x1c4bb82d911ce 0xcac2784145957e 0xe740fa897a839f)) (q (w 0x3f406a888d045e 0x3564c182a9157e 0xa940e6c2fb0399 0x16642ed857d0bfe) (w 0x4fc43784ed12fa 0x1d443a98a3b0f96 0x75428982890226 0x25dc16c88e7157e)))) (q (q (q (w 0x78606a8145000e 0x21bc27681cd0541 0x13c40a28113027e 0x3e406a8a770656) (w 0x784080893312f2 0xb6447381d50a26 0x4fe55f800712ee 0x8dc2b185990409)) (q (w 0x13c409f87490e4e 0x29dc19580f90202 0x24cc4bc80d503c2 0x239c55f81d50a26) (w 0x356003897705b2 0xcac4c181390389 0x9cc02d8825147a 0x7e40fd83e304ee))) (q (q (w 0x8dc4a985630b32 0x3544c0893312f2 0x223453b87490e4e 0x144c3a189c701fa) (w 0x25dc16c88e703aa 0x71202dcabf000e 0x19c09cc953033a 0x34427b8476827f)) (q (w 0x12340ce829712ea 0x6020a2c95306c2 0x6020a6c14d0d9e 0x4640a6850109ee) (w 0xde40d781ec829b 0x5320cec3f712c6 0xb84173819d01a2 0x1c5438687070efa))))) (q (q (q (q (w 0x1bd403e86d70eda 0xfdc0a281b711f6 0x20940c6808912f6 0x1c9c09f81fd04f2) (w 0xca41ce85990e92 0xaa44c180fd111a 0x25e44998a77039e 0x3e4080805b0372)) (q (w 0x239c0ea8743138e 0x2afc003897705b2 0x3544c0874b1482 0x4fc0fe82ed0a26) (w 0x1c9c06a89810b32 0xaa40dc88fb0e92 0x3e4080805b039e 0x1c4bb81d514ee))) (q (q (w 0xb644738743138e 0x25e44998513157e 0x12f40e2405b92fa 0x1f64be80d51302) (w 0x2264be80d50385 0x9ac04481a312e9 0x2afc06a898100fa 0x1a542fe407d92fa)) (q (w 0x1cac0c087dd088e 0xbb42ef8a930b0e 0x23ec36780110e2a 0xa540d281d501fa) (w 0xbfc06885990512 0x6c409c8a210372 0x24cc4bc807d12c6 0xb64473800712ee)))) (q (q (q (w 0x144c06a898100b6 0x124a02dc97d157e 0x1b04154407d819a 0x3544c0897d00b6) (w 0x29dc19581c880b7 0x62044c1b9036e 0x2152066cae31052 0x112c09d40d587ea)) (q (w 0x4e417780428273 0x2ad2021c5270aaa 0x183452740e781ce 0x1fa43ab8a4b057a) (w 0x17c012413b8fe6 0x516001837c827f 0x49209dc1d50275 0x4ec52583290412))) (q (q (w 0x79c4da41258fd2 0x5361c7846c8277 0x18e451d89fd091d 0x16c16d88488303) (w 0xfa0d1c97f033b 0xfe0e3856f048e 0x15bc0a388ab15f9 0x18a401f846f0bae)) (q (w 0x144bf403f8c92 0x7401f805f028f 0x189423080d90766 0xe7c085836b0c42) (w 0x16cc2d583e907a6 0x133c23e84c307b2 0x263a01fc00d06fe 0x130c46286cb16b6)))))) (q (q (q (q (q (w 0x263206cc3b3003a 0x26cc26186cf026e 0x5b42e7801d01b2 0x16cc01f800f00e6) (w 0x19241d9807707b2 0x118c31484c306fe 0xfe267800d08fa 0xa1c02885b30141)) (q (w 0x342678463007e 0x6fc20485d680a3 0xdfc32481091406 0x146028803f0c52) (w 0x118c006828700f1 0xfe028803f099e 0x17c028c0050345 0x934039803f08c2))) (q (q (w 0x1ce36789b2807f 0x1de369826b1231 0x3e2328463001d 0x263403cc6cf0159) (w 0x36603c89ac815b 0x42608284ef1249 0x25fa056c0ad12fd 0x27c052410b8212)) (q (w 0x14dc1c340998132 0x29609c854c813f 0x8f206fc0df02a5 0x2a9a09bc6530962) (w 0xfbc0524153895e 0x22720b6c4af0a4e 0x4e40b6822301fa 0x7640d2c4af0102)))) (q (q (q (w 0x1194017836c835f 0xcc20281850c42 0xfbc19687f9127e 0x1c6409584fd04b2) (w 0x143c4688a510976 0x2f409680bd0cfe 0xc19e402f8226 0x6bc02f802e8067)) (q (w 0x67c250402f834a 0x136a096c8470992 0x4b40028849148e 0x354096c5410066) (w 0x67c16d833081ab 0x15040b6812d01aa 0xfc4b940d58766 0x216401689830006))) (q (q (w 0x68a017c02f01aa 0x187a06ac0030066 0xfe06980d5007e 0xbc362815310a9) (w 0xecc00e803f005a 0x12bc04080f6805f 0x34e2e78b37007f 0x24606986770121)) (q (w 0x24401f867715d1 0x17c01fc4af01a6 0xbc002805a8123 0xfe01f80910a1e) (w 0xfc25d83190571 0x12ec06780ec8123 0x179403f80b281a7 0x189423282870156))))) (q (w 0x1ba40678bc701a6 0xfc25d8091001a 0x1da017c02f0226 0x20a40c882b70a4a) (w 0x7f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123703179010133),(1,16979255381),(2,2072663),(3,2040039),(5,1148541615004565708),(6,163),(7,117112150016204),(8,32038674289823494663512068),(9,9798992004),(10,123709555400863),(11,1099002567047127213),(12,14631420108),(13,76775866388575340004491462),(14,917576),(16,5030547669827696657812613565153400),(17,6896781871367752692412705476255749),(18,116556286443604),(19,9408875427564709216415),(20,138553498476640),(21,1139548161054556366),(22,139103322169497),(23,139103322054711),(24,9408947485160492425406),(25,139102583201877),(26,16980385975),(27,116561655931021),(28,138552827191382),(29,1135044003818774624),(30,8302039254097997709509),(31,8302039254647349633049),(33,9408852906269715538080),(34,1013428677844263057),(35,954848891298914397),(36,1491011),(37,5131999341297973902823682334802054),(38,1376296),(39,139102852333756),(40,16980295800),(41,11363757332347545362452),(42,9408852906269715587225),(43,1139540462594089158),(44,855779047694802996),(45,136903559659545),(46,1121516168412831950),(47,16980295801),(52,54500457452822275743952979604977942544),(53,9003024536098215444676),(54,136904230830134),(55,1253428),(57,1135043453593198689),(58,139103255052384),(59,117659959279641),(60,1116958685869645911),(61,1148536113151058067),(62,93091567993669817861349381),(64,1139534415481471191),(65,8707822583874506072197),(68,51510160965148391471071185977613787161),(70,139651399491656),(71,918838238302544004),(73,88521357262876),(74,36391186522030295863961056291794813060),(75,1148557008301645986),(76,73751042816591677388529716),(77,1134993975837909017),(79,9408843900169972523205),(80,138555109933176),(81,131402243891334),(82,1013431976580546761),(83,84630747553408787952115732),(84,139104865198177),(86,1117015867252473969),(88,136903627808964),(90,1481734860644581396),(91,126457259827241),(93,7822104116319625445429),(94,139104664338552),(95,2007092),(97,86321663090740),(98,88517128732700),(99,16980549684),(102,9335065931074455961760),(106,16980295765),(107,11611185204),(108,136347495702615),(109,138550679707702),(111,139098154115124),(112,118761551192116),(113,819723859779051545),(115,118761551241349),(116,14430150857),(117,1116992774421545013),(118,76472601843936063990726709),(119,968391031027638324),(120,774711505958502453),(121,139654889996384),(122,139104999415860),(125,139099899183261),(129,1121519458960728089),(131,9150485859658302169097),(132,1116958684124446745),(133,1117010363385544729),(134,9334773163559008436276),(135,1144024264971591785),(136,25994340335143130677428228),(138,1139547610023682263),(139,139105000128717),(142,138548666638360),(143,9297843628468399939605),(144,9335065931620386021460),(146,933483866832999959601661534249),(147,100067571884085),(148,9371648620262064889941),(149,17114832948),(151,1126021967331434643),(152,140202833830071),(153,279796513287508077533527703569),(154,7822320286348798533641),(155,136904298946775),(156,123709689569481),(157,1144050652847808599),(158,1148541613997555871),(159,1139528367696822356),(160,138555176222816),(161,103912170749980),(162,8322211925),(163,139104865665144),(165,4612068869479248314397),(166,56494542842847369755120428590750138374),(168,89464975092337560468619289),(170,16980590644),(171,139102919041076),(172,900803498021822473),(173,8264825944947502260245),(175,549702807950062650539814150288),(176,684608721716158485),(177,1148544913673773246),(178,1139506374780403764),(179,851272699623800885),(180,34730280319139297086324912641604313245),(189,109959552376904),(191,126457260597391),(192,15384998935372755279892),(193,9372080965826292457557),(194,702645114753835061),(196,93091568137790504435097629),(197,139654889087073),(199,3657725147760045242221036917539506038908461064),(201,86871619854391),(203,10330505473189151449105),(205,140204712976546),(206,16711860310),(209,14362280022),(211,136352864993385),(212,140204511576247),(213,1148541614534877337),(214,140202833797333),(217,1108005919353659551),(221,109959686594632),(222,126457259958377),(224,86868935499801),(229,59489849117875565292023822768329244692),(232,1148539962314195103),(238,10330415388002196004872),(239,9335065929974205907101),(241,1135017065582633065),(245,16980222125),(248,140200551743650),(249,1148539962515521695),(251,102266259734690),(257,100067437764742),(259,105014904504479),(261,139648178266136),(263,140202431152343),(265,9408884439714182652111),(268,9335178535359395643608),(271,4464580470439084851220),(276,1148544913673674942),(280,103915527094324),(282,76473560957520559727706257),(283,89464311009554755215458329),(284,9150287705672744869909),(289,127008022798471),(295,103915527094429),(296,126457260343401),(297,1148548761964495064),(300,139100905914530),(301,103365838430368),(304,17114325164),(305,981903480318476494),(306,1134990676565172248),(307,5829873772402676318229),(309,117658347823129),(312,139103724478633),(314,17114833084),(319,1116976278525370423),(325,11363716799951167463444),(327,702645112270397461),(328,1148544363716395151),(330,11363757328498919055401),(334,9150598490336890331256),(336,1387141674136010772),(337,462830544345350767486093518102030509613076),(343,136904634335337),(345,123709354008729),(349,109959686398024),(351,27808430103891370167140360),(359,1384500),(370,116556756164692),(380,136904097587413),(389,102266460979345),(392,139652204601428),(393,8043748802220925706402),(394,1148544913472446654),(395,1139538813527982293),(396,16980090932),(401,1135023661914005588),(406,140202833731759),(412,1148554809278398679),(413,9261193370991319974031),(414,14362288214),(419,102266461036706),(421,138555177050236),(427,140204444491991),(428,1148557009912316066),(431,1108004270019068111),(433,99135717629532080812924953),(434,1693419985244168233),(436,887298196832829572),(439,9335174015816044159133),(450,76473634987712128990503090),(454,1148555360644817055),(457,74357239914028594649202823),(459,2292184663154700393794776561139737),(460,1139534415213011077),(471,1035941177416278150),(479,9002970490152766709893),(482,99135754491495030840303621),(485,1071984270166909126),(487,136354475270264),(488,9408965512754081022158),(490,9408979025751449460898),(491,1121530463204942039),(493,17047683169),(494,1116979577060253751),(497,89464680084040120937947153),(498,138551887913032),(499,123153826160736),(501,262474421489152474352848510994),(509,138546988843105),(511,16912474209),(512,139654889193569),(517,1148536116372553871),(519,9408807865323961450655),(523,1148539965200122039),(524,631424986976103888759909777567),(525,16980590797),(527,1013428127618302111),(528,9298113844446847803421),(529,123709958062239),(534,1148557007630491810),(538,36573843348933426312019976),(548,1116979577060253721),(553,9408979014756534509774),(565,140202833338510),(566,6896306499370610955911931900362758),(569,10367453008382134755353),(570,1044950026273980580),(571,1531274456545656852),(581,8301967182757513920671),(590,122060287959238),(593,99136381680793537099407385),(598,106691983662512022409879581),(610,73752334255305073588092952),(614,113260906135695),(620,1116992771199787033),(622,1013431975841890449),(623,1116958684124348441),(624,886439425257561276350460485670),(627,9408956492909435781240),(628,36574286156359588261298184),(631,1499188),(638,1148557009576845474),(639,139654621560952),(645,1148541614467727431),(646,138552828133500),(647,1139547059529613432),(649,2039860),(650,1116985070256037913),(651,9334908281994935025824),(652,123709958062237),(653,1139528367697231896),(657,108202919607636518232317959),(666,136896714563609),(671,111229993457179255739383856),(674,9002993011450579665102),(675,4612077878327770497053),(679,1148553160346525911),(685,136903627808916),(688,16711868617),(690,37780887443024900887027720),(693,129757942939812),(700,732948758678933967724783665156),(703,86868935237657),(705,1148544913673740489),(706,1337586683192967176),(707,279796513545776008663348224020),(718,140204712927447),(728,16980402364),(737,18135842811238431282331656),(740,99135754491495030840434713),(742,8302007724501015724191),(752,74357239941050192413450400),(755,1693419988130258985),(760,16980336828),(761,131407076245678),(770,139652204798036),(780,139648580919326),(783,139102583947348),(820,1148554808607285455),(825,136896714563639),(828,9076811512392852299936),(830,1144030861705748564),(838,16980222113),(839,16711024694),(840,299616552525123791796675182609),(847,8191210148874247463057),(849,16980476092),(850,17114833053),(860,140203706269886),(877,16711024664),(879,139654687866904),(880,1823994134176776196),(885,3547445),(895,36574286156368385428209672),(899,3514649),(900,3547417),(903,3547421),(915,3481897),(917,3547433),(922,1819512527466643500),(923,4464580473187864035348),(939,3547447),(958,3481929),(964,15938536382617843548210),(972,2941225),(984,88521222914078),(998,981901280825409620),(1004,3481969),(1020,1117012568181407864),(1031,684626311486185496),(1044,123709555335328),(1064,3456788386828252150479121184780894575630794756),(1085,139101979844796),(1105,886458763938104537795170590758),(1109,17047715961),(1122,16912425057),(1127,1148541614467727558),(1129,1139534415213011140),(1174,1148555360443572383),(1178,1148557008100319422),(1180,105011816611870),(1181,2576128490155799620174094440783916),(1182,1148554257240096798),(1183,1139529467276435661),(1191,140204712845471),(1220,1008926177124515936),(1248,11363577188362450542617),(1251,3383607),(1252,131401304367238),(1256,140204713017557),(1262,1134995625105686558),(1264,140204713083068),(1266,1116981226327769118),(1267,8053391384),(1270,1139547611433074904),(1273,140202833805471),(1276,1148555360443490463),(1278,3416405),(1294,139105000128685),(1296,11363577185613537116185),(1302,1135007169977704473),(1307,1139529467276443796),(1309,3416373),(1312,3514709),(1314,9297843613625530097688),(1317,3383655),(1318,1139534415481462938),(1319,108202698242201285109932073),(1323,1040445326731427912),(1325,1139528917520589001),(1326,13208377720165357969481),(1328,1099005867595538637),(1335,83571407331352),(1336,3514697),(1340,138003609223383),(1342,999903581552361505),(1348,138548666441752),(1350,136905708339416),(1353,89464679944432381115809817),(1357,1148555905367113890),(1361,99136086609449551411879961),(1366,9003056067342383816868),(1368,139104060211364),(1373,1139506924200648861),(1378,113260906021007),(1381,99136086640974748803276808),(1382,138555109138552),(1386,12581147876616525348872),(1390,1121524412534292534),(1393,9335065929974206136480),(1396,1013428677173125280),(1402,139650191532086),(1403,963880278937100359),(1404,1144050653183541361),(1406,1135043454063018097),(1411,41211057931422660685249863994376003623),(1415,116556756394068),(1417,100066162245719),(1419,1134986279256465449),(1420,954842291477291049),(1421,900799095143538729),(1422,139648178298904),(1430,109959283810345),(1431,1135007172259709015),(1432,1148521270884950173),(1434,900819991636017177),(1437,954848886466486293),(1438,76773726314028768258408464),(1439,140201759989950),(1447,9298163434072474353694),(1454,99135754491495030974652441),(1457,15680200863405396246536),(1458,16980476061),(1462,108202698242201285109817351),(1466,122060287959111),(1469,9297978721614351212598),(1476,12544348966810663755801),(1477,1148548761964232863),(1490,16980082861),(1493,609136020532996765652469997702),(1499,1108004270019092678),(1500,206716307046485),(1502,140204713083037),(1505,206716307046453),(1508,99136086640974748669124625),(1521,16040902799),(1522,123709958062113),(1543,9076838537839242788999),(1546,11437445230550093045801),(1557,139105000128669),(1564,16980222140),(1573,123709957996701),(1585,2576128492272046993798198600974340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611504 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109424e819104d5 0xfe414803f0a9a 0xfc25e84a7028d 0xfe01f84a700be) (w 0x129c2a684250939 0xfc00288490a4a 0xb5c026403f8566 0x17a032c06500ff)) (q (w 0x20e42164091805a 0x82c01f80910a36 0x2dd42c040918122 0x176c0fe87231496) (w 0x10b4429880f10b2 0x21340ea85251072 0x194c3368593000e 0x12c402281590c76))) (q (q (w 0x146c42a89e7005e 0x142055c091007e 0x24604880ab005a 0xfc28781050339) (w 0x6442e640ab8122 0x3f460a888b0652 0x2c645498723138e 0x108a059c1d512da)) (q (w 0x161a067c4b10a4a 0x204c44b827917ca 0x2cc06880cf01fa 0x75425880450a4a) (w 0x34e0448a208167 0x1c943918a3b138e 0x25844ac8b1b03fa 0x10b40ea80b312a2)))) (q (q (q (w 0x34128804d02b2 0x12425882d9008a 0x44c01f802f056e 0x1e22022c5730122) (w 0x11c435085770cde 0x11b41e18bc905f6 0x28ec4fe877d1382 0xa2438187050e12)) (q (w 0x76c2cb80d10c72 0xd0424540b3888e 0x77443a80f781f6 0x105441681070166) (w 0x25bc4d088d112ba 0x26b4048802f007e 0x13742a089e51132 0x24ea059c54113ca))) (q (q (w 0x2f2411583fd09e6 0x2704510846d057a 0x28ec4fe89c70efa 0x40438187010e0a) (w 0xa2415b8049032e 0x4b62cb80d10c72 0x96c13e834104d9 0x4b443a831f01f6)) (q (w 0x2cc2a9842b0852 0x23444ae8415135a 0x279426e882d1342 0x25bc07e88990a82) (w 0xadc048811301d6 0x10b44da802f007e 0x2ac292804511a2 0x33c44840458c86))))) (q (q (q (q (w 0x244003897701fa 0x145404840ab8006 0x17bc10185168167 0x9c42c5858f040e) (w 0x279405982430b5a 0x19741d380fd1132 0x143c46889970aba 0xadc02280250156)) (q (w 0x96048803f0a82 0x1161ae848b04b1 0x242055c9e10c09 0x64426e40b381fa) (w 0x3dc43640cf8a5a 0x33c09a882303ba 0x5a207bc191116e 0xd0455d80eb068e))) (q (q (w 0x3ec2a985d10442 0x1c2407b412d96ca 0x25b42d08bc30fe6 0xfc01780b31116) (w 0x11207bc0250122 0x17443418207068e 0xbec35186a101d6 0xa2415b85a10e6e)) (q (w 0x34401286630226 0x4d6321809101ee 0x13a42c983cb0379 0x1094415806302ee) (w 0x154c439844d0852 0xadc09681350a4a 0x18cc3318113005e 0xcc292809101a2)))) (q (q (q (w 0x10b430c802501ee 0x9407b8033001a 0x204c348889680c7 0x5bc0d08191026b) (w 0x344012863300c6 0x18e059809101ee 0x44c15b812d10d5 0xcc29288b30cc6)) (q (w 0x9407e88890322 0x18c048803f12a2 0x33c41040b3805e 0x24407e888902ee) (w 0x33e0598063005e 0x13a4020802310a1 0x258405982fd019e 0x1d5c37589fd129e))) (q (q (w 0x1fcc3f588890456 0x2ee407e8737043e 0x18cc14482b70092 0x344012803312b2) (w 0xfc017806312a2 0x80c02240238122 0x90c138858f040e 0x69c32e8a570aba)) (q (w 0x22cc3318191037a 0xcc0118b350b26 0x9403189510006 0xbc15b803f0122) (w 0x6ec04b89608047 0xbc00189531166 0x164c31d83d6804b 0xfc012895c807f)))))) (q (q (q (q (q (w 0x96017800312a6 0x1184253808104c5 0x254201fc00512a6 0x8c017803f004a) (w 0x155c24c8552804b 0x13f4351801b06b6 0x190c0068a610b9e 0xe1200dc65d0aba)) (q (w 0x6201fca4d024e 0x157432e803f0036 0xbc15b81bd0c86 0x4fa022c5930046) (w 0x942cd80450066 0x18e002897c808b 0x246253808101d9 0x16840228063005a))) (q (q (w 0x1fe2022c0250046 0x19742ae803f0036 0xadc4d68597132e 0x8c01280450b26) (w 0x1c157401b8c86 0x6e017801b004b 0x6c0a3802f0049 0x11cc0cb401b808a)) (q (w 0x24d2012c2fb10ea 0x222a01fc52703e2 0x1f34423812101fa 0x17c0118090808b) (w 0x146011809100a2 0x4dc031c0fd13c9 0x8c2a0868d0032 0x25e07e88988123)))) (q (q (q (w 0x59c00483af00ad 0x173c2ab84071562 0x45416c801915c6 0xbc04b80070962) (w 0x52004c0910046 0x81c34f40578962 0x190c3508a1d04b2 0x154c01784570d02)) (q (w 0x8c00c85290122 0x1a8a059c00d0012 0x10244168b65004a 0x25bc2a980b308a2) (w 0x24294805712ba 0x26028802f0122 0x20cc3a88a3b0311 0xcbc17d831f182a))) (q (q (w 0x20d442c868d15c6 0x114c42689e70032 0x12c408a80570c72 0x2442a8847000e) (w 0x20ca004c0510046 0x9617d831f0312 0x1fcc37588471872 0x18cc00d80510cca)) (q (w 0x2462f8801880af 0x8c423802500ae 0x14433287f30dd6 0x242012c01b0c66) (w 0x944e082fb0046 0x18cc33287f30dd6 0xbec61c80090036 0x1fcc37580251382))))) (q (q (q (q (w 0x2400d86330cca 0x7ac01f867c8037 0x2400d896d008a 0x26028800d0046) (w 0xc019805b12fd 0x187c02880090a36 0x25ba004c0510012 0x1a0416d80cd097e)) (q (w 0x3540cf80bd0d42 0x24016805f005a 0xb406a861e8037 0x37404a40258012) (w 0x64007830b146e 0x39c49f8457011e 0x96401284bf0aae 0x67c00d830f063e))) (q (q (w 0xbc011800d0012 0x132007c06f0013 0x31c055401b859e 0x2418c851312de) (w 0x2418c8ba48047 0xce2e78018804b 0xd7411a815f0a5a 0x31c0068025040e)) (q (w 0x55434083190d46 0x960048191059e 0x212201fc009059d 0x9400782b700ee) (w 0xe4c1b44025800a 0xe64253887b01c2 0x1894006802511a6 0xc6401181550c3a)))) (q (q (q (w 0x149453c40238012 0x3f409a8888808b 0x15e18c804e80a3 0x240aa80450012) (w 0x4ac10540458102 0x13a407e826680b7 0x16e0ac863100b6 0x187431286790031)) (q (w 0x2d9407a81570b9e 0x109458340818012 0x96c2a985870852 0x26b40b2852504f2) (w 0x1a042e885cf0032 0x55435185b10c3a 0x234401f804d0632 0x21d40bb802f12ba))) (q (q (w 0x144c00788550102 0x24289882d0012 0x91c06f808a8103 0x8e40868b650822) (w 0x8c28980810182 0x15040318009001e 0x24289800f10aa 0x68429284dc80c7)) (q (w 0x1a04019406380c6 0xc6403181550d46 0x64402d40638012 0x1a0402b405b8342) (w 0x16a02bc00902aa 0x3c017816f0332 0xfc02680090046 0x189430e85e100c6))))))) (q (q (q (q (q (q (w 0x1342d3800902aa 0x15c2928063007e 0xbc031812b011a 0x20ca004c0250012) (w 0x2dec48b400f89f2 0x11c21088768047 0x25b427c8872804b 0x19c2c28236805f)) (q (w 0x11e365896c807f 0x13202bc2d90099 0x45c4c4405b8b6a 0x14cc4c440638c86) (w 0x12c18940818a72 0x12e1d1846114b6 0x6202ac4b300a9 0x4f2045c5310a6e))) (q (q (w 0x140ce408d8322 0x1e63688078811f 0x153a040c5290101 0x12ec57440918cb2) (w 0x10e2578042812b 0xf52055c4b30355 0x18e40c440b38cfe 0x30631c84ac817b)) (q (w 0x132063c2810099 0x16b402640cd84fa 0x356163804c819f 0x132038c0710099) (w 0x7bc078404d837e 0x37e0f785b881bb 0x372070c1ef01d5 0x39e2b685670482)))) (q (q (q (w 0x742075c6490ad9 0x22ac598853b002e 0x15e40ea89990aba 0x1fcc370872b0e36) (w 0x25245dc8375017e 0x3e40a1887700ce 0xdc407e889b1302 0x5e4d785a30b92)) (q (w 0xdc400b80ef12e1 0x21dc4d785a30b92 0x5dc21a40179302 0x30c04c40ed8196) (w 0xc6204cc6270c2a 0x1bac00181111382 0x52405c814f003e 0x21d427c82fb0e1e))) (q (q (w 0xc7c11c81190082 0x962001c7090226 0x23444d087350496 0x8b415083188187) (w 0x1b8400181230186 0x53c0a4801f0172 0x8e408c804109f2 0x1bac387831f10ea)) (q (w 0xe17d81130e12 0x25fa00fc6811855 0x1184035404181fe 0x2e60bd895e80d7) (w 0x19240358953000a 0x702061c4bb0706 0x298435f810f011a 0x214c002855d135e))))) (q (q (q (q (w 0x166c2d0897d132a 0x12fc1c1806b0186 0x30e32485930976 0x215403584df12fd) (w 0x26b42d280ef897e 0xe0c32484bb12ba 0x2492061c0c3097a 0x41c56540f181aa)) (q (w 0x2be207ac95d105a 0x10242e789b3011a 0xe0c32480ee81ef 0x42442a40ef897a) (w 0x226207cc4bd097e 0x21544d680ff01ee 0x1924035897f097e 0xf8a07bc4bd0706))) (q (q (w 0x1e042b5872b036a 0x26b441680f501be 0x215407783910186 0x265c25d895d097e) (w 0xe0c324806b12fe 0x15aa061c0f7097a 0x3d625e84bb01be 0x21c07a80dd01f1)) (q (w 0x30c22880830826 0x1ac4bf80ef01ee 0x20e25e83830c92 0xe0c324806b0215) (w 0x21e25e84bf10aa 0xcea061c2b701c1 0x234496846b053a 0xfa419f80ff1132)))) (q (q (q (w 0x30c492865f07da 0x12fc043897f10aa 0x12f41c1864900d6 0x26cc4d68af90106) (w 0x1924035897f000a 0x25fc26f84bd0706 0x21541c1864900d6 0x25fa035c4bd097e)) (q (w 0x277420f4083820a 0x2632043c5411136 0x19a42a240c385b6 0x2634230863f041e) (w 0x11845d58bb681bb 0x30e33180c281df 0x263424880750051 0xbfc14540298186))) (q (q (w 0x264445f819a8187 0x262c365898f0d8a 0x1d445f842c81eb 0x1b2c4c786c51322) (w 0x3d404880631316 0x263c4c880750cfe 0x18e4c586cb0d8a 0x190c05985310055)) (q (w 0x231402f867f001a 0x18c36886c71362 0x231402f800d085a 0x18c36886c71362) (w 0x14c401989d08057 0x228a019c42d0166 0x292c3f9875703aa 0x167419e405f8fd2)))))) (q (q (q (q (q (w 0x2bd2002c02b000a 0x140158009006a 0xd7407e89dc800b 0x47c144873705f6) (w 0x15044b88857124e 0xd72031c0050056 0xbec1838709014e 0xa245e187370fe6)) (q (w 0x25b4491885302c2 0x33400d80630d96 0x1445586b10be6 0xd542a94063837a) (w 0x15bc01b84070492 0x98406385d3009a 0x1405c40378056 0x1434000804680eb))) (q (q (w 0x6002802b067a 0x1d401b80630d71 0x185404880190156 0x149c32c83d10c46) (w 0x14455802b0002 0x11ac44d403781aa 0x1442b892701fa 0x142c09240478056)) (q (w 0x18bc4ca89230bce 0x149c5f180470d96 0x18e01580051156 0x215c493811f007d) (w 0xfa053c99912e2 0x26544918853051e 0x5bc05386cb12da 0x6d406b85531896)))) (q (q (q (w 0x149c53085d30ad2 0xac00288ab0002 0x149c03186b904c2 0xac00288ab0002) (w 0x29e19f8416807f 0xdc33180df007e 0xf4430a86230c4a 0x24400c85270cb2)) (q (w 0x1445580010156 0xde03a81bd0056 0x215c01580fd010d 0xfe0028927000a) (w 0x344029869708d9 0x292c291801b00a7 0x1fac3f486eb13fa 0x248c42986650fe6))) (q (q (w 0x18bc4ce896d132a 0x1764214803f0d96 0xac0008055082a 0x249a01fc0051156) (w 0x2e642b80878136 0x1b2c491857f10a5 0xfc35c83450172 0x1445580550a4e)) (q (w 0x6f403a80010056 0x102a01fc0d5006e 0x17e402f80470652 0x19c2f381d50dfe) (w 0x25c442b89270c62 0x22ac02a89af1332 0x11e0158001000a 0x21cc07e8b31112d))))) (q (q (q (q (w 0x13840298b890462 0x27f4525839504de 0x1fa409286ff0dd6 0x75403387f30fd6) (w 0x265449188530bce 0x1b2c317899d12da 0x1964293800d008e 0xcb40008055082a)) (q (w 0x29c01580051156 0x1d40de8037007e 0x1445580010a4e 0x68402840378056) (w 0xfe015816f0322 0x1a1c2f680c703ed 0x11e35b86b906ba 0x11c028c3450135))) (q (q (w 0x47c4e082fb007e 0x1bac32c8527001a 0x215c0f186650fe6 0xdc03f89710c62) (w 0xac00288ab0002 0x14e00289270036 0x11c02ac3450afd 0x3401f873705f6)) (q (w 0x34431786590a4e 0xdc03f885312da 0xac00288ab0002 0x14c36589230512) (w 0x7dc0268aac807f 0x185434380190bda 0x3435b83150d72 0x164c02a80478aba)))) (q (q (q (w 0x214c32c8527007e 0x22ac000803700fe 0x1b2c491802b000a 0x1574109405380a6) (w 0x6c01f80530b26 0x144558001006e 0x1408e403f81aa 0x17e33180e080a7)) (q (w 0x22ac00080ab007e 0x16204dc02b000a 0x277400b40b98342 0x3b407e844703a6) (w 0x2e458b882f1526 0x1ae434385ed03ee 0x22ac00685410d6e 0x144d780670056))) (q (q (w 0x1fc43958a7100a2 0x249c31886650fe6 0x1964293849112e2 0xac00288ab0002) (w 0x2646078012802f 0x3f4439889700f6 0x7dc05c882b01da 0x1ae431286870bda)) (q (w 0xac293800d0d6e 0x15400288ab0cb2 0x5c365896d1246 0x14c0338b2d0136) (w 0x22ac00080370156 0xfc03a802b000a 0xac0008527014e 0xf0a009c0051156)))))))) (q (q (q (q (q (q (q (w 0x155421c806900ca 0xe440cf84bf0226 0xde2978b2e802f 0x2f0c3f88a71002e) (w 0x2ac19e8999124e 0xfe01580051156 0x5c028c52f1625 0x248c5e187f114e2)) (q (w 0xcf401f86cb132a 0x14455802b0156 0x5e0de801300ea 0x1445581ad0055) (w 0x38c516403f8026 0x14c01f8055867a 0x5e00d8005002e 0x249c1c880370249))) (q (q (w 0x144092401b9332 0x1b2c4ca892315ee 0xfc19e83650036 0x6f403a80051156) (w 0x94a00dc02b002e 0x149c23084a700c6 0x4c00288ab0056 0x6c0378017037a)) (q (w 0x6c037805300aa 0x6d40754017800a 0x17ec2bd81510ab2 0xd8c25183710bee) (w 0x144d789990722 0x1fa452587f30e56 0x39a00dc7f114e2 0x188c312856d077e)))) (q (q (q (w 0x24b40e040378c92 0x26541b18371006e 0x1fc4538801b0d96 0x198c06f833d06ca) (w 0x6b406a82c900a6 0xac00288ab0cb6 0x1d400981bd002e 0x14a00bc01709de)) (q (w 0x249c00dc07f020a 0xde01f833d000a 0x248c01f801b0679 0x2cba00dc0370d96) (w 0x1445584bf13e6 0xcf433180e10056 0x12fc4f98b12806f 0x17c01580051156))) (q (q (w 0xfc19e80370d96 0x6200dc01b0026 0x14a01bc22902c6 0x6b419e806f145a) (w 0x1445580130036 0x6b419e80e30056 0xac00d806f00a6 0x6e00980051156)) (q (w 0x23423584511589 0x3fc161889b007f 0xcfc00281a90c4e 0x3fc44d40518056) (w 0xac028852f00ab 0xfc44b4051800a 0x6a431380ff0586 0xcf41648053067e))))) (q (q (q (q (w 0xac00288ab035a 0xfc29781c0807f 0x8a432b80510d96 0x6b419e82c900a6) (w 0x6c00b833f006e 0xac00288ab0026 0x5e25d85508027 0x25400b852b0015)) (q (w 0xac02180010017 0x5e00288ab0026 0x6e06a80fd124d 0x7402986cb1136) (w 0x64400983b3000a 0xfe0158017033e 0x7402986cb00a9 0x67c0c883b3000a))) (q (q (w 0x3a419e801700a3 0x10d202ac02b0026 0x25c4417805f80c2 0x14c36585a31676) (w 0x4c1d98005003a 0x6840cf819902de 0x154015803f002e 0x10c00d89dc802f)) (q (w 0x7400080530d96 0x4c1d9802b0a82 0x6e002801700de 0x21dc41780cb00bd) (w 0x25c40b781990342 0x14c36585a30086 0x4c1d9801d0002 0x6c002801700de)))) (q (q (q (w 0x600288ab0056 0x407480510679 0xac005802b0026 0x1445580130002) (w 0x1601489748003 0x2e29d834f082d 0x233a009c6590061 0x10640b5862502fe)) (q (w 0x223a00bc6590a4e 0x4a00dc98f129e 0x2ca009c3450a76 0x5d442b40298a0a) (w 0x106c00c402b9136 0x3433f842d0122 0xfe04880a48063 0x16342c783ab0145))) (q (q (w 0x144254051899a 0x14e006819a800b 0x1c4342812f0175 0x214057801902ba) (w 0xa2414a405588a2 0x22c025849a80bf 0x34230865914b6 0x5fc0b5404b8952)) (q (w 0x18e094897280c3 0x22a007c00f108d 0x1961ac867f0836 0x1944b94069801a) (w 0x3a40774065801a 0x19242624071830a 0x1c42ad407581ca 0x1c632980070956)))))) (q (q (q (q (q (w 0xbe405885250079 0x14040d6896e807b 0x1c9c044823680f7 0x7543a18749138e) (w 0x1d4c1378b6280ff 0x1c2042c08906ba 0xa9a04ac0b106de 0x75403f8341010a)) (q (w 0x19c18f80fb0512 0x267443989230126 0x34024801d132a 0xb2c00386c9003b) (w 0x18ec33685930093 0x15fc49140858ca6 0xb2c04286c90127 0x21606884f90c72))) (q (q (w 0x7600382cb0039 0x6412e853902d5 0x1a8c1a085cf06ba 0xc7c00f80fb030e) (w 0x2dc024401f801a 0x24a024c007096a 0x21402486c90596 0xb9431c84f901a2)) (q (w 0x1265378057012a 0x81c08c809d14f9 0x1c1c00c808103ee 0x1a0434185cf0ba2) (w 0x22435086a30eaa 0x2704510888f05f6 0x2554033807f01fa 0xb2c48d81d50ac2)))) (q (q (q (w 0x56c49b89870c76 0x212c003898512ca 0x2540248057001a 0x502040c3ff0093) (w 0x126024808107ce 0x2064d784f712d9 0xba042ca45108d 0x18ec4d88bbd00e2)) (q (w 0xc2c07e8b3c805f 0x226006831f1062 0x226044817d0265 0x24a404481d51335) (w 0x3ec16582170442 0x1584034806312c2 0x194068800d000e 0xbe02b802f012a))) (q (q (w 0x21645de8071001d 0x27a007c63b005e 0xbe17c80b10a62 0xbe41c1808b0801) (w 0x60c4b940638162 0xd140c3802680cb 0x2061918080804f 0x3f45a780271135)) (q (w 0x194012808109ee 0x1c03182cb0046 0x21401788588047 0x3e024800f0046) (w 0x1292011c4ab01b9 0x14ec1a2862500c2 0x3f444787b1071a 0x194c165891b0ac2))))) (q (q (q (q (w 0x1404438884b000e 0x1a40a0802312ca 0x3e024800f1322 0xcc4da4023879e) (w 0x340078023004b 0x8c35289b4804f 0x9c4b784f910ea 0x303a011c00f131a)) (q (w 0x8c05040278cba 0xd4492400f801e 0x3c57e80238012 0x8c566402f935a) (w 0xbe01789b48067 0x21d2024c3750789 0x3c01189b300f6 0x10c1a2801680c3))) (q (q (w 0x101c23a4017812e 0x134028805508ae 0x7c41a280c70636 0x15740678213008e) (w 0x6640218527002e 0x196406a892510aa 0x312c2a884a7001a 0x149c030804d8332)) (q (w 0x63a028c00f005e 0x115a02ac7270efa 0x2cfc30a862314c2 0xa74492833f0352) (w 0x149c06f8091002e 0x2c07040178086 0xa7409880e08017 0x18e2938c4b105a)))) (q (q (q (w 0x1c143ec853f00a9 0x9e40b981190d26 0x1574005889900c6 0x16944b780d1002e) (w 0x10e44ae84a700ce 0x66462580430aa2 0xbc32c852700c2 0x26cc42a89ad00a2)) (q (w 0x15c005c00f0046 0xbe53c8218802f 0x188c2b781b50b85 0x2b8c34e840705f6) (w 0x1a3403385cf0aae 0x6401a8009122a 0x12c431d802f0a4a 0xecc56e4043822a))) (q (q (w 0x2cec43281710086 0x194c4f6883f00e2 0x18ec01785291106 0xd601a80090962) (w 0x6401a819903bd 0x18ec08a802f0a4a 0x2c3c4b940198962 0x21cc3608878805f)) (q (w 0x1c41ab802f0a02 0x2c00b80190696 0x1b0444e402f801e 0x3f44914035912e) (w 0x3f449440438d82 0xb2c58e80350086 0xd2c01785190a52 0x2c1ab84b10032))))))) (q (q (q (q (q (q (w 0x92005c00f002e 0x26b44d9896f0d92 0x2a44d9400f801a 0x263400784f910ea) (w 0x21d42308074801f 0x3c27b84fb12de 0x2c0898491131a 0x26cc0558af8801f)) (q (w 0x964d68017805a 0x2c16d800b001e 0x26d44a780968017 0x215407889ad0d92) (w 0x26b44c68073131a 0x117c22e83ea801f 0xbe32c89f8805b 0x1c243de80290a91))) (q (q (w 0x257403384430232 0x253c44c81750016 0x10fc1514029801a 0x1e6c1fb87030a92) (w 0x141427381810182 0x9d405982fb0006 0x26b44a289a10016 0x3244a7889902ea)) (q (w 0x344b78639131a 0x26cc06480290096 0x26341ed89ad0d9e 0xc35288748007) (w 0x26b41ed86cf1366 0xe007898d10aa 0x26cc36081ad1369 0x3e4d680030046)))) (q (q (q (w 0x33c07e893d008d 0x11b420a8a5d132e 0x182c3e48a410202 0x2f40a581810e96) (w 0x32431b89a10512 0x26b436089b5060e 0x196429380d5124a 0x3c4b786c1136a)) (q (w 0x26cc42a800b10ea 0x25744d680030046 0xdd405a8048801f 0x26d4293804c8053) (w 0x8c4d9800f0d82 0x382007c9ad0006 0x1b044da8527014e 0xc01189b3001e))) (q (q (w 0x160c01f400f935a 0x26cc36089b50a4e 0x3c25789ad0046 0x3454d40038006) (w 0x36006824e801f 0x11841af81b30a89 0x1b3c01889b28047 0x9427f89ad131a)) (q (w 0x13fc03980530006 0xc00b89ad131a 0x5e02b8003935a 0x318a00fc63b003d) (w 0x2d742a4845f072a 0x27f43be87bd08f2 0xdcc38187050e12 0xa403382bf0232))))) (q (q (q (q (w 0x5e400e8896804b 0x18e405b801d82ea 0x182c5b64029800e 0x27f4525847908da) (w 0xed438187010876 0x19c15f8119004a 0x9401483fa804b 0x25044ce895b02c2)) (q (w 0x18e43648853132a 0x1c05b84ab05ca 0xd656a84768053 0x1df423c802d16b9) (w 0xd4381870513fa 0x754069402d80ce 0x2d7201ac6eb0eae 0xd43c0879b029a))) (q (q (w 0x24dc165891b0202 0x3440038985130e 0x1e64549403f8c72 0x11b41da81d70b02) (w 0x1b2021c43d08ee 0x17ec021879b006a 0x261c49b80b7007e 0x18e44aa884b01a2)) (q (w 0x262c2ed84ab12ca 0x1c2588029130a 0x21e400f818a8053 0x4640ba8179113a) (w 0x19c2218639005a 0x26c44b0897301a2 0x21644cd89911352 0x2c00b80b70052)))) (q (q (q (w 0xc25884ab000e 0x12ac191896c803f 0x265436789988053 0x1b3c4d2802c807f) (w 0xed452740438886 0x10c4ce8923005a 0x27f452584790c16 0x46415f87030e02)) (q (w 0x103c2f9404380ce 0x14ec1a281f30d72 0x11c367802a808f 0x1c01f804302de) (w 0xb2c014863901a2 0xac02388968057 0xfc021816f02ea 0x1c014863901a2))) (q (q (w 0x1c05b8a890596 0xb2c59a402980d2 0x1b3c4af402b929e 0x21144ad802b007f) (w 0x159441340298052 0x6c023818d018a 0x246c14480fd111e 0x6e03380070596)) (q (w 0x5c014884b12aa 0xc00584b1003e 0x194c02d8a8c802f 0x11b200fc0170006) (w 0x17744fe89730c72 0xe5c3bd85bd0bb6 0x40424e838b1546 0xc7c027402983aa)))))) (q (q (q (q (q (w 0x227443c85330a72 0xa408c80fd02f2 0x266c4d48929005a 0x18e406886c90596) (w 0x1c05b80950622 0xa6034844300ce 0x1a3c07e8023112d 0x92011c63b0ca6)) (q (w 0x25040038995003a 0x760688639133a 0x25b400e80691361 0xa400380b70046) (w 0xb2c0098086803b 0x740c540238d9e 0x24a011c01d0046 0x1b0c4d882cb0026))) (q (q (w 0x4e00e8023135e 0xc442c401d94de 0x9940098007003a 0x2c00f801310a6) (w 0xaec009c0170006 0x740158960803b 0xfc00988450006 0x172009c01312b6)) (q (w 0x194c336831706be 0x76079863f08c2 0x5c00e803d0005 0x72a00ec0030026) (w 0xd40ea879b0f9e 0x56c03680238c72 0x262c4c889650bb6 0x2dc49b8987130a)))) (q (q (q (w 0x640014025800e 0x4c00f801d004a 0x227200cc0030016 0x1b0449480fd002a) (w 0x1f400840158596 0x1fc2f1805f0186 0x34431b82890046 0x26744d8896d0d1e)) (q (w 0x50400a89951282 0x5c00580250032 0x1c00f80b70026 0xea005c01d0006) (w 0x212c165883f008a 0x5c005885910a6 0xf92005c0030026 0x25841658915008a))) (q (q (w 0x4c00b800b12aa 0x6c425400b8006 0xc009801f0016 0x4c005833912aa) (w 0xa005c003002e 0xc2b0800b05b6 0xc09d897e8007 0x2c019898c8017)) (q (w 0x13644bf400b936a 0x1ac4f940118006 0xdc001897f0892 0x265c42a8011067e) (w 0x25fc03c898d0016 0x1122009c9ad0006 0x263400984d313e6 0xc4d6897f00f2))))) (q (q (q (q (w 0x2152009c00b10aa 0xc05640118022 0x11ac44c4015935a 0x2f8c001897f01fe) (w 0xcfc2b988550d72 0x440058013002a 0x14bc02088988023 0xc42a80150022)) (q (w 0x9fc4bf40118016 0x3644bf40138006 0x4e404640158006 0x544c684490262) (w 0x25fc0088013124a 0x4600588550006 0x12fc009c9f307b9 0xc4bf89250022))) (q (q (w 0x5e0058015131a 0x82009c11b0025 0x7445c5800d086e 0x14bc1a2846b03e6) (w 0x654005801307ba 0x2494144854710ea 0x25fc00b896f028a 0x4400a898d0006)) (q (w 0x2c16480108017 0x2c001808e8017 0x460018038801b 0x2c16d810504c9) (w 0x44339800d0022 0x3406d800b001a 0x34165800a801b 0x140818974801b)))) (q (q (q (w 0x16006800b0006 0x3600580030339 0x1504001808f0281 0xa42008c00b000a) (w 0x64c235852f068a 0x2a009c6c10dbe 0x2e2a00ac97d0a6a 0x24a449c846b17c6)) (q (w 0x41407f80770d82 0x4400580070006 0x2c165800d000a 0xb6c009883e801b) (w 0x340d182cb000e 0x14008800b0006 0x1b6c0018015000b 0x2e2a001c00b000a))) (q (q (w 0x40014005868a 0x2152003c06f0007 0x26b2003c0070002 0xc289400b8002) (w 0x26cc18c89e0801b 0xc05f86cf07b6 0xc28980010016 0x4e00184ee8023)) (q (w 0x2632001c00300b1 0x3400540158002 0x4006898c8017 0x5044d940178022) (w 0x5c00880010012 0x3a004c00b0d82 0x98435c86b70bda 0x404b80068017))))))))) (q (q (w 0xc4e4846a801f 0x1894023800b004e 0xbc00283450322 0x26d432c8527001e) (w 0x4400480150002 0xc00080828007 0x2492001c00d000e 0x4c0018001001a)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h11 h44 h59 h64 h92 h96 h110 h114 h120
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611504 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3876,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1017 92),(R u37 Z1912 37),(R u57 Z2917 57)⟩,⟨⟨Z284,Z3964,Z284,Z284⟩,(R u96 Z1219 96),Z2145,(R u121 Z3137 121)⟩,⟨⟨(R u11 Z520 11),Z4040,(R u11 Z520 11),(R u11 Z520 11)⟩,Z1510,Z2348,Z3432⟩,⟨⟨(R Z801 u32 32),Z4131,(R Z801 u32 32),(R Z801 u32 32)⟩,Z1753,(R Z2619 u59 59),Z3660⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨⟨(R Z350 u69 69),Z3982,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1309 u28 28),(R Z2220 u75 75),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,Z1543,Z2411,Z3506⟩,⟨⟨(R u96 Z823 96),Z4156,(R u96 Z823 96),(R u96 Z823 96)⟩,Z1799,Z2664,Z3722⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3926,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1109 85),Z2023,(R u121 Z2976 121)⟩,⟨⟨Z459,Z4003,Z459,Z459⟩,(R u92 Z1372 92),Z2263,(R u64 Z3266 64)⟩,⟨⟨Z683,(R Z4095 u120 120),Z683,Z683⟩,(R u96 Z1587 96),Z2435,Z3560⟩,⟨(R u114 Z925 114),(R Z1842 u44 44),(R u37 (R u21 Z2720 21) 37),Z3769⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,(R u85 Z1166 85),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨⟨Z495,Z4021,Z495,Z495⟩,(R u21 Z1449 21),(R u37 Z2290 37),Z3325⟩,⟨⟨(R u11 Z731 11),Z4113,(R u11 Z731 11),(R u11 Z731 11)⟩,(R u37 (R u1 Z1666 1) 37),(R u114 Z2580 114),Z3602⟩,⟨Z969,(R u37 Z1879 37),Z2823,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨Z293,Z3969,Z293,Z293⟩,(R u57 Z1239 57),(R Z2166 u110 110),Z3155⟩,⟨⟨(R u11 Z528 11),(R Z4046 u120 120),(R u11 Z528 11),(R u11 Z528 11)⟩,(R Z1524 u32 32),Z2385,Z3439⟩,⟨⟨(R u96 Z809 96),Z4136,(R u96 Z809 96),(R u96 Z809 96)⟩,Z1760,Z2639,Z3666⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3913,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1078 21),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨⟨Z375,Z3986,Z375,Z375⟩,(R Z1314 u28 28),Z2251,(R u64 Z3214 64)⟩,⟨⟨Z645,Z4064,Z645,Z645⟩,Z1553,Z2415,Z3514⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4160,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1809,(R u114 Z2675 114),Z3746⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1128,Z2035,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z471,Z4008,Z471,Z471⟩,(R u96 (R u92 Z1426 92) 96),Z2267,(R u64 Z3272 64)⟩,⟨⟨Z694,Z4099,Z694,Z694⟩,Z1595,(R Z2457 u44 44),Z3568⟩,⟨(R u114 Z929 114),Z1846,(R u101 (R u85 Z2746 85) 101),Z3786⟩⟩,⟨⟨⟨Z162,Z3948,Z162,Z162⟩,(R u85 Z1170 85),(R u121 Z2106 121),(R u92 Z3094 92)⟩,⟨⟨Z501,Z4025,Z501,Z501⟩,(R u21 Z1462 21),(R u101 Z2320 101),Z3337⟩,⟨⟨Z774,Z4118,Z774,Z774⟩,(R u101 (R u65 Z1692 65) 101),(R u114 Z2589 114),Z3613⟩,⟨Z981,(R u101 Z1889 101),Z2832,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3896,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1053 21),(R u101 Z1941 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z326 u5 5),Z3974,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1256,Z2170,Z3168⟩,⟨⟨(R u11 Z538 11),Z4051,(R u11 Z538 11),(R u11 Z538 11)⟩,Z1533,Z2390,Z3469⟩,⟨⟨(R u96 Z813 96),Z4140,(R u96 Z813 96),(R u96 Z813 96)⟩,Z1773,Z2646,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3917,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1084 21),(R u101 Z1997 101),(R u57 Z2949 57)⟩,⟨⟨Z402,Z3993,Z402,Z402⟩,(R u92 Z1328 92),Z2255,Z3252⟩,⟨⟨Z660,Z4082,Z660,Z660⟩,(R Z1574 u32 32),Z2420,Z3521⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4164 u120 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1817,Z2682,Z3754⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),Z2052,(R u121 Z3027 121)⟩,⟨⟨Z475,Z4012,Z475,Z475⟩,(R u96 (R u92 Z1432 92) 96),Z2271,(R u64 Z3281 64)⟩,⟨⟨Z709,Z4103,Z709,Z709⟩,Z1599,(R (R Z2484 u110 110) u128 128),Z3574⟩,⟨Z943,Z1865,(R u114 Z2797 114),Z3817⟩⟩,⟨⟨⟨Z179,Z3952,Z179,Z179⟩,Z1188,Z2122,(R u57 Z3106 57)⟩,⟨⟨Z506,Z4031,Z506,Z506⟩,(R u85 Z1478 85),Z2335,Z3352⟩,⟨⟨Z778,Z4122,Z778,Z778⟩,Z1712,(R u114 Z2593 114),Z3639⟩,⟨Z990,(R u101 Z1895 101),Z2852,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3901,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),(R u37 Z1960 37),(R u121 Z2933 121)⟩,⟨⟨Z335,Z3978,Z335,Z335⟩,Z1282,Z2201,Z3183⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4055,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u96 Z1539 96),Z2400,Z3493⟩,⟨⟨(R u96 Z819 96),Z4152,(R u96 Z819 96),(R u96 Z819 96)⟩,Z1788,Z2654,Z3713⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3921,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1105 85),Z2011,(R u57 Z2956 57)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z3997,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u11 Z1355 11),Z2259,(R Z3261 u128 128)⟩,⟨⟨(R Z668 u69 69),Z4086,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1583 96),Z2426,Z3534⟩,⟨Z897,Z1825,(R Z2698 u120 120),Z3762⟩⟩,⟨⟨⟨Z151,Z3939,Z151,Z151⟩,Z1154,Z2064,(R u121 Z3037 121)⟩,⟨⟨Z480,Z4016,Z480,Z480⟩,(R u96 (R u92 Z1438 92) 96),(R u37 Z2278 37),Z3319⟩,⟨⟨(R Z721 u110 110),Z4108,(R Z721 u110 110),(R Z721 u110 110)⟩,(R u96 (R u92 Z1643 92) 96),Z2488,Z3589⟩,⟨Z954,Z1870,Z2806,Z3829⟩⟩,⟨⟨⟨Z192,Z3960,Z192,Z192⟩,Z1201,(R Z2140 u44 44),(R u57 Z3118 57)⟩,⟨⟨(R u11 Z515 11),Z4036,(R u11 Z515 11),(R u11 Z515 11)⟩,(R u85 Z1493 85),Z2342,Z3385⟩,⟨⟨Z790,Z4127,Z790,Z790⟩,(R Z1737 u50 50),Z2613,Z3652⟩,⟨(R Z1011 u28 28),(R u37 Z1906 37),(R u64 Z2868 64),Z3870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u92 Z1020 92),(R u37 Z1913 37),(R u57 Z2918 57)⟩,⟨⟨Z286,Z3965,Z286,Z286⟩,(R u96 Z1222 96),Z2158,(R u121 Z3138 121)⟩,⟨⟨(R u11 Z521 11),Z4041,(R u11 Z521 11),(R u11 Z521 11)⟩,Z1517,Z2353,Z3433⟩,⟨⟨(R Z802 u32 32),Z4132,(R Z802 u32 32),(R Z802 u32 32)⟩,(R u114 Z1755 114),Z2626,Z3661⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3907,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),(R u37 Z1973 37),(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),Z3983,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1310 u28 28),(R Z2221 u75 75),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z621,(R Z4061 u120 120),Z621,Z621⟩,Z1544,Z2412,Z3508⟩,⟨⟨Z830,Z4157,Z830,Z830⟩,Z1800,Z2665,Z3724⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3927,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),Z2028,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z463,Z4004,Z463,Z463⟩,(R Z1393 u75 75),Z2264,(R u64 Z3267 64)⟩,⟨⟨Z684,(R Z4096 u120 120),Z684,Z684⟩,(R u96 Z1588 96),(R u64 Z2438 64),Z3563⟩,⟨Z926,(R Z1843 u44 44),(R u101 (R u85 Z2736 85) 101),Z3773⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R u85 Z1167 85),(R u121 Z2096 121),Z3052⟩,⟨⟨Z496,Z4022,Z496,Z496⟩,(R u21 Z1452 21),(R u37 Z2296 37),Z3327⟩,⟨⟨(R Z771 u75 75),Z4114,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u37 (R u1 Z1672 1) 37),(R u114 Z2583 114),Z3603⟩,⟨Z971,(R u37 Z1882 37),Z2824,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1048 21),(R u101 Z1935 101),(R u57 Z2926 57)⟩,⟨⟨(R Z296 u69 69),Z3970,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),Z2167,Z3158⟩,⟨⟨(R u11 Z530 11),Z4047,(R u11 Z530 11),(R u11 Z530 11)⟩,(R u96 Z1527 96),Z2387,Z3446⟩,⟨⟨Z810,(R Z4137 u120 120),Z810,Z810⟩,Z1765,Z2641,Z3668⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3914 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1081 21),(R u101 Z1988 101),(R u121 Z2944 121)⟩,⟨⟨Z376,Z3990,Z376,Z376⟩,(R u92 Z1316 92),Z2252,Z3227⟩,⟨⟨Z647,Z4079,Z647,Z647⟩,Z1566,Z2416,Z3515⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4161,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1811,(R u114 Z2676 114),Z3747⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2042,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z472,(R Z4009 u120 120),Z472,Z472⟩,(R u96 (R u92 Z1427 92) 96),Z2268,(R u64 Z3275 64)⟩,⟨⟨Z695,Z4100,Z695,Z695⟩,Z1596,Z2468,Z3569⟩,⟨Z930,Z1849,Z2753,Z3789⟩⟩,⟨⟨⟨Z163,Z3949,Z163,Z163⟩,(R u85 Z1171 85),(R u121 Z2109 121),(R u92 Z3098 92)⟩,⟨⟨Z502,Z4027,Z502,Z502⟩,(R u21 Z1467 21),(R u101 Z2322 101),Z3339⟩,⟨⟨(R Z775 u75 75),Z4119,(R Z775 u75 75),(R Z775 u75 75)⟩,(R u101 (R u65 Z1698 65) 101),(R u114 Z2590 114),Z3620⟩,⟨Z982,(R u101 Z1890 101),Z2849,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3897,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1057 21),(R Z1957 u110 110),(R u121 Z2930 121)⟩,⟨⟨Z331,Z3975,Z331,Z331⟩,(R u121 Z1274 121),(R u11 Z2188 11),(R u64 Z3172 64)⟩,⟨⟨Z565,Z4052,Z565,Z565⟩,Z1536,Z2394,Z3470⟩,⟨⟨(R u96 Z815 96),Z4148,(R u96 Z815 96),(R u96 Z815 96)⟩,Z1774,Z2647,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1086 21),(R u101 Z1998 101),(R u57 Z2950 57)⟩,⟨⟨Z403,Z3994,Z403,Z403⟩,Z1331,Z2256,(R Z3258 u128 128)⟩,⟨⟨Z663,Z4083,Z663,Z663⟩,(R Z1577 u32 32),Z2421,Z3522⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4165,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1818,(R u114 Z2687 114),Z3756⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z3936 u120 120),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1141 21),Z2055,(R u121 Z3028 121)⟩,⟨⟨Z477,Z4013,Z477,Z477⟩,(R u96 (R u92 Z1433 92) 96),Z2273,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨Z718,Z4104,Z718,Z718⟩,(R u96 (R u92 Z1633 92) 96),(R (R Z2485 u110 110) u128 128),Z3577⟩,⟨Z944,Z1866,(R u114 Z2798 114),Z3823⟩⟩,⟨⟨⟨Z181,(R Z3957 u120 120),Z181,Z181⟩,Z1189,Z2135,(R u57 Z3111 57)⟩,⟨⟨Z508,Z4032,Z508,Z508⟩,(R u85 Z1481 85),Z2336,Z3372⟩,⟨⟨Z782,Z4123,Z782,Z782⟩,Z1723,Z2594,Z3641⟩,⟨Z992,(R u101 Z1898 101),(R Z2855 u120 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3902,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u37 Z1969 37),(R u121 Z2934 121)⟩,⟨⟨Z343,Z3979,Z343,Z343⟩,Z1288,Z2217,Z3193⟩,⟨⟨(R u92 Z607 92),Z4056,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u96 Z1540 96),Z2401,Z3495⟩,⟨⟨(R u96 Z820 96),Z4153,(R u96 Z820 96),(R u96 Z820 96)⟩,Z1796,Z2655,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3922,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1106 85),Z2016,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z437 65),Z3998,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u11 Z1358 11),Z2260,(R Z3262 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4089,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u96 Z1584 96),Z2427,Z3543⟩,⟨(R Z906 u50 50),Z1831,(R u37 (R u21 Z2710 21) 37),Z3763⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u121 Z3038 121)⟩,⟨⟨Z486,Z4017,Z486,Z486⟩,(R u96 (R u92 Z1439 92) 96),(R u37 Z2284 37),Z3321⟩,⟨⟨(R Z722 u110 110),(R Z4110 u120 120),(R Z722 u110 110),(R Z722 u110 110)⟩,(R u96 (R u92 Z1644 92) 96),(R Z2511 u50 50),Z3596⟩,⟨Z956,(R u37 Z1873 37),Z2811,Z3830⟩⟩,⟨⟨⟨Z193,Z3961,Z193,Z193⟩,(R Z1206 u32 32),(R Z2141 u44 44),(R u57 Z3124 57)⟩,⟨⟨(R u11 Z516 11),Z4037,(R u11 Z516 11),(R u11 Z516 11)⟩,Z1500,Z2345,Z3399⟩,⟨⟨Z792,Z4128,Z792,Z792⟩,Z1749,(R Z2615 u59 59),Z3653⟩,⟨(R Z1013 u28 28),(R u37 Z1907 37),(R u64 Z2879 64),Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3880,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1038,(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨⟨Z287,Z3967,Z287,Z287⟩,(R Z1231 u120 120),(R Z2164 u110 110),(R u121 Z3143 121)⟩,⟨⟨(R u11 Z522 11),Z4043,(R u11 Z522 11),(R u11 Z522 11)⟩,Z1518,Z2382,Z3436⟩,⟨⟨Z804,Z4134,Z804,Z804⟩,Z1756,Z2630,Z3663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3908,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,(R Z1311 u28 28),(R Z2222 u75 75),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4062,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1545,Z2413,Z3509⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4158,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1801,Z2666,Z3742⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3928,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1111 85),Z2029,(R u121 Z2978 121)⟩,⟨⟨Z466,Z4006,Z466,Z466⟩,(R u96 (R u92 Z1421 92) 96),Z2265,(R u64 Z3269 64)⟩,⟨⟨Z687,Z4097,Z687,Z687⟩,(R u96 Z1589 96),Z2439,Z3564⟩,⟨(R u114 Z927 114),(R Z1844 u44 44),(R u101 (R u85 Z2742 85) 101),Z3774⟩⟩,⟨⟨⟨Z160,Z3945,Z160,Z160⟩,(R u85 Z1168 85),(R u121 Z2100 121),(R (R (R Z3076 u28 28) u44 44) u59 59)⟩,⟨⟨Z498,Z4023,Z498,Z498⟩,(R u21 Z1456 21),(R u101 Z2313 101),Z3328⟩,⟨⟨(R Z772 u75 75),Z4115,(R Z772 u75 75),(R Z772 u75 75)⟩,(R u37 (R u1 Z1677 1) 37),(R u114 Z2586 114),Z3608⟩,⟨Z972,(R u37 Z1885 37),Z2829,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3892,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨(R Z297 u69 69),Z3971,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1245 57),(R Z2168 u110 110),(R u64 Z3161 64)⟩,⟨⟨(R u11 Z531 11),Z4048,(R u11 Z531 11),(R u11 Z531 11)⟩,(R u96 Z1529 96),Z2388,Z3456⟩,⟨⟨(R u96 Z811 96),Z4138,(R u96 Z811 96),(R u96 Z811 96)⟩,Z1770,Z2642,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1082 21),(R u101 Z1995 101),(R u121 Z2945 121)⟩,⟨⟨Z377,Z3991,Z377,Z377⟩,(R u92 Z1325 92),Z2253,Z3231⟩,⟨⟨Z648,Z4080,Z648,Z648⟩,Z1571,Z2417,Z3517⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4162 u120 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1813,(R u114 Z2677 114),Z3749⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3933,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),Z2046,(R u121 Z2982 121)⟩,⟨⟨Z473,(R Z4010 u120 120),Z473,Z473⟩,(R u92 Z1430 92),Z2269,(R u64 Z3276 64)⟩,⟨⟨Z696,Z4101,Z696,Z696⟩,Z1597,(R (R Z2482 u110 110) u128 128),Z3570⟩,⟨Z936,Z1851,(R Z2778 u50 50),Z3791⟩⟩,⟨⟨⟨Z172,Z3950,Z172,Z172⟩,Z1180,Z2112,(R Z3099 u128 128)⟩,⟨⟨Z503,Z4028,Z503,Z503⟩,Z1470,(R Z2325 u110 110),Z3341⟩,⟨⟨(R Z776 u75 75),(R Z4120 u120 120),(R Z776 u75 75),(R Z776 u75 75)⟩,(R u101 (R u65 Z1703 65) 101),(R u114 Z2591 114),Z3632⟩,⟨Z983,(R u101 Z1891 101),Z2850,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3899,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u121 Z2931 121)⟩,⟨⟨Z332,Z3976,Z332,Z332⟩,(R u121 Z1277 121),(R (R Z2191 u44 44) u59 59),(R u64 Z3173 64)⟩,⟨⟨(R u11 Z566 11),Z4053,(R u11 Z566 11),(R u11 Z566 11)⟩,(R u96 Z1537 96),Z2395,Z3471⟩,⟨⟨Z816,(R Z4150 u120 120),Z816,Z816⟩,Z1775,Z2652,Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3919,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1102,(R u101 Z1999 101),(R u57 Z2952 57)⟩,⟨⟨Z404,Z3995,Z404,Z404⟩,Z1339,Z2257,(R Z3259 u128 128)⟩,⟨⟨(R Z665 u69 69),Z4084,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u96 Z1580 96),Z2424,Z3524⟩,⟨⟨Z883,Z4166,Z883,Z883⟩,Z1819,(R u114 Z2688 114),Z3757⟩⟩,⟨⟨⟨Z141,Z3937,Z141,Z141⟩,(R u21 Z1142 21),(R Z2058 u120 120),(R u121 Z3029 121)⟩,⟨⟨Z478,Z4014,Z478,Z478⟩,(R u92 Z1435 92),Z2275,Z3317⟩,⟨⟨(R Z719 u110 110),Z4105,(R Z719 u110 110),(R Z719 u110 110)⟩,(R u96 Z1635 96),(R Z2486 u128 128),Z3578⟩,⟨Z945,Z1868,Z2799,Z3825⟩⟩,⟨⟨⟨Z182,Z3958,Z182,Z182⟩,Z1194,(R Z2138 u44 44),(R u57 Z3112 57)⟩,⟨⟨Z509,Z4033,Z509,Z509⟩,(R u85 Z1484 85),Z2340,Z3375⟩,⟨⟨Z784,Z4124,Z784,Z784⟩,Z1727,Z2606,Z3649⟩,⟨Z995,(R u101 (R Z1904 u69 69) 101),(R Z2856 u120 120),Z3866⟩⟩⟩,⟨⟨⟨⟨Z35,Z3904,Z35,Z35⟩,(R u85 Z1064 85),(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨⟨Z346,Z3980,Z346,Z346⟩,Z1296,(R Z2218 u75 75),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u92 Z611 92),Z4058,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u96 Z1541 96),Z2406,Z3500⟩,⟨⟨Z821,(R Z4154 u120 120),Z821,Z821⟩,Z1797,Z2656,Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1107 85),Z2017,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R u65 Z449 65),Z3999,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1363 u28 28) u59 59),Z2261,Z3263⟩,⟨⟨(R Z670 u69 69),Z4090,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u96 Z1585 96),Z2428,Z3546⟩,⟨(R Z908 u50 50),(R Z1839 u44 44),(R u37 (R u21 Z2716 21) 37),Z3764⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,(R u85 Z1158 85),(R u57 Z2070 57),(R u121 Z3039 121)⟩,⟨⟨Z489,Z4018,Z489,Z489⟩,(R u92 Z1440 92),(R u37 Z2285 37),Z3322⟩,⟨⟨(R Z723 u110 110),Z4111,(R Z723 u110 110),(R Z723 u110 110)⟩,(R (R u96 Z1656 96) u128 128),(R u121 (R u114 Z2516 114) 121),Z3598⟩,⟨Z957,(R u37 Z1875 37),Z2812,Z3832⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3962,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1213 96),Z2142,Z3129⟩,⟨⟨(R u11 Z518 11),Z4038,(R u11 Z518 11),(R u11 Z518 11)⟩,Z1506,Z2346,Z3412⟩,⟨⟨Z795,(R Z4129 u120 120),Z795,Z795⟩,(R u114 Z1750 114),(R Z2616 u59 59),Z3656⟩,⟨(R Z1014 u28 28),(R u37 Z1910 37),Z2882,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3881,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨Z289,Z3968,Z289,Z289⟩,Z1235,(R Z2165 u110 110),(R u121 Z3144 121)⟩,⟨⟨(R u11 Z525 11),Z4044,(R u11 Z525 11),(R u11 Z525 11)⟩,Z1519,Z2383,Z3437⟩,⟨⟨(R u96 Z806 96),Z4135,(R u96 Z806 96),(R u96 Z806 96)⟩,(R u114 Z1758 114),Z2636,Z3665⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1077 21),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨⟨Z360,Z3985,Z360,Z360⟩,(R Z1312 u28 28),Z2250,Z3211⟩,⟨⟨(R Z644 u5 5),Z4063,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1546,Z2414,Z3512⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4159,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1808,Z2667,Z3745⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3929,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u85 Z1112 85),Z2030,(R u121 Z2979 121)⟩,⟨⟨Z469,Z4007,Z469,Z469⟩,(R u96 (R u92 Z1425 92) 96),Z2266,(R u64 Z3270 64)⟩,⟨⟨Z692,Z4098,Z692,Z692⟩,Z1592,(R u64 Z2451 64),Z3566⟩,⟨(R u114 Z928 114),Z1845,(R u101 (R u85 Z2745 85) 101),Z3784⟩⟩,⟨⟨⟨Z161,Z3947,Z161,Z161⟩,(R u85 Z1169 85),(R u121 Z2102 121),(R u92 Z3087 92)⟩,⟨⟨Z500,Z4024,Z500,Z500⟩,(R u21 Z1461 21),(R u101 Z2317 101),Z3331⟩,⟨⟨(R Z773 u75 75),Z4117,(R Z773 u75 75),(R Z773 u75 75)⟩,(R u37 (R u1 Z1678 1) 37),(R u114 Z2588 114),Z3610⟩,⟨Z980,(R u37 (R Z1888 u5 5) 37),Z2830,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3895,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨(R Z298 u69 69),Z3972,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1248 57),(R Z2169 u110 110),(R u64 Z3162 64)⟩,⟨⟨(R u11 Z532 11),Z4049,(R u11 Z532 11),(R u11 Z532 11)⟩,(R u96 Z1530 96),Z2389,Z3458⟩,⟨⟨Z812,Z4139,Z812,Z812⟩,Z1771,Z2644,Z3690⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3916,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1083 21),(R u101 Z1996 101),(R u57 Z2947 57)⟩,⟨⟨Z400,Z3992,Z400,Z400⟩,(R u92 Z1326 92),Z2254,(R Z3237 u59 59)⟩,⟨⟨Z651,Z4081,Z651,Z651⟩,Z1572,Z2418,Z3519⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4163 u120 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1814,Z2681,Z3752⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3934,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),Z2048,(R u121 Z3026 121)⟩,⟨⟨Z474,Z4011,Z474,Z474⟩,(R u96 (R u92 Z1431 92) 96),Z2270,(R u64 Z3278 64)⟩,⟨⟨Z697,Z4102,Z697,Z697⟩,Z1598,(R Z2483 u110 110),Z3572⟩,⟨Z941,Z1861,(R u114 Z2796 114),Z3792⟩⟩,⟨⟨⟨Z176,Z3951,Z176,Z176⟩,Z1182,Z2117,Z3105⟩,⟨⟨Z504,(R Z4030 u120 120),Z504,Z504⟩,(R u85 Z1475 85),Z2330,Z3351⟩,⟨⟨Z777,Z4121,Z777,Z777⟩,(R u101 (R u65 Z1704 65) 101),(R u114 Z2592 114),Z3637⟩,⟨Z989,(R u101 Z1894 101),Z2851,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3900,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z2932 121)⟩,⟨⟨Z334,(R Z3977 u120 120),Z334,Z334⟩,(R u121 Z1280 121),Z2198,(R u64 Z3174 64)⟩,⟨⟨(R u11 Z567 11),Z4054,(R u11 Z567 11),(R u11 Z567 11)⟩,(R u96 Z1538 96),Z2399,Z3488⟩,⟨⟨(R u96 Z817 96),Z4151,(R u96 Z817 96),(R u96 Z817 96)⟩,Z1782,Z2653,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1103 85),(R u101 Z2000 101),(R u57 Z2953 57)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3996,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,Z1341,Z2258,(R Z3260 u128 128)⟩,⟨⟨(R Z666 u69 69),Z4085,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u96 Z1582 96),Z2425,Z3525⟩,⟨⟨Z894,Z4167,Z894,Z894⟩,Z1822,(R u114 Z2689 114),Z3759⟩⟩,⟨⟨⟨Z149,Z3938,Z149,Z149⟩,(R u21 Z1144 21),(R Z2060 u120 120),(R u121 Z3036 121)⟩,⟨⟨Z479,Z4015,Z479,Z479⟩,(R u96 (R u92 Z1437 92) 96),Z2276,Z3318⟩,⟨⟨(R Z720 u110 110),Z4107,(R Z720 u110 110),(R Z720 u110 110)⟩,(R u96 (R u92 Z1638 92) 96),(R (R Z2487 u110 110) u128 128),Z3579⟩,⟨Z946,Z1869,(R Z2803 u120 120),Z3826⟩⟩,⟨⟨⟨Z187,Z3959,Z187,Z187⟩,Z1195,(R Z2139 u44 44),(R u57 Z3117 57)⟩,⟨⟨Z511,Z4034,Z511,Z511⟩,(R u85 Z1490 85),Z2341,Z3384⟩,⟨⟨Z788,Z4126,Z788,Z788⟩,(R Z1735 u50 50),Z2610,Z3651⟩,⟨Z1001,Z1905,(R u64 Z2867 64),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3905,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1065 85),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨⟨(R Z349 u69 69),Z3981,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1305,(R Z2219 u75 75),(R Z3206 u128 128)⟩,⟨⟨(R Z613 u75 75),Z4059,(R Z613 u75 75),(R Z613 u75 75)⟩,(R u96 Z1542 96),Z2409,Z3501⟩,⟨⟨(R u96 Z822 96),(R Z4155 u120 120),(R u96 Z822 96),(R u96 Z822 96)⟩,Z1798,Z2657,Z3721⟩⟩,⟨⟨⟨Z87,Z3924,Z87,Z87⟩,(R u85 Z1108 85),Z2019,(R u121 Z2975 121)⟩,⟨⟨(R u65 Z450 65),Z4000,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 Z1369 92),Z2262,(R u64 Z3265 64)⟩,⟨⟨Z671,Z4092,Z671,Z671⟩,(R u96 Z1586 96),Z2430,Z3559⟩,⟨(R u114 Z922 114),Z1841,(R u37 (R u21 Z2719 21) 37),Z3765⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,(R u85 Z1159 85),(R u57 Z2074 57),(R u121 Z3040 121)⟩,⟨⟨Z492,Z4020,Z492,Z492⟩,(R u92 Z1444 92),(R u37 Z2287 37),Z3323⟩,⟨⟨Z724,Z4112,Z724,Z724⟩,Z1659,(R u114 Z2579 114),Z3601⟩,⟨Z962,(R u37 Z1876 37),Z2813,Z3833⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3963,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u96 Z1216 96),(R Z2143 u44 44),(R u121 Z3132 121)⟩,⟨⟨(R u11 Z519 11),Z4039,(R u11 Z519 11),(R u11 Z519 11)⟩,Z1507,Z2347,Z3427⟩,⟨⟨(R Z800 u32 32),Z4130,(R Z800 u32 32),(R Z800 u32 32)⟩,(R u114 Z1752 114),(R Z2618 u59 59),Z3658⟩,⟨(R Z1015 u28 28),(R u37 Z1911 37),(R u57 Z2916 57),Z3875⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

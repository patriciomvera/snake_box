import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2612793 : Store4 := (node (node (node (node (node (lf 155655) (lf 3691405331) (lf 6241820701) (lf 3506553)) (node (lf 46731190542357) (lf 16979959965) (lf 16040714415) (lf 589864)) (node (lf 720660063086346376) (lf 117661100425350) (lf 1148555360443547838) (lf 138552693194836)) (node (lf 56628003282983) (lf 102762974726248130400632852) (lf 3309875) (lf 56628003282983))) (node (node (lf 1543577607) (lf 93696104730989123407855654) (lf 6376054863) (lf 98966247473176)) (node (lf 117110136316053) (lf 106115691372703) (lf 811059) (lf 12080472116)) (node (lf 10478164982626875817996) (lf 1794255) (lf 3260675) (lf 17047576702)) (node (lf 483373) (lf 103367511432038939215052822) (lf 3342661) (lf 483373))) (node (node (lf 40133852209159) (lf 35737953558553) (lf 778273) (lf 116558702215196)) (node (lf 47830836371463) (lf 106115691323553) (lf 8389566549) (lf 139650191573046)) (node (lf 2214846493) (lf 6376005711) (lf 3375385) (lf 2214846493)) (node (lf 3288719375) (lf 5973401673) (lf 3408215) (lf 3288719375))) (node (node (lf 927837191354310790) (lf 11585104751532957909018) (lf 1941739) (lf 10604183582)) (node (lf 118209782145171) (lf 14295867589) (lf 13872496543863466033208) (lf 1925187)) (node (lf 106113677893785) (lf 14027432081) (lf 3326245) (lf 106113677893785)) (node (lf 35737416622121) (lf 14564376728) (lf 3359079) (lf 35737416622121)))) (node (node (node (lf 1204359) (lf 12550856883) (lf 68725718556701) (lf 3309947)) (node (lf 29139004465157) (lf 35738356211743) (lf 1941681) (lf 876584)) (node (lf 972865490711117960) (lf 12101460469257547055112) (lf 8523849849) (lf 138552827412566)) (node (lf 56628540203047) (lf 121510599237829) (lf 3522869) (lf 56628540203047))) (node (node (lf 4764917767) (lf 93696104730988573316399126) (lf 140202699612375) (lf 10201382936)) (node (lf 7822230220957683957892) (lf 140200686117023) (lf 2023651) (lf 139650057355316)) (node (lf 34636696870935) (lf 1053962173398220994) (lf 3482023) (lf 34636696870935)) (node (lf 1433773) (lf 119311441649815) (lf 3424585) (lf 1433773))) (node (node (lf 40134926082057) (lf 35737953542185) (lf 1859683) (lf 10469965852)) (node (lf 84023517438318590189256710) (lf 565315) (lf 8121147495) (lf 116561118134336)) (node (lf 2214846481) (lf 14966989007) (lf 3522841) (lf 2214846481)) (node (lf 4228243471) (lf 48934106505241) (lf 3359067) (lf 4228243471))) (node (node (lf 7674638247921714299016) (lf 12953542813) (lf 1639370194860736556) (lf 12214255651)) (node (lf 118209782145159) (lf 1630279) (lf 17114833147) (lf 16913031292)) (node (lf 417827) (lf 6107603027) (lf 3375401) (lf 417827)) (node (lf 35737416572945) (lf 6376087635) (lf 3539303) (lf 35737416572945)))) (node (node (node (lf 4630585349) (lf 11363446580124630417428) (lf 139103053717709) (lf 3383707)) (node (lf 99516071190675) (lf 34638307647519) (lf 958547) (lf 17046683688)) (node (lf 87421711769747) (lf 876621) (lf 1024121) (lf 983142)) (node (lf 11678310534) (lf 990909030104334484) (lf 3506487) (lf 11678310534))) (node (node (lf 13355786375) (lf 1107986125593821334) (lf 122609976598687) (lf 139648178307096)) (node (lf 30238650343447) (lf 140200551833775) (lf 2056403) (lf 12214403126)) (node (lf 86441664369572614550765582) (lf 5167947789) (lf 3178761) (lf 86441664369572614550765582)) (node (lf 128655344124076) (lf 9076770979996205891734) (lf 3244363) (lf 128655344124076))) (node (node (lf 24740957921293) (lf 66524279119913) (lf 13208400242012121219142) (lf 98966650126366)) (node (lf 87421443301511) (lf 1614019) (lf 8523800663) (lf 15772155968)) (node (lf 4362346525) (lf 13893165199) (lf 3522845) (lf 4362346525)) (node (lf 16040468655) (lf 5973385241) (lf 3440993) (lf 16040468655))) (node (node (lf 7748434236364146507923) (lf 12953493677) (lf 16980484301) (lf 983075)) (node (lf 84628054144109948558278664) (lf 56630687899719) (lf 2072701) (lf 14362001480)) (node (lf 29139809902597) (lf 14430150867) (lf 3522857) (lf 29139809902597)) (node (lf 106114751766673) (lf 14967070875) (lf 3285391) (lf 106114751766673)))) (node (node (node (lf 11074084997) (lf 11363716797751741415444) (lf 1135028616763637916) (lf 138548129792016)) (node (lf 99516339658901) (lf 106115691405495) (lf 974899) (lf 13087703092)) (node (lf 981886983952629915) (lf 1679555) (lf 3187075) (lf 1925240)) (node (lf 10920724715757726105608) (lf 103367511432038939215151174) (lf 3350935) (lf 10920724715757726105608))) (node (node (lf 13355901063) (lf 31339772813353) (lf 1144036915530023070) (lf 100066027552796)) (node (lf 47832447000599) (lf 4362477601) (lf 1728691) (lf 12214689846)) (node (lf 8191210140077751713934) (lf 14832738501) (lf 3522833) (lf 8191210140077751713934)) (node (lf 1941677) (lf 5973401685) (lf 3391829) (lf 1941677))) (node (node (lf 9961593105863934074886) (lf 66524279021593) (lf 893035) (lf 117658348077086)) (node (lf 118207768879239) (lf 46734412161093) (lf 7986667575) (lf 1597512)) (node (lf 88521357631641) (lf 5436448841) (lf 3178789) (lf 88521357631641)) (node (lf 16040583343) (lf 8120901657) (lf 3195235) (lf 16040583343))) (node (node (lf 46730922074131) (lf 16980123821) (lf 1957999) (lf 12214255656)) (node (lf 84628054252200188107194376) (lf 56630687883271) (lf 2089087) (lf 17046683720)) (node (lf 12148056197) (lf 1744981) (lf 3309867) (lf 12148056197)) (node (lf 3691421747) (lf 8389369947) (lf 3252619) (lf 3691421747))))) (node (node (node (node (lf 9518817198302440767492) (lf 92484965266054652776169490) (lf 8389369933) (lf 3539321)) (node (lf 29138736029701) (lf 864793395117523100) (lf 140203773255855) (lf 14227767336)) (node (lf 972865490711134356) (lf 44535120453701) (lf 1148555359906676926) (lf 139652204838996)) (node (lf 30239321546759) (lf 102762974708232082422267924) (lf 3375413) (lf 30239321546759))) (node (node (lf 4764803079) (lf 93696104730989123407855638) (lf 8523604055) (lf 105563317338136)) (node (lf 99516339626117) (lf 140200686117047) (lf 679987) (lf 15772057652)) (node (lf 10478164982626875768844) (lf 1925327) (lf 3293443) (lf 16912449656)) (node (lf 483375) (lf 122610110881991) (lf 3211591) (lf 483375))) (node (node (lf 22541666164741) (lf 31339772715033) (lf 761889) (lf 117658213859356)) (node (lf 47832447049751) (lf 12953460897) (lf 8389566517) (lf 12885450816)) (node (lf 18144022437905) (lf 6375989319) (lf 3408153) (lf 18144022437905)) (node (lf 7449485359) (lf 8120901719) (lf 3473751) (lf 7449485359))) (node (node (lf 26940249612297) (lf 1564859) (lf 1958123) (lf 138549069316126)) (node (lf 100615985488007) (lf 117111747289221) (lf 2056315) (lf 983107)) (node (lf 106113677861009) (lf 114912791199888) (lf 3211559) (lf 106113677861009)) (node (lf 26941189333009) (lf 14564360344) (lf 3408231) (lf 26941189333009)))) (node (node (node (lf 1597575) (lf 12282388627) (lf 139103053766869) (lf 3342715)) (node (lf 46732801187861) (lf 34638576148511) (lf 130857723101360) (lf 1925160)) (node (lf 32437673631771) (lf 12101460473106039095304) (lf 1040509) (lf 139652339056726)) (node (lf 56628540137479) (lf 990910679573217476) (lf 3359031) (lf 56628540137479))) (node (node (lf 4765048839) (lf 855784546461073558) (lf 122610245099679) (lf 15771828248)) (node (lf 1237015) (lf 105015911309471) (lf 2023635) (lf 105565330604086)) (node (lf 52231030431767) (lf 1679437) (lf 3514795) (lf 52231030431767)) (node (lf 1532077) (lf 9076798002144061571270) (lf 3457353) (lf 1532077))) (node (node (lf 79791760533807327459983364) (lf 35737953542169) (lf 13060772241828601151522) (lf 138548935098396)) (node (lf 87421443301523) (lf 581699) (lf 8121147479) (lf 117660629778496)) (node (lf 18143888220177) (lf 16040730831) (lf 3244315) (lf 18143888220177)) (node (lf 7449600047) (lf 66526426882073) (lf 3318163) (lf 7449600047))) (node (node (lf 7674638256168252850316) (lf 16980123835) (lf 2072813) (lf 12885426211)) (node (lf 1253401) (lf 47834058006599) (lf 16980599003) (lf 17046683715)) (node (lf 811043) (lf 5704933395) (lf 3408169) (lf 811043)) (node (lf 11215908654132681342992) (lf 104576584825608357357961242) (lf 3178861) (lf 11215908654132681342992)))) (node (node (node (lf 2483200005) (lf 11363716797751741530148) (lf 121510330736797) (lf 13087408144)) (node (lf 117108257235091) (lf 69823216672815) (lf 958515) (lf 100067638165556)) (node (lf 120407194837147) (lf 876635) (lf 1024065) (lf 16912449638)) (node (lf 26940786663461) (lf 990910679573102740) (lf 3522871) (lf 26940786663461))) (node (node (lf 11208351879) (lf 1107989974220062870) (lf 140202699579551) (lf 86871887822876)) (node (lf 47830836387863) (lf 140200551833759) (lf 2056371) (lf 116560447045686)) (node (lf 7010483411371519295630) (lf 7315496973) (lf 3178765) (lf 7010483411371519295630)) (node (lf 3288703013) (lf 9076798002144061472918) (lf 3293515) (lf 3288703013))) (node (node (lf 9887797121270329483268) (lf 66524279119897) (lf 13208400242012121219110) (lf 100066161770526)) (node (lf 100615985504407) (lf 1630403) (lf 8523800631) (lf 12885884992)) (node (lf 2214797329) (lf 16040845519) (lf 3490079) (lf 2214797329)) (node (lf 12819226791) (lf 66526426865689) (lf 3490145) (lf 12819226791))) (node (node (lf 1220629) (lf 12953493661) (lf 16980484269) (lf 16912449571)) (node (lf 84628054252200188107210772) (lf 47833655336967) (lf 14020088513050675347548) (lf 1925192)) (node (lf 10773096719422698307588) (lf 14295916691) (lf 3162411) (lf 10773096719422698307588)) (node (lf 12953460909) (lf 9224371956933029675162) (lf 3342703) (lf 12953460909)))) (node (node (node (lf 13221568645) (lf 99517749035156) (lf 1826911) (lf 139647641436176)) (node (lf 117108525703317) (lf 106115691405471) (lf 1007699) (lf 116560312827956)) (node (lf 981886983818403986) (lf 1794253) (lf 3195139) (lf 16912449643)) (node (lf 10920724719606218145800) (lf 103366625961301253300994070) (lf 3375425) (lf 10920724719606218145800))) (node (node (lf 13356032135) (lf 31339772813337) (lf 778333) (lf 105563585773596)) (node (lf 30238650327059) (lf 11806208975238511067168) (lf 8389599349) (lf 15772074038)) (node (lf 1318945) (lf 15906480325) (lf 3178773) (lf 1318945)) (node (lf 1433647) (lf 48934106603593) (lf 3490133) (lf 1433647))) (node (node (lf 9961593105864873598982) (lf 4228341787) (lf 909419) (lf 10604036126)) (node (lf 118209782161559) (lf 46734143692805) (lf 17114783959) (lf 14227767363)) (node (lf 106113677910173) (lf 5436448785) (lf 3195173) (lf 106113677910173)) (node (lf 16040452239) (lf 66526426767385) (lf 3228003) (lf 16040452239))) (node (node (lf 46732801122323) (lf 16980123805) (lf 13503584176538449985582) (lf 12885426216)) (node (lf 88520954929301) (lf 98531217785703672605851654) (lf 140203773386943) (lf 117661971955796)) (node (lf 98967590576260) (lf 51132995510293) (lf 3178801) (lf 98967590576260)) (node (lf 3959857203) (lf 68725718605909) (lf 3375481) (lf 3959857203))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 8389369885) (lf 3187075)) (node (lf 46730922074117) (lf 1135012671697289372) (lf 1144045712696787118) (lf 14362001448)) (node (lf 972861642219094152) (lf 40136939708425) (lf 1148553160883421374) (lf 15772336214)) (node (lf 56628540153895) (lf 102762974726246480931749908) (lf 3391797) (lf 56628540153895))) (node (node (lf 4764852231) (lf 93696104703966975552176150) (lf 6376054815) (lf 13087473688)) (node (lf 117108525670533) (lf 106115691307167) (lf 111830139851395718072385586) (lf 12080578612)) (node (lf 14832345237) (lf 1794243) (lf 3326211) (lf 17046683768)) (node (lf 876603) (lf 122610110881943) (lf 3342663) (lf 876603))) (node (node (lf 40133852274697) (lf 66524279136297) (lf 663585) (lf 10469818396)) (node (lf 47832446984199) (lf 106115624206496) (lf 7852433461) (lf 13087801408)) (node (lf 35736342749209) (lf 5302181903) (lf 3473689) (lf 35736342749209)) (node (lf 4228243495) (lf 5973401625) (lf 3490135) (lf 4228243495))) (node (node (lf 82209907429036952849072140) (lf 1532059) (lf 1925347) (lf 139648580960286)) (node (lf 118208171532423) (lf 14295801989) (lf 8255135803) (lf 1597560)) (node (lf 303139) (lf 1728595) (lf 3227943) (lf 303139)) (node (lf 35737416605737) (lf 6376104027) (lf 3457383) (lf 35737416605737)))) (node (node (node (lf 1597587) (lf 1482805) (lf 121510733455517) (lf 3391869)) (node (lf 46732801122309) (lf 69823216705591) (lf 974965) (lf 983080)) (node (lf 50029859676187) (lf 12101460473106039078920) (lf 1040505) (lf 876646)) (node (lf 88859811120685952352403462) (lf 990910679573217428) (lf 3408183) (lf 88859811120685952352403462))) (node (node (lf 10134560903) (lf 1107989974220161190) (lf 140202699612319) (lf 10201530392)) (node (lf 30238247673875) (lf 140200551866551) (lf 2023603) (lf 12214362166)) (node (lf 86441664369572614550798358) (lf 5436448837) (lf 3547567) (lf 86441664369572614550798358)) (node (lf 1532079) (lf 8191327264458147414166) (lf 3490121) (lf 1532079))) (node (node (lf 84122371432583) (lf 66524816023605) (lf 1941669) (lf 139648446742556)) (node (lf 100615582834835) (lf 680003) (lf 8121147447) (lf 12885737536)) (node (lf 2214830105) (lf 14966972615) (lf 3391773) (lf 2214830105)) (node (lf 11879702695) (lf 5973385289) (lf 3375457) (lf 11879702695))) (node (node (lf 1543675923) (lf 16980074677) (lf 1941709) (lf 14362001443)) (node (lf 18143619768341) (lf 56630151028807) (lf 17114816731) (lf 17047249022)) (node (lf 1351717) (lf 6107619411) (lf 3457321) (lf 1351717)) (node (lf 106114751783057) (lf 14967087323) (lf 3211631) (lf 106114751783057)))) (node (node (node (lf 4630683653) (lf 11363716797751741530132) (lf 139103053717661) (lf 15771762704)) (node (lf 117108525670547) (lf 69823216672799) (lf 1007735) (lf 105565196386356)) (node (lf 120409073901723) (lf 12175328519692063703106) (lf 991297) (lf 17046683750)) (node (lf 10920724719606218145828) (lf 1761367) (lf 3359035) (lf 10920724719606218145828))) (node (node (lf 13355835527) (lf 9076653868811560468630) (lf 140202699514015) (lf 10469310492)) (node (lf 30238247673863) (lf 140200551768223) (lf 1859795) (lf 117659958689846)) (node (lf 8191210140627843104918) (lf 14027432133) (lf 3211535) (lf 8191210140627843104918)) (node (lf 1450157) (lf 9076798001593970114710) (lf 3342667) (lf 1450157))) (node (node (lf 112710479126669) (lf 66524816023593) (lf 13208400238163494748198) (lf 105563719991326)) (node (lf 118208171548823) (lf 1728707) (lf 7986798679) (lf 138551351017536)) (node (lf 4362346521) (lf 1712209) (lf 3522847) (lf 4362346521)) (node (lf 11745419407) (lf 8120901705) (lf 3514795) (lf 11745419407))) (node (node (lf 15944596496403) (lf 16980123829) (lf 16980484301) (lf 17046683683)) (node (lf 84628054252196339615170568) (lf 56629748359175) (lf 16980484317) (lf 983112)) (node (lf 10773132750418740527108) (lf 14698602707) (lf 3195179) (lf 10773132750418740527108)) (node (lf 12953460881) (lf 1810525) (lf 3482023) (lf 12953460881)))) (node (node (node (lf 13221666949) (lf 1499191) (lf 6376087639) (lf 86871619387416)) (node (lf 99516071190661) (lf 140200686117051) (lf 1007667) (lf 117659824472116)) (node (lf 1286173) (lf 1925325) (lf 3227907) (lf 16913358972)) (node (lf 10920724719606218129416) (lf 103367511432038939215151126) (lf 3547567) (lf 10920724719606218129416))) (node (node (lf 1122313) (lf 66524279136309) (lf 6376103969) (lf 10469531676)) (node (lf 47832446984211) (lf 12953575601) (lf 8121131093) (lf 12214796342)) (node (lf 18144022470681) (lf 14832738445) (lf 3211543) (lf 18144022470681)) (node (lf 3288719399) (lf 66526426882133) (lf 3539285) (lf 3288719399))) (node (node (lf 87420906365063) (lf 8254906427) (lf 876643) (lf 10604077086)) (node (lf 100615985488019) (lf 11953832472922519257092) (lf 17114783927) (lf 14362894422)) (node (lf 106113677910169) (lf 5436416017) (lf 3227941) (lf 106113677910169)) (node (lf 8781505959783715618958) (lf 119311441764505) (lf 3309923) (lf 8781505959783715618958))) (node (node (lf 15944596496389) (lf 16980025517) (lf 17114718415) (lf 548904)) (node (lf 119307817394327) (lf 118211393151111) (lf 1148555360443678942) (lf 14227914836)) (node (lf 1368103) (lf 102762974726248130400632900) (lf 3211569) (lf 1368103)) (node (lf 3557187603) (lf 6241820749) (lf 3408249) (lf 3557187603))))) (node (node (node (node (lf 1597573) (lf 12148170899) (lf 68725718556749) (lf 3219847)) (node (lf 46732801155093) (lf 1564735) (lf 1958065) (lf 835624)) (node (lf 972865490711134344) (lf 12101460473106039095364) (lf 9408965512754617893054) (lf 14362280022)) (node (lf 56627600613383) (lf 102762974726248130400518164) (lf 3506485) (lf 56627600613383))) (node (node (lf 2617434119) (lf 93696104730989123407757334) (lf 8523603999) (lf 10201137176)) (node (lf 117110136283269) (lf 140200686117039) (lf 2056439) (lf 138550545711156)) (node (lf 1302559) (lf 1925339) (lf 3350935) (lf 139654889193596)) (node (lf 10994736881380318609442) (lf 135804250415303) (lf 3375433) (lf 10994736881380318609442))) (node (node (lf 40134926016521) (lf 66524279136281) (lf 12986931216839938277408) (lf 10469859356)) (node (lf 84022336846697872777953286) (lf 1597507) (lf 8523817079) (lf 12885491776)) (node (lf 2214846489) (lf 14027448519) (lf 3490073) (lf 2214846489)) (node (lf 3154436111) (lf 66526426882121) (lf 3539287) (lf 3154436111))) (node (node (lf 82209907429036952849072136) (lf 12953542837) (lf 2056427) (lf 12080021539)) (node (lf 118209782210711) (lf 954875284410613892) (lf 114248139091603012690067514) (lf 16912449603)) (node (lf 319523) (lf 5839167571) (lf 3326247) (lf 319523)) (node (lf 26941055115281) (lf 8255152219) (lf 3506535) (lf 26941055115281)))) (node (node (node (lf 106662426886276) (lf 29140480991253) (lf 139103053766813) (lf 3416479)) (node (lf 83417800140907063963435012) (lf 69823216705567) (lf 958563) (lf 16912449576)) (node (lf 10404369013426366930962) (lf 647245) (lf 1040449) (lf 1925222)) (node (lf 100617059360903) (lf 972894631594852500) (lf 3473719) (lf 100617059360903))) (node (node (lf 11208302727) (lf 1107989974220161174) (lf 140202699579599) (lf 138548666662936)) (node (lf 47830433718291) (lf 140200551866527) (lf 2056419) (lf 13087719478)) (node (lf 86441664369572614550798350) (lf 6241755205) (lf 3383707) (lf 86441664369572614550798350)) (node (lf 1925295) (lf 9076798002144061571222) (lf 3162443) (lf 1925295))) (node (node (lf 79174032212100) (lf 31339638497305) (lf 129757540286628) (lf 10603528222)) (node (lf 118207768879251) (lf 811075) (lf 8523800679) (lf 12885778496)) (node (lf 2214830097) (lf 16040714439) (lf 3490077) (lf 2214830097)) (node (lf 12819243183) (lf 8120901717) (lf 3408225) (lf 12819243183))) (node (node (lf 3422724115) (lf 16980074653) (lf 1941677) (lf 1925155)) (node (lf 13745439023113) (lf 43435608825863) (lf 17114816699) (lf 14227767368)) (node (lf 29140078370853) (lf 5839151123) (lf 3506473) (lf 29140078370853)) (node (lf 12953460911) (lf 16846151899) (lf 3244399) (lf 12953460911)))) (node (node (node (lf 4630814725) (lf 93091568007182266614972436) (lf 139103053652125) (lf 9664659472)) (node (lf 117110136283283) (lf 96114251527134608856825886) (lf 974931) (lf 12080144436)) (node (lf 981871590655615122) (lf 1695949) (lf 3162371) (lf 983147)) (node (lf 10920688686960707141640) (lf 52232641372183) (lf 3326271) (lf 10920688686960707141640))) (node (node (lf 11208417415) (lf 35737953558581) (lf 1004422578034032798) (lf 98966515908636)) (node (lf 47830433718279) (lf 1581121) (lf 1859763) (lf 12214648886)) (node (lf 8191210140627843072142) (lf 14832771277) (lf 3293455) (lf 8191210140627843072142)) (node (lf 1417381) (lf 1777753) (lf 3375445) (lf 1417381))) (node (node (lf 43432789811215) (lf 66524816023577) (lf 13208400242012120989734) (lf 10603790366)) (node (lf 100615582834823) (lf 1613893) (lf 7986798647) (lf 139650862661696)) (node (lf 87045020344130017658339344) (lf 5436465225) (lf 3211553) (lf 87045020344130017658339344)) (node (lf 16040452263) (lf 5973286937) (lf 3539297) (lf 16040452263))) (node (node (lf 29138736029715) (lf 12953428125) (lf 15906480301) (lf 12080021544)) (node (lf 84628054252200188107210760) (lf 56630687948871) (lf 139105000063196) (lf 16912449608)) (node (lf 12148121765) (lf 14430134419) (lf 3244331) (lf 12148121765)) (node (lf 1466419) (lf 6241869909) (lf 3359091) (lf 1466419)))) (node (node (node (lf 1105927) (lf 93694038668630720082395158) (lf 6376087583) (lf 10200875032)) (node (lf 117108257235077) (lf 106115691372719) (lf 811091) (lf 12080431156)) (node (lf 10478164982626875818004) (lf 1695939) (lf 3252619) (lf 17046683755)) (node (lf 385069) (lf 103367511405016791359471638) (lf 3178821) (lf 385069))) (node (node (lf 22541666164743) (lf 35737953558569) (lf 778321) (lf 10469572636)) (node (lf 30238650327047) (lf 12953575585) (lf 8121131061) (lf 138550679928886)) (node (lf 18144022470673) (lf 8707854109071898083468) (lf 3277079) (lf 18144022470673)) (node (lf 4228259887) (lf 48934106603545) (lf 3359063) (lf 4228259887))) (node (node (lf 96217938911367) (lf 8254873627) (lf 1007723) (lf 15771877406)) (node (lf 118208171532435) (lf 11953868503918561476612) (lf 16577650871) (lf 1597542)) (node (lf 106113677910161) (lf 14027448465) (lf 3309861) (lf 106113677910161)) (node (lf 1450033) (lf 14564376788) (lf 3342691) (lf 1450033))) (node (node (lf 29139004497941) (lf 16980025501) (lf 17114718383) (lf 1597480)) (node (lf 119307817394325) (lf 113263053914246) (lf 1148555360443678910) (lf 14228062292)) (node (lf 30239724216359) (lf 102762089264516544363790356) (lf 3277107) (lf 30239724216359)) (node (lf 3959873587) (lf 8389369941) (lf 3449251) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe62273c45f09cd 0xe62394c2f10782 0x8ca395c2f70842 0x8ba115c22b095a) (w 0xd9c1ce4233840a 0xa7415381b08e5b 0xe8424b839a853b 0x150429785bf0737)) (q (w 0xe8621283c501ee 0x7e426280870429 0x1cc630885be8e5f 0xc241cd87338b4e) (w 0x1284112473585e2 0x14ac2f2859108aa 0xe6c2e185c50a52 0x14a626c82f1030a))) (q (q (w 0x150439bc6110b15 0x7e407982230e73 0x1836307860c8e77 0x1cf605c83bf01e5) (w 0x1cfe25584b109f9 0x13ac3a0c46b09ed 0xe7439885408e87 0x1264251839c8e8b)) (q (w 0x13dc258838c8e8f 0x30c0fc82228e93 0x1d3627484f68e97 0x1d3e1b383bb0701) (w 0xeca3a8c4db075d 0x8521d6c3ad0956 0x124412583b380fe 0x129c27b47538946)))) (q (q (q (w 0xa6c15281b08eab 0x1d5e0ae81068537 0x16da2a6c60f0a99 0x1d322dfc5bf0c22) (w 0x1b5436b875988d6 0x14bc2fb84a48eb7 0x17de1548500894b 0x17d42e1475d8866)) (q (w 0xacc115475f8bca 0x1374159822e8ec3 0x16e630785b88ec7 0x8f410b47658b9e) (w 0x174e2ea85d28ecf 0x1da636b87630d55 0x31a3b2c765088d 0x7e43b340c78a7a))) (q (q (w 0x86424982108a7b 0x1a9405086fe8423 0x14ae295854e8433 0xc542bc85cb0b65) (w 0x11fc0d8454f834e 0x1d9e135827908c6 0xdfe1bf8491070d 0xe1e0ae82a90589)) (q (w 0x1dae2c2860f0bf9 0x8ba3b6c3710719 0x1344392476f89ba 0x1dce20a838c8ee3) (w 0x3a3bac60f0b09 0x17542c346e58dca 0xab40d847778b76 0x16ee2ea85ba855b))))) (q (q (q (q (w 0x8c22f0c6110bc1 0x69a3bcc4ab0972 0xd3c24245798af2 0x1dee1e1839a890b) (w 0x15aa3bec2e10715 0x8523bfc5850c1e 0x10443be47818946 0x16a62ff85a88efb)) (q (w 0x13f22ffc30b0ba2 0x17e428e478389d2 0x1e1e00185770f0b 0x9b6136827d0361) (w 0xc5400187850b61 0x1e260fc82128f0b 0x13443c5c4230731 0x1e3e0fc82208f1b))) (q (q (w 0x9be13782810361 0x16ba292c5270a49 0x149e18a85330c0a 0x86c15581b70361) (w 0x1712155c2050466 0x1e462c885338baa 0xb7628c859f05b9 0xe022cfc3150b5e)) (q (w 0x1e4e26284010116 0xe6a3cac3670701 0x13643a547978f22 0x1e6627781b08e97) (w 0xe823cdc7910449 0x17542d643a18166 0x152629685488b5b 0x56c16282770535)))) (q (q (q (w 0x1e7e04086368f3b 0x147628f851d0005 0x13441c085bf0f15 0x17ac23444d186ce) (w 0x147e18a85af0a32 0x164a2b8c52d0ae1 0x14b42c445938a5a 0x16263c381a68a5b)) (q (w 0x8822bbc577034d 0x12418445af8942 0x16c62d883148f0f 0xfca3c5c2670361) (w 0x44e276842d0226 0x16162c2860f0a85 0x15142d5c5f50b55 0x1e7e043879e8c1f))) (q (q (w 0xa3d0c5b90a85 0xe0228cc5190a2e 0x15b23d1c64b0802 0x1e962a2856d8bea) (w 0xb7600182dd0a2d 0x13fa28bc79b073d 0x119c3cc479b8546 0xe043d080f28f33)) (q (w 0xe860a383a08f4f 0x1ea626c8289044d 0x87a3d5c4e909fd 0x194a10fc2270932) (w 0x7e411242278166 0x1ebe04180f88f5b 0x14be297858b0449 0x1c22c5c60f01ed)))))) (q (q (q (q (q (w 0x134204ac0950222 0x44604584c50802 0xeba28bc4d90a2d 0x1e441cf460f86e2) (w 0x1e2a114c4d90452 0x5e410d478b84e2 0x1ec61b8838e8f23 0x1823d9c433075d)) (q (w 0x1e9407c406183aa 0x1ed625b844e83ab 0xe023dbc1ef0589 0x4342a747b98812) (w 0x6d416247bb8216 0x1efe07086e48f7b 0x16fe39685bf0701 0x1f0613a871d0f15))) (q (q (w 0x9a613482770361 0x19523e1c2d7089d 0x1da605580b30ed2 0x1f1601c803b0461) (w 0x6423e3c49f08a9 0x12e43bc822f03a6 0x42400c821a8f93 0x179c22a47cb813a)) (q (w 0x17162e284a10baa 0x179e162829f04d1 0x179e2f381ef04d1 0x8a23e6c1ef0f15) (w 0x8a626a839f0b8a 0xe122e2c5f50bc9 0x73416243858eee 0x17d63e3839e8bcb)))) (q (q (q (w 0xe6c3e7c7310bf5 0x1374151822c8fa3 0xdc4050838e8fa7 0x149629280028fab) (w 0x47c09180510f75 0x11c186413f827e 0xb1414f878a8faf 0xab615882ac8fb3)) (q (w 0x13fc3edc1d70459 0x1f7626e84e90562 0x81411981d30461 0x1f860db821a8fbf) (w 0x1aaa3f1c09d0f21 0x1af23f2c6d3048a 0x1f963f28255047e 0x8ca0e6c1cd0455))) (q (q (w 0x8ca3f3c4dd055a 0x9b23f4c2a309ba 0x13fa3eec2050fba 0xf2437a47eb8f32) (w 0x18b412186bc8fdb 0x1fc61dd872c8fdf 0x12ec1de83670f71 0x6c414f87b68fe7)) (q (w 0x6c23fac27904d6 0x1eaa3fbc27904d6 0xb120e8c7f703a2 0x16fa0e6c29f039a) (w 0x1ccc18545bf86ce 0x1fe600d838e8e67 0x8aa3fdc2f10731 0x16742aa47fd8542))))) (q (q (q (q (w 0x1a9412286928aab 0x94411c86bc8fff 0x1a923ffc7ff1003 0x18b2401c62104b2) (w 0x200c402c251049e 0x1dc626587709007 0x1414280847f0f31 0x20262358748900f)) (q (w 0x202e10280d30ec5 0x113a3e6c7cd0fb1 0x203627b87d9895e 0x1e640d882af0a01) (w 0x140c2538504901f 0x196c06186b68a07 0x18601980608a0b 0xb9a17fc2d305fd))) (q (q (w 0xb4c18042e785a2 0x121623184848603 0x11a235bc3dd0fa9 0x59c0c6446988b2) (w 0x6360b4820282cf 0xbea101c2c905bd 0x116c23d42df8596 0x112e22e844a85f7)) (q (w 0x5d20b9c16502e5 0x8ec397417582ca 0x14f625f853c88f7 0x1caa394c4d50e51) (w 0x30c3d4472b89aa 0x1ea626087b88e5f 0x1da2268c3b909a1 0x12ac3e447698172)))) (q (q (q (w 0xaae3ef82aa8f73 0xa291c5230005 0x1484001451b8a36 0x14862b981a68007) (w 0x6320d3c575034d 0x16040c645738afe 0x9862ca8260831b 0xc522bac5b30629)) (q (w 0x17241f543158b6a 0x15fe2ed844a87d7 0x112a2c0c5df0895 0x177422545958bb2) (w 0x16ce30584e68897 0x982273c60909cd 0x18441f542618c22 0x151e2ea854687d7))) (q (q (w 0x15422a9c5d50aa5 0x167429c45518b3a 0x148630285208a73 0x146a2adc6070ab5) (w 0x181c0d3451b8c0e 0x16563038594834f 0x15922aec5f90ab9 0x17e42bf45658bf2)) (q (w 0xe2f880028aff 0x148a29bc5cb0a6d 0x172c2ba45238b96 0x165e2cc85968aeb) (w 0x159a2b0c5990ac1 0xc7c00745678b32 0xb5616a800e863f 0x3a168c2d1001d))))))) (q (q (q (q (q (q (w 0xb4c00742c7858e 0xc6618c800e85a7 0x3a192c325001d 0x1b6400745998cfe) (w 0x16d6362800e8b3b 0x3a2e4c6e9001d 0x1b7400745cb8dda 0x1766357800e8bab)) (q (w 0x3a2edc6df001d 0x1a6400745dd8c4a 0x3e309800e8bbf 0xca2006c00d0651) (w 0x2c1944007800e 0xca60b585808017 0x1652225c16b0895 0x5ac2bf458182d6))) (q (q (w 0x4461dc811082d7 0x16220e8c2bd03a1 0x8540b881fd03f6 0x3437242bd8422) (w 0x15fe38c80070016 0x165606b80cd0dc9 0x17c614480c30445 0x14722fcc76b0429)) (q (w 0xe741cd836f05e6 0x132c1de872c8c0b 0x182615382c48c0f 0x1bfa0e8c7f703a2) (w 0xda43c243d187a2 0x61c2c4460b86d6 0x13a428041878302 0x7c40f681b08b13)))) (q (q (q (w 0x2b6056851c83e3 0x3e2308c4b10761 0x7c430b407d80fa 0x80411141f18e32) (w 0x189626d85888c27 0x19fe36082a90ca5 0x19fc15082a30cc9 0x1a66214857e8cff)) (q (w 0x136c3d5862506a6 0x1abe0c284548c4b 0x1b16218842b0afd 0x1c005800d0b69) (w 0x1b760c182248db3 0x1c84003800b0b95 0x2b605a80ac8dbf 0xe32374c04901ed))) (q (q (w 0x39437246ed80e6 0x3a43df40df81be 0x7ac290857a8ed7 0x15ee15985888a43) (w 0x1e161518271100d 0x1efe07480e10b91 0x1f260df81bd043d 0x3e23eac02908a9)) (q (w 0x192a3efc043010a 0x1f52408c27504e6 0x152430147d5804e 0x205627080f71027) (w 0xacc26d84330a01 0x10cc331481789d2 0x97414b48198e4e 0xe461b88390852f))))) (q (q (q (q (w 0xc2a40dc0490615 0x12407c481d86ae 0x208626f8232903f 0x1b62411c0a70b91) (w 0x144436a46d98da2 0x20642fb48258a2a 0x8922fbc7270cc6 0xce420c48278162)) (q (w 0x7942bc4829871e 0x13743c241e183c2 0x1e161b883b483cb 0x20ae20b840f0afd) (w 0x1faa416c29d100d 0x1fae0f981ef053a 0x17a2417c1850331 0xad440345e98b26))) (q (q (w 0x3dc39c821e9063 0x1c8400686de9067 0x20d607387628dbf 0x1e960cd87a501ed) (w 0x20de0f981ef0361 0x118c23384fd0e41 0x20ee259821a9073 0xe3a357c4d70d5d)) (q (w 0x11fc27f483d812e 0x11c4208874c907f 0x11fc15a84fe9083 0xf641eb86f49087) (w 0x2c41448222908b 0x21260c58224908f 0xeaa2f6c5ed05f5 0xa2410f484b8852)))) (q (q (q (w 0x12f42df484d8162 0x21461a782fe909f 0x8aa429c5d30c01 0x1eaa42ac17d0156) (w 0x13740e8485789ba 0x1374286869083a3 0x216e06d83ae90b3 0x21763d5847f0fed)) (q (w 0x1a3c42c885f8546 0x1a2c28685110d22 0x21860c7822a90b3 0x8f433d88590cf1) (w 0x642126c68d049a 0xec233cc03b03ae 0x14a3bcc0db0ef2 0x145434640538a4e))) (q (q (w 0x21661a682fe8a4f 0x9d43474863875e 0x19ec346851110cb 0x93612686770a4e) (w 0x149e081802d0211 0x217a433c5110d19 0x1f1c394486989ba 0x1f6e0ec87da8f8f)) (q (w 0xec2053c0a70f21 0xd54245486b86e2 0x21be178839a90db 0x1492438c17d0455) (w 0xc5430280af016e 0x1d7c22a46058b62 0x14043ed87988ebf 0x1e423ccc2ad0a06)))))) (q (q (q (q (q (w 0x169c18540a38146 0xf941f483808fb7 0xfa605c839e87cb 0xe32439c7370bf5) (w 0x3ca43ac38b003a 0x1ddc10a487780fe 0x140a43dc79310f3 0x76c09b487d88fe)) (q (w 0x1c16341db8a06 0x22c10a42c7801a 0x220628886e690ff 0x220e23e84350a05) (w 0xec2421c4e91085 0x10e2442c3af069a 0x852443c3b1069a 0xb34262808b070a))) (q (q (w 0xe3a1c2c4010592 0xe32444c38d0672 0x11f428148299052 0xeac01c83ae9117) (w 0xbf617e83ac911b 0x1dca447c0370761 0x12c444648918136 0x7e410a4893894e)) (q (w 0x81c1bb8070912b 0xb1a038c0cf0122 0x122a048c6e10016 0x36417e41cf839e) (w 0x12f41de84e0840f 0xbf643c8382858f 0xd2e1a4834b0a05 0x122a43cc3751119)))) (q (q (q (w 0x7bc15388978696 0x11f437084f50fee 0x1b9c20584110122 0x143428886c30dd6) (w 0xe12048c6e30a2a 0x18f434b81f9047a 0x1b0c373827b04ea 0x1b8c35685150a22)) (q (w 0x1b8a048c0910db6 0x1d6437543859102 0xe1404886e30a1a 0x2841ee876c8123) (w 0x18f61ba83ae870b 0x1b0c375885f0dcd 0x1b8428a850d0a22 0x137437546ad8122))) (q (q (w 0x1ab6048850d0d5a 0xb2c27087cf073d 0x1402361c4cb059a 0x1b6e15987630966) (w 0x8aa356c6ad0dc5 0xc43bc46e18546 0x10e23b6c4df005e 0x137c30747798636)) (q (w 0x217e102821a8c1f 0x220626e82b30469 0x89239ec0870e79 0x9fc31d48998e8e) (w 0x124c24682229137 0x1ec0468524891b 0x2c00685dc913b 0x215a2eec62b000e))))) (q (q (q (q (w 0x12fc2704857855a 0x1d1c111489f84a6 0x1cc439b80b909b2 0x6e413181b08447) (w 0x4f443b48a189ee 0x136c1ba884a90ef 0x228e1ef81029097 0x5ca23bc477089d)) (q (w 0x148c2ae80c50dba 0xe7a0b9c5790aee 0x164c39882250056 0x1b7606286030bf6) (w 0x30c2c885330fe1 0x13823f8c4d90e96 0xe82452c0f31026 0xec21d0c04905e2))) (q (q (w 0x204c07c48a781b6 0x22a628886729027 0x86a455c5110ce1 0x21cc11248ad8972) (w 0x145413a866a915f 0x106c28148b18ce2 0x1e5245ac4791167 0x22c4454479587fe)) (q (w 0xa743db48a98ce2 0x13823dbc2710f16 0xf0c27048b1847a 0x19c425f87750bfa) (w 0x59410988a90cce 0x22a43338671097e 0x21a433a416582d2 0x19bc28a866b0a1a)))) (q (q (q (w 0x19c40b2823d0cd2 0x22a433388ab0ce6 0x594265867082cb 0xa7423f87aa82cb) (w 0x136c33782790fee 0x19d433581650cda 0x19cc338850d0a2a 0x5a604f882882cb)) (q (w 0x112a0b2c8ab02c9 0xb3c0b5444b859e 0xca6167832882d7 0x2132167c2cf0b01) (w 0x132c16345818482 0x199e2058742858f 0x211a2f8c4d90be1 0x13641f442418482))) (q (q (w 0x19a611d873c87d3 0x1b72335c4cb109d 0x13743cc466d89b2 0x19c626c88988cdf) (w 0x19aa12ac2550499 0xff418a466b877a 0x94c2fc467387ee 0xb722fcc4bf113e)) (q (w 0x1cc433842dd82ca 0x13742bd46718e6e 0x6fc2d784528af7 0x135438841c38386) (w 0x2e407a45af8996 0x1c9c40586628ceb 0x1b76353862f0d7e 0x1cf626a82f1073d)))))))) (q (q (q (q (q (q (q (w 0xdd626d83750769 0xb7418a83fb06f9 0x8921fdc1650a4a 0x23a100c0bd0402) (w 0x23e0b285190a76 0x17ea29dc1b302e9 0x1f3c16347438ce2 0x109438546078c0e)) (q (w 0x108c3324799884e 0x1b0232cc7990cb2 0x1c9a3ccc4c7099a 0xf5437847cf8a1a) (w 0x3400748478786 0x3e30a800b000e 0x185601680310759 0x1eea426c5a505bd))) (q (q (w 0x59409f47bb82ca 0xaf60b282bc827f 0x14620c3c165030d 0x594001451982ca) (w 0x146e0b2851a8007 0x1492305c1650c15 0x59428e452582ca 0x148e0b285228a3b)) (q (w 0x15da2bcc1650af1 0x5940d3457782ca 0x153e0b2854e834f 0x14820f0c16503c1) (w 0x594056452182ca 0x18160b28604815b 0x5ca427c1651139 0xfb421b416582ca)))) (q (q (q (w 0x18b41ee870682e7 0x22761f684389133 0x22a637b835d0c31 0xc52298c5190a61) (w 0x94427048ab8a4a 0x22c626688b0916f 0x1c5245cc8030499 0x8ba263c4c70992)) (q (w 0x22ee25c84ab01b6 0x1cb2307c0db0c1d 0x213c194472d877e 0x31a45ec2f105e6) (w 0x6b414140c78a36 0x1b404748bf8352 0x108420e85b09183 0x231615685069187))) (q (q (w 0x22aa43fc4c510fd 0x5ac2d848c785b2 0x8a6061822882d7 0x87a464c1850f1d) (w 0x1f0a465c1850162 0x16b40ce830d02da 0x22dc30186010ae2 0x119423084bf04a2)) (q (w 0x6bc28887c0861b 0xf5418686a3035f 0x132438c804706ba 0x9d4351430d8e32) (w 0x118625d84bf0e3a 0x1a2c0ef830d0de5 0xc9c19181f5001e 0x6140cd400f863a))))) (q (q (q (q (w 0xbc4183430d848a 0x119603f8210863b 0x1c82007c00f0e1d 0x149442644bb8a1a) (w 0x1f0605e839c8e3b 0x1f0e06780930209 0x61a426c5150e31 0x672466c1fb03fa)) (q (w 0xbc43e348cf82e2 0x12e298804a8f8f 0xbe617c80c50be9 0x1c1435d81850f8d) (w 0x140c26d84dd0836 0x14c6231846709fe 0x3c2fac84d0da1 0x23460618528801f))) (q (q (w 0x223a469c0db0455 0x17843e3488f8076 0xec17f47c78e62 0x235e0b6821091ab) (w 0x41a46cc09b0205 0xd417f48db809a 0x119c26e879a91bb 0x232c32f479b88c6)) (q (w 0x1bcc29882870552 0x17ec2c987310bc2 0x11841ec84e10c06 0x1a2c38c82470992) (w 0x12ec387879b0d76 0x15da123c6d10e32 0x91c31540ad815a 0x11862d08202848f)))) (q (q (q (w 0xdcc10580dd0129 0x1c6428a8246812b 0x2bc05b8524848f 0x119c26d84fe8a63) (w 0xacc21b462b88c6 0x118c23384ff1072 0x1c8426e83270646 0xaa43a5865e88cf)) (q (w 0x197e38c823d050e 0x1c6241cc0470615 0xe5423344bb8976 0x17d2233c4bb09f2) (w 0x232e38c86a3035e 0x118c1c384370a05 0x91c00783270646 0xe5442686d10cbe))) (q (q (w 0x22c430185930976 0x232c25f84670d76 0xbe2007c7190786 0x64c10942478316) (w 0x1e6c39041938f1e 0x1c82191c7190a1a 0xa1c38c850d0c56 0x1c62007c00f0e0a)) (q (w 0x1c3a0d7c5f5035e 0x133412885931192 0xf5437943278e32 0x1aec19386031162) (w 0x12fc00785f50646 0x1a2c38c81af0d46 0x6be0b088d8801f 0x3d2191c08d0a39)))))) (q (q (q (q (q (w 0x66a193c03f016e 0xb7c01184638056 0xe6401488c088cf 0xef41b384cb0c0e) (w 0x1ab416385fb0e62 0x6942b984a48977 0xfc23141a588be 0x118e2988525073e)) (q (w 0x1b520d2c45d0349 0x9d444d45739022 0x18e43f4863a8beb 0x6f40b3462b8c9a) (w 0x19ca32fc199033a 0x10f421088a50a62 0xef425e83810996 0xb1c2fe85b906ce))) (q (q (w 0xae01581988d17 0x1a8e05b803f073e 0x220435dc50d0dad 0x4400b819902fa) (w 0x180c2b882f105ba 0xb2c05b80af0156 0x17ec39884cb0732 0x12f41c08383065e)) (q (w 0x17f42dc8367077a 0x195405c86ab058e 0x1b4612c86070166 0x12940ba81a10319) (w 0x158c2af83e70cbe 0xca402482eb0c0a 0x14c416e851b0a46 0xb2c05b80af0172)))) (q (q (q (w 0x63619787310732 0x2e435582050da1 0x68612c86070d9a 0x5c3ef82b90339) (w 0xbc416e82b98022 0x6940c643298596 0x2dc05780b90006 0x63639883990596)) (q (w 0x632194c32f0651 0xe0c0d083290572 0x152410684bd0702 0x17f42dc86030ae2) (w 0xd9c26583bd0732 0x2bc16385fb0e62 0x68612c8607016e 0xb7415cc32d088d))) (q (q (w 0xae41be432986fa 0xbc417b83fb080e 0x174c2fe85b9097a 0xef41cc82cb0c02) (w 0x17ec39883670996 0x66c0cf816687cf 0x5d632f853b02ea 0x6942fa83e70da9)) (q (w 0x157c0ba84bd0006 0xb2c28d85630a46 0xd9c26583bd0732 0x180c2b885fb0e62) (w 0x3bc28a820d058e 0x684040808501da 0x181c05b80af0172 0xbc416e419f84b2))))) (q (q (q (q (w 0xb2c05b80af031a 0x63619787310732 0x15cc28482730c55 0x198a1f3c2b70343) (w 0xf9a1fdc6bf0ffa 0x6640be83fb0fe6 0x9d40c68011002e 0x83425e83810706)) (q (w 0x17f42dc86030ae2 0x181c05980b90156 0x17ec1b384cb077a 0x6821f3c259058e) (w 0xadc1f3808104ea 0x181c05580b9033e 0xd0418a419f84b2 0xc16e81a51036))) (q (q (w 0x2bc05c82c90a62 0x10f43ef41a1872e 0xf94193832f0342 0x17ec30085ad0706) (w 0x180c2a484cb041a 0xd9c1de84bd0702 0x96416385fd0b72 0x10f445241a1833e)) (q (w 0x132c25e83810342 0x17f42dc83bd06ce 0x6860cf8259058e 0x1aac32a857b0dad) (w 0x106c2118515104a 0x69605980b9033e 0xadc28882750ae5 0x68404081a5064f)))) (q (q (q (w 0x149429d86a2834b 0x67a1a0c56108c6 0x9fc36a43e78876 0x139c25243fb8c76) (w 0x158c2af8174880f 0x662231c51b0a46 0x157c0c2830d0a76 0x1b1a273c5230e3a)) (q (w 0xd0c367831505b2 0x6943618341073e 0x1cc40d0808500f2 0x83430185710bf6) (w 0x16e41f3837d0996 0xd9c12c82c70bfa 0x67c20e83bd097a 0x14ec0cd40798a2a))) (q (q (w 0xc9c03c419f8332 0xb7203cc1a10102 0x3e20d0c011060a 0x2bc05b81a102aa) (w 0x19f426586070732 0x17ec39886030a92 0x12f41c08383065e 0x17f42dc8367077a)) (q (w 0x69603c824d058e 0xd0c00883050b3d 0x3e2193c39f01ea 0x1524345843d0022) (w 0xd9c1c183810c06 0xef416385fd0b72 0x19f40d28341897a 0x69603c824d0d12))))))) (q (q (q (q (q (q (w 0xcbc39683e5064d 0xc9e1b383810706 0x9cc31a87a910c9 0xef41b381a50cf6) (w 0x93416385fd0b72 0x145433d41a580f2 0x694040863504e6 0x9dc403407980f2)) (q (w 0x180c2b8818c834b 0xe0c30385fb0996 0xd9c1de84bd0702 0x63616385fd0b72) (w 0xe040c684430fbd 0x16e43018549097a 0xb1c1b383bd0bfa 0xbdc3398328831b))) (q (q (w 0x158c2af817505e2 0x3bc298851b0a46 0x1a840c6808501da 0x16e43018571097a) (w 0x2e430085d30bfa 0xb2c30380b7015e 0xd9c26583bd0732 0x21616385fb0e62)) (q (w 0x3b60d0844301f1 0x21c1c0838307fa 0x2bc05b82cb010a 0x132c25e86070732) (w 0x180c2a483bd06ce 0x17ec39885fd0b72 0x14443534085858e 0x145434a827b01df)))) (q (q (q (w 0x1a5c35083410f3e 0x1e407588b9010a 0x2ac0fb876282eb 0x19a445284a50d72) (w 0x117c22e865d0e3e 0x21c1c08341087a 0x109421181750d5a 0xd9c26584bd010a)) (q (w 0x180c2a485fb077a 0x22e416385fd0b72 0x3b2042c0eb00f2 0x181c1cc80af016e) (w 0xe041c1832f0682 0x19dc33e8689010e 0x15242dc8731010a 0xb1c30185fd0bf6))) (q (q (w 0x12f407580791172 0x1e61de83670996 0x1aa2076c00f0fcd 0x6620bac6a70eb2) (w 0xbc40c282dd002e 0xbac455418d8342 0x6042a742cb85b6 0xfec34a418185ee)) (q (w 0xca620083ff0a2a 0xd0631082750c5d 0x20421a1c2a3045d 0x18da1f3c40107fe) (w 0x1426353843d84f6 0x10041ff832907ce 0xb1c2fe85b90702 0xca61de8367097a))))) (q (q (q (q (w 0xf9e36a87dd0dad 0x1afa29dc00f0fca 0xfea2a7c7270fd2 0x10041ff83fb9022) (w 0x6c22afc32904aa 0x3c1178299053e 0x157c28486948ac3 0xca412a83ff0802)) (q (w 0x14ec13a854e8a13 0x1ffc43486a88a77 0x2ac29d86950d4e 0x142433585110a1a) (w 0x3c1948255048a 0x117c22e84a484ab 0x78e0f185768653 0x118a22ec16f0421))) (q (q (w 0x194025445f802a 0x6042b2865e80cb 0x1a9a0c0c1990aee 0x13741a144639022) (w 0xbac178816a8687 0x5ac2ba840682d7 0x137411a440785d6 0x14ee00788568a13)) (q (w 0x78a156c00f0559 0x9bc32241e383ce 0x12c32f455f801e 0xbc4182845e8acb) (w 0x7140e3812e88bf 0x7040df812e838b 0x15542b881c5032a 0x1ab4032819a837f)))) (q (q (q (w 0xc542b3816680cb 0xb720e0c2eb05e2 0x7161c08383065e 0x14f20e3c4f5089d) (w 0x16a29ec08d02e2 0x974252405b8392 0x88412d81208393 0x12c03181e303fe)) (q (w 0xcc438e84e7030a 0x9141bd82dd061e 0x101a031c6ad0a3a 0xb2c0e081fd0346) (w 0x1ab438682d906ce 0x2f419482ca8243 0x1ab41b3812103f2 0x1b52090c2d90052))) (q (q (w 0x157c31741a38eb2 0x15dc0e0c1bb0206 0x4ec28e84a509ca 0x1cc03688bd041e) (w 0xc4c1fb8381088e 0x66c0ce816f0242 0x12f416d83050606 0x180c2b880ab0d5a)) (q (w 0x16e43c986010ba6 0xef41cc80290bfa 0x1cc439486070996 0xd9c12882c70bf6) (w 0x4861bc839507be 0x191c367827b0e35 0xe0c4278673033b 0x12f428a812106fa)))))) (q (q (q (q (q (w 0x17f42dc87930d5a 0xe6417586070052 0x94416385fb0e62 0x4861b384cb077a) (w 0xb2c12dc1fd0429 0x19cc42783830627 0xbac1b383f707fa 0x5240e081ea8acf)) (q (w 0x2ac32f80c702de 0x146c2be856300e6 0x70609d86ad00da 0x12940ab84e503c5) (w 0x155c0e081f90186 0xb2c28d851d088e 0x22f4182830305b2 0xe041be806d011a))) (q (q (w 0x48428a870d0ace 0x14b42b886ad097a 0x1e4c30085d30c06 0xe6401485fd0b72) (w 0x1ca430384cb077a 0x94416385fb0e62 0xde41ca83df06ce 0x68446741218a22)) (q (w 0xa8c284415785ba 0x60438f86cf0d72 0x7dc0fd817d037a 0x14f422e82170332) (w 0xb740d0815702e2 0x12f41bd851504b6 0x14b42b880ab0d5a 0x1cc41cc80290c06)))) (q (q (q (w 0x132c1de82c70bf6 0x484128860706ce 0x59a0abc3fd07ee 0x83c0878195037e) (w 0x4ba087c57103f6 0x12942d9825f04ba 0x31c2218555021e 0x146c2b1851d0a96)) (q (w 0x1bda087c6ad00da 0x7e425284e30e82 0x1cac1a2844b021e 0x1b429183f504a2) (w 0x132c39883990052 0x78c2b2410f8d5a 0x158c28e81fb041e 0x4ba0b3c6ad0a36))) (q (q (w 0x16cc12f825d0886 0x112c0638167094a 0x4be356806d0a46 0x12942d9825d0325) (w 0x43c225812f03f2 0x674339872b068a 0x23442785230a2a 0xfdc0ab838300da)) (q (w 0x15c42c986ad097a 0x1e4c301852d0aaa 0xe6401485fd0b72 0xef416385fb0e62) (w 0x94430383670996 0x9ec31f410f8242 0x228c317412f8d8e 0xde409780ab072a))))) (q (q (q (q (w 0xb1c2fe85b90f26 0x1cc1b383bd04a2 0xcb4223813b0a2a 0xe64014808d05ba) (w 0x48426585fb0e62 0x1ab4303838100da 0xd9c2fe85b906fa 0x18042e983bd097a)) (q (w 0x14340878251058e 0x5d2087c51100f2 0xfd428a810f07f6 0x486286840107fe) (w 0x55e23182750879 0x31c16e81410571 0x5403686ad08be 0x40c1a041678052))) (q (q (w 0x4ec05580730d9a 0x1ca418183df088e 0xe6428a839506f2 0xdf426585fb0e62) (w 0x12f41b385fd0b72 0x181c16386010ba6 0x1e408782550242 0x53c0254175877a)) (q (w 0xc3c19684e7088e 0x5d20c0c6ad05ba 0x12ec0b381810a22 0xdf41cc80150052) (w 0x15c42dc87310ba6 0x17f42fd860100da 0x12f416386070c06 0x1e41de83670996)))) (q (q (q (w 0xa6090810f04aa 0x3c3f283e70d29 0x3c43487fe8243 0x9d4354416784ea) (w 0x17220b3c16702eb 0x217c06b80cd02f2 0x59c35386bf0a9e 0x91428881210682)) (q (w 0x95403985150052 0xa62868079021e 0x193436081610bcd 0xc4a087c00f0c62) (w 0xcc0c8412185e6 0x140c259847f0a12 0x2032019c4dd0a02 0xb2a0b3c46b11ae))) (q (q (w 0x157a0c0c2d905e6 0x112423c847f08a2 0x5b41aa844f0916 0x66c0cc830b03be) (w 0xe5c06380270042 0x1ac2063c46b0d5a 0x6020c9c6570af6 0x31c1cf873d0e1a)) (q (w 0x106c35683670326 0xcc09b40c785ae 0xaa019c0d30566 0x840cc402b8046) (w 0x86015839f004e 0x1afc331815d0065 0x59c39386d50c5e 0xe0c1fa82d7084a))))))))) (q (q (q (q (q (q (q (q (w 0x9e20d83670702 0xdf2015c10f0dad 0xd9c3ac83f5018e 0x198c0b08032818f) (w 0x1b5431786bf0c96 0xac212841d018e 0x9c045808d00f6 0x108c2f087310836)) (q (w 0xef426584bd0a2a 0x14b42b8802900f2 0x17ec2fe85b90c06 0x94416386010b5a) (w 0x13741518588804f 0x7ec0c384528057 0x2f41cf403383fa 0x230c2cf851d0242))) (q (q (w 0xe0c1f2832f0842 0x1cc42fe85b90702 0xca4301852d0a7a 0x19b425e84cb0bf6) (w 0xd9c1de82c703f2 0x61438e408d84a2 0x72c17d40c7844a 0x4860c288c908ae)) (q (w 0x1c4a063c397018d 0x14540638121025e 0x230c339837d05b2 0x14742f984210846) (w 0x234045807b109e 0x16e42c980290d5a 0x14b429e85e10bfa 0x132c2fd83290c06)))) (q (q (q (w 0xb1c0fc866d097a 0x9c1288367077a 0x2361ff8380804f 0x31e26e82a30a01) (w 0x115a013c511004d 0x10ec1c04121830a 0x35e06b85c8825f 0x1e443f087e7019a)) (q (w 0x18bc35f8727040a 0x1942066c00f0d4e 0x106c35486930af6 0x19520c3c423084a) (w 0x9d431186d71016 0x64c13a86aa8327 0x108c21281870a2a 0x1e421284230dba))) (q (q (w 0x184a03cc0270052 0x440cc4187817a 0x461008525002e 0x64e00a81810e39) (w 0x67a0cec1850e25 0x6860c180238046 0x3140c18023073d 0xa72011c55b0a36)) (q (w 0x3c0d841bd801e 0x6fe007829a8363 0x1e720e0c00f0555 0x3c13741eb801e) (w 0x83e007878a83f7 0x1f3212ac00f04d1 0x3c3fb425b801e 0x97e007826c84bb))))) (q (q (q (q (w 0x1f72134c00f101d 0x3c003426d801e 0x2e007800a800f 0x1faa006c00f0019) (w 0x3c416426f801e 0xa76007885c8537 0x1eda155c00f106d 0x3c3fa42b9801e)) (q (w 0x74600781d08597 0x19ba16ec00f0bcd 0x3c45042f3801e 0x3e00788c48607) (w 0x1f240f181b30a41 0x68423381ff0aba 0x64c0c0866d0042 0x164c1b380230b46))) (q (q (w 0x17ec39886030ae2 0x9d43634021802a 0x1084292831505b2 0x1ab400a8029083a) (w 0x314010839e8303 0xef426583670302 0x17ec39886ad004e 0x13c403c8245058e)) (q (w 0x86014841d0842 0x8601082750d9d 0xb3c2cb82970949 0x101a0c0c5a30b4a) (w 0xb7c16c816b0392 0xe7c194817f0302 0x2f40378201030e 0xd9c34f80210002)))) (q (q (q (w 0x9c1de84cb097a 0x1cc430185930d5a 0x1e412282c70bf6 0x108c210842509e2) (w 0x882000c029083a 0x115417d84a10396 0x192010c1850242 0xe5c031821f00b6)) (q (w 0xcc4025814f0042 0x154418a832d05b2 0x108c21084250a72 0x17cc0478029083a) (w 0xd9c01185350022 0xbe428c8559033e 0xef42fd87310bc2 0x1ab426585930402))) (q (q (w 0x540c28027010a 0x91416386030ae2 0x48200ac4f100f2 0x54188845b031a) (w 0x40c2820105f2 0x164c35683bd0996 0x178439886030ae2 0x1e412282c70bf6)) (q (w 0x10ec1be400189e2 0xef425e83670002 0x91416385fd0b72 0x4bc01484f100f2) (w 0x16e41de84bd06ce 0x1e412282c70bfa 0x628a802909e2 0x198c393815d0571)))))) (q (q (q (q (q (w 0x1444353862f0daa 0x10940008085004e 0x172200ac0290846 0x77c0ca40218196) (w 0x1c2ef402382da 0x5415b8824804f 0x342ec40018002 0x342e44015800e)) (q (w 0x3400585da8053 0x1444393404b800e 0x34005802680b7 0x137406986da804f) (w 0x1374156880680c7 0x1c006859880cb 0x1e613d864c80df 0x97c042c2b510f9))) (q (q (w 0x1c0058028811f 0x32e23f825e8053 0x140a097c2b503b5 0x2cc43b416b88f2) (w 0x2cc09e88a48303 0xa720c3c4cb04a6 0x1a9a0c9c4dd0546 0xd4c21b41958a9e)) (q (w 0x1b620cfc5890f56 0x9ec31a41a1881e 0x1a3c13a86770f26 0x19ec1de83670a22) (w 0x93416385fd0b72 0x5c0e240018002 0x10b421a86d8802f 0x628a8000838b)))) (q (q (q (w 0x85a06bc0d70d7d 0x1dba00bc383002e 0x2cc05587690cfe 0x1be005806e8393) (w 0x6c200ac00b0029 0x231a0edc29f0532 0x374372420185b6 0x204316421f81c6)) (q (w 0x165407642978c92 0xa663af83e881db 0x15fa163c4810915 0x44c2bf42cf885a) (w 0xb7e2d5830a8227 0xb3a134c83104d1 0x34401042cf886a 0x151c2dd83268043))) (q (q (w 0x11ec2c185870e62 0x1ddc43f40d18172 0xbe60fc82370f26 0x37606e80e30b91) (w 0x8dc21282890fe1 0xbf626282fc860b 0x1d92187c46f0915 0x192430b879306ba)) (q (w 0xc4609d816102c6 0x3ca189c0ab0b7d 0x13140684145828a 0x16e400b40d1810e) (w 0x1c9200bc4c50eea 0x9ec32443278a1e 0x12ac24181128653 0x7ec15a85010a06))))) (q (q (q (q (w 0x44e27484f708ea 0x44c27b8475059d 0x15ec392411389d2 0x1094330841b0846) (w 0x10040a687a6865f 0x51605981448663 0x5621684350029 0xe020d0c4170341)) (q (w 0x161c0c685bb07fa 0x13141b3821505fa 0x17043c6823903f2 0x2f406280170ad6) (w 0x5e11c81f906ce 0x6f205ec35d0fad 0xb2410040c584f2 0x8060eb822a831b))) (q (q (w 0x14b415ec45d0579 0xc4a164c0b70b7a 0x100432442fd8802 0x1c42188c31102c2) (w 0x94412643138002 0x19841ad813e86f7 0x58c0ae84470c2e 0x173c35e82cb0276)) (q (w 0x16e417b80170aa2 0x1e4c08885bf0b7a 0x1ab41b384230802 0x1314045862d09aa) (w 0x73200bc7170d1a 0x5a09fc15d01a6 0x7e443d40178376 0x131404583670472)))) (q (q (q (w 0x75c17e822a86b7 0x1af4015853b0836 0x5c39281bd06b6 0x9e418984d50d1a) (w 0x9ec324808b04ba 0x413a86a5098a 0x19842128310802f 0x442015c36702ba)) (q (w 0x1dfc10a411185e2 0x6140fc80470336 0x1af43ff81df03e2 0x1c9406281d1058a) (w 0xac262808b0222 0x9d4324868d0d4a 0x5c189826b04f6 0x1e4a00bc0010c5a))) (q (q (w 0x13141b383310592 0x9740dd80eb1006 0x9ec3cf86490d4a 0x5c38b86e304ea) (w 0x2c2ce40178d1a 0x842015c00d000e 0x11fc29d41118b0a 0x5e00080168337)) (q (w 0x1b4a0e8c23d1129 0x66a00bc0170002 0x15ea0cdc1fb0502 0x66c19341df859e) (w 0x17042dc87930c92 0x5c1b3832f0e52 0x7c637a86a50e22 0x56408981250205))))))) (q (q (q (q (q (q (w 0x198439286490156 0x143c17c85170c5a 0x7e40688305030a 0x16bc17881f10d7a) (w 0x1b8c38b83670e22 0x1a9434680170492 0x1bd41ca837907be 0x10b421a802a81a3)) (q (w 0x49628780168057 0x1fea01fc03f01ed 0x98c141415989aa 0x8460db844e83e3) (w 0xcfa140c1f910fd 0x5bc10942c980aa 0xbf6214837485f3 0x1f8a182c3dd0c1d))) (q (q (w 0x12fc4584311840a 0xc9e1ee87c28627 0x182a0e8c4bf03a1 0x137400742cd859a) (w 0xcc625f88b6801f 0x48219fc4d71191 0x13543e3412189ae 0x91e26c824686b7)) (q (w 0x6920c4c1890385 0x1fc0c341a58552 0x70e10e81c8830f 0x5920e4c3c90c09) (w 0x8e419f416589b2 0x62626b8188867f 0x70a0c3c3cb030d 0x12433a41c389f2)))) (q (q (q (w 0x10d421685dc86eb 0x8a6144822886fb 0x8d21c1c17d06b5 0x11521cbc4a70966) (w 0x32c29d43998bd2 0xf7e167808e8197 0x85a1f2c52f0a81 0x128428b421782e2)) (q (w 0xa6605c84d90532 0x49639283b90249 0x15a40e380230915 0xb3c1ad8339066e) (w 0xad425485030836 0xbc411486611086 0x11fc38881850dea 0x1d0435e87e504be))) (q (q (w 0x13a41b3826d08d6 0x8e1dc8017056e 0x81418887e101d9 0x344011868c81db) (w 0x5a011c3b9024a 0x5e01183bd0a2a 0x8e25484b7045d 0x3460a280b30e89)) (q (w 0x15fa092c1b90e99 0x15120dcc40b0822 0x11d43a6422985be 0xb7e1e587ec845f) (w 0xb84005800d05a1 0x92c369431185ca 0x2dc01f424b84a6 0x5960b78164807f))))) (q (q (q (q (w 0x10da113c0b9044d 0xe7218dc3170636 0xdbc3e043bd86da 0xa4c0bf878e86df) (w 0x97415f88608527 0xf0c1e086f487cf 0xb3c0dc822e87d3 0x22d41ad422f886a)) (q (w 0x61433843f78242 0x6141f280f287f7 0x7421fec0b903f2 0x101e07985430eea) (w 0x1a3411c85290de9 0x1094207c7110186 0x222c0dc44178cc2 0x105c1548759045e))) (q (q (w 0x852117c1930d7a 0x1cc41ce84178922 0x10d62a185410eea 0x1dca117c3e9045d) (w 0xe74039864906ca 0x150429981450302 0xa2412082230b22 0x5160fc80b9084a)) (q (w 0x88e03f83fd0d19 0x88c32484150225 0x44e0aa81450cc2 0x3442a187750ea5) (w 0x1984324807f0302 0x1af419781df0336 0x1b4c420824b0226 0x1bd2068c5af0e22)))) (q (q (q (w 0x1644299839b05e2 0x7e421280c30be2 0xfcc2bf4113846e 0x140c255847d0372) (w 0x51642084e90b12 0x7a4245835f0c2d 0x11cc2cd82bb036a 0xabc19f81b10e6e)) (q (w 0x11f42818287056a 0x54434687590372 0x44c33082cf046e 0xfa411786d30e22) (w 0x11fc39f41559082 0x554324889103f6 0x21040898661059e 0x34431687110da6))) (q (q (w 0x122a068c3e9045e 0x199c0cf41138692 0x21040ef84dd02ab 0x11f4089878283bf) (w 0xc0c23981b50372 0x88e26e84e9055a 0x1af40cd88bf03be 0x8bc106839501a2)) (q (w 0x1fc0a6840681a3 0x87411381df847a 0x90613d8635044f 0x18cc44f8873104d) (w 0x7e42658227030a 0x61c3224227847a 0x12fc12082270cb6 0x1d0c270418784f6)))))) (q (q (q (q (q (w 0x30c30f8227830a 0x61c314861d084a 0x61e11e84bf0996 0x227a0efc0b903bd) (w 0x8f40fc8185115e 0x77c32286350483 0x77e13d84cb0172 0x77c3b3837d0a05)) (q (w 0x61e42081870552 0x6140efc2f10d01 0x17ec39886710736 0x8f425f84cb09c2) (w 0xd6a125c4250186 0x97432b847f1166 0x17ec2c9833f050e 0x193c0c284e10c06))) (q (q (w 0x8f425f84cb0496 0x84c04481648497 0xdbc0bf828b03a2 0x14b439886710e96) (w 0x138430185fb0b26 0x141432d84250d0e 0x12fc265824b0e1a 0x874048823d03f2)) (q (w 0x30c11386348113 0x2243228633084a 0x9ec11e84bf0996 0x10b43b385028113) (w 0x220c420806f0123 0xac097406f8552 0x894055884104ba 0x12fc27086030b26)))) (q (q (q (w 0x7e411e81850996 0x4bc17883f6825f 0x61427085fb0bc2 0xaa411e84bf0996) (w 0x4bc048804a825f 0x220c0ae884100de 0x2260c380890552 0x13842fd83fb0cf5)) (q (w 0x12fc26584250186 0x4541414091847a 0x12ac20583f3024a 0x7ec44185010db2) (w 0x13a442081c5010a 0xd5418e86c6822b 0xe3c0da848b05ae 0x14b42d681d100e6))) (q (q (w 0x1cfc27086030c02 0x6c436c847308fa 0x45418182af0816 0x24432a81c5010a) (w 0x83411e80890d9a 0x12fc265884109d2 0x13d443684468113 0x174c3ac809187ea)) (q (w 0x10da097c4e10c02 0x140c20584f5112e 0x4ba0b2c47f0eb2 0x9ac12e82ab08fe) (w 0x18e4212814106f6 0x12fc26581930ca6 0x52097c08904f6 0x97414e808509ba))))) (q (q (q (q (w 0x4bc42080158552 0x6d4089412f8112 0xc0c156878309ea 0x13a436c819f08fa) (w 0x102c3ad417f89ba 0x5fa0c3c4f909e2 0xe540c3819f0562 0x4bc35584dd1082)) (q (w 0xacc08a41878112 0x22409786ab030e 0x102c0bf4089841a 0x34428a8088825f) (w 0x12c43a0408987d2 0x1c94211840e81a3 0x5fe33083e90112 0x53403f843501e5))) (q (q (w 0x61e0fc80b90476 0x4dc09983f10235 0xe3404982d100be 0xb1202fc38b10ea) (w 0xaac0c3862d02ba 0x9e41358649037e 0x1c94211877104f6 0x4de04483e902fe)) (q (w 0x1cc41ce8747082d 0x5fe2a185410eea 0x22e4059807f10ee 0xe6a0c3c20d0c5a) (w 0x169c2e1835b10aa 0x11c1ae830b0b56 0x58c30b86f505e2 0x76c34681870596)))) (q (q (q (w 0x108c13d82790c92 0x1c943b886610e22 0x5fe0bf80f2830f 0x1cc415e84910e51) (w 0x3e42a185410eea 0x1bd40a6807f0092 0x1fc0a6817f016e 0x1b8c106862d1172)) (q (w 0x6ec13d86490e2e 0xb2a0bfc68d04ba 0x61c0bf819f82ba 0xfa438881370d7a) (w 0x22439284230ee2 0x5fe06183fa826f 0x104404884810dbd 0xd9437640918816))) (q (q (w 0x61e3a3839d042a 0xf9c15e87b90dd9 0x2440c380ab0182 0xaac0dd81410596) (w 0x9ec135825d0c9a 0x180c29686eb0e3e 0x1b0430085d30e62 0x12fc27085fb02fe)) (q (w 0x199438a869106f6 0x14341f483950cb2 0x1fc05b82bc8183 0x574068805e83f7) (w 0x61c05581fb0c62 0x1a44375871f097e 0x193413583e906f6 0x30413c81bf04f6)))))))) (q (q (q (q (q (q (q (w 0x14b4286825d0376 0x17e2fd87310c06 0x120430d835f0915 0x13d404886df029e) (w 0xfa402f840b0822 0xaac13d864d04ba 0x18042e9850d04d6 0x1be4178883880bf)) (q (w 0x1204245835f0c36 0x102c20884f50dbe 0x1fc0fd88a48123 0x12fc27086030a5a) (w 0x744039880881a3 0x344318819f0d82 0x17c21f84410122 0x180c300852d0b5a))) (q (q (w 0x1c7c25f871509c2 0x3041bd86910dd6 0xaac13d864d07d2 0x143412e81bb04d6) (w 0x17e0448771026e 0x246392850f0da5 0x24604885150d75 0x234202fc08900be)) (q (w 0x592044c6bd0ffe 0x9ac12e81bd0556 0x77a060c39504f2 0x1cc4061839b02fe) (w 0x53e1518854826f 0x12c0b2c18506b5 0x21420d842d0056 0xaa4441825d002a)))) (q (q (q (w 0x12fc26584e10bf6 0x304037837b1082 0x21c200ac3e9045e 0x3f4015c35b057e) (w 0x5fc36082cb0df2 0x1c541bd86910cca 0x1e2025c3950cb2 0x152402586310302)) (q (w 0xdec27086030bf6 0xc4a025c665097e 0x12a037c0c30fa2 0x442f9404b8ee2) (w 0x10fc210830705f6 0xcfc123835b0396 0x1b0417881850242 0x1bac1f4819f0df2))) (q (q (w 0x342008c5e10e62 0x97432681bb029a 0x18c4375871f04f6 0x164c2b885ad0022) (w 0x138430185fb0c02 0x1c54025869106f6 0x12fc3b8805f07d2 0x169a008c0150a1a)) (q (w 0xd74023830b0056 0xb2c0b180fd0c2e 0xf8437a82f10112 0x108c10683950d1a) (w 0xae39287110cc2 0x9ac0df82ab0589 0xac025c15d04f2 0xe5400a801107c2))))) (q (q (q (q (w 0x68a008c05f07d2 0x1aac0cd88bf025e 0x8341ca84f1026e 0x1b3432a84251082) (w 0x132c1bd84e10bf6 0x12a42274015897e 0x1b6423e81b70f06 0x6c4205838908e6)) (q (w 0x45404282af0606 0x14544208015038a 0x13a402f820d07d2 0x17c200ac0110122) (w 0x7e411b80c30f2e 0x22fc11181548057 0xac35e84dd0336 0x8341ca871105e2))) (q (q (w 0x109437a86610da6 0x9940a2402b8cc2 0x13a409283030362 0x12a410881b08113) (w 0x11f44418783055e 0x2240dc838909ea 0xac42082cf010a 0x17c0088091002a)) (q (w 0x3040ba401187d2 0x1b1a00ac50d0022 0x30c33d82450a52 0x1b3432a84250caa) (w 0xac06586aa8057 0x5434a809104fa 0x5628a801107d2 0x9c0d8842d0109)))) (q (q (q (w 0x220c13a827904d6 0x440ba88410552 0x23a013c0150a1a 0x1a540488841038a) (w 0x4428a8015004e 0x16429b81e0802b 0xe6c0858345004a 0x14cc0f4812d0262)) (q (w 0x166c2c882bb0aa6 0x30c0c2817f0e5e 0x6ec388823f0512 0x504212871704be) (w 0x1b4c346827f0c92 0x1a94330826d0d7a 0x185c02286f4804b 0xfa413a8024804f))) (q (q (w 0x9600a80110d4a 0x94015c2750121 0x9600880150d4a 0x54352884107bd) (w 0x1a9401580250022 0xa72008c011002a 0x122a00ac279037a 0x932012c473036a)) (q (w 0x8a407c402b8472 0x17e08880f880b3 0xe62042c58b0615 0x22628b8225093e) (w 0xb1a047c2990946 0x306135825d0556 0x189a065c2a91105 0x23a068c3cb078e)))))) (q (q (q (q (q (w 0x13640c282f10172 0x106c1ad408f8792 0xcc428181850bf6 0x137434d847f0d66) (w 0x1bf400a827504ba 0x14343648703018a 0x1bbc1e084cb0a2a 0x1a0c37f80170022)) (q (w 0x972008c0170022 0x58c162411183de 0x4960218530822b 0x1eba03ec04300f9) (w 0x1dc29240438086 0xbc43c340778106 0x94c03f88a4825b 0x4c609e80f6825f))) (q (q (w 0xe0209bc81309c1 0x36c11a41458f02 0x5d6285872282ab 0xf420c0c1d30bc9) (w 0x122a0c3c37907a6 0x137c453419b869e 0x716439878e8347 0x18420e5c4db0f05)) (q (w 0x440ba41d3894e 0x7861d4830083bf 0x7a607480e105a1 0xeaa0fdc3d907a1) (w 0x1b2a108c4ad0972 0x58416e42138002 0x2ac03981c08447 0x1a720e0c0f701f2)))) (q (q (q (w 0x21641d842278022 0xdc426f80db060a 0x1ec191422987ba 0x11f417f83b480f7) (w 0x136c28085030962 0x125424d839e845f 0x5c2608722846b 0x91e0088722847f)) (q (w 0x98c0d482a70509 0x1fa401b87d28497 0x6143d6424d840a 0x7b60f6825484c7) (w 0x1040c583e501ed 0x158410481b08083 0x9ae26f85608317 0x9b61a783530759))) (q (q (w 0x1a13ec049105d 0x4da13fc413081a 0x122a141c04907b6 0xdcc41e4289866a) (w 0x80e19682028533 0xc4214ec3d70dd1 0xf5437c42af8856 0x25c1c642b58e4a)) (q (w 0xf2409642bb86e6 0xc5c1908418825b 0x69621981a4857b 0xb1e0b0860904a9) (w 0x952157c431055d 0x1d3a0f5c1eb03de 0x1402165c3750f42 0x21e417f42cf8962))))) (q (q (q (q (w 0x137c1da42d19096 0x137c42d430181ce 0xc7626e829a860f 0x1de2191c7d51091) (w 0x10bc0e54317862e 0x89c07741cb88fa 0x136c14d40ef872a 0xcb604f87f8844f)) (q (w 0xc22197c50d0d49 0x1aa101c30b0406 0x7643c1405d80ba 0x1ae27485010606) (w 0x14b404587810f25 0x7662e785b90bae 0xc261d183a70a0d 0x1d5a19ac8990719))) (q (q (w 0xf6c37840d581aa 0x34616f870701a2 0x1c1a0bbc17708ed 0xc7a16fc6ff002e) (w 0x1472049c093013e 0x8fa03ec07d007e 0xe40f0423f897a 0x34607580d08073)) (q (w 0x552047c243011d 0xa7c107415589be 0xa4e11c829283c3 0xbe21a2c4c909c1) (w 0x135c12042f98986 0x4be25f812e8483 0x222191c4d70645 0x2d4020408989aa)))) (q (q (q (w 0x2d61df82ca8083 0xb4c16a81a30bb1 0x8ec26182148347 0x130c1d942cb83f2) (w 0xb56008868e85a7 0x6521a7c3db0ded 0x1c8a0cac0ab0172 0x2643d1435f8002)) (q (w 0x10b4280409980e6 0x614066436f89da 0xc2c2d3850d06b6 0x109438983c305e2) (w 0x18644548663008e 0x3ac106816302ba 0x1f3a066c6f70d1e 0x1c8c06683738572))) (q (q (w 0xcb425c87ca819b 0x36406785c8865b 0xb5c39a871286eb 0xa6433184250782) (w 0xdd42e480210e12 0x2ac01e832d0dee 0x28408185270212 0x13c1f686148043)) (q (w 0x1adc1b8801b1052 0x5840668709070a 0x284082802102c6 0x8641287228037) (w 0xb941ba401b8036 0x8406687090d6e 0x1c8a00dc01b0142 0x33436a403d8a2a))))))) (q (q (q (q (q (q (w 0xf7438480a1007a 0xdcc412401b8036 0xda41b5818c807b 0x1722027c37f0702) (w 0xf439140198032 0xddc00c88ac807b 0x111a00cc3af0c2a 0x64066c41b1152)) (q (w 0x10040b1813b020a 0x1c2426d81610c96 0x138430085d306be 0x153c12284bd099a) (w 0x841e7868f09f2 0x1c8c00d8701007a 0xd9406687508033 0x10040b1813b0132))) (q (q (w 0xd7c38481610c96 0x18042e985fd0b72 0x91425e84cd09c2 0xf3c34784f90a9e) (w 0x6c380803d0042 0x1e4200cc0190e46 0x11c18582e90422 0xd7c38486f71152)) (q (w 0xf3c0b186190d1e 0x6c380803d0042 0x16b42e980cd0e46 0x133412284e10c02) (w 0x36c1ba80fb0d7e 0x1a3c1af87090032 0xf3c0b184bd0276 0x58432584010e46)))) (q (q (q (w 0xf4010801b0e02 0x89c25c87e08033 0x111c174841b076a 0x18042d685d30616) (w 0x11c266824509c2 0x3f437b88a90a9e 0x13e426d801901fe 0x4ec347835f0e12)) (q (w 0xf3c0b18619097a 0x58432584010e46 0xf4010801b0e02 0x5da00cc7230f9e) (w 0xebc01483e305c2 0xdbc25784b1044e 0x198c2fb88190196 0xc2200dc72709b6))) (q (q (w 0x49407c40218cf2 0x136c00a403d81e6 0x336175881c8133 0x20e207dc2e30725) (w 0x12cc01040fd86ba 0xd0c37083b5060e 0xa8c26f80db1176 0x3be07786a48043)) (q (w 0x144434a80990d4d 0xcbc35486a50a2a 0x2052077c0ef0d3a 0x2372022c0450286) (w 0x11ac060410386a2 0x49615c80ee8213 0xc4a0a1c20f01dd 0xc4437d418d838a))))) (q (q (q (q (w 0x22c0e383ed0696 0x12a40b685030916 0x1e240e8847f0c86 0x1d6412e827b002a) (w 0x180c296846b0222 0x9d407784bf0626 0x64c35a41c5848a 0x1c240628685038a)) (q (w 0x211c28a85110d96 0x314286870a818b 0x64e13380ee818b 0x1c020e2c27501dd) (w 0x1f3a0e3c0110a22 0x97635f82050fa6 0x114c2f782f705f5 0x15242e2807d08aa))) (q (q (w 0x106c1ce85c70b86 0x374331813d05e6 0x143439381950a9e 0x8342478491014e) (w 0xf2c12c84cb0dce 0x18bc03a825d02fa 0x814139864b0032 0x12437b40758d7e)) (q (w 0x180c2b8819900fb 0x132c0dd807509c2 0x1c4c12e817d0796 0x5b412c820f0352) (w 0x1afc10280730436 0x1d634780190c5e 0x151c07c813b0301 0x5f412c81990ade)))) (q (q (q (w 0x25e04b882281bb 0x5ce15e81730639 0x86c0b6807d01b9 0x9740c78075012e) (w 0x18bc34783cb041e 0x1c8c35f82050032 0x81405387be80eb 0x78441040dd8e12)) (q (w 0x1afc03a870901ba 0x180424684e080eb 0x13342a085470e6e 0x606152820e81bb) (w 0x63e00c834f0c5d 0x4f406e807d01ed 0x198a03ec2430162 0x64317807d0302))) (q (q (w 0x1a3c1ec8811050e 0x1f603a80190c5e 0x124c39b819d0449 0x6400d40dd8a82) (w 0x18bc05580b10a1a 0x37440a401b8032 0x6c408814d053a 0x1a3c12186f70092)) (q (w 0x1d426680190c5e 0x1c4a00dc18f00fa 0x18bc34786f7011e 0x1d400d87090032) (w 0x1d620087008037 0x1c0203ec42f0d31 0x18f206ec70906be 0x3ba07bc4db0852)))))) (q (q (q (q (w 0x794077413d84b6 0x63e13980ee8303 0x18ba00dc01b01b9 0x101432041958032) (w 0x44062419d87fe 0x130c043879483cb 0x142c0ca420f878a 0x51c14e419584ea)) (q (w 0x23212dc6f70cc6 0xd7c26083670772 0x10741de408d802e 0x1c13f80fa84bb) (w 0x20420480b481f7 0x99e058825a816b 0x3d62c8854701e9 0xb2a139c23b0e75))) (q (q (w 0x3ce11d80f30b0a 0x1ec213ac7bd0315 0x54347427f85ca 0xb5200ac4db10ce) (w 0x1a3400a86850a22 0x104c1c640158d22 0x2c402242998136 0x4441624045899a)) (q (w 0xae62618894854b 0x19ea085c10b04c1 0x5628a850d002a 0x73e23f81cf09fd) (w 0x13a427f802503e1 0x5600a868c804b 0xe4a0f8c43304d1 0xb42130c41305c2)))) (q (q (w 0xdba134c3210852 0x86c07742b38566 0x8ce11980ee8437 0x3ba138c27101dd) (w 0x83405440a18142 0x27604e80ee8153 0x3ba102c20501dd 0x8340bd417982f2)) (q (w 0xaf63f480ee82f7 0x3ba12fc25f01dd 0x208407742cb8f22 0x1c603880ee85a3) (w 0x22fa051c0a301dd 0x3b407742d5841a 0x1db 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8120885333),(1,1805979735667294212),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,9408965508355497320620),(8,2072663),(10,40),(11,16979255381),(12,138550613057660),(13,9298122889584891101305),(16,9408839394919601070233),(17,124807321936022),(18,631425893670504620832362758300),(19,79172890468361),(20,1135026966690889852),(21,3825655861),(25,3991994022093203357795497823688881586068332548),(28,14564253847),(30,67962460577096589955951829604918042644),(31,693273021577830168732083888135),(32,19608202243916197124102777795615334407),(33,693273020434118525363209576453),(34,2454458790730027837909815223590929),(37,139101174227097),(39,56494542842844045061542538519756570630),(41,2150158270771006118234128973406212),(44,1785050137593111662507816745336840),(45,139654889193593),(46,62870636594538024132509831),(47,217894373831218552184353488904),(48,113260906135695),(49,1148539963052384409),(50,140202632208556),(53,1148557009710989532),(55,299609902510841778938254368799),(56,968358592548855860),(58,1135023662652170269),(59,15089733919008555704326),(60,1144053406526062620),(61,14647097636781151133702),(62,1148540514956050552),(66,1785050137593111662507816745353224),(68,2089306092919755653615272073674774),(70,186922815889428),(71,3800421132487614603289),(72,2080960),(73,959380530352267398),(74,959367336615452819),(75,9298118379386046562428),(76,140204712845505),(78,84122639835188),(80,117108257234996),(81,97867072053300),(83,117110136520837),(84,7822122130718134927413),(86,2150098843603716468584700197396484),(90,20771540409080593310691008480488431641),(94,12101460469257412616209),(96,1139540462057152705),(98,14362288214),(99,1148555358832697527),(101,140201625657503),(102,12101460476954732470280),(104,14362026009),(106,7969961819875954598024),(107,76167972019532010070442038),(110,138552828133500),(111,968361341193584760),(118,9408663720446252744756),(119,1474612),(121,309511608218757147048789852180),(122,93997229354209715719143432),(123,1148538315999994006),(125,65894427121817113412665477),(126,12101460469257546833937),(129,1630351),(132,139102181253313),(133,124826092160020063264694301),(135,9371815253445391384600),(136,16980123825),(137,1071986468653228208),(138,869299193499558033),(144,13208364209364596613161),(146,140200685862964),(150,99135717629532080812924953),(151,299617156065606323433506021398),(152,693273020434019439573867872264),(155,2454463750953219119042885543165960),(158,106115154313268),(159,869295345141801113),(161,12953436212),(162,6896781871368011104488712133058580),(167,1148524020132798487),(170,7932955736241568268441),(171,106111194005532),(172,103366958029716727928602697),(178,124825391327875845084078121),(179,93096623153727417405054996),(180,623987674226953477861527462021),(181,140202632265839),(185,5172638437512023399232252767617180),(186,16912474232),(187,1017926228882399405),(188,11074052148),(189,94569074032693),(191,8376890210369236453171560085528607),(192,1148539963723669556),(195,5973385241),(196,108210298300736562694332463),(197,9076667379610174193814),(198,299617156065646869026036949030),(199,12953296948),(201,12953542708),(202,106115019825176),(205,1062963875161890992),(206,116558702551133),(207,1139516820879040665),(208,9335047910077265846336),(209,65289927048272686871511094),(210,9408947481310657765533),(211,1769972931565568044),(215,7969952812676565639318),(216,12483674284),(220,1139532216055480440),(222,140200686117036),(223,106115691282591),(224,46527969778375318000805243712182624264),(225,77075773310452154306338839),(226,16980123700),(227,116556353429588),(228,3813588059840100953665745196412329075820142596),(229,140204712845519),(230,869295345141809302),(231,9408965512754483560623),(232,1387175209375014932),(233,1130522268155822230),(234,89765988985562362099695624),(236,106691983621979625495109661),(237,106115691372716),(239,8523808855),(240,106115691372725),(241,14610298719827592028177),(242,16980295801),(244,968382234062151812),(245,12953313437),(246,106114751635601),(248,1148553159339507871),(253,14227808281),(256,1076464776828543126),(257,812186592009603544775428997124),(258,12282388532),(259,8191327264457945718919),(263,12544348967910376906777),(264,999917878962077875),(265,963875881494421568),(267,762606125114837128110189740037),(268,689132664657707060),(269,97867541938228),(271,824246153117728888),(273,106115154288793),(275,1148539965200146604),(276,968391030155190406),(277,104465886920854),(279,9408839394919399473286),(281,1107989974219931700),(282,12618126937555850543126),(287,7852449877),(288,299612622593791787319033012246),(291,8322482263),(293,1148556456263803036),(294,1148524020133961863),(298,12953436317),(301,693322590156178280016605552662),(302,12618104421207048380438),(303,16979968052),(304,972894631258988692),(305,767558491468895913001538101270),(307,5679698658559412469903730342617113),(308,1148553159608303831),(309,7932969247040450429078),(310,1076479072627450006),(311,1148553160883183793),(312,12953428020),(313,2393542229418190921537392270819348),(314,74356059205296692323942550),(318,732891635790277066021579030553),(319,972895731307413637),(320,11363577186163427287069),(321,2454463750952665716725622528745492),(324,1071986467445186736),(329,93696437024583479422476329),(331,702645112807268373),(332,7969952822025635733657),(333,1148553159809441964),(334,84627500849882925092773910),(338,139101174481056),(341,12953534641),(342,140200551833772),(343,1004420928699408543),(345,1148553159608033439),(346,17046683737),(348,11363757330148522106900),(349,990910679572979859),(350,1148524020133707828),(355,1148524019664003225),(356,71334740861516989099909265),(357,97866468073524),(358,32039670540121858879045636),(359,1148553159809589438),(360,968378385771446324),(361,93091900048575593386844185),(362,105564861595701),(366,106115154313373),(367,139102583947384),(371,116561924366468),(377,1148539963052540076),(380,93091900048575593386975273),(382,1148538315932745878),(383,13826056326),(384,8191322758108935544991),(385,1139548159443722414),(386,999917329071923353),(390,89464975227449398050234376),(391,130855843791021),(392,119861063303365),(393,1693419986250817589),(394,15053020595190753755202),(395,139652943683742),(396,112709740839044),(397,122609909473438),(399,113809252466820),(401,886458763679823073326479589383),(402,120406322233476),(403,968391028141875336),(404,139101173907484),(408,13872496543861586698281),(410,66498779337617298539855896),(415,11437445230550093045801),(416,869278299288141848),(417,1148524020133937302),(418,13872496542763081990200),(421,140201759989950),(429,15237474527328594370598),(431,138546787311701),(439,1148553159608090783),(447,12544200349672429617172),(449,15237762762653018284105),(451,1148524019664019609),(456,990910129817288852),(459,1130507972356915350),(464,31133049917339088586006553),(470,999917878962077846),(500,729175),(501,124826092304153396034289690),(558,11363446580124294914068),(560,1837514832556367876),(562,11363446580123690835993),(564,200118431744044),(578,139654017376430),(611,17046642807),(616,38387674831768577091616788),(641,140203706269886),(652,1751936540138848260),(654,1787965337157812228),(655,32947139699609123953328172),(656,32038895664264827462058000),(657,1823994134176776196),(658,1842008532686258180),(661,3514653),(662,3547445),(663,124825944559043676800860182),(668,3547409),(676,3547417),(678,3416349),(688,9076667379610442629270),(694,3481897),(696,3547433),(700,1819512527466643500),(703,119860593524856),(704,11437274089914821238809),(713,3547447),(724,3449161),(725,3481929),(726,3514697),(727,974935),(728,14610298737421724516418),(730,864771401797632064),(732,3416405),(733,3514709),(735,2393611563733162676467502080507924),(740,1134987379439861884),(741,1143994578694602878),(745,3514721),(746,963850593599782998),(752,3383655),(758,1765480330611507246),(763,623997346740324037168890609694),(764,36574359871289835611430932),(767,13023797676791516676104),(774,3416445),(786,9408979006508787810424),(819,16980336853),(831,869299739899117598),(854,67),(855,13208332681418425950249),(866,1004420928095117432),(876,981897982156210240),(880,1148524020133838998),(882,80273342496888),(920,3383639),(921,12654862795317325643784),(923,3383607),(924,2547993),(928,16980590812),(932,9335115471769868869780),(934,140204713017564),(936,9408839395470833500310),(938,139104798736604),(940,17114833116),(942,9408965512753074151583),(944,1148518521434792086),(945,1148518522240098454),(949,968374535333118072),(950,7969961814377993674887),(954,3416373),(957,12618117933655130685462),(958,1139529467276443853),(962,9076798001594171441302),(964,11363716797751875772452),(967,93696104730989123407880230),(969,12544182333624451244061),(970,102763306875727848363696148),(972,139650191532151),(978,1784990708914369599442120798814216),(980,102763306749625409193877524),(985,77078097771412606093090966),(986,129755526881444),(989,2150128559605231334346751075393563),(994,1107994922022486151),(1003,99135164195684672134782993),(1004,138004548583588),(1005,15200513477489243766792),(1015,819738703118671913),(1024,100059383767081),(1026,83566709350441),(1034,2454463750953219119042885543182344),(1035,1148557007630295199),(1036,9298163434072474353694),(1037,99135164195684672269000729),(1039,693273021061321334668216442900),(1042,16913006713),(1043,767558489734897463723427094553),(1044,76170370389032406965518484),(1045,1139532215585316984),(1049,1785005566613209172068741805162504),(1050,1148536114761842847),(1053,138000857333908),(1055,1148555360443285679),(1056,140204712829133),(1058,729113),(1064,16040648838),(1065,3088737),(1073,74356907868128918732193926),(1077,9076770979996407218326),(1079,103366958029716727928528918),(1082,990910679573217413),(1086,140202632265903),(1090,9076770979996205965462),(1091,5152341173232510891605297156309142),(1092,972894631594926228),(1093,140202632405182),(1094,9076798002144061571207),(1095,9076770979996205637767),(1097,1130525566757953671),(1100,977398225181523992),(1102,1144036915731349662),(1108,138548129792081),(1117,968389931113570457),(1121,14610298740171107565634),(1126,2150190453584401461496005454520324),(1129,968378385771577497),(1130,13826056359),(1133,7969714099905612619911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612793,get4 s2612793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3ba0e0c1c101dd 0x93407742bb8576 0x7860f080ee849b 0x3ba0bbc17701dd) (w 0x6407740a7814e 0xb8e41d80ee8033 0x3ba00dc01b01dd 0x6540774097812e)) (q (w 0x96106802481df 0x15e20cac0c50e0d 0x14fc064828b0522 0x2b2001c0030a46) (w 0x2b60fc82250526 0x85a064c0f50449 0xa3405640f58106 0x5c40b7823b0f1e))) (q (q (w 0x92c16181dc815b 0x1e120d6c1ad050a 0x61c40f41dd89b6 0xcdc2bf41878dea) (w 0x144c391420d87da 0x1aba11dc011042f 0x164c2f082210942 0x492110c6030bf6)) (q (w 0x10a427e424b82c6 0xd7a142c4db09da 0x12b410d4017802e 0x61426b82208437) (w 0xa1c0b581208443 0x5ae2fd82210bc2 0x63a110c1df0e49 0x5c3168297041e)))) (q (q (q (w 0x3b40778724851b 0x88c32440ed81d6 0x1cc14680ed0116 0x5642e085b90f2a) (w 0x5c1b384250e22 0x435e823f0776 0x142c13c872281db 0x82c2b083430e4a)) (q (w 0x3be06d84df0dca 0x19c0f1828f0215 0xdac16d80570a3a 0xdfc02784a30936) (w 0x173429c85b90f26 0x109c22385d70b9e 0x1004045835d098a 0xbb40274057808e))) (q (q (w 0x17442dc85a90616 0x106c22387110b9e 0x11c02b87250042 0xf3426286e30d1a) (w 0x185c1ae813b003e 0x1924200808b02c6 0x15c392402182c2 0xbc02686e10c2e)) (q (w 0x50405481010d1a 0x243718379023a 0xb74324404d803e 0x36c0778021009a) (w 0x7340c54021879a 0x1c9415182c4809b 0x9e40da87230a16 0x13606d84df009a))))) (q (q (q (q (w 0x6a415f81910455 0x13fc3924067800a 0x111c17a85fe8153 0x11c054842700ae) (w 0x1c440eb84b30d1a 0x76c0c585610456 0x19241ae840100ce 0x4ec0b181610c2e)) (q (w 0x1b8c06d8021009a 0x512010c3cd09be 0x13626287750b72 0x3b435e80210e0d) (w 0x4a43c740218e2e 0x60c05f822480af 0x7e402b822480cf 0x2a6008870680af))) (q (q (w 0x1c9205fc3370831 0x16a076c7230a16 0xab427f405b8a1a 0x4060c2871081df) (w 0x1da085c18f0c91 0xc4201ec03d007e 0x6fc099403f885e 0x221421c803502ba)) (q (w 0x4a606c888d0762 0x13e262807b009d 0x1ee37a886f0e0d 0x51c058829504e5) (w 0x142c00b413389a6 0x67403a864a828b 0x1240ea827c80eb 0x57e0af82c48307)))) (q (q (q (w 0xb2a0c5c04d0bf9 0x27423f84ff0966 0x6d617184fe833b 0x6fe06d82a305a1) (w 0x14440e6c1c50031 0x75e28685ca83ab 0x754392850b0399 0x33c06c86e4839b)) (q (w 0x8444288506819f 0x1426d82cb0966 0x27613881bd013a 0x27406782cf0ea1) (w 0x27613881bd09b6 0x40c01881ad020d 0x13fc25881d3111e 0x136c067831908fe))) (q (q (w 0x9c40de81c50286 0x10cc08c807100fa 0x2742148193031e 0x6f40a184db033a) (w 0x9c4113409d84e2 0x147c3dd83ea835b 0x79c16d82ed059a 0x11c0cb87d70616)) (q (w 0x13cc00a8711030a 0x17442b8860d0b52 0x111c2eb85cf0b9a 0x185c171835d02da) (w 0x138c092824b01fe 0xedc20287170d5a 0x504195841b0982 0x3fe0dd883f003e)))))) (q (q (q (q (q (w 0x1c407f819d0dc9 0x10a403e86610232 0x1bd437f81ad0866 0x19240de809d07ba) (w 0x9c40c981430032 0x1af426d81c5031e 0x7540ca81cd037e 0x1c60b188da8033)) (q (w 0x27618d834b06c5 0x122c226821b0369 0x92c23f887d013a 0x641ca8143037a) (w 0x64c155838704e2 0x71c10c409d839a 0x28600c809d0142 0x1bd207fc0010e49))) (q (q (w 0x46605080190002 0x4330815d0249 0x51407f8159084a 0x1cc04685b70e62) (w 0x2841dc8367013a 0x62046c1190032 0x28404687110002 0x14ac02b811e8003)) (q (w 0x76c13c87268033 0x137c447822b0a22 0x15e06c87250d82 0x1af428888410d7d) (w 0x223c442800b0dc2 0x68c06c84db01ee 0x144433386be811b 0xb04242830e813b)))) (q (q (q (w 0x27411581db053e 0xc0c391409d820e 0x1af4115850b053e 0x22741b183ef013a) (w 0x21ac44283170872 0x23402b888d111e 0xc9c0d180d900e2 0x143435e409d81aa)) (q (w 0x23402b809d09be 0x6202bc3270346 0xae42c185870e6e 0x101400a802b030a) (w 0x414039813b0002 0x35433081af0c92 0x41c02b871109ae 0xcec3a6401981b2))) (q (q (w 0xe2c33384390016 0xd3400c87230372 0x199c21c401981aa 0x142c27a87228057) (w 0xd243a080c10e4a 0x1c9428587230056 0x6443581d309b6 0x1d0200cc0d901aa)) (q (w 0x1c9428587230372 0x643a88893040e 0x1d0402d401981b2 0x6406c87511126) (w 0x45c25381288057 0x16c13c86670e82 0x23407b803e811b 0x3640d780d5064e))))) (q (q (q (q (w 0xfe015838b0032 0x227420c83490211 0x6bc06a83ed062e 0x214c223408d81b2) (w 0x22a437b83d509c2 0x10bc00584110a22 0xfc1fa83ed011a 0x41c09d80710836)) (q (w 0x8f425f84cd01b2 0xfe00080570032 0x15e208840b0015 0x1d44103802b00b6) (w 0x6606c8019007e 0x172400880990ba9 0xc7c192857f03ae 0x1454372402b8632))) (q (q (w 0xd02015c02b0b6a 0x14340ef403f8002 0x2361a4820c80e3 0x5a04ec4dd0565) (w 0x29407d40a1841e 0x35626d8268814b 0x9f207bc2a7107d 0xf0406640fb8486)) (q (w 0x41626d81f0819b 0x3ba07ac24f01e9 0x93c02140ef89ba 0x41e26281d88087) (w 0x632084c4590a3d 0x135c0204117899a 0x2d605a80168083 0xf2022c3db0089)))) (q (q (q (w 0x90c0c1403d849e 0x49612c82828233 0xaa001c6ad0005 0x784119402b8a22) (w 0x209c0ff85208253 0x180c2c980450b02 0x1e22022c3db09c2 0x113a0a0c6030a5a)) (q (w 0x50e0f9817b0912 0x8ba015c02b0dc9 0x4ec09e41458552 0x1b5209dc4dd0382) (w 0x4f612982570036 0x18ba02ec1ed00b9 0x218c43541638022 0x143b680188307))) (q (q (w 0x15c3aa418d86e2 0x15e1b8888d040e 0x15c21c83530225 0x60a02bc46b0222) (w 0xc4435411386e2 0xd1c0cd402d805a 0x60e26d81a48063 0x13dc12f8337039d)) (q (w 0xa120c9c4e908e2 0x64c12f86d908fe 0x65e04c81cb09b6 0x62e128818b0689) (w 0x1b341e7808b002a 0x18ec1fa840b0d92 0x2640e587590342 0x62a0cdc197097e))))))) (q (q (q (q (q (q (w 0x1b3400a818b897e 0x210436483cf0116 0x18ec1fa819b0db2 0x2640e587590342) (w 0xbfc17e4099832e 0x264062419781b6 0x113a04cc5150022 0x5ec062c46d0512)) (q (w 0xa14257842f0016 0xa9c23f80f710fa 0x9540ab827703de 0x136c0028825023a) (w 0x144404c837901ba 0x2040a68124823b 0x22c0c54081897a 0x1c4c2648081007e))) (q (q (w 0x1d41e786f7002a 0x144408e864b06f2 0x4e203ac099104a 0x13bc0ee811b006a) (w 0xaa40c1836f01ca 0x2433185f71032 0x10c230403589b6 0x206c0968445007a)) (q (w 0x4fc13a403d85e2 0x16b401e816302ba 0x180c300832b0a92 0x27407183310016) (w 0x132428884dd049a 0x10e1e182a90196 0x38e0b5841b02c9 0x23c01f83130bf6)))) (q (q (q (w 0xbc402186bf048a 0xd40ca83c30dee 0x1b9c412850d0cc6 0xd600a85110e02) (w 0x35c2fd83830dc1 0xfc03783310d7e 0x10941ea84c902c6 0x4f41d0404385e2)) (q (w 0xe42021c1950086 0x2c037c3110826 0xba417e81dd085e 0x149432585a10406) (w 0x20c03f80ab0b5a 0x2054300807300da 0x1b9c25f8331024a 0x12412c8701003e))) (q (q (w 0x1504249852e803f 0x614058825b102a 0x12400f824d0d7e 0x49c2648259028e) (w 0x122a00fc6f707aa 0x11e404d80bf0286 0x11b4444838b0892 0xc4417486af0242)) (q (w 0xec42f086bf0016 0x17ec0c680d5110a 0x18bc19883dd01b2 0x136c1b8801f007e) (w 0x2437b83d50086 0x1c4c2648701000a 0x1d400a8713006a 0x7e04c88250a22))))) (q (q (q (q (w 0xbc41ad814f0ef5 0x10940bf86bf0dee 0x9441a285fb0e62 0x1b8201ac4bf0786) (w 0x10e069813f0322 0x1bdc2fd82f101c5 0xd433180430d7e 0x94425f83c3068a)) (q (w 0xd60b1803f0e26 0x15242d6803d0275 0xf602486030c02 0xcac01e83310035) (w 0x1374065836f0052 0xe8435f86630cfe 0x132c3738713011e 0x65401a813d0786))) (q (q (w 0x2642868825003e 0x144404c86f70a22 0x164c05582628037 0xf7430186bf0226) (w 0x18bc12883310452 0xd638984c9007e 0xf633188190289 0x12fc12080450156)) (q (w 0x6cc0c284c90e36 0x15c4186818901f6 0x17ec2f082590092 0x99a021c6030b26) (w 0x9c40824045824e 0x10c022866300db 0x96438986030a92 0x112021c4db006a)))) (q (q (q (w 0x1b433188270e72 0x10c1a283310926 0x96438984c9030a 0x20a2021c4db006a) (w 0x8cc0c78429074a 0x136c19880970302 0x11615184c906e2 0xa420982e10721)) (q (w 0x1fc21784290c96 0x2ac03982bd045e 0x198c0a3825b01f2 0xf2036c2a304b2) (w 0x1524036812701ce 0x10c35f80450c06 0x136c38980350092 0x1bda01ac7010dee))) (q (q (w 0x143400d803507aa 0x7c04c88250a22 0x12cc07b81908037 0xa8c46980db0686) (w 0x11c30c403589b6 0x122c0b683610332 0xa423680c50dee 0x13fc28184af085e)) (q (w 0xa626d826f050a 0x127c3c982550c95 0xa423c847f08a6 0x15c42dc85e1050e) (w 0x180c2fe85fb022e 0x13343898345030a 0x18bc12880350d7e 0x37425e83cf007e)))))) (q (q (q (q (q (w 0x60c331402986f2 0x4dc04081470c96 0xf3c04387130992 0x9641bc80dd097a) (w 0x132404040358092 0x1bdc01a81570e26 0x2094288801b0052 0x6e00a801f0132)) (q (w 0x12fc11e81410625 0x4c0b78002803f 0x74400f80bb00ce 0x1c7c152815d0cca) (w 0x7e43cc825101d6 0x98c14380010d82 0x180c08b85930a5a 0x12fc38a8345030a))) (q (q (w 0x4360879904a2 0x16c00880150dae 0x143428a801b056a 0x22c0c587148023) (w 0x221a009c2b50802 0xdc41ee83050cce 0x137c08780130e06 0x4410e819f01b6)) (q (w 0x7940758001002a 0x16c28685150dae 0x53403c40118036 0x7e1a483b48027) (w 0x7e4055826b0d81 0x1fc2fc812f03ee 0x9ec3268279098e 0x7940e28013056a)))) (q (q (q (w 0x18c428a86d700b6 0x46286801b0022 0x3400580070055 0xdb407a81c8800f) (w 0x1b22005c1590946 0x21441d5400d8426 0x140428184b11126 0xa14003401389b6)) (q (w 0x3a00dc1cb0326 0x3e0d482b10402 0xa620f804f0b61 0xbe201ac2a30229) (w 0x11fc12f403d83f2 0x2a00dc4db0036 0xed2005c049019a 0x46a01bc8d5006e))) (q (q (w 0xe417f81390012 0x27c13f40098206 0xc040c180088073 0x13b426d829b0356) (w 0x140c23e8013018e 0x3c0c840098546 0x20d43b084b30076 0x4c2007c0e70602)) (q (w 0xc441c840138162 0xfd43ac80908077 0x210403e403f856e 0x242021c4db00d6) (w 0xfc10b4045856e 0x13e04d8334807f 0x1b4a007c433001d 0x30202dc03f04f6))))) (q (q (q (q (w 0xc440f48031003e 0x1d040b384eb05ca 0xdc41fa846b0222 0x3e42a1877509be) (w 0x1b4c37a88450092 0x19240a6807f007e 0x7e402862d00b6 0xabc06f80310769)) (q (w 0x1d5427582e50622 0x11ac088874102ce 0x150c3ba805b86e2 0x12409980f90cc2) (w 0x1fc0a686f5108a 0x7c35e827b0c92 0x18b401f86d307ea 0x1c9200fc015100a))) (q (q (w 0x7e1fa801f0086 0x7c37f84010651 0x17200fc03f0da6 0x1560ad836100aa) (w 0x3ca02ec01f02e9 0x1ae058831500ee 0x1ac17683570109 0x51c0fc80b10082)) (q (w 0x1ae13b82268083 0x85423c84990065 0x1dd42f084ff0892 0x1504151844f0fb2) (w 0x5b40b781710a86 0x10402f80f90d7a 0x11b401d871100e6 0x130c371871705c2)))) (q (q (q (w 0x211426d83f90806 0xffc37f86f50092 0x60c330814707ea 0x1014324803f0da6) (w 0x1ac03e8429085e 0x54402803f0da6 0x1c9420286490c5a 0x7e00f872300ba)) (q (w 0x2212019c2c90c2d 0x21d41c58311019e 0x192420086ff1132 0x9ec3aa84b109d6) (w 0xfd41ca846b0e82 0x7c39186d301d6 0xdc4027403b807e 0xffc20286ff0c92))) (q (q (w 0x3ac1fa83950076 0x10cc004401f803e 0x10a004c50b0e4a 0x1d6201dc1cb0372) (w 0xfe39181cb1056 0x1d72020c5130122 0x2b408c404389b6 0xc0426786bd030a)) (q (w 0x6e436280310e22 0x11ac088805b0822 0x150c3ba86e30e2e 0x12407c85410e6e) (w 0x13e01d872506e2 0x48c0b8810d00a5 0x11742a6805f023e 0x1fc07c85430eea)))))))) (q (q (q (q (q (q (q (w 0x111c1ac835706ba 0x1c940278661084e 0x1b8c38b801f0076 0x12407c85490bae) (w 0x1bfa027c07f029a 0x150c00f804f009a 0x1fc0a6804901f2 0x11541778518809f)) (q (w 0x43446685eb0212 0xccc330871108d2 0x1af427983710012 0x12840fe81710dfe) (w 0x47c0918499093a 0xb4c232804d0572 0x117402787230986 0x15343ba860d0bc2))) (q (q (w 0x12407c85430a82 0x1b8c38b801f0dea 0x2014369807f029a 0x263168649002a) (w 0x13e0268543030d 0x244391803b0dfe 0x7c00482b70a26 0x1fc0a68015100a)) (q (w 0x18b4422862d0c92 0x14e369827b0013 0xca02dc06b0011 0x11b4170835506ba) (w 0x106c03e84470826 0x211437a801f00b6 0x240c18661028e 0xce2a485d70c5a)))) (q (q (q (w 0x124422880501f2 0x19840a380150dea 0x2428587250306 0x10bc445405b8c5a) (w 0x31c46a839680bb 0x1ba035c2a303ba 0x174035807d0852 0x2ac05886bd0546)) (q (w 0x544028033053a 0x60c33081470dea 0x16c039862d0012 0x14c391850b0e4a) (w 0x51c02740338da6 0x142c39281830cc2 0x1bfc043827b0e46 0x201400f86d30066))) (q (q (w 0x18b400a88450012 0xcc15b80408067 0x7ac32440098012 0x3540b480ce8067) (w 0x3ac44c83710226 0x22020c4db072a 0x234245404b8096 0xc43a4826d075a)) (q (w 0x4442358093019e 0x15fc02580570072 0x13e436986670efa 0x3ac37f889906e2) (w 0xc60ba83950012 0xc8c22a82ed0599 0x1e4c16d82d9093e 0x178c2c385bb06fe))))) (q (q (q (q (w 0x7e402682810b1a 0x6141e6808b09ae 0x13600a88010097 0x192438b801f0062) (w 0xc638886bd0dea 0xe4020802d0031 0x3ac44c837109b6 0x1b4c004803b072a)) (q (w 0x1bfa00cc0310e4a 0x7c3888019009a 0x1af437a86490e2e 0x22640c682288033) (w 0x3b2016c0eb072a 0xa8445d819f001e 0xb437f80210cc2 0x64004821d0dea))) (q (q (w 0xec048400f8da6 0x144c3918019856e 0x1bfc02580148043 0x1bd438b801f0042) (w 0x1c4400782370c92 0x85c00c800e8043 0x121c0344019801e 0x1840c88617005e)) (q (w 0xcf4223815506ba 0x189420d808d0412 0xab403280ef0362 0x72c2748009003e) (w 0x1ed2016c759102e 0xbf400287c505ce 0x36c26f857f032e 0x13ec01b8190800b)))) (q (q (q (w 0x12dc25a80230462 0xce419b844f004a 0xb5401681b7000a 0xadc0e5846b0eb2) (w 0x137c06d804502a2 0x41c00480210d7a 0x1bd41e680150492 0x192400c86ff001e)) (q (w 0x5d2002c00f042e 0x3e00286d304f6 0xb6417a82ed0051 0x174c05e830b088e) (w 0x163c2c885b90b56 0x5241ae80470b1a 0xf40b880028033 0x175c2b8852d0332))) (q (q (w 0x19c09580bb088e 0x52400c833f04c6 0x7e40c2804706ba 0x7d4163400389ae) (w 0x1bfc001c0030c2e 0x7c1ca83b707ba 0x198407587170dc6 0xb7440086bd0306)) (q (w 0x9ec391800902c2 0x9dc14d4019800a 0x136c1b8829900fa 0x1bfc1e680028043) (w 0x9ec39180190042 0x198416e86bd1002 0x5400787250306 0x7c1ca86d302c2)))))) (q (q (q (q (q (w 0x2407587170dc6 0xe37a8711000a 0x144c01f4009808a 0xe0048003000a) (w 0xc002c2210e0d 0x9c0a580f08013 0x91c383400f8c2e 0x7e00180a88033)) (q (w 0x1c1c316808f0029 0x13ca010c6f50006 0x8d402884210212 0x1cc4091825d00f6) (w 0x150c2a0854d0c1a 0x3443718617001e 0x101437a870705e2 0x7d40af400f829a))) (q (q (w 0xaa42618003001e 0x32c04e857f0656 0x1af4019862d00fe 0x7c39180090042) (w 0x1b4c38387110b5e 0x6e40b3400f8006 0x11ac09682d70182 0x15141aa87750b56)) (q (w 0x53407c80590a86 0x34413d864900fe 0xc38382f10da6 0x543168049100a) (w 0x2a010c6f50e22 0x1dd439885ab1186 0x150c2a085450a3a 0x16407c817106b2)))) (q (q (q (w 0x124178814d00be 0x54c02c400b8986 0x1b9402a861706ba 0x13741b780a50afe) (w 0x192404a80050196 0x34438b86e30016 0x1c1c17883e10542 0x18b402488050006)) (q (w 0x9842bf400b8dea 0x1406584dd06de 0x2c039807f0c92 0x16bc1f082a10c5a) (w 0x1c8c38880030e0e 0x2bc05b80150042 0x18b400780b90d7a 0x1600186d30e0e))) (q (q (w 0x106c28084b30385 0x1c9439884dd02b2 0xffc05084d10b6e 0x21c26280b90d7a) (w 0xbc400b83670c5a 0x1bd438880030e0e 0x2e435e82a101a2 0x1b4c383862d001e)) (q (w 0x1600180050dfe 0x1c4400a88050741 0x1c1c00286610c5a 0x85a002c0030dea) (w 0x222002c005003e 0x2e0fc8239030a 0x1c4417880630d7a 0x1c1c20d84230e4a))))) (q (q (q (q (w 0x1ea007c0050006 0x11c1ae82f10e66 0xe1c0fa86170e22 0x1400780710e4a) (w 0xc38383e90dea 0x7e0fa8034801f 0x16ac00f80fd0c2d 0x1ec00585c30d7a)) (q (w 0xfa437a800505e2 0x1c9438880030e0e 0x3c330842500e2 0x1f6a005c0030e0e) (w 0x52007c2f106b6 0x1f6a005c6d30016 0xd7402382f102ca 0x99438881350836))) (q (q (w 0xaa40fa82ab0c2e 0x19840ae8009070e 0x1bd405580050186 0x86001870707d2) (w 0x1c44023835d001d 0x5f428086170836 0x1374151801f0966 0x1af400483430dc2)) (q (w 0x1c1c37a83e90042 0x2ac36980050006 0x1c1c11d80150016 0x1582001c0110006) (w 0x1626f80e10416 0x1c8a004c0030389 0x6c048400b8022 0x7e001800b001f)))) (q (q (q (w 0x2e00f80090015 0x2e00580110031 0x1b4a00cc0110c59 0x144c005401f8022) (w 0xc00086d30043 0x42a000c0190022 0x4401086d30006 0xc4425781768033)) (q (w 0x10c082836f000e 0xc26d82a90196 0x69c17685ec800f 0x12840d986af08a6) (w 0x17842b6822501f6 0x1514148828b0e6e 0x4c41987a50a82 0x1c9400386610162))) (q (q (w 0x2c28986d30a16 0x53442280490e2e 0x61426b80010032 0x1c4400a80110dea) (w 0x1c42003c0110e0e 0x1c37a8015011e 0x52003c0110002 0x1e00080070486)) (q (w 0x9c42b080a70ed5 0x81426f80210da6 0xc00380110d7a 0x1b940b982ba8027) (w 0x1c9415e824d043e 0x63c13883e10a16 0x29c00980210da6 0x1af4102800101d6))))))) (q (q (q (q (w 0x2c27880070022 0xc0c740078006 0x1c8c00787068017 0x2c3698513002e) (w 0x4400180070dfe 0x1c8c00d8706801f 0xc00386ff002e 0x4e15b85130122)) (q (w 0x209c05587b30cc1 0x128c24b83650192 0x16e439b84db0f52 0x2d42a185410e0e) (w 0x1fbc0c380490202 0x13042858725002a 0x1bd41f180090e46 0xa5c0a680130da6))) (q (q (w 0x7ec075800f0c92 0x1af400386ff0002 0x4437f400f8022 0x5600182048027) (w 0xb2a00cc00302f1 0xc0c0401b8006 0x9600180a28047 0x9c2013c00303c1)) (q (w 0xc09440298006 0xb616f80dc8007 0xbe00380ff0025 0x5d2006c00d0da5) (w 0x8400886d30012 0x1f423687d88013 0x8b40c8802301ee 0x6c00e8019004e)))) (q (q (q (w 0x137c00180e90056 0x3c00a8029000a 0x65400f80110e4a 0x16fa001c0090042) (w 0xa5c3248409084a 0x1b4c33080b30016 0xefc00b823f0022 0x1c00980030b5e)) (q (w 0x1600080eb0042 0xe5401080070019 0x106c179400b8006 0xa5c32484090b7e) (w 0x1d8c0e1821f004a 0xefc11f8009005e 0xa400886ff005a 0xc1ca85af0016))) (w 0x1c00080eb000a 0x10800f002a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h48 h64 h81 h92 h94 h112 h114 h116 h120 h122
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u120 (R u116 (R u114 Z2674 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2684 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2685 114) 116) 120)
  have u84 := (R u120 (R u116 (R u114 Z2686 114) 116) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612793 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1251 57),(R u48 Z2342 48),Z3863⟩,⟨Z472,(R u94 Z1546 94),(R u120 Z2842 120),(R (R Z4022 u84 84) u100 100)⟩,⟨(R Z612 u92 92),(R (R Z1815 u100 100) u115 115),(R Z3260 u128 128),Z4122⟩,⟨Z943,Z2140,Z3560,Z943⟩⟩,⟨⟨(R u1 Z90 1),Z1363,(R u48 Z2387 48),Z3923⟩,⟨Z501,Z1585,(R u57 Z2927 57),Z4044⟩,⟨(R Z695 u30 30),(R u101 Z1895 101),Z3323,Z4161⟩,⟨(R u21 Z1046 21),Z2195,Z3641,(R u21 Z1046 21)⟩⟩,⟨⟨Z150,Z1400,(R u64 (R u48 Z2445 48) 64),Z3950⟩,⟨Z530,Z1640,(R u57 Z2952 57),Z4064⟩,⟨(R u48 Z781 48),(R u37 Z1960 37),Z3432,(R u48 Z781 48)⟩,⟨(R u21 Z1132 21),(R u48 Z2228 48),Z3718,(R u21 Z1132 21)⟩⟩,⟨⟨(R Z352 u69 69),(R Z1470 u30 30),(R u101 (R u85 Z2736 85) 101),(R Z3978 u124 124)⟩,⟨Z554,(R u114 Z1755 114),(R Z3076 u52 52),Z4092⟩,⟨Z815,(R u120 Z2053 120),Z3496,Z815⟩,⟨Z1187,(R (R (R Z2274 u100 100) u112 112) u124 124),Z3784,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1274 121),Z2348,Z3871⟩,⟨Z476,Z1559,(R u120 (R u116 Z2898 116) 120),(R Z4028 u84 84)⟩,⟨(R Z617 u92 92),(R Z1842 u52 52),(R u64 Z3265 64),Z4131⟩,⟨Z954,Z2154,Z3570,Z954⟩⟩,⟨⟨(R u1 Z103 1),Z1367,Z2420,(R Z3933 u115 115)⟩,⟨Z510,Z1589,(R u121 Z2936 121),Z4049⟩,⟨Z736,(R u101 (R Z1904 u69 69) 101),Z3335,Z736⟩,⟨(R u85 Z1060 85),Z2205,Z3654,(R u85 Z1060 85)⟩⟩,⟨⟨Z161,Z1405,Z2488,(R Z3958 u124 124)⟩,⟨Z534,(R u37 (R u1 Z1666 1) 37),(R u57 Z3001 57),Z4068⟩,⟨(R u48 Z786 48),(R u101 Z1986 101),Z3439,(R u48 Z786 48)⟩,⟨(R u21 Z1143 21),Z2232,Z3733,(R u21 Z1143 21)⟩⟩,⟨⟨Z402,(R u94 Z1529 94),(R (R Z2776 u50 50) u56 56),Z3985⟩,⟨Z558,Z1765,(R u121 Z3132 121),Z4100⟩,⟨(R u21 (R u1 Z847 1) 21),(R u57 Z2070 57),Z3508,(R u21 (R u1 Z847 1) 21)⟩,⟨Z1199,(R u37 Z2287 37),Z3792,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1309 u30 30),Z2372,Z3881⟩,⟨Z488,Z1570,(R u57 Z2917 57),(R Z4033 u84 84)⟩,⟨Z645,(R u37 Z1876 37),(R u64 (R u48 Z3276 48) 64),(R (R Z4151 u115 115) u124 124)⟩,⟨(R (R (R Z985 u81 81) u84 84) u115 115),(R Z2168 u122 122),Z3578,(R (R (R Z985 u81 81) u84 84) u115 115)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1391 u92 92),Z2426,Z3939⟩,⟨Z518,Z1597,(R u121 Z2940 121),(R Z4053 u100 100)⟩,⟨Z749,(R u37 Z1912 37),Z3351,Z749⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2220,Z3665,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z261,Z1409,(R Z2615 u52 52),Z3964⟩,⟨Z543,(R u101 (R u65 Z1692 65) 101),(R u57 Z3011 57),Z4074⟩,⟨(R u48 Z793 48),(R u101 Z1997 101),Z3458,(R u48 Z793 48)⟩,⟨(R u85 Z1159 85),(R u48 Z2236 48),Z3760,(R u85 Z1159 85)⟩⟩,⟨⟨Z455,(R u94 Z1537 94),(R u120 Z2793 120),(R Z4011 u124 124)⟩,⟨Z587,Z1773,Z3158,(R Z4104 u100 100)⟩,⟨Z897,(R u121 Z2093 121),Z3515,Z897⟩,⟨Z1222,(R u101 Z2317 101),Z3823,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1314 u30 30),(R Z2379 u112 112),Z3916⟩,⟨Z497,Z1580,(R u57 Z2922 57),Z4037⟩,⟨(R Z668 u69 69),(R u101 Z1890 101),Z3318,(R Z4157 u124 124)⟩,⟨(R Z1013 u52 52),Z2191,Z3613,(R Z1013 u52 52)⟩⟩,⟨⟨(R u65 Z129 65),Z1396,(R Z2432 u112 112),Z3945⟩,⟨Z522,(R u64 Z1626 64),(R u121 Z2944 121),Z4059⟩,⟨Z776,(R u101 Z1936 101),Z3399,Z776⟩,⟨(R u94 (R u85 Z1111 85) 94),(R u48 Z2224 48),Z3708,(R u94 (R u85 Z1111 85) 94)⟩⟩,⟨⟨(R Z323 u5 5),Z1414,(R u37 (R u21 Z2710 21) 37),Z3971⟩,⟨Z547,Z1723,(R u57 Z3015 57),(R Z4080 u100 100)⟩,⟨Z804,(R u48 Z2022 48),Z3488,Z804⟩,⟨(R u85 Z1170 85),(R u48 Z2242 48),Z3767,(R u85 Z1170 85)⟩⟩,⟨⟨Z463,(R u94 Z1541 94),Z2806,(R Z4018 u84 84)⟩,⟨Z591,Z1785,Z3211,(R Z4113 u100 100)⟩,⟨(R u114 Z929 114),Z2117,Z3524,(R u114 Z929 114)⟩,⟨(R u57 Z1239 57),(R u48 Z2332 48),Z3854,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1256,(R u48 Z2343 48),Z3864⟩,⟨Z473,(R u94 Z1547 94),Z2852,(R Z4023 u84 84)⟩,⟨(R Z614 u92 92),Z1819,(R Z3261 u128 128),Z4123⟩,⟨Z944,Z2141,Z3563,Z944⟩⟩,⟨⟨(R u1 Z92 1),Z1364,(R u48 Z2388 48),Z3925⟩,⟨Z502,Z1586,(R u57 Z2928 57),Z4045⟩,⟨(R Z697 u30 30),(R u101 Z1896 101),Z3325,(R Z4165 u124 124)⟩,⟨(R u21 Z1050 21),Z2201,Z3644,(R u21 Z1050 21)⟩⟩,⟨⟨Z155,Z1402,(R u64 (R u48 Z2451 48) 64),Z3951⟩,⟨Z531,(R u94 Z1646 94),(R u57 Z2953 57),Z4065⟩,⟨Z782,(R u37 Z1969 37),Z3433,Z782⟩,⟨(R u21 Z1133 21),(R u48 Z2229 48),Z3721,(R u21 Z1133 21)⟩⟩,⟨⟨Z370,(R u94 (R u85 Z1475 85) 94),(R u101 (R u85 Z2742 85) 101),Z3979⟩,⟨Z555,Z1756,Z3105,(R Z4097 u124 124)⟩,⟨Z820,(R (R Z2059 u100 100) u112 112),Z3500,Z820⟩,⟨Z1188,(R (R (R Z2275 u100 100) u112 112) u124 124),Z3786,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1277 121),Z2361,Z3872⟩,⟨Z478,Z1565,(R (R u120 Z2909 120) u128 128),(R Z4029 u84 84)⟩,⟨Z621,(R Z1843 u52 52),(R u64 (R u48 Z3267 48) 64),Z4132⟩,⟨Z956,(R Z2164 u122 122),Z3572,Z956⟩⟩,⟨⟨(R u1 Z104 1),(R Z1388 u92 92),Z2421,Z3935⟩,⟨Z512,Z1591,(R u121 Z2937 121),Z4050⟩,⟨Z743,Z1905,Z3337,Z743⟩,⟨(R u85 Z1062 85),Z2217,Z3656,(R u85 Z1062 85)⟩⟩,⟨⟨Z163,Z1406,(R Z2511 u50 50),Z3959⟩,⟨Z539,(R u37 (R u1 Z1672 1) 37),(R u57 Z3002 57),Z4069⟩,⟨Z788,(R u101 Z1987 101),Z3445,Z788⟩,⟨(R u21 Z1144 21),Z2233,Z3756,(R u21 Z1144 21)⟩⟩,⟨⟨Z403,(R u94 Z1530 94),(R u120 (R u114 Z2790 114) 120),Z3987⟩,⟨Z565,Z1770,(R u121 Z3137 121),Z4101⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2074 57),Z3509,(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1206 u56 56),Z2299,Z3810,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1310 u30 30),Z2373,Z3905⟩,⟨Z489,Z1571,(R u57 Z2918 57),Z4034⟩,⟨Z648,(R u37 Z1885 37),(R u64 (R u48 Z3280 48) 64),(R Z4152 u115 115)⟩,⟨Z990,(R Z2169 u122 122),Z3579,Z990⟩⟩,⟨⟨(R u65 Z126 65),(R Z1392 u92 92),Z2427,Z3940⟩,⟨Z519,Z1598,(R u121 Z2941 121),Z4054⟩,⟨Z771,(R u37 Z1915 37),Z3372,Z771⟩,⟨(R u21 Z1077 21),Z2221,Z3668,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1410,(R Z2616 u52 52),Z3965⟩,⟨Z544,(R u101 (R u65 Z1698 65) 101),(R u57 Z3012 57),(R Z4076 u124 124)⟩,⟨(R u48 Z795 48),(R u101 Z1998 101),Z3465,(R u48 Z795 48)⟩,⟨(R u85 Z1166 85),Z2239,Z3762,(R u85 Z1166 85)⟩⟩,⟨⟨Z459,(R u94 Z1538 94),(R u120 Z2794 120),Z4013⟩,⟨Z588,Z1774,(R Z3183 u30 30),(R Z4109 u100 100)⟩,⟨(R Z906 u50 50),(R u121 Z2100 121),Z3517,(R Z906 u50 50)⟩,⟨(R u120 Z1223 120),Z2325,Z3825,(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1338 u92 92) u122 122),Z2382,Z3917⟩,⟨Z498,Z1582,(R u57 Z2924 57),Z4039⟩,⟨(R Z669 u69 69),(R u101 Z1891 101),Z3319,Z4158⟩,⟨(R Z1014 u52 52),Z2192,Z3614,(R Z1014 u52 52)⟩⟩,⟨⟨(R u65 Z130 65),Z1397,(R u64 (R u48 Z2438 48) 64),Z3946⟩,⟨Z524,(R Z1627 u30 30),(R u57 Z2947 57),Z4060⟩,⟨Z777,(R u101 Z1937 101),Z3412,Z777⟩,⟨Z1129,Z2225,Z3713,Z1129⟩⟩,⟨⟨(R Z326 u5 5),(R u21 Z1461 21),(R u37 (R u21 Z2716 21) 37),(R Z3974 u115 115)⟩,⟨Z548,Z1727,(R u121 Z3037 121),Z4081⟩,⟨Z806,(R u48 Z2026 48),Z3489,Z806⟩,⟨(R u85 Z1171 85),Z2243,Z3769,(R u85 Z1171 85)⟩⟩,⟨⟨Z469,(R u94 Z1542 94),(R Z2830 u56 56),(R Z4019 u84 84)⟩,⟨Z592,Z1788,Z3257,Z4114⟩,⟨(R (R Z930 u81 81) u84 84),Z2135,Z3545,(R (R Z930 u81 81) u84 84)⟩,⟨(R u57 Z1242 57),Z2335,Z3858,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),(R u48 Z2345 48),Z3866⟩,⟨Z474,(R u94 Z1550 94),(R Z2858 u115 115),(R Z4024 u84 84)⟩,⟨(R Z615 u92 92),Z1822,(R Z3262 u128 128),Z4128⟩,⟨Z945,Z2142,Z3564,Z945⟩⟩,⟨⟨(R u1 Z101 1),Z1365,(R u48 Z2389 48),Z3927⟩,⟨Z503,Z1587,(R u57 Z2929 57),(R Z4047 u124 124)⟩,⟨(R u94 Z716 94),(R u101 Z1898 101),Z3327,(R Z4166 u124 124)⟩,⟨(R u21 Z1057 21),Z2203,Z3651,(R u21 Z1057 21)⟩⟩,⟨⟨Z159,Z1403,(R u64 (R u48 Z2455 48) 64),(R Z3954 u115 115)⟩,⟨Z532,(R (R Z1657 u92 92) u128 128),(R u57 Z2956 57),Z4066⟩,⟨Z783,(R u37 Z1971 37),Z3436,Z783⟩,⟨(R u21 Z1140 21),(R u48 Z2230 48),Z3722,(R u21 Z1140 21)⟩⟩,⟨⟨Z377,(R u94 (R u85 Z1481 85) 94),(R u101 (R u85 Z2745 85) 101),Z3980⟩,⟨Z556,(R u114 Z1758 114),(R u57 Z3124 57),(R Z4098 u124 124)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2064,Z3501,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1193,(R u37 Z2278 37),Z3789,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1288,Z2362,Z3874⟩,⟨Z479,Z1566,(R u57 Z2914 57),(R (R Z4031 u84 84) u124 124)⟩,⟨Z622,(R Z1844 u52 52),(R u64 (R u48 Z3270 48) 64),(R Z4148 u115 115)⟩,⟨Z962,(R Z2166 u122 122),Z3574,Z962⟩⟩,⟨⟨(R u65 Z116 65),(R Z1389 u92 92),Z2424,(R Z3937 u124 124)⟩,⟨Z515,Z1592,(R u121 Z2938 121),Z4051⟩,⟨Z747,(R u37 Z1906 37),Z3339,Z747⟩,⟨(R u85 Z1066 85),Z2218,Z3658,(R u85 Z1066 85)⟩⟩,⟨⟨Z172,Z1407,(R u116 (R u114 Z2580 114) 116),Z3960⟩,⟨Z541,(R u37 (R u1 Z1677 1) 37),(R u57 Z3003 57),(R Z4072 u115 115)⟩,⟨(R u48 Z790 48),(R u101 Z1995 101),Z3452,(R u48 Z790 48)⟩,⟨(R u85 Z1156 85),(R u48 Z2234 48),Z3758,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z408 1),(R u94 Z1533 94),(R u120 (R u114 Z2791 114) 120),Z3997⟩,⟨Z566,Z1771,(R u121 Z3143 121),Z4102⟩,⟨Z883,(R u57 Z2076 57),Z3512,Z883⟩,⟨Z1216,(R u101 Z2304 101),Z3820,Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1311 u30 30),Z2374,Z3913⟩,⟨Z492,Z1572,(R u57 Z2919 57),Z4035⟩,⟨Z660,(R u37 (R Z1888 u5 5) 37),(R u64 (R u48 Z3283 48) 64),(R Z4153 u115 115)⟩,⟨(R Z1011 u52 52),Z2170,Z3589,(R Z1011 u52 52)⟩⟩,⟨⟨(R u65 Z127 65),Z1393,Z2428,(R Z3943 u84 84)⟩,⟨Z520,Z1599,(R u121 Z2942 121),Z4055⟩,⟨Z773,(R u101 Z1932 101),Z3384,Z773⟩,⟨(R u94 (R u85 Z1104 85) 94),Z2222,Z3670,(R u94 (R u85 Z1104 85) 94)⟩⟩,⟨⟨Z288,Z1412,(R Z2618 u52 52),Z3966⟩,⟨Z545,(R u101 (R u65 Z1703 65) 101),(R u57 Z3013 57),Z4077⟩,⟨(R u48 Z796 48),Z2011,Z3467,(R u48 Z796 48)⟩,⟨(R u85 Z1167 85),(R u48 Z2240 48),Z3763,(R u85 Z1167 85)⟩⟩,⟨⟨Z460,(R u94 Z1539 94),(R u114 Z2796 114),Z4015⟩,⟨Z589,Z1775,(R u94 Z3204 94),(R (R Z4111 u100 100) u124 124)⟩,⟨(R Z908 u50 50),(R u121 Z2102 121),Z3519,(R Z908 u50 50)⟩,⟨(R u120 Z1228 120),Z2329,Z3830,(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1341,(R u48 Z2383 48),Z3919⟩,⟨Z499,Z1583,(R u57 Z2925 57),Z4040⟩,⟨Z671,(R u101 Z1892 101),Z3321,Z4159⟩,⟨(R Z1015 u52 52),Z2193,Z3620,(R Z1015 u52 52)⟩⟩,⟨⟨Z141,Z1398,(R u48 Z2439 48),Z3947⟩,⟨Z528,(R u94 Z1634 94),(R u57 Z2949 57),(R Z4062 u124 124)⟩,⟨Z778,(R u101 Z1940 101),Z3424,Z778⟩,⟨(R u21 Z1130 21),Z2226,Z3715,(R u21 Z1130 21)⟩⟩,⟨⟨Z331,(R u21 Z1462 21),(R u37 (R u21 Z2719 21) 37),Z3975⟩,⟨Z550,(R Z1735 u50 50),(R u121 Z3038 121),Z4084⟩,⟨Z809,(R u48 Z2029 48),Z3491,Z809⟩,⟨Z1180,Z2253,Z3773,Z1180⟩⟩,⟨⟨Z470,(R u94 Z1544 94),(R u120 Z2840 120),(R Z4020 u84 84)⟩,⟨Z598,Z1809,(R Z3258 u128 128),(R Z4117 u115 115)⟩,⟨Z936,Z2138,Z3546,Z936⟩,⟨(R u57 Z1245 57),(R u48 Z2340 48),Z3859,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z1271 121),Z2346,Z3868⟩,⟨Z475,Z1553,(R u120 (R u116 Z2892 116) 120),(R (R Z4027 u84 84) u115 115)⟩,⟨(R Z616 u92 92),(R Z1839 u52 52),Z3263,(R Z4130 u124 124)⟩,⟨Z946,Z2143,Z3569,Z946⟩⟩,⟨⟨(R u1 Z102 1),Z1366,(R u48 Z2392 48),(R Z3928 u100 100)⟩,⟨Z505,Z1588,(R u121 Z2935 121),Z4048⟩,⟨Z724,(R u101 Z1901 101),Z3328,Z4167⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2204,Z3652,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z160,Z1404,(R u48 Z2457 48),Z3955⟩,⟨Z533,Z1659,(R u57 Z3000 57),(R Z4067 u100 100)⟩,⟨(R u48 Z784 48),(R u101 Z1985 101),Z3437,(R u48 Z784 48)⟩,⟨(R u21 Z1141 21),Z2231,Z3724,(R u21 Z1141 21)⟩⟩,⟨⟨Z378,(R u94 Z1527 94),(R u101 (R u85 Z2746 85) 101),Z3983⟩,⟨Z557,(R Z1760 u100 100),Z3129,Z4099⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2067 57),Z3506,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1194,(R u37 Z2284 37),Z3791,Z1194⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1296,Z2365,Z3875⟩,⟨Z480,Z1569,(R u57 Z2916 57),(R Z4032 u84 84)⟩,⟨(R Z643 u5 5),(R u37 Z1873 37),(R u64 (R u48 Z3274 48) 64),(R Z4149 u115 115)⟩,⟨Z979,(R Z2167 u122 122),Z3577,Z979⟩⟩,⟨⟨(R u65 Z117 65),(R Z1390 u92 92),Z2425,Z3938⟩,⟨Z516,Z1595,(R u121 Z2939 121),Z4052⟩,⟨Z748,(R u37 Z1910 37),Z3341,Z748⟩,⟨(R u85 Z1068 85),Z2219,Z3661,(R u85 Z1068 85)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1408,(R (R u114 Z2592 114) u122 122),(R Z3963 u84 84)⟩,⟨Z542,(R u37 (R u1 Z1678 1) 37),(R u57 Z3010 57),Z4073⟩,⟨(R u48 Z792 48),(R u101 Z1996 101),Z3456,(R u48 Z792 48)⟩,⟨(R u85 Z1157 85),(R u48 Z2235 48),Z3759,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z414 1),(R u94 Z1536 94),(R u120 (R u114 Z2792 114) 120),Z4006⟩,⟨Z567,Z1772,(R u121 Z3144 121),(R Z4103 u100 100)⟩,⟨Z894,(R u57 Z2080 57),Z3514,Z894⟩,⟨(R u120 Z1217 120),(R u101 Z2316 101),Z3821,(R u120 Z1217 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1312,Z2375,(R Z3915 u124 124)⟩,⟨Z495,Z1577,(R u57 Z2921 57),Z4036⟩,⟨(R Z666 u69 69),(R u101 Z1889 101),Z3317,(R Z4156 u124 124)⟩,⟨(R Z1012 u52 52),Z2188,Z3612,(R Z1012 u52 52)⟩⟩,⟨⟨(R u65 Z128 65),Z1395,(R Z2430 u112 112),Z3944⟩,⟨Z521,Z1606,(R u121 Z2943 121),(R Z4058 u115 115)⟩,⟨Z775,(R u101 Z1933 101),Z3388,Z775⟩,⟨(R u94 (R u85 Z1107 85) 94),Z2223,Z3707,(R u94 (R u85 Z1107 85) 94)⟩⟩,⟨⟨Z309,Z1413,(R Z2619 u52 52),(R Z3969 u100 100)⟩,⟨Z546,Z1712,(R u57 Z3014 57),Z4078⟩,⟨Z798,(R u48 Z2016 48),Z3470,Z798⟩,⟨(R u85 Z1168 85),(R u48 Z2241 48),Z3764,(R u85 Z1168 85)⟩⟩,⟨⟨Z462,(R u94 Z1540 94),(R u114 Z2798 114),(R Z4017 u84 84)⟩,⟨Z590,Z1782,(R (R Z3205 u122 122) u128 128),(R Z4112 u100 100)⟩,⟨(R u114 Z927 114),(R u121 Z2106 121),Z3521,(R u114 Z927 114)⟩,⟨Z1235,(R u48 Z2330 48),Z3833,Z1235⟩⟩⟩,⟨⟨⟨Z88,Z1362,(R u48 Z2386 48),(R Z3922 u84 84)⟩,⟨Z500,Z1584,(R u57 Z2926 57),(R Z4043 u115 115)⟩,⟨(R Z694 u30 30),(R u101 Z1894 101),Z3322,Z4160⟩,⟨(R u21 Z1044 21),Z2194,Z3632,(R u21 Z1044 21)⟩⟩,⟨⟨Z149,Z1399,(R u64 (R u48 Z2443 48) 64),(R Z3949 u100 100)⟩,⟨Z529,(R u94 Z1635 94),(R u57 Z2950 57),Z4063⟩,⟨Z779,Z1957,Z3427,Z779⟩,⟨(R u21 Z1131 21),Z2227,Z3716,(R u21 Z1131 21)⟩⟩,⟨⟨Z343,(R u21 Z1467 21),(R u37 (R u21 Z2720 21) 37),Z3976⟩,⟨Z551,(R Z1737 u50 50),(R u121 Z3041 121),(R Z4090 u115 115)⟩,⟨Z811,(R u120 Z2047 120),Z3495,Z811⟩,⟨Z1182,(R (R (R Z2270 u100 100) u112 112) u124 124),Z3774,Z1182⟩⟩,⟨⟨Z471,(R u94 Z1545 94),(R u120 Z2841 120),(R Z4021 u84 84)⟩,⟨Z604,(R (R Z1814 u100 100) u115 115),(R Z3259 u128 128),(R Z4121 u124 124)⟩,⟨Z941,Z2139,Z3559,Z941⟩,⟨(R u57 Z1248 57),(R u48 Z2341 48),Z3861,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

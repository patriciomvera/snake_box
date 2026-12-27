import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2612836 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (lf 11611218085) (lf 8486430125394151096454) (lf 1941677)) (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 15906218149) (lf 16040714383) (lf 2072821)) (node (node (lf 46732801122309) (lf 116559507521576) (lf 46732801122309) (lf 46732801122309)) (lf 1499191) (lf 119311441764505) (lf 3318163)) (node (node (lf 51131384569877) (lf 15772221512) (lf 51131384569877) (lf 51131384569877)) (lf 35738356244535) (lf 9298167940976811278492) (lf 3277107))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (lf 127005875314855) (lf 972891882211819716) (lf 1958063)) (node (node (lf 112711552966797) (lf 92369580261406) (lf 112711552966797) (lf 112711552966797)) (lf 12819243183) (lf 123709085556881) (lf 16712130743)) (node (node (lf 17044108140563) (lf 12080472116) (lf 17044108140563) (lf 17044108140563)) (lf 12282306713) (lf 9150593986187843240136) (lf 3293455)) (node (node (lf 10551816850933027127310) (lf 126458870415456) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12819226783) (lf 1843297) (lf 3211583))) (node (node (node (lf 4764917767) (lf 9663963152) (lf 4764917767) (lf 4764917767)) (lf 97318121824421) (lf 1794255) (lf 1007715)) (node (node (lf 82209907356971112272592904) (lf 12080021539) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11879702697) (lf 14430134419) (lf 16980599003)) (node (node (lf 100615985488019) (lf 548928) (lf 100615985488019) (lf 100615985488019)) (lf 12685107355) (lf 16846119067) (lf 3440925)) (node (lf 53328528777241) (lf 1613893) (lf 134155586797732) (lf 3408201))) (node (node (node (lf 40133852209159) (lf 100065759117336) (lf 40133852209159) (lf 40133852209159)) (lf 1925295) (lf 15906480325) (lf 2056403)) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 9003002017000365523092) (lf 9335178535360133824700)) (node (node (lf 7969714099905612644488) (lf 14362894422) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723839311917) (lf 123709890977949) (lf 3375401)) (node (lf 123705863905425) (lf 47834058006599) (lf 66527500755017) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 12148056197) (lf 40136939708425) (lf 16980484301)) (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 53331750395977) (lf 2007221)) (node (node (lf 99516339626131) (lf 11275165736) (lf 99516339626131) (lf 99516339626131)) (lf 11437512784544503578662) (lf 119311441666201) (lf 3482023)) (node (node (lf 8117288054694580748428) (lf 123159530176596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738356146207) (lf 15101288607) (lf 3424565))) (node (node (node (lf 11074084997) (lf 3162491) (lf 11074084997) (lf 11074084997)) (lf 6715398561535624495238) (lf 972891882211803272) (lf 15973843152)) (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 14027399313) (lf 16577781975)) (node (node (lf 47830836387863) (lf 12214337590) (lf 47830836387863) (lf 47830836387863)) (lf 16711590057) (lf 9150593986187843141784) (lf 3178773)) (node (node (lf 1318945) (lf 138553498501216) (lf 1318945) (lf 1318945)) (lf 4362575921) (lf 15101305049) (lf 3375425))) (node (node (node (lf 10134560903) (lf 9664225296) (lf 10134560903) (lf 10134560903)) (lf 97318121808009) (lf 5436448837) (lf 679987)) (node (node (lf 7674638256168252850316) (lf 524323) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879653521) (lf 51132995510293) (lf 16846119099)) (node (node (lf 7895918115861830975622) (lf 14362001472) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824091) (lf 51133398294557) (lf 3522847)) (node (lf 35736342700049) (lf 11953868503918561476612) (lf 57731273252903) (lf 3162443))) (node (node (node (lf 40134925950981) (lf 109961363914776) (lf 40134925950981) (lf 40134925950981)) (lf 3288703013) (lf 1695823) (lf 9224480056518695862450)) (node (node (lf 29139004465171) (lf 1335403) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 1540278906820018198) (lf 8389599329)) (node (node (lf 50029859676187) (lf 15436636262) (lf 50029859676187) (lf 50029859676187)) (lf 68723570810909) (lf 123709890928845) (lf 3522857)) (node (lf 319523) (lf 56629748359175) (lf 893035) (lf 3178845)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 12101532530700077023240) (lf 1957999)) (node (node (lf 1155085) (lf 117658213859356) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 14027448521) (lf 8121147479)) (node (node (lf 117108257235077) (lf 12080119860) (lf 117108257235077) (lf 117108257235077)) (lf 93696104730988573316399126) (lf 123709622493337) (lf 3457287)) (node (node (lf 8117414157133615890572) (lf 136353669906516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11732417495893935505438) (lf 15101190303) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3342715) (lf 11074183301) (lf 11074183301)) (lf 26940786663461) (lf 745551) (lf 15973613744)) (node (node (lf 87420906365063) (lf 117658348077086) (lf 87420906365063) (lf 87420906365063)) (lf 35737416622121) (lf 6107603027) (lf 1693419988264583272)) (node (node (lf 47830836371475) (lf 116560447045686) (lf 47830836371475) (lf 47830836371475)) (lf 136351657132200) (lf 6241869851) (lf 3375385)) (node (node (lf 53328528793629) (lf 16643981419) (lf 53328528793629) (lf 53328528793629)) (lf 565315) (lf 1013430876934635680) (lf 3547567))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 483373) (lf 6241755205) (lf 2007267)) (node (node (lf 3422740499) (lf 1597603) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 12544308434414017740820) (lf 8389369917)) (node (node (lf 1261025489527685140) (lf 1925184) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 35738222026805) (lf 53332555767837) (lf 3227941)) (node (lf 87045020344130017658339344) (lf 117111478853765) (lf 108203214782563847118569510) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 126454038577176) (lf 40134926082057) (lf 40134926082057)) (lf 4094009381) (lf 14027448519) (lf 8121131061)) (node (node (lf 29139004497941) (lf 16912449571) (lf 29139004497941) (lf 29139004497941)) (lf 11363716796102272647188) (lf 12618104419007622332438) (lf 211114554818624)) (node (node (lf 87421711769747) (lf 16644595832) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021021) (lf 123709890863261) (lf 3260715)) (node (lf 1368227) (lf 118211393167559) (lf 1941739) (lf 3375457)))) (node (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (lf 56628540203047) (lf 119311039013063) (lf 1958119)) (node (node (lf 112709673787525) (lf 136349911810076) (lf 112709673787525) (lf 112709673787525)) (lf 7449600047) (lf 123709085556937) (lf 7986667575)) (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 9076653868811560468630) (lf 136904298930377) (lf 3178765)) (node (node (lf 34636696870935) (lf 14362173526) (lf 34636696870935) (lf 34636696870935)) (lf 12819325087) (lf 1761487) (lf 3522871))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929636) (lf 1679555) (lf 958547)) (node (node (lf 1187857) (lf 136350046027806) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 14430150867) (lf 8389615675)) (node (node (lf 47832446984199) (lf 12214689846) (lf 47832446984199) (lf 47832446984199)) (lf 8254890043) (lf 1794259) (lf 3522841)) (node (node (lf 53328528793617) (lf 138555109113976) (lf 53328528793617) (lf 53328528793617)) (lf 1614019) (lf 15906414757) (lf 3342661))) (node (node (node (lf 13356032135) (lf 10200834072) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 14027432133) (lf 2023651)) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (lf 92484965266054652776169490) (lf 9003002018649834406084) (lf 1139548161054703836)) (node (node (lf 10805780629) (lf 13423370312) (lf 10805780629) (lf 10805780629)) (lf 35738221977645) (lf 68725718556701) (lf 3211559)) (node (lf 123705863954589) (lf 13758931077) (lf 1108016365720846502) (lf 3424597))) (node (node (node (lf 110510650499207) (lf 138548666662936) (lf 110510650499207) (lf 110510650499207)) (lf 12685025453) (lf 16040714439) (lf 16980582645)) (node (node (lf 46732801155093) (lf 11274813480) (lf 46732801155093) (lf 46732801155093)) (lf 12685058197) (lf 9076770979996205891734) (lf 3227907)) (node (node (lf 51129505521691) (lf 117661166649416) (lf 51129505521691) (lf 51129505521691)) (lf 139100905906333) (lf 139103053717661) (lf 3440943)) (node (lf 29140078370853) (lf 127007083520135) (lf 1941613) (lf 3539297))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148088997) (lf 8486466157489704943750) (lf 16980484301)) (node (node (lf 110511187370117) (lf 98966515908636) (lf 110511187370117) (lf 110511187370117)) (lf 12684992653) (lf 1712209) (lf 16980549845)) (node (node (lf 83417800140907063963435012) (lf 117659019165736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307680279) (lf 136904298930391) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 136352864600136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738356244511) (lf 9298167940976408625308) (lf 3309875))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 936859236700815496) (lf 16040714415)) (node (node (lf 774704907479523460) (lf 98966650126366) (lf 774704907479523460) (lf 774704907479523460)) (lf 16040468655) (lf 14027432081) (lf 2023655)) (node (node (lf 30238247673875) (lf 15772057652) (lf 30238247673875) (lf 30238247673875)) (lf 16711606441) (lf 8265118743802991411352) (lf 3326223)) (node (node (lf 10551816850933027094542) (lf 15033262176) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 860289795624386718) (lf 6510321745) (lf 3244351))) (node (node (node (lf 4765048839) (lf 92368640737296) (lf 4765048839) (lf 4765048839)) (lf 11879653543) (lf 1794243) (lf 1007667)) (node (node (lf 82209907429036952849072140) (lf 12080930868) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879702673) (lf 14698569875) (lf 16980598971)) (node (node (lf 118209782145171) (lf 1597504) (lf 118209782145171) (lf 118209782145171)) (lf 16845873339) (lf 1810525) (lf 3490077)) (node (lf 35736342732817) (lf 46734412161093) (lf 1099008066618687652) (lf 3457353))) (node (node (node (lf 40134925950983) (lf 10201071640) (lf 40134925950983) (lf 40134925950983)) (lf 1925307) (lf 15906611405) (lf 2056371)) (node (node (lf 15944596496403) (lf 15435874339) (lf 15944596496403) (lf 15944596496403)) (lf 1482805) (lf 9003002018649834291348) (lf 1139544861982818492)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 139103053766869) (lf 3408169)) (node (lf 1008894837821505688) (lf 56630151028807) (lf 66527500754985) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 6641602578041397330052) (lf 12101532530700077023300) (lf 16980484269)) (node (node (lf 110512261177481) (lf 13087506460) (lf 110512261177481) (lf 110512261177481)) (lf 3288719399) (lf 53331750363153) (lf 16443416757)) (node (node (lf 117108525670547) (lf 136350717116456) (lf 117108525670547) (lf 117108525670547)) (lf 11437512784544503578646) (lf 136903762043033) (lf 3514795)) (node (node (lf 8117414157133615939732) (lf 126458065109076) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576148511) (lf 15101255887) (lf 3473717))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (lf 8486285992611741450374) (lf 647245) (lf 15973843120)) (node (node (lf 43433863667727) (lf 13087522846) (lf 43433863667727) (lf 43433863667727)) (lf 16040583343) (lf 15101206673) (lf 16577781943)) (node (node (lf 30238247673863) (lf 12214362166) (lf 30238247673863) (lf 30238247673863)) (lf 16711590041) (lf 9150593986187708924056) (lf 3211543)) (node (node (lf 18144022470681) (lf 15772467302) (lf 18144022470681) (lf 18144022470681)) (lf 4362477601) (lf 15101272273) (lf 3408193))) (node (node (node (lf 11208302727) (lf 109960827043856) (lf 11208302727) (lf 11208302727)) (lf 11342749833) (lf 6241787981) (lf 111830139851395718072385586)) (node (node (lf 7674638256168252850312) (lf 1335360) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 797232803100295312) (lf 12544308438262509879364) (lf 2072701)) (node (node (lf 1253401) (lf 15033172032) (lf 1253401) (lf 1253401)) (lf 16845856923) (lf 68725718605853) (lf 3211553)) (node (lf 53328528744465) (lf 117111747322053) (lf 108203214782563847118798918) (lf 3244363))) (node (node (node (lf 22541666230281) (lf 116558433779736) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 5436465223) (lf 2007157)) (node (node (lf 46731190509587) (lf 1925283) (lf 46731190509587) (lf 46731190509587)) (lf 11363464594523139899412) (lf 1540295949585891350) (lf 8389599297)) (node (node (lf 10404369013426501156891) (lf 1925187) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 95509714830349899919622172) (lf 139103322218709) (lf 3162411)) (node (lf 417827) (lf 56630687948871) (lf 909419) (lf 3195229)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 30239321546759) (lf 12101532530700077006856) (lf 61029808201775)) (node (node (lf 15944059559941) (lf 123155772080156) (lf 15944059559941) (lf 15944059559941)) (lf 4228243495) (lf 15101206735) (lf 8121147447)) (node (node (lf 117110136316053) (lf 12080144436) (lf 117110136316053) (lf 117110136316053)) (lf 12282388647) (lf 136903762026697) (lf 3178761)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 11732412989545260630046) (lf 1843359) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 22542605918217) (lf 876635) (lf 15839396016)) (node (node (lf 113809185431687) (lf 123155906297886) (lf 113809185431687) (lf 113809185431687)) (lf 26941189333009) (lf 5704933395) (lf 136905708437720)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 136351657033880) (lf 8255135771) (lf 3408153)) (node (node (lf 35736342749209) (lf 16644923512) (lf 35736342749209) (lf 35736342749209)) (lf 581699) (lf 1859683) (lf 3178821))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 876589) (lf 7315497029) (lf 2007251)) (node (node (lf 5570224147) (lf 13422362659) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 102762974726246480931749908) (lf 114852565098911132447113276)) (node (node (lf 1261021641035644936) (lf 16643981376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738222026781) (lf 68725987057693) (lf 3309861)) (node (lf 87046201075363972785569808) (lf 13490495621) (lf 127008828350631) (lf 3293521))) (node (node (node (lf 79791760533807327459983364) (lf 10201423896) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3020201997) (lf 1712335) (lf 8389566549)) (node (node (lf 46731190542357) (lf 16912769148) (lf 46731190542357) (lf 46731190542357)) (lf 93091568025196665124454420) (lf 119311441748167) (lf 3162371)) (node (node (lf 102815008792731) (lf 16912449603) (lf 102815008792731) (lf 102815008792731)) (lf 103915996946589) (lf 139103322218653) (lf 3309867)) (node (lf 1466531) (lf 127007486189767) (lf 1958123) (lf 3408225)))) (node (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (lf 56628540137479) (lf 114912455614601) (lf 16040911055)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 7449468943) (lf 14027432137) (lf 2040055)) (node (node (lf 117110136283269) (lf 117659824472116) (lf 117110136283269) (lf 117110136283269)) (lf 12282405033) (lf 123709622395033) (lf 3244301)) (node (node (lf 34636696838159) (lf 15772336214) (lf 34636696838159) (lf 34636696838159)) (lf 105015642808479) (lf 1761439) (lf 3178813))) (node (node (node (lf 2617319431) (lf 3342721) (lf 2617319431) (lf 2617319431)) (lf 10920940888539839889416) (lf 1794253) (lf 958515)) (node (node (lf 44531361898505) (lf 138549069316126) (lf 44531361898505) (lf 44531361898505)) (lf 35737416572945) (lf 14698586323) (lf 8255135803)) (node (node (lf 84022336846697872777953286) (lf 15772074038) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8254906427) (lf 2056411) (lf 3244315)) (node (lf 53330676293663) (lf 1630403) (lf 134156258132164) (lf 3162439))) (node (node (node (lf 1122313) (lf 10939990040) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 14832771277) (lf 2023635)) (node (node (lf 10403111059) (lf 14362001443) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 8117540287063797563540) (lf 1139548161054703804)) (node (node (lf 14563877013) (lf 14227767363) (lf 14563877013) (lf 14563877013)) (lf 35738221977629) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 123705863954585) (lf 14295801989) (lf 1108012517094375590) (lf 3490133))) (node (node (node (lf 110511187370119) (lf 86871887822876) (lf 110511187370119) (lf 110511187370119)) (lf 15906250925) (lf 13893165199) (lf 2040053)) (node (node (lf 29139004465157) (lf 11274838056) (lf 29139004465157) (lf 29139004465157)) (lf 12148056213) (lf 123709622509781) (lf 3252619)) (node (node (lf 51129237069845) (lf 123158724870216) (lf 51129237069845) (lf 51129237069845)) (lf 851282596235411612) (lf 139103053652125) (lf 3522863)) (node (lf 29139809902597) (lf 127008023109831) (lf 1639370194860736556) (lf 3162467))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (lf 11342749829) (lf 1646665) (lf 16980484269)) (node (node (lf 110512261111941) (lf 100066027552796) (lf 110512261111941) (lf 110512261111941)) (lf 15906349229) (lf 53331750412361) (lf 16980549813)) (node (node (lf 83418980732527781374738436) (lf 123156577386536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 30239992635415) (lf 123709622509721) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 138551887888456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738356211759) (lf 15101288663) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3506553) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 972888033719779464) (lf 16040911055)) (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (lf 12819226791) (lf 15101206729) (lf 2023639)) (node (node (lf 47830433718291) (lf 136351522422836) (lf 47830433718291) (lf 47830433718291)) (lf 16711606425) (lf 9150593986187843240088) (lf 3522833)) (node (node (lf 10805829783) (lf 15772418144) (lf 10805829783) (lf 10805829783)) (lf 35738356260913) (lf 6510321697) (lf 3277119))) (node (node (node (lf 79187223900077411688054791) (lf 98965710602256) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11342766217) (lf 1053962173398220994) (lf 811091)) (node (node (lf 6493974569610265067656) (lf 12214255651) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686313) (lf 8043744303020015894674) (lf 2056411)) (node (node (lf 100615985488007) (lf 13422362688) (lf 100615985488007) (lf 100615985488007)) (lf 12819325107) (lf 53332555817045) (lf 3522845)) (node (lf 53328528777233) (lf 46734143692805) (lf 134156257886372) (lf 3490121))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 1053944579064430754) (lf 14832738445) (lf 1859795)) (node (node (lf 29138736029715) (lf 15436374118) (lf 29138736029715) (lf 29138736029715)) (lf 33538661834773) (lf 1761367) (lf 1958079)) (node (node (lf 17044376608787) (lf 15033983072) (lf 17044376608787) (lf 17044376608787)) (lf 33538661785629) (lf 121510733455517) (lf 3457321)) (node (lf 1335331) (lf 56630687899719) (lf 57731273269289) (lf 3490135)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 12101424440460528091144) (lf 15906480301)) (node (node (lf 110512261243017) (lf 109961632350236) (lf 110512261243017) (lf 110512261243017)) (lf 4228259887) (lf 12396576851988690042896) (lf 2023543)) (node (node (lf 117110136283283) (lf 138549740404776) (lf 117110136283283) (lf 117110136283283)) (lf 11437512780695877238806) (lf 123709622493385) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 14227955796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 34638307647519) (lf 1843415) (lf 3506485))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (lf 8486322024707295297670) (lf 745549) (lf 130857723101360)) (node (node (lf 9961593105863934074886) (lf 109961766567966) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16040452239) (lf 1728595) (lf 16577650871)) (node (node (lf 47830433718279) (lf 13087719478) (lf 47830433718279) (lf 47830433718279)) (lf 16711491737) (lf 1794139) (lf 3227927)) (node (node (lf 18144022470673) (lf 136354877866086) (lf 18144022470673) (lf 18144022470673)) (lf 11806208975238779502624) (lf 123709890961617) (lf 3506497))) (node (node (node (lf 13355786375) (lf 117657408552976) (lf 13355786375) (lf 13355786375)) (lf 792726454291169416) (lf 7315529805) (lf 2023669)) (node (node (lf 7674638256168252833928) (lf 1597475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 12544200348022960848916) (lf 8389615709)) (node (node (lf 18143619768341) (lf 15435874368) (lf 18143619768341) (lf 18143619768341)) (lf 9224227824150620029082) (lf 53332555767885) (lf 3244321)) (node (lf 53330676293657) (lf 13758963909) (lf 108203214782563847118798886) (lf 3293515))) (node (node (node (lf 40133852274697) (lf 117657945423896) (lf 40133852274697) (lf 40133852274697)) (lf 3288702989) (lf 7449747535) (lf 8389599349)) (node (node (lf 46732801122323) (lf 16643981347) (lf 46732801122323) (lf 46732801122323)) (lf 11363716799950764785700) (lf 12618104419007622332438) (lf 8389402689)) (node (node (lf 10404369013426366930962) (lf 1597547) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 103916399665309) (lf 123709890928797) (lf 3195179)) (node (lf 811043) (lf 56630687883271) (lf 876643) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 114912455614661) (lf 1648378493627318350)) (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154436111) (lf 123709085573265) (lf 7986798679)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 12819292327) (lf 119311307448473) (lf 3211529)) (node (node (lf 18144022454295) (lf 123159664394326) (lf 18144022454295) (lf 18144022454295)) (lf 105015911309471) (lf 1794263) (lf 3473719))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 57727112224777) (lf 12175328519692063703106) (lf 974965)) (node (node (lf 113810124972175) (lf 126454441230366) (lf 113810124972175) (lf 113810124972175)) (lf 35737416605737) (lf 6107619411) (lf 2056315)) (node (node (lf 47830836371463) (lf 123157516910646) (lf 47830836371463) (lf 47830836371463)) (lf 136351522816152) (lf 1810651) (lf 3473689)) (node (node (lf 53328528793625) (lf 16912449643) (lf 53328528793625) (lf 53328528793625)) (lf 680003) (lf 13060772241828601151522) (lf 3227973))) (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 483375) (lf 5167947789) (lf 2007219)) (node (node (lf 82814444134824463330082835) (lf 13423108168) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959873587) (lf 12544308438262509764628) (lf 139105067049149)) (node (node (lf 1261025489527685128) (lf 16912449600) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 68723570860085) (lf 68725718556749) (lf 3326245)) (node (lf 88521357631641) (lf 14295867589) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 79791760605864921497911300) (lf 15771828248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307602444) (lf 16040730831) (lf 8389566517)) (node (node (lf 29138736029701) (lf 98967321215016) (lf 29138736029701) (lf 29138736029701)) (lf 11363716799950764670996) (lf 14564384967) (lf 3187075)) (node (node (lf 981886983952621714) (lf 16913031292) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100905971885) (lf 139103053717709) (lf 3391789)) (node (lf 1859747) (lf 113812943986823) (lf 1925347) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 88859811120685952352403462) (lf 119311039013061) (lf 16040911023)) (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 91277957943850287122137102) (lf 114912724066449) (lf 16712130791)) (node (node (lf 6641530511650192507012) (lf 123157382692916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12282405017) (lf 136904298930329) (lf 3211535)) (node (node (lf 86440483642843358226989070) (lf 136353804124246) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 12819292335) (lf 1695903) (lf 3326269))) (node (node (node (lf 4764803079) (lf 83572547584016) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 1925325) (lf 974931)) (node (node (lf 44531361882121) (lf 11274616867) (lf 44531361882121) (lf 44531361882121)) (lf 11215841098488869093392) (lf 14295916691) (lf 13946297033705294348346)) (node (node (lf 118207768879251) (lf 136351656640566) (lf 118207768879251) (lf 118207768879251)) (lf 8254873627) (lf 1794203) (lf 3277083)) (node (lf 18143888220177) (lf 1728707) (lf 134156258132132) (lf 3342663))) (node (node (node (lf 40133315338247) (lf 92369177608216) (lf 40133315338247) (lf 40133315338247)) (lf 1925293) (lf 15906513101) (lf 2023603)) (node (node (lf 14161240211) (lf 14362632278) (lf 14161240211) (lf 14161240211)) (lf 12550840499) (lf 9003002018649834406036) (lf 1139548161054572732)) (node (node (lf 14563942553) (lf 14228676692) (lf 14563942553) (lf 14563942553)) (lf 68723839311925) (lf 123709890978005) (lf 3309863)) (node (lf 123705863938201) (lf 7822338331541218279556) (lf 1108016365720617126) (lf 3539285))) (node (node (node (lf 110512261111943) (lf 10469269532) (lf 110512261111943) (lf 110512261111943)) (lf 12684992677) (lf 1958095) (lf 16712114389)) (node (node (lf 46731190509573) (lf 13087604776) (lf 46731190509573) (lf 46731190509573)) (lf 103915996881045) (lf 119311441764553) (lf 3260675)) (node (node (lf 51129505521685) (lf 126457259802696) (lf 51129505521685) (lf 51129505521685)) (lf 1135011022429913260) (lf 8265136760400524181660) (lf 3211569)) (node (lf 10773096719422698307588) (lf 127008023044231) (lf 2072813) (lf 3228003))))) (node (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (lf 12148121765) (lf 44535120453701) (lf 15906480301)) (node (node (lf 92919001391241) (lf 10469507100) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 53331750412305) (lf 2007253)) (node (node (lf 117108257235091) (lf 126455112319016) (lf 117108257235091) (lf 117108257235091)) (lf 11437260579116744491030) (lf 136903762043081) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 117661971955796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738356211743) (lf 1843419) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3539321) (lf 10000343173) (lf 10000343173)) (lf 127005875298439) (lf 972891882211819656) (lf 16040911023)) (node (node (lf 17043571204103) (lf 10603724830) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 123709085524113) (lf 2023607)) (node (node (lf 30238650343447) (lf 138550545711156) (lf 30238650343447) (lf 30238650343447)) (lf 12148088985) (lf 9150562459341049888920) (lf 3391763)) (node (node (lf 10671579287) (lf 136354475212896) (lf 10671579287) (lf 10671579287)) (lf 35738356260897) (lf 1585320401323032608) (lf 3350935))) (node (node (node (lf 9597689991) (lf 9664200720) (lf 9597689991) (lf 9597689991)) (lf 11879653541) (lf 1679437) (lf 811059)) (node (node (lf 7674566190327676371080) (lf 12215148598) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686289) (lf 1744981) (lf 2056379)) (node (node (lf 118209782210711) (lf 14227767360) (lf 118209782210711) (lf 118209782210711)) (lf 16845889723) (lf 68725718605909) (lf 3490079)) (node (lf 53330676293661) (lf 11953832472922519257092) (lf 1892455) (lf 3539273))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 1417261) (lf 8707854109071898083468) (lf 1859763)) (node (node (lf 46730922074131) (lf 1925155) (lf 46730922074131) (lf 46730922074131)) (lf 29140480991253) (lf 1540295949585891398) (lf 137455464202430)) (node (node (lf 32437673631771) (lf 15435874371) (lf 32437673631771) (lf 32437673631771)) (lf 68723570810925) (lf 139103053766813) (lf 3506473)) (node (lf 303139) (lf 47833655336967) (lf 66527500509225) (lf 3539287)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 12101532526851584983048) (lf 139104127393965)) (node (node (lf 6198790635083801870468) (lf 116558702215196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719375) (lf 12396644407632502292496) (lf 8121147495)) (node (node (lf 117108525703317) (lf 100067638165556) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503480342) (lf 136904298930389) (lf 3383707)) (node (node (lf 8117414155484147122316) (lf 15772319828) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 11732417495893935570990) (lf 1843407) (lf 3522869))) (node (node (node (lf 13221601413) (lf 3309947) (lf 13221601413) (lf 13221601413)) (lf 1384489) (lf 876621) (lf 130857723101360)) (node (node (lf 9961593105864873598982) (lf 116558836432926) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 1450033) (lf 5839167571) (lf 2039929)) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (lf 100067639099544) (lf 8255152219) (lf 3293463)) (node (node (lf 35736342749213) (lf 138553901154406) (lf 35736342749213) (lf 35736342749213)) (lf 1597507) (lf 123709890961569) (lf 3522881))) (node (node (node (lf 10134610055) (lf 123154966773776) (lf 10134610055) (lf 10134610055)) (lf 385069) (lf 5436448781) (lf 2056437)) (node (node (lf 1543675923) (lf 1335363) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 12544308438262509879316) (lf 8389615677)) (node (node (lf 13745439023113) (lf 876608) (lf 13745439023113) (lf 13745439023113)) (lf 1548349) (lf 68725987057749) (lf 3178789)) (node (lf 53330676293649) (lf 14295834821) (lf 108203214755541699262988326) (lf 3342667))) (node (node (node (lf 40134926016521) (lf 123155503644696) (lf 40134926016521) (lf 40134926016521)) (lf 7315267629) (lf 5302181903) (lf 8121131093)) (node (node (lf 15944596496389) (lf 16644333688) (lf 15944596496389) (lf 15944596496389)) (lf 11363716799950764785684) (lf 1540295949585793046) (lf 8120967233)) (node (node (lf 10404369013426501148690) (lf 16643981379) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139100906021045) (lf 139103322218701) (lf 3244331)) (node (lf 1351843) (lf 98531217785703672605851654) (lf 1007723) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 119310502125765) (lf 1648378493627121710)) (node (node (lf 86321394720901) (lf 10469859356) (lf 86321394720901) (lf 86321394720901)) (lf 4228243471) (lf 14027448465) (lf 7986798647)) (node (node (lf 117108525670533) (lf 109963242962996) (lf 117108525670533) (lf 117108525670533)) (lf 12282290327) (lf 136903762026649) (lf 3326217)) (node (node (lf 34636831121435) (lf 126458199326806) (lf 34636831121435) (lf 34636831121435)) (lf 12819325111) (lf 1794207) (lf 3506487))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 1695949) (lf 958563)) (node (node (lf 927837191354310790) (lf 10604077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 26941055115281) (lf 5839151123) (lf 8389615707)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 4228358203) (lf 16846135515) (lf 3490073)) (node (node (lf 35736342749201) (lf 16913358972) (lf 35736342749201) (lf 35736342749201)) (lf 811075) (lf 1892579) (lf 3293509))) (node (node (node (lf 13355901063) (lf 86871619387416) (lf 13355901063) (lf 13355901063)) (lf 876603) (lf 7315496973) (lf 2056439)) (node (node (lf 10134659219) (lf 14227767331) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 121510599237829) (lf 139104127525053)) (node (node (lf 1261025489527668744) (lf 13422362691) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723570860061) (lf 51132995575837) (lf 3162407)) (node (lf 88521357631633) (lf 117111747289221) (lf 1108016365720846534) (lf 3391829))) (node (node (node (lf 92918464454791) (lf 136349643374616) (lf 92918464454791) (lf 92918464454791)) (lf 11879686309) (lf 1695943) (lf 7852433461)) (node (node (lf 46730922074117) (lf 100066832859176) (lf 46730922074117) (lf 46730922074117)) (lf 12685058213) (lf 14564384919) (lf 3195139)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 139100905971869) (lf 121510330736797) (lf 3522861)) (node (lf 1351717) (lf 127008023060679) (lf 2056427) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 114912455598217) (lf 1958095)) (node (node (lf 112711552868493) (lf 10940039198) (lf 112711552868493) (lf 112711552868493)) (lf 11879702695) (lf 15101206733) (lf 16712130775)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 16711606453) (lf 136903761928345) (lf 3244303)) (node (node (lf 10551816850933027127318) (lf 138552827412566) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12819292319) (lf 1008926177661403294) (lf 3162431))) (node (node (node (lf 4764852231) (lf 86871082516496) (lf 4764852231) (lf 4764852231)) (lf 10920940892388331913224) (lf 1695939) (lf 974899)) (node (node (lf 26940249612297) (lf 11275624488) (lf 26940249612297) (lf 26940249612297)) (lf 11215908654132681342992) (lf 14698602707) (lf 2072827)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 12819341499) (lf 14698569883) (lf 3391773)) (node (lf 35736342732825) (lf 1859779) (lf 129757540286628) (lf 3375433))) (node (node (node (lf 22541666164743) (lf 98966247473176) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 14832738501) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 15033172003) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 9002984002601856041108) (lf 1139548160517701820)) (node (node (lf 14563877001) (lf 14362001475) (lf 14563877001) (lf 14563877001)) (lf 35738221912093) (lf 139103322218715) (lf 3326247)) (node (lf 123705863938193) (lf 1630279) (lf 9076870067985174806694) (lf 3359063))) (node (node (node (lf 92918464454789) (lf 10940022812) (lf 92918464454789) (lf 92918464454789)) (lf 11611185293) (lf 1695887) (lf 16712114357)) (node (node (lf 46732801187861) (lf 109962437656616) (lf 46732801187861) (lf 46732801187861)) (lf 9002857884217955877012) (lf 136903762043093) (lf 3293443)) (node (node (lf 51129237020685) (lf 13422649416) (lf 51129237020685) (lf 51129237020685)) (lf 1564735) (lf 9298167940976811344028) (lf 3244337)) (node (lf 10773132750418740527108) (lf 7896134315035445444742) (lf 1941709) (lf 3309923))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139a35ec5ef0d79 0xfac27349bb87ca 0x26fe2bc8898937b 0x13a24e0c4af09d5) (w 0x1f7c274c4ef0c7a 0x554277c7310e1e 0x1b8c32786de9387 0x1b8e07c82ee8dbf)) (q (w 0x1f7a4e2c2cf0cee 0x27263df89c79072 0x1e5c2e786470619 0x1f94384870b1012) (w 0x179410a84e90fc6 0x1e42384c69907ca 0x273639889cb9072 0x3e416781510616))) (q (q (w 0x20ce41a8832939f 0xe7437382a90631 0x1b7c1b8837904ca 0x16fc32885c493a3) (w 0x197433385d88b7f 0x274e09781508b8b 0x1b044eac5fd0db1 0x271c39849d78d06)) (q (w 0x5544edc4eb13b3 0x192427549dd80da 0x194c26d49df8c7e 0xb3c18544db89c6) (w 0x1afc36c44e3826e 0x133a4f1c68313c3 0x4dc27649e5895e 0x137a4f3c4af0d32)))) (q (q (q (w 0xbba08dc11b07a2 0x192431c835b01e2 0x27ae09484e893d3 0x8b615283150459) (w 0x27b64a9832d11f1 0x249c4f0c67913c1 0x17f449349ef924a 0x27ce2fe899293e3)) (q (w 0x1b624fac6790db1 0xc9c47c49f78cae 0x2514289894693f3 0x147c4bb49fb92a6) (w 0x14544c849fd8a2e 0x21aa4fec9fd1306 0x27f443b88690a26 0x147c28e897a93ff))) (q (q (w 0x269c28d89829403 0x14644374a039402 0x280e501887710d2 0x1b7239fc8350e7d) (w 0x44c26e4a058d7e 0x1f7c41c87d4940f 0x12bc27384cd1413 0x1e2441187409417)) (q (w 0x25542fe89e28f13 0x1a145024a0d928e 0x284650484d0941f 0x192e387881b0c95) (w 0x1aca40dc6790d65 0xcac4854a138cfa 0x20643f14a15864e 0x272c3c24a179012))))) (q (q (q (q (w 0x286e41a87d69433 0x12bc2d384cd0fe6 0x287e1e78424943b 0x251a510c5fd0b75) (w 0x24a2511c9450a2a 0x218c512c8f90642 0x61c3c482f2944f 0x1e263fb87f485e7)) (q (w 0xcf40b747ad8f5a 0x1e1c17845338a66 0xfdc27c47f58e0e 0x28ae4f688629453) (w 0x1d043ecc8230fb1 0x134e0c384d30e83 0x1362516c9f910c5 0x146c4a54a2f8796))) (q (q (w 0xcb44924a31928a 0x1b6a519ca1511ea 0x1a2c5034a358d7e 0x1cae395813a940f) (w 0x169a51bc9cb0f51 0x147c4924a398a62 0xa541844a3b922e 0xf2c26d4297852e)) (q (w 0x28fe25285b0947b 0x2906446851b1125 0xbaa521c2cf05e1 0x249a175c2f50c76) (w 0x1b7a17ac67f0cf2 0x1c043974a458bfa 0x1cbe38587428e03 0x1d0e33c86831321)))) (q (q (q (w 0x1f324fcc9f91221 0x96421a87730fde 0x17f4310862a948f 0x133431c84d49493) (w 0x150c1a786dc899b 0x292e32984f889ab 0x29361bb86850db9 0x1372396c81d0e59)) (q (w 0x243a527c5790d06 0x23da528c8f50642 0x29465288327063a 0x294e44083211109) (w 0x5a52ac8350f0d 0x24e24b8c8ef12e2 0x1b7a52bc9090642 0x296e2bd8a598c06))) (q (q (w 0x1f6c52ec7f70f19 0x1344530c2f114bf 0x142428f899c94c7 0x260c285897894cb) (w 0xe5c1324a6594ca 0x206e34d881a94cf 0x298a534c7f70fb5 0x7544594a6b8cee)) (q (w 0x286c4104a6d83ba 0x200e41c880294df 0x134241cc5fd0c51 0x1dcc12c4a718c92) (w 0x29ce2b98a4c8ee7 0x11dc29a845f0889 0x195436c4a758b62 0x22ac00b465593a2)))))) (q (q (q (q (q (w 0x15dc51e48ab913e 0x28f61e784de93a3 0x246253bc69d0d65 0x218253cc86b0656) (w 0x243a53dc85f063e 0x29ee53d83250656 0x1f9a53ec6ed128d 0x13c63cc84f10e1a)) (q (w 0x19a253fc3cf0b81 0x19241774a818d92 0x2a1628986b29507 0x215a543c67d0d3a) (w 0x19f453b41bb8376 0x2a2e14f86309513 0x1be2546c06f1079 0xc3b78a8f903a))) (q (q (w 0xdbc1ba82649523 0xc54787ca9527 0xb3c1764a8f886a 0x2a5e23b83fe952b) (w 0xeec5438a8909fe 0x20d43e04a8780b2 0x18242de47c18fae 0x2a6616783089513)) (q (w 0x2a6e1b8837904c9 0x37a381c7050e05 0x20ac3e440df85be 0x992382c4350e32) (w 0xb84334471984fa 0x2a7e3fb87e4953b 0x1ecc1e34aa18f2e 0x10d43e48aa38dea)))) (q (q (q (w 0xbb40fb85c0954b 0x154407f84ce954f 0x105c2e04aa98cee 0x1bb44314aab8a46) (w 0x1c2c3cb8a98955b 0xdfc34c84e70fca 0x2abc194885e955f 0x21b44308229095e)) (q (w 0x1b9c27a8315054a 0xf7c33c86bf0d66 0x2abe02c820d03e2 0x21ac5578aad10f1) (w 0x2a1e2ea869d150e 0x8a419486ed1221 0x2abe02c81f1054a 0x1a64558c35d1291))) (q (q (w 0xdfc1678309138a 0x1e343ea870f0f22 0x24a2559c7db0e16 0x2ace5598ab58dda) (w 0x1c3c3c28ab11389 0x12bc49983090f22 0x2acc267863d0c92 0x3e41bf854f0ce6)) (q (w 0x2ace33d86b29563 0x2abc5588ab789ea 0x16ea557c20d0d3a 0x1a642734ab18bfe) (w 0x105c5584ab9895e 0x111435984f50a46 0x1b9c2fb864f0d8a 0x1a741dd8477155e))))) (q (q (q (q (w 0x2a1c2e985d50b42 0x181c2224aaf898e 0xeec318862b08e2 0x106430386289577) (w 0x1acc13284f50a46 0x193c36286c7088a 0xc5437384770bee 0x131c0f885a10776)) (q (w 0x18c413d8628957b 0x2abc1118abc957f 0x1aca557c5d50d3a 0x2af637384f50c9e) (w 0x2b0633e84ff0d65 0x138a561caa109d1 0x1b142cf44e38d32 0x19a2562c6e708ee))) (q (q (w 0xa941d183450cf6 0xd1623b859f0a72 0xa941a286c70745 0x14e620c8630868b) (w 0x19f44c78abb04c9 0x90c563c5390d66 0xe6423b859707fe 0xeec1528229068a)) (q (w 0x139402c81f10b42 0xa7c1218228868b 0xffc35985391593 0xd1437384770c9e) (w 0x139402c81f10776 0x9ec20c8628868b 0xffc13286b3158e 0x165c2fb864f0d8e)))) (q (q (q (w 0xeec3738ac508ee 0x13941a28223062a 0x1640f885a10d3a 0x9ee55785d30baa) (w 0x9921a2c67d14f9 0x144c54b4ac58d8e 0xd1435984f5130e 0x1a741dd8aaf04f6)) (q (w 0x2a84186427b80b2 0x4bc16784e9068b 0x2abe2388630952f 0x270a563c53907fe) (w 0x75c4444acb8252 0x1fdc3e24acd9092 0x2b1e1dd8ac68f8b 0x55c39cc70d0e71))) (q (q (w 0x2b460798882959f 0xa3ecc7d9106d 0x16ea37cc6fb0df2 0x1ccc0ab46fb8cf6) (w 0xbc432484ce906f 0x2a02569c7870fae 0x1c343b444bf897e 0x1e6638687988ed3)) (q (w 0x290a540c21f04c9 0x1c343c74ad581f2 0x1e3e54882588e1b 0x962548c0f302ad) (w 0x1c4207476f8ede 0x1f2e3e5843495af 0xdb61b9836d04c9 0x1aca56cc951110e))))))) (q (q (q (q (q (q (w 0x2a7256dc67909ea 0x90c13282290d86 0x7c43188abf053e 0x2ade34e8ab695bb) (w 0x1cca56fc5fd0b79 0xbc2570c787106a 0x19dc3c387d714e2 0x2b963e2840a95c7)) (q (w 0xbc2573c0f31119 0x1f0a574c67701f2 0x3e456847c39032 0x2bae3e084d095a3) (w 0x2bb6038806d1085 0x1342577c60b0b79 0x1b7a578c5c10782 0x2b7422d8abb04f2))) (q (q (w 0x221a307c60f00b2 0x1cca55dc1cd0382 0x1bcc0014add9436 0x12a406546f58dea) (w 0x214c079889b03ae 0xa7c0a888bb130a 0xe1c038806b054e 0x25544868229039a)) (q (w 0x1cc43cb830f0652 0x1f7c3f2870f0e16 0x24fc34c812f09da 0x16410681f107be) (w 0x2552579c05b095e 0x1c3c3988155039a 0x1a6409784ed0fbe 0xf7c18f893f15e6)))) (q (q (q (w 0x2adc4cf84af150e 0x2bd64e3878495e7 0x1a640978ad509da 0x1d9257bc677095e) (w 0x2be639a87659032 0x1bca57dc3df09cd 0x1534379c0031546 0x1c402f8065024a)) (q (w 0x54426784d11547 0x1c2c39987db02ae 0x2ba43c3878d0e0e 0x12bc4b988f10c7e) (w 0x1c2e0e680f90cee 0x2b8c0ab8aa302a1 0x1c3c383873115a6 0x1c2c57d87df0fc2))) (q (q (w 0x8844868955039a 0x23c41ef8af7127e 0x3e433b84af12e6 0x1a7455586b28e0f) (w 0x2adc26385d30b42 0x2764276470b83ee 0x1a6409789d30f0f 0x1c2c38347db895e)) (q (w 0x2adc4cf8af3124e 0xd142764707950e 0x1c1e33d87068e17 0x5423efc5f71589) (w 0x2a8e2678a8795ba 0x2aae0f381eb15d1 0x1c1a562c3c10995 0x6d4565470784f6))))) (q (q (q (q (w 0x1a641c3830e9597 0x2b8e35f86e695a7 0x20e2564c1f11591 0x1acc29184190baa) (w 0x2adc34e87070cf2 0xc1a383c5a1098e 0x2292183c30f0c7e 0x144c1ff430f8252)) (q (w 0x2bce1dd8987156f 0x1a742ea82a515c5 0x139456386b295ef 0x2bf6238883895f7) (w 0x7c4114831515c5 0x2bdc34e85d500b2 0x90c33c8afa95ff 0x1a742ea805915fe))) (q (q (w 0xfdc289898695f7 0x90c56d8ac695ff 0x1a7435985d500b2 0x183c1324ac78cf2) (w 0x19a436086c3088a 0x263c29183fb09e6 0x174c2ea85a10776 0x1640f882290626)) (q (w 0x13fc57e8af28627 0x2bec57f8ac70626 0x1c1c2ea805915ee 0xc4e33c869d0d66) (w 0x1702279c699152d 0x1924276460f87b6 0x2b1e31c84ec952f 0x55a13dc27b1325)))) (q (q (q (w 0x1e441864adb81ea 0x1c1c13d470f8e1e 0x26c064427b8626 0x1cdc52e82ee8627) (w 0x22b231ac6350e0f 0xb1c06447918252 0x2bce1ed84da94bb 0x136257bc3cf0851)) (q (w 0x2b0455b4afb879e 0x11dc33e83bb0d66 0x9ee02c869d04f6 0xc941ff8ac9155d) (w 0x1a74359850b0a3e 0x9ec2ea80590776 0x2abe28586b284f7 0x1c2a55bc51f0d65))) (q (q (w 0x19ec13d470b8d32 0x2bf61c38a9884f7 0x19a257fc51f07fd 0xdf21a4c34b0692) (w 0x13c418843418682 0x145c50943118d32 0x11dc57f86b28697 0xeec55e86e70c9e)) (q (w 0xc94196822895ff 0x1640f88aff054a 0x1acc29c83fe95ff 0x2af4373864f08ee) (w 0xeec0f88229054a 0xbba29cc0591592 0x14645594b019432 0x1a7423b83ff1607)))))) (q (q (q (q (q (w 0x2472582c0590776 0x21bc49a899509e6 0xca41ef820d160a 0x1a742ea827b0a72) (w 0xc1c4e68150960b 0x262409381b301f2 0x22cc49a891d1296 0x2b04106859b0b1a)) (q (w 0x21ba583cabd06fe 0x2c145838b098b1a 0x175434e85390652 0x183437d453984f6) (w 0x1acc22283ff082e 0x193c36287df08ee 0xc5455e86e70bee 0x1a740f885390446))) (q (q (w 0x17542e980590776 0x105e2ea869d15fe 0x14e62e084610b79 0x174e07981bf0fb5) (w 0x2792306c0f31109 0x156426746c58ab2 0x59c0b48a46957b 0x2c162db85da95ff)) (q (w 0x140a44b078d3a 0x189c1324b0b800e 0x1f063e08412961b 0x2c3e4e08a09099d) (w 0x212e038806b1095 0x10a2588c6450b9d 0x16dc2ec4b13894a 0x279450484ec962b)))) (q (q (q (w 0x2c5e257869507ca 0x191c3fb880b0b9d 0x1a5427683110fca 0x15bc24c85b08623) (w 0x1f663ec86d28933 0x1e3a3f2c8191011 0x59c0b280a70152 0x2a60d6819f0346)) (q (w 0x13a40d6c9c7103d 0x2c6625286309013 0x133a58dc1730699 0x178c4be4a6f94de) (w 0x17f436d4b1d8bce 0x2c8602685da963f 0x1b9a591c11309bd 0x1a8c5824b258cbe))) (q (q (w 0x1c0e3818002964f 0xc42594c6a30bb1 0xf942e84b2b87ca 0x2cbe2528632965b) (w 0x1f5c41a87e109cd 0x299e1ce8a668faf 0x19a2598c5fd0b85 0x1ec43d74b338686)) (q (w 0x2cd625284268f5f 0x1b12403c823100d 0x15ac26e46c58cda 0x17fc1e685ba9047) (w 0x19dc07f8abc966f 0x2c3e2578b0e9673 0x2cd23a4c7b10e91 0x4dc49f4b3b87f2))))) (q (q (q (q (w 0x197c2e14b3d9176 0xeec2014b3f8db2 0x10061dd84008807 0x13121ffc3bb07fd) (w 0xee41ee44c5877a 0x8a60f8822887bb 0x82a115c1f10455 0x7c4116420b83de)) (q (w 0x2b0634f8ac0845b 0x8722f4c5e90bf5 0x7ac16c421d83d2 0xf261d883c885b3) (w 0xfba1e3c3b1078d 0x17ac30b43ef8766 0x17ae2f586148bf7 0x7f22dac5ed0b69))) (q (q (w 0x79c0ff41fd83ce 0x18563388a4283ff 0x2a2230bc67715a9 0x232c56c4a438d02) (w 0x29fe3438a7e9513 0x183a56ac68115dd 0x1a2c591460f8d0e 0x26ee34a89ba95b3)) (q (w 0x2b4a4dec6951379 0x1a0459f4ad3826e 0x2af63398abc95df 0x195253ac3b914e9) (w 0x1bfc00146558d7e 0x1bde37b80028dff 0x112001c6fd0005 0x1c9c06a40458e22)))) (q (q (q (w 0x1bf63b5825881ab 0x962388c76d04b1 0x1dd413a42598ee2 0x9d63bb82748e4f) (w 0xa723b5c7790539 0x1e0416c429d8ef6 0xb663c182d88edb 0x10d23b8c7c90869)) (q (w 0x1f3c21a47758f9a 0x1dde3fe85b4886b 0x16d23bcc8010b69 0x1fec2da477b8ffe) (w 0x1e0641886bc8b6b 0x1af23c1c82f0d79 0x20d406a46bd9052 0x1c9e41a872681ab))) (q (q (w 0x1cda022c8190089 0x1fdc3a347378fee 0x1d163d887448e8f 0x9d2392c7b10e49) (w 0x1ec414e42758f62 0x1e7e415879e853b 0x1eea3abc82b0ead 0x20ac37e47b19056)) (q (w 0x1dc641587708dfb 0x1af22dac82b0b69 0x20b43f546bd9056 0x1bde41686f68f77) (w 0x1d42388c82d0e21 0x20743ad4751903a 0x1ed640e87b48eb7 0xa3bbc81d0eed)))))))) (q (q (q (q (q (q (q (w 0x205412c4003902a 0x1c863f7872084b3 0x1f4a3dbc7ef0f6d 0x1fbc37f47c98fde) (w 0x1dd63f787748dff 0x1d52391c7a70e45 0x1e9c3af47558f4e 0x1c5e3d387168ebf)) (q (w 0x5a3cec7a70f39 0xef400b443f887e 0xee61dc8016877b 0x5a3d3c8cd002d) (w 0xebc00b47cd92da 0xeee1dd8016875f 0x5a1dfc3bf002d 0x110c00b44398872))) (q (q (w 0x1f3e47e80168887 0x5a3e9c959002d 0x250c00b47eb92ba 0x1fde4ba80168fdf) (w 0x5a3fdc961002d 0x25a400b47fd925a 0x200643380168fff 0x5a40ac965002d)) (q (w 0x222c00b4819922a 0x5600a8444802f 0x111240ec8d10889 0x44222400b8016) (w 0x1116475881c8023 0x1f323d3c1e50f4d 0x233c1d747cd91d2 0xefe0fa83be875f)))) (q (q (q (w 0x1dea3bcc1ed0ef1 0x7b42da477b83da 0x1dde0f687768b6b 0x1f4a3e7c8bf0f9d) (w 0x23643f547d391aa 0x1fbe46587ee8fd7 0x1fea3fbc8f30fed 0x231c3fe47fb91ba)) (q (w 0x1ffe47287fe8ffb 0x2052400c85b1001 0x230c40c481591c2 0x5e43f80169033) (w 0xeb232ac6a70ca9 0x20761c384e3146e 0x1e3a414c07b1675 0x7ec415c2d305a2))) (q (q (w 0x2bda416c2eb05de 0x544b8482f894a 0x20c64d9800b0022 0x20d625283d30851) (w 0x219e1c381370615 0x884445c6ab0bb5 0x23463cc830a919b 0x18cc36182c506f5)) (q (w 0x1a042fe86df0db2 0x12bc3eb8b3891d7 0x127c31448fd87ca 0x163c00849158bfe) (w 0xa1436e492d8b0e 0x245c1f2891e9287 0x257630c862a92b3 0x13a425b83e70df1))))) (q (q (q (q (w 0x1a444e0496189d6 0x22b41c3892e92cb 0x23f634a88fc92d3 0x138a40ec35b1039) (w 0xe1c4b6c2cf1602 0x186411085d892eb 0x1b7a51bc6a70b6e 0x12c45474b018af2)) (q (w 0x2b742664a8f8966 0x3cc59dc1571647 0x29c41774b3f8aa2 0x1e3a538ca551436) (w 0x8e25a0c211042e 0x13e25a1c1f7041a 0x3bc0ab4b458cc2 0x2c6e16e8b1a968f))) (q (q (w 0x2d260f481e70471 0x5425a5c21d0471 0x20c2090c0e70242 0x2b8c23e8b4d8b2a) (w 0x75c4434b4f8d4a 0x8542e74b51908e 0x28be2ba8a2e96a7 0x2c00880150fdd)) (q (w 0x2d5e109830c96ab 0x1e925acc07102a9 0xcde19b839104b2 0x132a08dc68b0235) (w 0x28d21c8c3b50762 0xb6c19947a58c0a 0x1dc43e84b5b85fe 0x17cc1548a928fa3)))) (q (q (q (w 0x191c2e74b5d83e2 0x2d86146830896bf 0x2d8e0f481e70475 0x229a5b2c6190c5d) (w 0x3dc0ab4b678b36 0x1ce44134b6980ca 0x2db6358815516d7 0x18c25b7c59b1175)) (q (w 0x5b40d04b718c32 0x2dd6038823a96e7 0x1a1417f86630db9 0x2de6038841096ef) (w 0x55a5bdc0350771 0x34c2674b7d80e2 0x2be411f40d381ce 0x7bc5bd4b7f82ae))) (q (q (w 0x2d564a88b5496f7 0x2e0637786e912a9 0xdd634283750f49 0x1dca3d2c20d0631) (w 0x1762158c2b1056a 0x1fea5c1c61d0446 0x266c00a800b0022 0x2e1e10b85ce970b)) (q (w 0x1da418c820d0475 0x15ec2b388309713 0x2e3610a823a9717 0x176c2eb82a904c9) (w 0x1b74302865f0d86 0x126c4184b8f8dbe 0x1b0c36d4b918922 0x2a4c30286da9727)))))) (q (q (q (q (q (w 0x445bd4b9584ca 0x2e663cc880c972f 0x27360aa89cd060d 0x27325cdca1b09a1) (w 0x22a25cec387024e 0xddc52d4b9f8b36 0x8f457c81549743 0x2e8e2a7893e95f3)) (q (w 0x176c2eb82a90451 0x109c0158420974b 0x2ea608684de974f 0x1f7c13283990dcd) (w 0x278a5d5c2c70586 0x1b9a5d6c6030aea 0x18c25d7c6210742 0x1a6c3594bab9756))) (q (q (w 0x2ece09388b09763 0x256a5dac0f31579 0xe1c1854bb78722 0x17ec2e54bb9824e) (w 0x49c1c381a29777 0x8b6116824c977b 0x1a5c1c282190611 0x2f0610d830c977f)) (q (w 0x2f0e236846b0b95 0x33405880970fdd 0xe1c1834bc58196 0x105c2ec4bc7824e) (w 0x15fa20bc69b0bae 0x100a2bfc5830876 0x19f426f458388ee 0x2f2e3538ae29793)))) (q (q (q (w 0x2c825e6c68113a9 0x17fc3194b218096 0xaa42ea822a979f 0x1c1404a45d580b2) (w 0x2f4603d83bc8e0b 0x241a5e9c13712c9 0x17025eac8ff0bc2 0x13825ebc64d0cb2)) (q (w 0x2c444dd4bd98976 0x180410385bc9623 0x16e62dc84e097b7 0x2f762eb827b0bb1) (w 0x1bea5efc5b70b79 0x1bb44864be18b6e 0x2f9634a89c097c7 0x2f9e34e85b717b9))) (q (q (w 0x2584092812d0e05 0x172a4b0c7cb086a 0x173a5f4c4e9142e 0x12e426c4beb942e) (w 0x2bee2868afa97db 0x6225f7c29f0455 0xc220d2c1a5034e 0x13b20d3c1e903d6)) (q (w 0x1b44244bf1825e 0xecc24184ab081a 0x272c40f440d8762 0x2fd62db866897e7) (w 0x70459f4bf78cf6 0x2c8e5918150967f 0x2fe607981c10aa2 0xe462a786730721))))) (q (q (q (q (w 0x244a5fdc32911f5 0x3c40a84bfd8652 0x30060e6815097ff 0xca40aa807111f5) (w 0x3cc2a884cc9807 0x301e33c8ab6980b 0x30261da83b317e1 0x297c1774c0b8d32)) (q (w 0x281e2888a06981b 0x303e4e3881f0d61 0x175a608c4a512ad 0x1a8c609c62507e6) (w 0x305e3778940982b 0x30664a086ef12c5 0x2f3260dc6810db1 0x9042ec4c1d8d7e))) (q (q (w 0x1a8c30c895d0b7a 0x257a4aec6810b6e 0x2c1d74c1f8b1a 0x308624983af802a) (w 0x19bc4b9856b12b5 0x1a0458f4c238cda 0x309e07f82ee984b 0x30a61da83b309cd)) (q (w 0x139a615c2810415 0x30be40f8c2d938e 0x2d4a514c6a91451 0x27525a9c3b70766) (w 0x127c6104c318d7e 0x10362068c109843 0x1f9a608c6bf14e5 0x1a0c41148d191a2)))) (q (q (q (w 0x15ac34189d49867 0x30d630186d893ab 0x2eba61bc9c71571 0x19e458f4c398d7e) (w 0x30ee07987da963f 0x2c7a52cc56f14b1 0x174c4444b1f8d7e 0x1c344e2891306ee)) (q (w 0xd3c1d98c0b0fce 0x137422f84de8ba7 0x30fe23e86e6987b 0x2d4e34b85e516a5) (w 0x10a2620c1cd1281 0xcb447d4c438936 0x311e33d8bb0988b 0x13c2610c96b1841))) (q (q (w 0xe1c09b84e30d32 0x164c2c688a912be 0x136a624c3b50766 0x140c3594c4b8ad2) (w 0x19ec34f8aae989b 0x314634f8ab2989f 0x314e33c869f0d65 0xf7262ac5070d65)) (q (w 0x18642eb4c5794b6 0x316e34f8c4c98b3 0x13e262ec3dd0b81 0x1a74559405580aa) (w 0x19dc07c84d098bf 0x2eaa630c3b1076a 0x22a44248619081a 0x300c4a081b30392))))))) (q (q (q (q (q (q (w 0x4bc34e896b119e 0x1f8c3e187e70e72 0x1a641d983b517e2 0x2f9a206c51912ae) (w 0x14744b18bab8c32 0x1f945a98bfa98c7 0x286c63089130fc6 0x143c4ad8c0b0fc2)) (q (w 0x14644ab851d10ca 0x1b7417c882297f7 0x19e435986570cb6 0xbdc2de42f98ad6) (w 0x552633c6db18cb 0x2a7c4dd4c6980da 0xbba636c80b18d7 0x28f2637c2cf0cea))) (q (q (w 0x1a0c5174a3d8d0e 0x10a2517c4b909fa 0x15cc60e4c718922 0x31d633086dc98e7) (w 0xbba63bc0e11479 0x1bac4b94c79859e 0x275635f89d498f7 0x306e2fe85431835)) (q (w 0x25043758c3112e5 0x446104c318d12 0x31f625e84dc9843 0x286c5db856b18f5) (w 0x441d74c7f9042 0x18c4231847d075f 0x320629a896b0c66 0x25ac4678a9318f5)))) (q (q (q (w 0x2e4e2fe8b929907 0x99464186eb12e6 0x25ac46782c50582 0x25ac61048cf8d12) (w 0x157c63d4c218926 0x320e22d8c2098f7 0x31ec64188cf1901 0x31fa467cc311282)) (q (w 0x18a263fcc230a86 0x25cc2fe8c818c32 0x1ac42f186eb12ce 0x320c46788fb18fe) (w 0x24ac349894118f6 0xeba467cc311846 0xa8431743af92d6 0x20d6041883492d7))) (q (q (w 0x1ac2611c0e102c1 0x12f451e4c318cde 0x31fe2db85c098f7 0x1342641c6bf1849) (w 0x31244a04c85981a 0x244c643c92b1893 0x161c61048cf919e 0x312662489129843)) (q (w 0xeba644ca5505dd 0xf3c2104c8b8b1e 0x31261958c48991b 0xe1c604812f11a1) (w 0x164c4af88a90d32 0x312443289410b1a 0x150c2b48bb6991f 0xca403588fa9923))))) (q (q (q (q (w 0x270c44481df1092 0x6a409783b31876 0xf2c60189569927 0x256c0a880e109b6) (w 0x32442d881a91926 0x1f9c3f087391436 0x31244328c09025e 0x323c31d863f183e)) (q (w 0x30265a989669807 0x24ac6438c031225 0x322a601c8cf12de 0x2fda601cc030b0e) (w 0x30846014bf78d3a 0x259a601cc03093e 0x31844898bfb081a 0xed45f887e11436))) (q (q (w 0x140c4af86990766 0x256c28e88651256 0x233c4b78c030a1e 0x233e1ae82ec881b) (w 0x21941c88a091815 0x13045144a0992b6 0x2fee2838c509453 0x24ac28f85131411)) (q (w 0x2fec4af840d12c6 0x300e32d8a3c9413 0x320a504ca09188d 0x144c432895b0ba6) (w 0x28244b9881b0a3e 0x25045fd895f1256 0x318c4018c088ba7 0x255c1c887d51413)))) (q (q (q (w 0x258c28b895b0ba6 0x30264958c47081a 0x311c2e98a0912ad 0x150c60e4a099256) (w 0x28243ea8bb7183f 0x244c33b8c0912e6 0x311c28b895b0656 0x31845fe4a09988a)) (q (w 0x128c04e80cc976f 0x16742cb83af1813 0x22244248acd0592 0x3c4454805b00da) (w 0x7346008bb902aa 0xca448982cf1282 0x1f9c39c8799025e 0x282443286991816))) (q (q (w 0x10344b185d312ae 0x2eac4b343af9256 0xebc47d88a996a6 0x24ac60587e30fca) (w 0x174c4ab8a0910ca 0x54a1d7c40d12c6 0x259e07c8c6115ba 0x3092566c3771489)) (q (w 0x22a256ec6bf06ee 0x25cc1c887d51006 0xec459f888915ba 0x1c420689631256) (w 0x174c4ab8a0910ca 0x259c0938b9e8723 0x2b044ad83911226 0x255c03883af12be)))))) (q (q (q (q (q (w 0x24ac50488650ba6 0xebc560895e8723 0x3e462081569113 0x256c5db87dd0e72) (w 0x258c50488651112 0x2ff41c888fb081a 0x2e7a454c39111f6 0x9341068941178e)) (q (w 0xca4489861703ee 0x16c03688490592 0x1f743cc870d1152 0x23ec444895b176e) (w 0x21941d7895f0722 0x24ac2e989571412 0xebe1a78c248723 0x18aa2e9c4910c61))) (q (q (w 0x323223ac63308ea 0x18aa1f8c3f10922 0x187c31848498c46 0x22a6239862e9113) (w 0xe444b7840d1831 0x10361e78bec8723 0x16ea495c6650b75 0x194c33285c11856)) (q (w 0x41e0838c7a8ca7 0xc624afc6811441 0x1a0c26c49678d5a 0x18445714a098ad6) (w 0x15bc2af8c8a9443 0x17f434086bf0db2 0x25bc4a086eb12e6 0x2d4e4b18391064a)))) (q (q (q (w 0x2d4a5cfc27f0415 0xe44192896f182e 0x1a9c1cf831896a7 0x24a40978a2a976f) (w 0x2ff607c89d297db 0x1faa605c9df0619 0x263c008800b002a 0x2c6e1cc8b1a982f)) (q (w 0x30662b8809d0311 0xc341c080cf0f1d 0x18aa3c7c309177e 0x1b7c54d861d0582) (w 0x11e402684029843 0x175a615c4210852 0x1aac54e4c418d46 0x177635185dc953b))) (q (q (w 0x1c62509c50f1425 0x117c36c8a450d86 0x16f4154803507ba 0x2c1c2fe85d70b76) (w 0x1acc28c8a130b6e 0x82a38cc69d0cf2 0x1bec13e8b07806a 0x291436c865f0b7a)) (q (w 0xddc4434c458bfa 0x23362db88cc9893 0x1c0a0ddc1cd0375 0x2002628c0ed0202) (w 0x21d40058011002a 0x2f2e5338bca98c7 0xc2a63dc6710d61 0x272c097869913be))))) (q (q (q (q (w 0xcfc1324c87938e 0x322e36e86d9050a 0xbba5ffc1ab17fd 0x1a1c206482b9056) (w 0x4e45ab81fc881b 0x1dcc3b786ff0ea2 0x96c12f837c96af 0x79c0f588ce991b)) (q (w 0x323e54f89c0919f 0x324e09b8c918f2e 0x325e34c8c9589c6 0x1ac2467c675119d) (w 0x13a25b5c15116d6 0x1bb446f4c9987be 0x1c41f28aca9937 0x1a541f285ce993b))) (q (q (w 0x2dd264fc1ed03d2 0x23225bac1e703d2 0x1bac4764ca18dd6 0x329665088f09947) (w 0x2f2a58ac2231629 0x79437588f10c42 0x96c18f88ed11ce 0x7840654ca79192)) (q (w 0x17f44784ca98956 0x2a4c6524cab8cda 0xc7c47688e703ca 0x1ac0ab4ca5994e) (w 0x5400587a6994f 0x157c2c78cad925a 0x237c4788a0f0ade 0x23b447386ef0dd6)))) (q (q (q (w 0x32964648ca5063e 0x2f7a657c6031469 0x238c1018cb18bfa 0xc32659c6850bc2) (w 0x7ac0f486b117e6 0x32d62c9889c97e7 0x7a43b089cb15a6 0x4400a87a6996f)) (q (w 0x11fc23285350016 0x12ac65480cd0b62 0xabc15d884103c2 0x32dc5b18b4900b6) (w 0x2e4c132447f91ce 0x18a417b82070c3a 0x12942db85fd0b7a 0x179c2f188d311c6))) (q (q (w 0x23b445e88c908fe 0x163446d832b064e 0x329446288e703ca 0x4dc65a447f8d0a) (w 0xc9c45e85e717e6 0x2314349851b11a6 0x19bc28288db194a 0x1474476851111ae)) (q (w 0x4bc46d447f88fe 0x7ac0f4858d061a 0x163446d45058d26 0x21f40df80f313a6) (w 0x1e5c39b86bf14e6 0x231423f88590a0a 0x15ac20647a7994a 0x12b4411440d8a1a))))))))) (q (q (q (q (q (q (q (q (w 0x6a40a884eb01c2 0x4bc252856b0b62 0x1a14286840d11b6 0x1e5c54f87370d26) (w 0x231423f88590a0a 0x10363d388d7194a 0x234c65985e71179 0x32ac4f1440d881a)) (q (w 0x235c2b5840d0d62 0x14144e5881f0f4e 0x231423f88590d26 0xf72206c8c9194a) (w 0x16f42dd856f0412 0x16dc52285fd1426 0x234c2f288e30d3a 0x23b43428329117a))) (q (q (w 0x195c6124505881a 0x1a1428285190d66 0x2b7a282c40d11da 0xbdc28c86b30cb2) (w 0x1a1420688ed0a0a 0x179465888e28f4f 0x141417b87a711a6 0x23b43428329117a)) (q (w 0x6fc5484505881a 0x29cc509887d11ae 0x1d9c39b86bf0d36 0x14140f381e90476) (w 0x11fc42c8329117a 0x141620688ed1192 0x236c0d48c3b10f9 0x1a7c1ef8a7514e6)))) (q (q (q (w 0x109c21488d70cae 0x146425382f90d66 0x1c403588d31082 0xca445e850500b6) (w 0x1a1465288c511ce 0x1034476847f10b2 0x11fe097830c881b 0x14160798add10f9)) (q (w 0x235c2898c030d65 0x1cdc0a880e10a0a 0x7a4097830d0f2e 0x216446481cd03d6) (w 0x237c47186970656 0x32944628685081a 0x1e9e34f8c548a0b 0x1416342850511b6))) (q (q (w 0x173434d837f1441 0x1d844e58803034e 0x234c2f280710476 0x7a447186970a0a) (w 0xcac42c81ed03ce 0x32944628329117a 0x21061038ad48a0b 0x2e74510c59b1139)) (q (w 0x236c28388d300e2 0x216446481cd03d2 0x237c19488bd0656 0x1acc65288c5081a) (w 0x2a4634285050d3a 0x144c5b1c9c111ad 0x2a7c0aa807111a6 0x4bc18687970e6e))))) (q (q (q (q (w 0x1a743598a910d32 0x216446481cd0a0a 0x23140f581e90656 0x103446f8685194a) (w 0x2322282c329117a 0x2fce46f8a918dde 0x103628288ed081a 0x2b8a282c63909d5)) (q (w 0x2322601c6190d46 0x30ee20688f10dda 0x236c61d8c4d11bd 0x3294462868d0d32) (w 0x163464d4c3b8cfe 0x313620688f11192 0x2d8a62ac46107b9 0x1e5c54f869b1426))) (q (q (w 0xcac42c812f061a 0x231461d8c4d11b6 0x2d8e0f581e9194a 0x30ee0f581e908fd) (w 0x237c20686ed11e1 0x27925b1c8c916c6 0x2d8c6514c4d8a9e 0x1036464840d11e2)) (q (w 0x237a5b1c1bd02ad 0x1a4c3584c9b8b1a 0x329628a8a3c9947 0x32a62ec847907fd) (w 0x230452a88cf1191 0x1a1c27048cf881a 0x187c2e94cab879e 0x19f42898bb08ba7)))) (q (q (q (w 0x32ce5d588e29963 0x284c46f4cb78bca 0x1bac47686a10dda 0x231265cc8d71192) (w 0x7ac0f48cb908fe 0x237a23fc8cf0f26 0x23243768cb98b26 0x23141868137113a)) (q (w 0x7ac0f488cf0f26 0xc9465088ec919f 0x11fc42c88cf919e 0x328630c841688ff) (w 0x30ea57ecafd1969 0x23040f386171432 0x14643594a19881a 0x29a436684ce996b))) (q (q (w 0x2aac3c2878d0c96 0x12bc467885901f2 0x7b40f5867508fe 0x23c223fc40d1182) (w 0x133c2a186b5179a 0x192c23f80f9119f 0x230433b81ed03d6 0x2b1265dc4af081a)) (q (w 0x16dc36c85bb0a86 0x178c47186810bfa 0x2b1620688c10cee 0x2d2417683a91191) (w 0x30c441387690e1a 0x11fc47881e7158a 0x7b40f5864b0d6a 0x12bc20688c10cee)))))) (q (q (q (q (q (w 0xebe1d782ec958b 0x7ac61888270e1a 0x19dc23f88f103ce 0x28fa65ec40d1182) (w 0x19dc4674a3f8a36 0x3082467c40d1182 0x234c2f088e30bfa 0x21f40ee8573147e)) (q (w 0x1bbc46f88cf01fe 0x2b1445e8cbd1192 0x11fc47888e703ca 0x7b40f5864b0d6a) (w 0x12bc20688c10cee 0x233e4768cbb10b2 0xbb4562c34f1905 0x79c0f588cf0f0a))) (q (q (w 0x230433b847f11e2 0x7ac1d748cf881a 0x1034460867703ce 0x1f54386864b0d6a) (w 0x7b40f588cf0fba 0x19dc257847f11e2 0xbb20f6c40d1182 0x1c340d38b49074a)) (q (w 0x327c40687990ed2 0x23040f381eb0bca 0x15cc36e41a7881a 0xbb407f834f10fa) (w 0x19dc0f381eb05e2 0x2bf21d2c40d1182 0x1afc1d287851396 0x103446081e91192)))) (q (q (q (w 0x11fc47881ed0cf2 0x234c0d38cb2874b 0x232445e8bb10a3e 0x21641d288df065a) (w 0x103446086771432 0x11fc47881ed0cf2 0x1b7461c8a9a834f 0x21f42a1889d074b)) (q (w 0x54455484cf0252 0x1e3439b8a690d7e 0x232407c81cd1556 0x239c0f2832510b2) (w 0x10344608677095e 0x69c46286a10cf2 0xebe0f6847f11e2 0x1c40ab83ab046d))) (q (q (w 0x2324359851911a6 0x1e2c3c687650e6e 0xc9442c80f91556 0xc8c45e83af11be) (w 0x19e40d388c50d42 0x23040f381e903da 0x69e23f88f1081a 0x235c0f6c69b1425)) (q (w 0x14141764237834e 0x15e435f86dd069e 0x2a7c60080f110fa 0x1e4c3cb8a550e6e) (w 0x79c0f58c3b025e 0x235c341840d1182 0xebe23f88f1034e 0x227443e85790749))))) (q (q (q (q (w 0x5540ab812901e2 0x230447381e50e6e 0x69c46b8683081a 0x11fc47886bf00e2) (w 0x1d9c65b8b74874b 0x231419188bd074a 0x144c0e688d3075e 0x1a6c1a586b310b2)) (q (w 0x23c40d388d70d06 0x232411b88df08fe 0xe96386880c846f 0x8dc47686ef1971) (w 0x7a41868137113a 0x5821d7c8c903d6 0x31d44114767811a 0x2fcc34185110ad6))) (q (q (w 0x185417680e1069e 0x7ac1d7879314aa 0x23c40d388d703ce 0x8dc476867108fe) (w 0xebe42c840d1182 0x208e11b8a9111d9 0x32b243ec4730b61 0x11f4304858711ce)) (q (w 0x28144f182851796 0x15ac34188e703ca 0x23c441188df119f 0x23140d388d708fe) (w 0xd3c52243af875e 0x2a463558b149433 0x272c61d88cf1189 0x28141a782ed0f0a)))) (q (q (q (w 0x1a0c0f381eb0ad6 0x11fc47881a711ae 0x230411b88ed0ce2 0x237a0d3c3af081a) (w 0x133a0d3c1a71046 0x1c446941e794be 0x6cc1ef84191386 0x22745938abf0252)) (q (w 0x1b9c1cf831514ce 0x18645d884170cbe 0x238c34688e703ca 0xc8c45e88c90d2a) (w 0x1a44476832510b2 0x19ec0d38699118a 0x69e0d3869111da 0x1e144e58bc71441))) (q (q (w 0x21641918aab118a 0x103446081e9065a 0x2df20f2c1a711b6 0x216446980f9039a) (w 0x140c285850711be 0x103446081a711b6 0x1a7c3c687370d66 0x22f433d81a711b6)) (q (w 0x2abc42c41e583ca 0x236c34f81e51556 0x1034460867b034e 0x79456088d683cb) (w 0x32820f2c1a711b6 0x79446441e98b6e 0x4f609e8a2883cb 0x69c46d86ef1935))))))) (q (q (q (q (q (q (w 0x69e46481e511da 0x15ec0f2c03507b9 0x1a0436f85bd0b76 0x180c24f863283d7) (w 0xebe5a98864846f 0x1dda206c3b70ef5 0xedc3bc4419876e 0xede1db85b488ff)) (q (w 0xeba2dac6791469 0x1454083477798c2 0x4f6284813c820f 0x20a23bcc50d105d) (w 0x1a745ee477b8a36 0x20a63488c309047 0x2e4a417c68715f5 0x146c41a48598d02))) (q (q (w 0x21960ef8c18906b 0x275a1f8c4fd07e1 0x1a64433489d8ac6 0x20760d7881c90cf) (w 0x2fc245ec1b31779 0x19dc53848c18d32 0x232633d8c44918b 0x2f12467c6851729)) (q (w 0x1a6460548d383ae 0xbe628782f891af 0x236e2a2854d0869 0x1b7c5bb86610b71) (w 0x4641bb85790dba 0x237e00a8b968b73 0x21a2471cb1d17a9 0x2082425c84b151a)))) (q (q (q (w 0x192a473cc7b118a 0x69c37948ed88fe 0x23c616386328de7 0x297c17549d78c0a) (w 0x1b6c2a1834f099e 0x8541864a218db2 0x16fc4a6820311f2 0x18ec1e085fd17c2)) (q (w 0x1f9c3cc8b0f099a 0x4bc4e087e11436 0x28a6494869910c6 0x72c31882c3108d) (w 0x124413281510c46 0x1b0c36f8b550c0a 0x29345d083770d82 0x28a42a18551110e))) (q (q (w 0x1f9c39c89511196 0x4bc28c894b1382 0x24a434c851f10c6 0x27ec2838949063e) (w 0x208a514c6af080a 0x159c4a68b550c36 0x199c1868a4d042a 0x29c65d082cd0cc6)) (q (w 0x2a3636085671499 0x17f4612865f0b79 0xddc33c82fb1557 0x197c28381ea955f) (w 0x1a7c2fe8c250d66 0x15e41bb86791292 0x10743144afb959a 0x1bec0f5862315fb))))) (q (q (q (q (w 0x195c32f82650d66 0x17f442c8c25040e 0x29c417f83770cf2 0x4bc4e087e70f32) (w 0x232c5578afb0d32 0x23e41bb867912a2 0x218c18f89290652 0x252c2bc89470656)) (q (w 0x2e845aa8acd0ae6 0x1f2440841eb951a 0x204623086de8f93 0x2e3c2ba856316a9) (w 0x177430e861b1526 0x272c4e388d7041a 0x25341ef87310d3a 0x1c438489c302aa))) (q (q (w 0x2aec33c89511196 0x4bc17c894b03d6 0xc7c4948ac11292 0x272c4e388d694e3) (w 0x1cc463b815091af 0x1a744a6821511ae 0x25144fd86b30cb6 0x19e435788f914e2)) (q (w 0x252c0f58abb098e 0x2b044a4812f05f2 0xca418f892910c6 0x54c4ec88c085f3) (w 0x27ee097807107ca 0x252c2a184a70b61 0x6f455d84cf108e 0xc340a8863b0352)))) (q (q (q (w 0x1f843cc87391436 0x12bc44380f30fce 0x28a45f2812f0d32 0x3cc10a89fb128a) (w 0xca447c81eb110e 0xc7c494812f095e 0x6f643182f9128e 0x271c46083df0e31)) (q (w 0x251403881530e62 0x1a743598a290a46 0x12bc09781bd129a 0x19e44a888cb09ca) (w 0xbe44a380f31252 0x23e443181eb110e 0x30920dec31f0652 0x1bec2df865f05ee))) (q (q (w 0x17f40388b3f0782 0x1acc4a58a29128a 0x6f44a4869f18b6 0x251c079832911f2) (w 0x221c33c886305f2 0x117c0f241bd83d6 0x6f217cc5bd03d7 0x49427641bd8656)) (q (w 0x1c6634a83e5096e 0x27ee0a889d91381 0x26b2514c12f162d 0x172a538c6910d2a) (w 0xc7449f4a8d87ca 0x2bee4938879155f 0x2c5634a83e509d9 0x2c7621a85470995)))))) (q (q (q (q (q (w 0x2d260d387030de6 0x2d4e09982d70619 0x69c37a87290205 0x2dd613481fe8207) (w 0x6b64b281ad1051 0x1a4e34886931265 0x1a4c49e86991339 0x177c2f98b0c8d27)) (q (w 0x1ef41f745df8d46 0x1b8e16886e2961b 0x2dde328866509c1 0x2df609481b302a9) (w 0x2bfa054c1a70151 0x69c4164aff834e 0x2d060d38b40905b 0xa37ac1a70de9))) (q (q (w 0x69c37b4003834e 0x2a3e0d38a8e8def 0x1be2381c1a70e05 0x69c37f46f9834e) (w 0x1dce0d387728dff 0x1bf23b7c1a70edd 0x69c38846fd834e 0x9660d382588e23)) (q (w 0xac2523c1a7148d 0x69c19b42b1834e 0x25860d38960866f 0x20aa3c7c1a70f1d) (w 0x69c628482b834e 0x69e0d38b56971f 0x26725abc5350b3d 0x21b25c9c8770a02)))) (q (q (q (w 0x145e5c984ff0a2e 0x2e4e4c3850b10d5 0x1dca5cac321127d 0x2b40d04b978dfe) (w 0x1abc28b8b929743 0xb40ba818e8a2f 0x18b25c9c0070062 0x2dca5dec28104ee)) (q (w 0x1be43b9873b0536 0x1bd4389429b8dfe 0x1d4a5e2c07516e7 0x27ea5eac1fd0dfe) (w 0x3cc5eec699025e 0x2c008881497e3 0x18a25f9c9a5002a 0x10d2605c6030936))) (q (q (w 0x159c6314c198e06 0xe041584c318af6 0x311632385cc9877 0x2042628c5fd0c65) (w 0x1b042be481188be 0x223a630c6db0dbe 0x64263ac0f901e2 0x2a02143c287050a)) (q (w 0x845ea4a8183e2 0x11fa63bc2ed05de 0x326e1f283e7171e 0x27ea395c6f70e55) (w 0x32b60d98c9f8252 0x97e12d825f06f5 0x309a081c0cf0205 0x3062659c67706b6))))) (q (q (q (q (w 0x3f40758cb78786 0x12bc33686c50996 0xc2a075c3e707c2 0x1b161678699025e) (w 0x17c42f984a50c51 0x16ec0f285bc9973 0x10f62fa85f1087a 0xc4220cc4190f95)) (q (w 0x85454c4cbb826e 0x8540938306997b 0x330607c8152997f 0x8f2661c73902a5) (w 0x1a8c3734cc5842a 0x2c363818b0c998f 0x27d62f885f713e9 0x2c1e2de8b070b75))) (q (q (w 0x2694664c4ab0c51 0x17d42f885f31046 0x17c42f98cc89997 0x98412e82cb1993) (w 0x333437789a4999b 0xb2c4a88ccb1366 0x1b62665c26104ba 0x33362f885f70d06)) (q (w 0x17cc59482431995 0x12bc61745f58bea 0x19ac3588c2f931e 0x17c42fb86d9199a) (w 0x20a2335c58d1336 0x19ac2b5898f185e 0x17842c6899b07ca 0x26dc4d28cb91302)))) (q (q (q (w 0x254434786eb0dde 0x273a335c5f51356 0x266c4c7812f039a 0x166c2bc8875134a) (w 0xdec19685a90d2e 0xdfc49d83a31246 0x1b6419183290d66 0x97433c85b515c6)) (q (w 0x98c13085f30bee 0x17d44d589510be2 0x1bb44a845f58d36 0x19ac4d985f5136e) (w 0x164c19183a28beb 0x17dc2fa89a50dce 0x1a6c13182610be6 0x2d02131c66b1366))) (q (q (w 0x8fa2fac2d105a6 0xf94588492383f6 0x26065b980729277 0x1bb44db86790879) (w 0x10f634d89510696 0x150c1d687ad0b4d 0x17c42da89f5069e 0x1b9c1bf8951055e)) (q (w 0x17de2f985f70d36 0x7342fb86ed136d 0x120c254843d10ea 0x269433589b30c52) (w 0x97413182cb1992 0x25442f882610be6 0x9865af830884bb 0x2594267811f1845)))))))) (q (q (q (q (q (q (q (w 0x2d0411c4263895e 0x15602c8054887b 0x17de4e388031275 0x9742f885f30c55) (w 0x17c64e38b1484bb 0x23122f9c1f705d5 0x14c200466b81f2 0x1eb65a085ce80a7)) (q (w 0x239a247c7d1091d 0x1c420947d181f2 0x1dbc10986f890eb 0x494096870291cf) (w 0x254608b8af29277 0x17324b2c08d1669 0x4e437c498f8c82 0x8e416687a49337))) (q (q (w 0x1e96386876905da 0x8c654c823105d9 0x269665986491551 0x1be24d5c70d1436) (w 0x4b40a949b38202 0x10c11e49b780be 0x40a01ec3ef007a 0x1a440d684e70082)) (q (w 0x20a440f89c7095e 0x4a45b54043875e 0x132a4fac6910366 0xfb42764af38de6) (w 0x26ba588c93b0e06 0x2d7e4d088951822 0x2dce4428bb710f5 0x17bc12b876d0c95)))) (q (q (q (w 0x1ee41e38b1c84af 0x2c76297864a8edb 0x109421184a50a49 0x30be218855a9847) (w 0xf63de87ed007a 0x229a12bc5ed04ad 0x32e64a587bd8b26 0x8ec11f828b0439)) (q (w 0x15842b88b549993 0x221460889349997 0x1a146248b5a999b 0x1fbc03c88d296b7) (w 0x7fc12882d891a7 0x1d4c2978cc90c96 0x1c41f089610eb2 0x1bcc37b86ff08fe))) (q (q (w 0x4b4092812f1276 0x11444e384e70766 0x8ec10685da85b3 0x16dc16c801f004a) (w 0x139c1ef894d0d56 0x24a44a789c7095e 0x8345db4961825e 0x1bcc00f80250476)) (q (w 0x229c16d896107ca 0x209c3b482e31252 0x4b4092812f023e 0x139c1d981ad0252) (w 0x114440f89c70d22 0x12bc33784cf09a2 0x258641488211436 0x8fa667cadd1109))))) (q (q (q (q (w 0x7c0128b690756 0xecc1f286f316d3 0xc12b82d899a3 0xecc0968125025e) (w 0x2eda16cc9c709ce 0x334e49f88bb05b6 0xb62668c45119a1 0x13444b08cd116d2)) (q (w 0x1ce4171866f099e 0x208450d88270ed2 0x271c257869109ce 0x4b40928829103e) (w 0x150c52242d9835a 0x62c0b888d292c3 0x211c5a88573094e 0x11542d380c11296))) (q (q (w 0x258426586f30892 0xfac1578945015e 0x332411f821107ca 0x31240fb82090476) (w 0x1c943b486af16b6 0x1e244108a1b104e 0x1bdc3ac871d104a 0x207c4e384e70766)) (q (w 0x19bc34884af1052 0x252a057c887114e 0x132c22485a70b26 0xf941f58b490aaa) (w 0x1e244108a1b0cde 0x1a4427383b3104a 0x30640f89c7095e 0x7fc11e824f0439)))) (q (q (q (w 0x2552253ccc916ea 0x95c45380af0182 0x1d4c253866f0006 0xecc37b87590dfe) (w 0x271c257869109ce 0x20a44138769103e 0xe4c1d640af85c6 0x7fc128824f04e2)) (q (w 0x15cc45940c196ea 0x2dcc1bb8a0f176e 0x334a1c9cccf05b6 0x8ec10683930dd6) (w 0x1d4c05786ef0182 0x53c37b86ff0f42 0x38407980f7029a 0x1ebc171814b05b2))) (q (q (w 0x4bc08f88270ed2 0x6b4094812d024a 0x12bc34884e70766 0x2be414881f138e) (w 0x5364438acd12a9 0x129a0a7c7830c95 0x1bdc37f87590ea6 0x33145ba823a85b3)) (q (w 0x1bfc5868753042a 0x8ec5ba823c8727 0x1e86667893e8e3b 0x1bca469c5931141) (w 0x2412507c01f0812 0x23e437788a10b26 0x271c4e080af0252 0x2be3488829103e)))))) (q (q (q (q (q (w 0x24725a4c5fd15dd 0xcd25a8c8a30b26 0x2be357814b015e 0x22da5adc0151031) (w 0x156a5b4c9a30b26 0x27c436c4b738866 0x2c0088b5a999f 0x334618e892896b7)) (q (w 0x304443c4cd38266 0x304642f886f10aa 0x4c466ac59310ad 0x33662c988ac99af) (w 0x221266dc31d1269 0x1afc5398cdd863a 0x146c252842099bf 0x129a671c94519c3))) (q (q (w 0x1dc43e5874f0eb6 0x150c60e887899cb 0x1c0c09984a699cf 0x33a621a87550ebe) (w 0x339a675c58718c5 0x208450d84cf0dd6 0x218c257866f1052 0x334e66986f299cf)) (q (w 0x33b632583050e39 0x1c0c37f847f0ea6 0x14bc18e89290266 0xf946748911095e) (w 0x244466983e10812 0x129a669c04108a2 0xedc23f874f0ebe 0x28141bb8cdc876f)))) (q (q (q (w 0x150c1f58aa50a92 0x2d2a3a7c68508a2 0x70c35e80c104aa 0x1cc3258cdf0576) (w 0xfbc253840d0862 0x1edc06884af0e9e 0x4cc0988afb16a2 0x1e7c1d780410de6)) (q (w 0x1d543d987b10eae 0x11441e387b90e2e 0x4cc0988b5119b6 0x10422883af0de6) (w 0x192c2978ce48183 0x34616c80d1076e 0x11fc3a9852f19d9 0x4cc38186ff086a))) (q (q (w 0xf8420483e501a2 0xebc2578cd30182 0x3342060c04108a2 0x24444a587bd026e) (w 0xede18e87a081a3 0xeda1f7cc1d124d 0xe0c0d043b78a92 0x4ec05681af15fe)) (q (w 0x1fa439687230ab6 0x1dc43e58435148e 0x59c0d044a7875e 0x156c09d81af0706) (w 0x1d743dd87110e02 0x11bc1f58cc90eb2 0xa2c02083b7094e 0x8fc15a82bb0476))))) (q (q (q (q (w 0xede67089848277 0x2c9c4d044a7983a 0x4ec10a84a70d7b 0x8ec10680d107de) (w 0x41e2801f004a 0x1ebc0d6866f0182 0x150c41387490ed2 0x139c1ef84510782)) (q (w 0x1a44414881f138e 0x334448840c1895e 0xf7c67140d18dd6 0xf8460c413b9296) (w 0x1bac09d44a7878a 0x151c0688133094e 0x11441e083af0182 0x208450d84cf09a2))) (q (q (w 0x271c27380410cde 0x12bc3488829103e 0x3060578ce7035a 0x26d2068c5931145) (w 0x150c09dcc1d0dd6 0x19bc4108a1b099e 0x3044a784af1052 0xfac1088a468183)) (q (w 0x1c5e33383188e03 0x2442391c3390c95 0x2c9c4d7414d829a 0x150c377814c8e5b) (w 0x133c06085510a9e 0x19bc41488211436 0x334443140c1895e 0x1d3e11385da829b)))) (q (q (q (w 0x3f42a485571831 0x6c010823e8aaf 0x5345e987bc8eab 0x20a440f89c71296) (w 0x304418e8ccc8eaf 0xa1c317475d8d96 0x77c18c86e514ce 0x20f416d86a70956)) (q (w 0x216c437886110aa 0x1bac557479f84ba 0xf8424784128f43 0x1d743d0879e8f63) (w 0x8ec15782bb041a 0x10c00d80210eaa 0x6b408f854301c2 0x1d7641488270ed2))) (q (q (w 0xac411e80c300e5 0x6841c48383043a 0x11ac23783e107d6 0x1c543ac82570aae) (w 0x1cac37b86ff0006 0x3f40be817f02f6 0x33c1d7866f0eba 0x209c39287490ed2)) (q (w 0x207c4e384e70082 0x6b425786911052 0x5ee2c9887a80e7 0x1c56566817f9126) (w 0x26a23aeccd510dd 0x192a3cfc8bb0b26 0x33622f6c5ef0bda 0x1ec435e81dd147e))))))) (q (q (q (q (q (q (w 0x1e7c2aa85470bda 0x85438a875d02fe 0x8ec15d820d060a 0x10c00d80210eaa) (w 0x13242a183af0cde 0x1f144138769035a 0x1a4427383df104a 0x271c0398bd3095e)) (q (w 0x11fa0bfc829103e 0x17b4325855707d6 0xeb41c083030f06 0x15240c0817d095e) (w 0x3f437f87030ab2 0x1e7a0bec041019e 0x2f4c0bf8559183e 0x304057875700e6))) (q (q (w 0x1ce414881f138e 0xa1c0b985b70bbd 0x229c4a681d50316 0x31245e982150dc2) (w 0x53444386bf0d0a 0x38443188cb12aa 0x12bc34884e707be 0x28c4131414d841a)) (q (w 0x286c265805b0812 0x271c273866f1042 0x5ce2578691103e 0xbaa0c0c2b30edd) (w 0xbaa131c1f906b2 0xbba143c1f904d6 0x326c32542b39432 0xb6601182d88607)))) (q (q (q (w 0x11fe20483e51991 0x33222efc54906d5 0x8ec3b787010eb6 0x26f44dd8aa48bdf) (w 0x1c061e08b488dc3 0x1c5630c85b71881 0x151c3808755935e 0x7dc37983e5094e)) (q (w 0x1c061ef84510a86 0x1d64380847f0de5 0x209c3b483af0dee 0x286c26784d108a2) (w 0x139c020866f1042 0x1a44414881f138e 0x22ea380c1ad095e 0x29143cf475b8b26))) (q (q (w 0x4c4177834f0da2 0x177a098c54305a6 0xea437e85ef0f36 0xb4436882870516) (w 0xbc4175823b047e 0xebc38081fb003e 0x139c098804108a2 0x1344348881f138e)) (q (w 0x12bc4108a1b099e 0x20a441387690e1a 0x253a098c66f035a 0x133c2a181310276) (w 0x19bc41488211436 0xf9420c4131895e 0x1dd40a7413b87c2 0x3020a7c3e10276))))) (q (q (q (q (w 0xeb2098c0af0262 0x8f41c48981036e 0x1bfc37c82b10ede 0x2f343aa4419875e) (w 0xf9464d864b0d6a 0xf7c25786910cde 0x2d0420c45df8dd6 0x77451f4419875e)) (q (w 0x21e444d89850da3 0xb9c2ef8c1d1352 0xebc414881f01fe 0x1cb22efc6eb0a86) (w 0xac411c820d183a 0x1e0237ec6eb05a2 0xbb432583510a5e 0x19bc1f28c9b0dfa))) (q (q (w 0x1da440f84af0d22 0xf7c41488270e1a 0x3b408086ff171e 0x1e9237ec6eb0a86) (w 0xdfc60e893f0d4e 0x8fc4c081b7075a 0x1ebc16882e50562 0x1bac1d786ff0ed2)) (q (w 0x2c34215803c8e03 0xd641a882391682 0x1bf438082ed0752 0x3b408080ff0cde) (w 0x20a4413870d0ed2 0x1bac2a183af171e 0x404395811f0bbe 0xf61d7804101da)))) (q (q (q (w 0x1bac01e842f16e5 0x1045c787ed01fe 0x1b34378403d875e 0x20ec2578c9b0c96) (w 0xfac20645df85ce 0x1554366876d0c96 0x1a9c18c46cd895e 0x9744658a668dfb)) (q (w 0x1b3636686f08e03 0x1a4433782e70bbe 0x20a44108a1b103e 0x20ec08080ed0dfe) (w 0x1f2a3aec3af171e 0x1bc43c1c5550a8e 0x2e3c41d86f907c2 0x1bf23cdc0ed0202))) (q (q (w 0x28c459a479f8e02 0x83435e8863128a 0x6023d0c7690472 0x26043d08181856e) (w 0x1db41f58cc900b6 0x12bc16886f10aaa 0x1be41ef88211436 0x1bdc3ac8b8f1076)) (q (w 0x1d743cd80ed0202 0xebc41488270ed2 0x19bc3cd86cd0cde 0x208450d881f0d22) (w 0x40407686ff1052 0x253c1d78b8f1076 0x2c1201ec041007a 0x1bac49f89af0d4e)))))) (q (q (q (q (w 0x16dc54d88948ebb 0x17f461285c303ea 0xf043b6c25d0d02 0x8f4144820d0eba) (w 0x1ad435d82b10ede 0x326c1e187cb0c96 0x19bc1f083e50812 0x207c07f84af0d22)) (q (w 0xf7c41488270ed2 0x1d7617381f903ee 0x7dc3cdc5fd0b7d 0x26a41db88788f43) (w 0x1be41ef875d0f42 0x10408080ed0dfe 0xf426583c1075e 0x12bc41488211436))) (q (q (w 0x10621dbc6eb0cde 0xb4417282b10e4e 0x10f2172c3af0dfe 0xbb41d4835906a2) (w 0x114c22a8b0d05ca 0xedc23f86f30856 0x209c38687690f5e 0x10437b87590e56)) (q (w 0x132c1d780ed0202 0x20a44108a1b007a 0x26d2172c66f095e 0xb944d1889718e6) (w 0x271c27386eb01fe 0x20a40d68691103e 0x1adc37842e5895e 0x326c1e187cb0c96)))) (q (q (q (w 0xede17384af07c2 0x131c35781731845 0x271c27383df09ca 0x132c1e08691103e) (w 0x19bc25788211436 0x8f40d4894500b6 0x173414c82910536 0x1ae4320876f1682)) (q (w 0x1d243b486f10da6 0x1cac4018833104e 0x114c216894f0df2 0x132c379842b161a) (w 0x10433788211436 0x271c27383af035a 0x12bc3488829103e 0x7e417483b702e7))) (q (w 0x20ec08080ed0df2 0x132c1d78041171e 0x207c4e384e7007a 0x208450d81ad0d22) (w 0x253c33784af1052 0x148c0ff05ca 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(30,11053765901749159849190202806525050824915098460181),(33,2454429079867296237708086993920004),(34,128450951049373550557331463),(41,1035941177416278159),(42,9076770979996205637767),(57,30077191149060060225645609513229123625),(84,47522050948155554692703369871835144196),(87,6198651001501764984857),(96,415984427043245742130542747668),(104,123707138146334),(105,102762974726246477106176019),(106,126033542186047456325828627),(111,7748447747163028619411),(117,3791296845040390002765814717956572204096831517),(129,163423802254450953630540414980),(131,117111478493331),(141,7969952822025367494789),(144,10330559504839942021139),(152,3407744426338601169952075030011924),(157,262473212563341868572330221634),(158,1040449724912705683),(166,31242050826304927384230435272556577841727462899733),(167,309054618177034597314949115782778862807636420189438002),(185,157974514374905623487148900963772189392629894119475572954215104516),(189,123705527353372),(190,2531922096718576834278529151693580834228539329048714862613),(191,16534586608963767626418587770810112607169301118997),(192,14610298719827592028177),(210,8117283551094752051340),(211,28317910111547137614676465219986985602716404957188),(214,544992735355641878),(221,711652310518341665),(222,139104932503616),(242,954875284611965093),(243,11400610305692517679124),(244,2040039),(245,995412079304810661),(246,16711950549),(254,1315075283132653572),(255,1315079681447600132),(261,810742502202318980),(270,10847144912193109417990),(276,819750800968704134),(277,1035923583082487942),(278,69520282076803788751044742),(280,422001312653412968016266689079482897539113),(283,139103322087600),(299,8377625554007159994497039079997458),(300,1806001728584532012),(302,235),(303,103915929854108),(304,7261870196598804012851694345314342),(305,11363487112520941248532),(314,130870204740245898366582796),(317,1121523314164293729),(323,11363433067126389547028),(328,164713947501006169431683230239681346207765),(331,11437512780695877312527),(334,130870278536229392593764366),(344,14905446628855839596585),(345,93096623153683436738592788),(364,3300651863796227931292824015852478074512801798),(370,164713947501006169432089063119499921915925),(373,1387141674136010772),(377,19275672069133640936976286897315938316),(378,136905640345652),(380,73753182877630196614758597),(385,37726371519693594701546194568220294961753657589781),(387,1396149973036613654),(391,6715326459403781218327),(392,2109625640725028670359478737354774),(393,62870636653085369849487502),(411,32038895686789422668677150),(416,1135011022027194523),(418,12654997889560707645462),(420,9076897086833086128283),(421,136905708183705),(438,8633927506343123763357),(442,16980025517),(456,1491011),(457,27038940035552090550680900675133361399526603145220),(466,2941237),(471,548888),(475,169918233755713688307155610976520645335726360804092088946216181781),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(483,1459208065542299652),(484,1459212463857246212),(494,954875284611965060),(503,120958359666740),(504,118211795869897),(511,963883583378350214),(512,1035941177416278150),(513,1035945575865442438),(518,27112816739),(523,136905171460322),(538,15053020595190753755202),(540,923326993851793540),(543,932334193106534532),(545,986377388634980484),(546,119860593524899),(570,15839387824),(575,402943173672822258811090086770538495377414),(583,262472305868950137102397882384),(588,9335065929974206242976),(595,144294679154210597108698960016868626284550),(607,74357940935341591244529842),(610,981902380739747986),(614,1531274456545656852),(617,19275672131039408277628379748389519372),(618,1139548161053532221),(621,990910679573102740),(625,11437373172956055117855),(628,188022327394326),(631,154487222747158),(632,11474406286437630132246),(633,3210048751039504760857),(642,1540295951599198230),(651,1121515609998917656),(665,1270082716897075218),(668,134155586871460),(683,2150165700526935801809428260470790),(703,1135030266232471708),(705,126458200121478),(730,139104932954300),(732,1139544860438995101),(735,15839297700),(738,130857387319462),(745,13893181616),(746,131404995559591),(750,130857387475110),(751,2531987946136348419524797101564987591786372389692653215765),(756,200118431744044),(757,201218077802574),(758,15237542093418975084594),(759,14864826765335248287130871984583288696117645338179551306514438),(760,15237474523479968129046),(761,1387199398966370324),(762,2150190453584401461496005454520324),(763,124825944775242849677025318),(765,201218077605934),(774,6715317451105014849557),(775,124259109470341),(778,11363739315200122454036),(779,11363577185613537116185),(794,10367606130769331109908),(805,124826092412252981700476978),(809,950367285595668612),(810,626468995135826801250543050902),(821,15384967400829514850329),(841,136353804632183),(862,1008915179323048032),(866,11437373172956055117849),(870,1391975108446445518765491589454131721011163463482010324442201689833476),(872,1013430875927584921),(879,139104060407996),(880,56826647010265992777535161802250797060),(881,93091568137790504703533081),(889,22972247214609227875139588),(890,1751936540138848260),(891,1769950938648330244),(892,1787965337157812228),(893,136905037201604),(894,855784546461073558),(895,1823994134176776196),(896,105015642783808),(897,1842008532686258180),(898,2150158270771006118234128973406212),(899,10367592619970448998420),(900,3800421132487614603286),(901,26297162157928486757777430),(902,3547445),(903,15237542059880044871702),(904,1769972931565568044),(906,1892550),(907,9076820505846399418518),(908,12618036865012607426579),(910,732948758678933967724783665156),(912,3318031),(913,1022574140041488761575499587634),(914,3547409),(917,163424406791147737239764647940),(918,1135015968889602150),(919,3514653),(923,3514649),(924,3547417),(927,3416349),(928,2793757),(929,139104663568468),(930,3547421),(931,3514655),(932,3547423),(935,9076838540037124972679),(936,3252517),(938,138551753670758),(939,448170868064706162776292720664),(941,138553565610014),(943,3350823),(946,3481897),(947,65289410611503914898604180),(948,3547433),(949,126941269622481847775969294),(950,76473782345463345558896668),(951,1783483730447679532),(952,14352044320389790793794),(953,1819512527466643500),(954,14942340130748496445506),(955,186922681524277),(956,123709353959560),(957,1040455222470844551),(960,1837536825943212090),(961,119688268305299409180672066),(963,10367601642015057035286),(964,3514721),(967,28317910111549796070685366212282779530186689921028),(968,7379409246058533036055),(972,3547447),(973,16980148388),(974,3350845),(975,6752310066280509128768),(979,136905573982409),(982,32702415023542671729326757736682564768141433520132),(983,3547457),(986,3252549),(987,3318085),(990,15100018718),(992,12581147876616525348872),(993,3481929),(994,3514697),(996,2990417),(997,14610298737421724516418),(998,80273342496875),(999,756685010740740136),(1000,299617156656046268773577433113),(1001,900800198816596040),(1003,1535792349958520902),(1004,103065538357668497993728060),(1005,26297272838392927807021076),(1007,138000387637410),(1010,3481959),(1013,954843394345042004),(1015,80273342496832),(1018,15385107004170954899476),(1019,1134987379439861884),(1021,963850593599782998),(1022,819735405523927094),(1023,1035908187637710950),(1024,684627416702812184),(1025,3383655),(1027,3449191),(1028,207263780880406),(1032,139101979844796),(1034,1008886589873487968),(1036,810728206269186100),(1037,16980582616),(1038,26296534901074886576562205),(1041,1121527164602957921),(1044,1693419987324821589),(1045,419247152002633912475140212974032112369668),(1046,419247152002633912475140212974033521770502),(1047,1013430876733325513),(1048,1117012568181407864),(1049,3416445),(1050,123708548259973),(1051,1873515038850056200),(1052,16980492496),(1056,139103388999853),(1060,129756265054383),(1061,900803498021822473),(1068,16980082875),(1074,8301958157414907936913),(1075,11437373174605322534943),(1082,99135754491495030840434713),(1086,1013430876934627488),(1092,13960339632),(1093,1040455772025577638),(1102,16980336853),(1108,130857723093168),(1109,711649014467035166),(1118,10551830374376292950030),(1120,12617964804669589348377),(1122,15384967400829514850324),(1124,1139547609687818408),(1126,127006882062505),(1127,76473782516606729610182818),(1128,12654997893409333985302),(1129,123706332741662),(1131,1860034478551121942),(1133,123314344747336099095494722),(1135,8634058124478226407589),(1137,1035937876733272169),(1139,17613609726801645310645872814238875652),(1141,9335043407576344895644),(1142,1022661787384861841762177138738),(1144,129756332138641),(1150,37782732284096247601995805),(1162,15973753037),(1169,89464347812967061796225029),(1173,134156258009284),(1174,128657961615495),(1181,15089828501747556081668),(1185,9335178535360200933549),(1192,990910679572783237),(1196,8486403092793753395252),(1198,139104060498089),(1199,16980394180),(1200,16980082781),(1202,8302007721203017785497),(1203,7932955736241568268438),(1204,7379517371482253041727),(1205,1071986467646464175),(1206,287228385538451353318900097044),(1208,1116972980930379896),(1210,287228385649131817761157406740),(1216,178283313818643190094904737796),(1223,108203399286036679835312166),(1229,119989097627488584571437060),(1234,102770058298488782395449373),(1237,130881604994736979389620253),(1241,119989023840511190087385094),(1243,10330568516986596392967),(1245,1540287703248683081),(1246,1540287703248683087),(1247,9335169515514951041052),(1248,1540295949585915926),(1249,3210048738393241862152),(1250,11363577188362450542617),(1251,3383639),(1252,2810185),(1253,3383607),(1254,18740379517029239962648584),(1255,292179541232660548004851425302),(1256,7969952819276588228756),(1257,10330568524683647590420),(1258,16980386005),(1259,139102180974737),(1260,2810137),(1261,1265576372316291094),(1262,292180146433521171515771633681),(1263,188022327238678),(1264,139104932954332),(1265,139104060408021),(1266,12544308438262644121620),(1267,12617964806318856790047),(1268,11363568183911840456729),(1269,1540278906014392345),(1270,84120693112872),(1271,8707854093673298853940),(1272,130304208502836),(1273,130306355986516),(1274,299616552193145467007030992916),(1275,1139546511787262172),(1276,84116934918184),(1277,35666521794923948306251796),(1278,977365239832674376),(1279,977347095474798616),(1280,1121515614495309896),(1281,977347096280104984),(1282,139104597278908),(1283,8302025742199402438809),(1284,9335065929974743187652),(1285,35666706271401024734920724),(1286,120954601242688),(1287,22972210321121080456060934),(1288,12654988898856275050516),(1289,136905708282069),(1290,99516070953000),(1291,2941271),(1293,3416405),(1294,240188176125331228580265590804),(1295,972894630990889096),(1296,42041906573284947472839198518743957524),(1297,977365237416656960),(1298,84116934934568),(1299,35187996295192),(1300,2353014557480190524965911041089556),(1301,65974992961560),(1302,99510097608728),(1303,1139528917520589001),(1305,84120693014568),(1306,139104597409980),(1307,15503646889),(1308,12986944727088527310875),(1309,8006697660043565269044),(1310,972894631594893460),(1312,8006589573650897764380),(1313,139103389196452),(1314,16980345020),(1315,262470492037476332793191841836),(1316,16979984559),(1317,9076901584935490994326),(1318,1139548159443640477),(1319,9335025395928627650708),(1320,84116263829544),(1321,702645658133528604),(1322,3416373),(1323,84119820615720),(1324,139103322087612),(1325,139101979771037),(1326,7674624745369370738828),(1327,2793781),(1328,12581201904967103053844),(1329,287227781813447336650000859156),(1330,977365239832690760),(1331,1053947328447479970),(1332,3514709),(1333,25692699239112873404039188),(1334,725165861937872926),(1335,13909367499717016698900),(1336,136354877857879),(1337,1139548159779184797),(1338,70730462455180858096132256),(1339,136905574113496),(1340,1121512861085368344),(1341,136892821962776),(1342,116556621946964),(1343,124259109773476),(1344,8634116660276118233255),(1345,11363716812595618291732),(1346,1121531563521777865),(1347,1535745066797285396),(1348,851279847052804124),(1349,130855843782823),(1350,886400735498763035597200875593),(1351,262468981064678267941168398340),(1352,130857387352239),(1353,9335106447525834768546),(1354,11363716799950899028004),(1355,12618104419006816870422),(1356,11437512784544503603238),(1357,9335106447525364908189),(1358,75566866777478066511241399),(1359,3514711),(1360,2810167),(1361,287229897544375165541547163668),(1363,762644817013601832336900923442),(1364,12544222866021097578525),(1365,139104597016740),(1366,83571273113624),(1368,134155586871492),(1369,16712122584),(1370,100063947530294),(1371,1121531563521679513),(1372,1540278907021344823),(1373,85768416796697),(1374,12544348966810663755796),(1375,15973613741),(1376,16711868629),(1377,170979897163798),(1378,2072637),(1379,12618104435500632293398),(1380,100067437764742),(1381,3579060201952221798408),(1383,1950076232515354632),(1384,810733700538114069),(1385,11437373174605322436639),(1386,139103388934308),(1387,99135754459968184181399577),(1388,7969952822025031950489),(1389,10330415389651463372805),(1390,16980025501),(1391,139104597328036),(1392,2531609),(1393,139104731644094),(1394,15827774833589406449732),(1395,7379400237759766667285),(1396,11363577184513824161817),(1397,12138480064792407605268),(1398,756683907134595081),(1399,1139540462862368932),(1400,841872979527722054744046977044),(1401,462803294684607349718762296454018997731332),(1402,2810165),(1403,972894631460675720),(1404,257506036793998641153001570312),(1406,1071986468250525893),(1408,1139540462392541341),(1409,136905708282057),(1411,9003074081739215569064),(1412,118207701319704),(1413,963857191877664901),(1414,252563344724350999821138575364),(1415,35667591737635661448134676),(1416,67963718160773255194799747774682382340),(1417,1013428676904648840),(1418,12618036865013211799574),(1419,287233222348656069942127542292),(1420,130856984846512),(1421,9224218816401206665373),(1422,1022574140041488767624826994738),(1423,16980582588),(1424,1108012517093875847),(1425,27808430103891370167156756),(1426,135255903985854),(1427,15503769766),(1428,130857387704486),(1429,2109625640725028683870277619466262),(1430,886400735498763035596462563366),(1431,129757473218736),(1432,1139544861311533220),(1433,74357940935336641697374386),(1434,1013428676904665224),(1435,134155586871497),(1436,12544348966810663952413),(1437,27808430103891370167140360),(1438,9297978755151536250903),(1439,3579051193653321211912),(1440,2150190453584585897409895756611588),(1441,10921224683490514436137),(1442,9261373529272213880982),(1443,10330320812410021150725),(1446,1117010918913966200),(1447,9335169512215812751480),(1448,98962489376798),(1449,11437512798288398827539),(1450,119860593524800),(1451,1008927826928844958),(1452,10330505466592283009046),(1453,8634058124478226268212),(1454,1139542110049312935),(1455,8486317493615514615836),(1456,93696104699460627078701094),(1457,10330307299411780313096),(1458,129757875929264),(1459,14428930078),(1460,7181434910),(1461,299617157098853675141968347156),(1462,299617157098853675141968347144),(1463,138552894521374),(1464,15503851696),(1466,1315079681783144452),(1467,1022438075987951764),(1468,99135754491495030974652441),(1469,108312969494662),(1470,10330568530181138620424),(1471,257506036793989633953746812936),(1472,16912425057),(1473,1108012517094252719),(1474,981902380337037398),(1475,886400735277397600362400391175),(1476,71949455215093599784251209269962375176),(1477,9335169515514481582200),(1478,89464348038150891455676424),(1479,15089819494550180372486),(1480,1117012568382709880),(1481,544759510679549850211432243333),(1482,1135000025098584118),(1483,262463237744553761983627837444),(1484,2941239),(1485,15385107021765288689684),(1486,19647073881740212246355976),(1487,810740302977540228),(1488,47525377293041114583293504812870664198),(1489,9297978721614351212598),(1490,74357461319984127709347974),(1491,972891882211819653),(1492,73752444949314404689027219),(1493,16711999585),(1494,16980287693),(1495,137455463686303),(1496,16712106200),(1497,7895918079571503816727),(1498,12544348966810663755801),(1499,824256599485046934),(1500,93696104744499372198453273),(1501,7424248315671788772765056908181550),(1502,130855843766437),(1503,11437445232199360462895),(1504,93696104915636158038458375),(1505,108203214755541699263078479),(1506,178283314408939000453610389508),(1507,11437274089914821238809),(1508,9187451443338951557268),(1509,9335124486663490076834),(1510,16980590812),(1511,13960323248),(1512,63778253305456582278062212),(1514,19948899517284195091136516),(1515,16577495204),(1516,9003002020299101733012),(1517,134155586674861),(1518,3210116305032505925652),(1519,134156258173092),(1520,136905037242564),(1521,1134999471584190504),(1522,1540287703248707606),(1523,136905171460193),(1524,292187098568775839153612439574),(1525,103669742931986839857840166),(1526,6715155322618612350999),(1527,1035925232349929606),(1528,3210116305032505958425),(1529,1008926177124515936),(1530,9224480056519031406770),(1531,1126036811544150194),(1532,3579051193653321211926),(1533,16711868617),(1534,84628017489329076144701465),(1535,10330415389101976133654),(1536,10330613566177009647636),(1537,16980435134),(1538,12544222866020157857817),(1539,1139547611432820889),(1540,7563957791726800871560),(1541,139104194502857),(1542,12581201908815595192340),(1543,1544801200561356904),(1544,5608368697541545656344),(1545,1108012517094449353),(1546,127008761307337),(1547,981901280825409620),(1548,262470492037476332790507159556),(1549,16980590685),(1550,2072796),(1551,2072669),(1552,626468995135876361187879043229),(1554,16980590780),(1555,93091568137790504300855325),(1556,188024407908419),(1557,72241804197143180798927044),(1558,1860051523129196614),(1559,105181121531399714988720156),(1560,9335047910074916995096),(1561,9335065929974743187604),(1562,1139548161054572749),(1563,1860034480564650039),(1564,139104731127967),(1565,122105418783589787157012521),(1566,9002984002601856114836),(1567,137455463948478),(1568,130857387704518),(1569,972890232944361608),(1570,108203214782563847118413862),(1571,2040024),(1573,8302007727800557535380),(1574,102763306875732796166021140),(1575,16711868569),(1576,16980246704),(1577,139104932790487),(1578,1067469673342738564),(1579,76472380410940788137238660),(1580,135255434215622),(1581,136905574064343),(1582,73752813879688980986101892),(1583,16711999704),(1584,626471413061271037147977580700),(1585,981897982155882520),(1586,1099008066618630325),(1587,9335178535360133873845),(1588,10330505461644010897425),(1589,1932100870829916233),(1590,1616848896913981513),(1591,11363757332347545362452),(1592,972891332455989384),(1593,16980385949),(1594,954848886466486293),(1595,51177630760659505729110241412768743430),(1596,11363716799950899027988),(1597,1693419988264484917),(1598,9003002018649833898131),(1599,134155922342052),(1600,15839584464),(1601,2072764),(1602,287227781813447340498492997652),(1603,1860034479021023257),(1604,15385107008019447037972),(1605,626473226745193404664540151970),(1606,138551150149807),(1607,1932109117167149078),(1608,1400684361137430550),(1609,11474406286437831335967),(1610,35666521794940442994188319),(1611,3210116308882340356127),(1612,188029843726358),(1613,245138425051357206955090681877),(1614,31133418915280303409061913),(1615,35666521794923948708929556),(1616,16711999714),(1617,1693419988130267191),(1618,959382182840967316),(1619,10330361346455935025169),(1620,609136323133382041686701817990),(1621,990909030104375444),(1622,35666521794942090650787860),(1623,139104597156028),(1624,16711852233),(1625,11363577191111095369757),(1626,1121531563521876169),(1627,17614096571487847391846150224063021060),(1628,6442975262),(1629,2109625640725028670359478737354783),(1630,93696104915640006664953897),(1631,93695551328666361425813529),(1632,10330559516384411435016),(1633,1950072384023330824),(1634,89464348038150891925479432),(1635,137454927274174),(1636,6004321182859828938078344638955526),(1637,1013431426018943040),(1639,76473782561661417514041396),(1642,123705258917912),(1643,8301719428143025152019),(1644,123708480487454),(1653,1013423179547475992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612836,get4 s2612836 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612836 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253c0b983551681 0x132c379842b161a 0x10433788211436 0x271c27383af035a) (w 0x12bc3488829103e 0xd9c13a429b8de2 0x115422982390536 0x1bdc3ac847f0de6)) (q (w 0x139c02088270ed2 0x6b4348881f138e 0x208450d84cb075e 0x1bc433784af1052) (w 0x8ec0c0898084eb 0x1be40b9829b06aa 0x1bdc3ac847f129e 0x208450d84cb075e))) (q (q (w 0x139c0d680410cde 0x12bc348881f138e 0x1bc441488270ed2 0x74c5d0417384ea) (w 0x93c15b816d071e 0x1d2413a817304a2 0x1cec38f87a30e56 0x10b421586f90e9a)) (q (w 0x1bdc3ac847f0de6 0x139c02088270ed2 0x6b4348881f138e 0x20a44108a1b0996) (w 0xa441d7866f095e 0x4040208b8f1076 0x139c01e83af01da 0x6b4348881f138e)))) (q (q (q (w 0x3fc17284af1052 0xa2c4c0823a807b 0xebc37c876f0302 0x74e4c08cc882e7) (w 0xf609880af0079 0x1ce2a1807307dd 0x9cc1d681990309 0x6bc0ff8b7506be)) (q (w 0xd7c1a98b4084eb 0x2604061819b075a 0x6bc1d7823f0472 0xac40b381848187) (w 0x115458680c30752 0x11fc379842b0892 0x1d643a9825704ea 0x1bdc37f8003035e))) (q (q (w 0x132c01181030e56 0x2bc1d7866f00e6 0x4c406786eb007a 0x1c943a287690f5e) (w 0x1044108a1b104e 0x20a440f89c709ce 0xe0d684af0d22 0x30e1c183890edd)) (q (w 0x40e1f2840905b1 0x1bc2098c7571221 0x1b4a0cdc7031076 0x4c212bc6b906ae) (w 0xe001803d015e 0x68201ec42b185d 0x68213ac293052a 0x9d411c828f051a))))) (q (q (q (q (w 0x8e213ac7490ed2 0x5ce1d78b4102e6 0xf9421a875f0439 0x103458e428d87c2) (w 0x133c2688451094e 0x1a4425782cf0bda 0x104a147c3e50cde 0xe042258a990466)) (q (w 0x192c29787810ab6 0x1fb416784af1936 0x83c3b742918992 0xea41ac83510472) (w 0xa7214ac2cf05da 0xac41c2820f052e 0xf0c25386bb034e 0xa4464d84cb0c96))) (q (q (w 0xf841f285eb051e 0x1f144108a1b0f32 0x12bc40f85ed104a 0x205c37f866f0d22) (w 0x209c3868cb30e06 0xa460fc82cf1052 0x133c26884510de5 0xa6e10a878e852f)) (q (w 0x2c34215803d15e5 0x7e414882970536 0x1e643758cb3052a 0x286c413870d0ed2) (w 0x207c16785ed1042 0x19bc34884af1052 0xf638187ed0df2 0xa4629783390f01)))) (q (q (q (w 0x1e0c2ef82ed0606 0x209c38680af075e 0x20a440f82cf0bda 0xf843378691095e) (w 0x9ac19c876e852b 0x8fc176864b041e 0x10241db840d0476 0xf9414782950996)) (q (w 0x286c413870d0ed2 0x207c16785ed1042 0x19bc34884af1052 0x1c0c41d86ff0df2) (w 0xa3e05783af007a 0x1b3214ac66f052d 0x1a4440f82cf0bda 0x1c0c41d86ff0cde))) (q (q (w 0x208450d828f007a 0x12bc05783af1052 0x1a0436b85c28537 0xade1d7819a853b) (w 0x1ae42e68299034d 0x32f415b86d30c82 0x10ac2298b0d042a 0xba414d84cb0de6)) (q (w 0x200c419879903f2 0x1a4440f82cf0bda 0xa3c14a803d0cde 0x20a441388211436) (w 0x2bc1d781330272 0x5cc2064295895e 0x1b3c1aa83670c96 0x1bfc16785ed0336)))))) (q (q (q (q (q (w 0xa3c14a82ed075e 0x4cc05783af007a 0x209c38687690272 0x12bc414881f059e) (w 0x185201ec66f0d22 0xf40b9c10103f6 0xf641488270e1a 0x66e1ef879b0e59)) (q (w 0xf04204823d041a 0x2dd412985570996 0x12bc33781f703fe 0x208450d88270ed2) (w 0x1bfc1f087531052 0x94e1f281390266 0xc1426585ed0aad 0xa3e11f82390812))) (q (q (w 0xc140c285330c95 0x10241e1823b012a 0xaec1d580730996 0x1c6c3a281370752) (w 0x1bfc20686f90e76 0xf84129828f07ca 0x139c01e80c10086 0x1da44108a1b138e)) (q (w 0x207c0998139104e 0xebc00181ad1052 0x19bc34884af015e 0x4e4381883b0de2) (w 0xebc00181ad0266 0xad43784095815e 0x19bc129828f012a 0x208450d88270ed2)))) (q (q (q (w 0x20ec01e80c10086 0x2bc1d781390e06 0x139c1f081ad0266 0xc414881f138e) (w 0x3aa04ac4af0d22 0xc142f6864b0d6e 0x156426584090e3a 0x1da4337840d012a)) (q (w 0x10c4108a1b104e 0x1bfc3a9803d0182 0x4e405783af0266 0x271c27383e5035a) (w 0x1a440018829103e 0x5f43784095895e 0x2c3421586f30996 0x12bc0ff8239042a))) (q (q (w 0x1bfc3a987031076 0x612075c1390266 0xe4c0b789810386 0x132c379842b085a) (w 0x12bc348866f02fa 0x1da43d78137103e 0x208450d88270e8a 0x4cc37c873b1052)) (q (w 0x9cc37883af0272 0x4e4381883b04e2 0x10c07582510266 0x286c25789c709ce) (w 0x209c3d787691042 0xebc0d68829103e 0x192a0b7c66f0d22 0x2c3420684310f02))))) (q (q (q (q (w 0x5bc11c8215060a 0x1ebc33780eb04a2 0x208450d88270ed2 0x20a440f89c709ce) (w 0x1c0c02184af0d22 0x4e41d781330dfe 0xaec37840eb835a 0x139c01e807282df)) (q (w 0x1a44414881f138e 0x132c00181ad095e 0x26041c9842b0de6 0x1da433780eb02de) (w 0x3044108a1b104e 0x207c4e384e7007a 0x20ec25786911052 0x2bc1d781330e06))) (q (q (w 0x25400181ad0272 0x1b4c2fd898e80e7 0x8e40ff8271049e 0x95c10a89810302) (w 0x10bc2298b0d0726 0x156426586f30856 0x209c3b4866f00e6 0x200c41088331436)) (q (w 0x139c01e80c10086 0x1a44414881f138e 0x1c0c40b86f9095e 0xebc09986ff0ea6) (w 0xc0d68139015e 0x34435e4073812a 0x271c27383df02fe 0x12bc3488829103e)))) (q (q (q (w 0x3f409b80af0262 0x6c11d8215041a 0x132c01088270ed2 0xf406080730046) (w 0x1a4440f89c709ce 0x20a44108a1b035a 0xe33784af0006 0xa341698255029d)) (q (w 0x253c1e184af094e 0x17b4253403d875e 0x12bc01e82cf0266 0xf61e18041075e) (w 0x2552039cc1d12a9 0x1dbc04ac2890eda 0x1be432586b50d76 0x133c0678c9b05ce))) (q (q (w 0x7e401e84330a8a 0x102411e823f03ee 0xebc33783c1078a 0x286c55488270ed2) (w 0x1a4427380411042 0x207c4e389bb035a 0xf637784af1052 0x13445c7894f11b5)) (q (w 0x19bc377803d0996 0x1044108a1b075e 0x271c27383e1035a 0x12bc3488829103e) (w 0x53c39182ee807b 0x12bc09d84a705a6 0x153446d8b8f09a2 0x3ae1f084af0a8a))))))) (q (q (q (q (q (q (w 0x192c15f86b50129 0x7dc0fc82e70372 0x1df43ac8cc90e56 0x2561d780cf0dee) (w 0x192c0e886bb0301 0x1d2c04a82cf026e 0x129c37b86f90b4e 0xf0420484070786)) (q (w 0x132c06781011936 0x1bbc4a780eb099e 0x1da41d7866f007a 0x20943c488270e1a) (w 0x1044108a1b1552 0x26ec0d6869109ce 0x12bc414881f138e 0x283c491403d8dd2))) (q (q (w 0x1b8420640958de6 0xdac19c85ed0c96 0x1ee43db81f90f3a 0xb4c1e382ef05e2) (w 0x17ba000c9c70002 0x8ec168828b129e 0x7ec0b9828705e2 0x43798a0f012a)) (q (w 0xebc33784c90dde 0x2aa4413870d0ed2 0x139c02088211436 0x1a44414881f138e) (w 0x151401e81ad095e 0x9d410e40018a9a 0xb44173816d0472 0xcec0d040958ed2)))) (q (q (q (w 0x2543258781067a 0x1cec39585a50e92 0x33c37b87590df2 0x2f343964095875e) (w 0x1e0419d8a99041a 0x254167864b0d6a 0x1e644de846f081a 0x33c37f854307be)) (q (w 0x1a444e384e70082 0x6040e94095875e 0x1d6437c82d105ce 0x682075c3af0dee) (w 0x1e0419e833b0b4a 0x103439580eb0c96 0x3ae1d780cf0dfe 0x1e04148833b0461))) (q (q (w 0x103407582cf0c96 0x236c4de846f012a 0x2e3c37f86ef129e 0x426880cf0202) (w 0x1e641d7866f0a8a 0x209c38687490ed2 0x1044108a1b1552 0x20a440f89c709ce)) (q (w 0xf40d684af0d22 0x7dc3cd8b808003 0x6e44c0823f012b 0x209c3b483af0e56) (w 0x40406780411052 0x5400887f681d7 0x108c24885970016 0x7dc3cd8b3d130a))))) (q (q (q (q (w 0x331410a805b0472 0x209c3b480eb0602 0x2c3422383c107be 0x1bcc22485a70856) (w 0x271c27380410202 0x33c01e8691103e 0x132c1d781ad099e 0x19bc25788211436)) (q (w 0x441488250f12 0x3ae12e80af0006 0xbb4166879f1251 0xa2c15f826704d6) (w 0x1e6c0fb823b041a 0x1cac0dc89811702 0x1c343b4811f0cde 0x1be43bf8829104e))) (q (q (w 0x8ea07ec6ef075e 0x8540e880bf012a 0x1bbc07580fd026e 0x10ac2248b0d0b4e) (w 0xf0437c86f30e9a 0x133c26580cf0202 0x1da41d7866f0002 0x2aa44128789104e)) (q (w 0x139c02088211436 0x1a44414881f138e 0xc01e81ad095e 0x600186e9015e) (w 0xfba01ec6ef0005 0x8ec40f89c7029a 0x20a441387690042 0x30405780430036)))) (q (q (q (w 0x153c2a1803d0002 0x169a010c0030aa2 0x1cac37981b10892 0x8c06783af0206) (w 0x2d944a6403d8082 0x66c0fb828f055e 0x10406783af095e 0x15f4231845b07c2)) (q (w 0x14b40bb84c700e6 0x83418285ed094e 0x26ec20483c30e3a 0x1d4c1e086ef0b42) (w 0x1041d780cf0dfe 0x139c0118043007a 0x132c348881f138e 0x19bc25788211436))) (q (q (w 0x209c3b488250f12 0x30401081ad1052 0x25605780030002 0xe4c2d381c51301) (w 0xebc379842b0892 0x2fc3748094817f 0x8c0208043007a 0x271c3c484cb09ce)) (q (w 0x209406787691436 0x6b44138821103e 0x12bc348866f1052 0x40608003015e) (w 0x17cc57740018042 0xe2fe8a45069e 0x861e183e7094d 0x2e7a011c1db10f5)))))) (q (q (q (q (q (w 0xd94175403d805a 0x15cc4d0404383f2 0x176204ac6dd112a 0x2fe35185b70c32) (w 0x18e1f38063081d 0x2d6a060c2150ba1 0xfbc2af856f0b1e 0x18a2067c25d123a)) (q (w 0x197c2dd40eb88f2 0x40e60f84ce81fb 0x26ba098cc1f0995 0x4ee1068215017e) (w 0x16ea0a6c60b0415 0x974132414f8b6e 0x5ce12e865482df 0x2a6a0bec25d14e9))) (q (q (w 0x9741b6417f84ba 0x61612e8a668303 0x2a0cdc25d1525 0x974008400b84ba) (w 0x5612e80148023 0x233a0d0c25d1259 0x97464541b984ba 0x71612e8bca8387)) (q (w 0x237a0e8c25d1841 0x97454041d384ba 0x6117800083ff 0x17ec32382990611) (w 0x87610a80c10b9e 0x8c60f880bf11c9 0x9460fb82af0471 0x1dca129c00b1031)))) (q (q (q (w 0x18646204255870a 0x2c00a87fc84af 0x99600a87f684bb 0x2c00a80110ffd) (w 0x4057885c84cf 0x3e45378c7a815f 0x54008825284d7 0x9d630085bc84e7)) (q (w 0xa1e00580150f9d 0xa2e48780f910c1 0xa3642b80f91145 0xa3e18e831b015d) (w 0x996005801104c9 0x1dca148c51b0ecd 0x247214ac35106b2 0x259214cc86f01f2))) (q (q (w 0x18840cd429b8a36 0xade3048c62856b 0x294215fc3e709d9 0x3fc42f42d98002) (w 0x224a172cad110aa 0x2202011ca6d0046 0x77452942e798e6 0x4c00488aa8607)) (q (w 0xce63758862860b 0x252a19dc3271209 0x419d433d8dd6 0xd4e37589288677) (w 0xd5e344820318fd 0x26821afc6eb0fdd 0xb140b74365919a 0xdb6126836b8582))))) (q (q (q (q (w 0x229a1c1c12917fd 0x76445341d583aa 0x4a40d58b6a871f 0x451243938d22) (w 0x4d609a82be8757 0xafe1cd839502dd 0xe56488828f1251 0x19bc135439b8dde)) (q (w 0x434884af144e 0xede507815684d7 0x55c1e3c1cb108d 0x2514212805b0116) (w 0x139c1e0802107be 0x286c4e3877709a2 0x208440f81250e72 0x20a40d680f9104e))) (q (q (w 0x12bc1358545144e 0x2bc00086910cde 0x131c35784e50a4a 0x9ae377839b0b42) (w 0x218c1cdc12f0359 0x167a135c26b0dde 0x2d521f0cae308fa 0x447c43ef8ace)) (q (w 0x104e0128296881b 0x1b6c31982a30335 0x1a14301849b1816 0x165c2ce8b548833) (w 0xdac310862e8857 0x1b6c22d836f0336 0x1a1435f86030db2 0x108c24d842a885b)))) (q (q (q (w 0x92c3cd442f811a 0x754217852102c2 0x3841e0888707be 0x133c2658aa909ce) (w 0x208440f8a1b138e 0x4dc45389f91052 0x131c5c081ad023e 0x19bc35784af09ca)) (q (w 0xeac2d080010d22 0x1ca0eac40d04d6 0x7560ea85430a9e 0x2c00a8011002d) (w 0x9ae13e86de802f 0x21820eac6ef03a9 0x28b442f43ab8c1a 0x27e400083950736))) (q (q (w 0x45440043958002 0x2292084c8550212 0x2184094840d8b26 0x10c60948b50885f) (w 0x6b4147842f1269 0x10cc218885e8867 0x3352218c1d5035a 0xe6c43781ad026e)) (q (w 0x2fca218c1d50862 0x234a219c5970b3a 0x6b416c8137064e 0x75421880010676) (w 0xcee067892685b3 0x7541ca86eb05b2 0x55c0e4884e85b3 0xf04212805b0116)))))))) (q (q (q (q (q (q (q (w 0xf941b2408b89a2 0xf7c4a5808b12f6 0x1ce450d89c709ce 0x209c410881f126a) (w 0x21bc14c8c7b0736 0x12bc27284c70a4a 0xb8c348866f0d5e 0x754000890505b2)) (q (w 0x9401082968117 0x24141908934852f 0x104c17843658002 0xd94045439589a2) (w 0x165c5f9436583aa 0x111c21188b30922 0xf7c4b183c10de6 0x23409884050202))) (q (q (w 0x4482866f095e 0x20a44d488211436 0xf9412286bc8263 0x4c4290897b02c2) (w 0x1abc27284c701c2 0x8c1ef8001120a 0x209c38682cf1966 0x1c0c47641319052)) (q (w 0x8401283e50a5e 0x133c2688615072a 0xb3c09b81330262 0x139c02086eb06ca) (w 0x47c3868a1b138e 0x6b44138821103e 0x258c045894b1052 0x754348866f095e)))) (q (q (q (w 0x4a43de408b85b2 0x4c604581ad10c6 0x5cc2c78587056d 0xb9442d88790ae6) (w 0x22c17180f90516 0x4c40d686eb023e 0x1734438416185b2 0xc64308820d0442)) (q (w 0x1a9c42d8185038a 0x5cc3058647059a 0x150c15942b790b6 0x21c2159c879099e) (w 0x1be43e583eb119a 0xd6c2a482eb004a 0x335c15982b710aa 0x2bc045886110f2))) (q (q (w 0x200c413870d023e 0x1bac02083df0eee 0x1a4440f89c709ce 0x133c2288543035a) (w 0x286c257816109a2 0xb6409888291042 0x6fc1db42b38cde 0xd9621781ac856f)) (q (w 0x22d21dbc8cd135d 0x184410682210b9a 0x1a9c0c281c50632 0xe543058647059a) (w 0x227c33787771006 0xf9446688b48443 0x21ec44f81730442 0x47c057875b0b26))))) (q (q (q (q (w 0x1041ef88270e1a 0x207c4e384e70dd6 0x19bc26785430d22 0x20a44108a1b095e) (w 0xd940d681250252 0x22c09881610566 0xacc09282b705b2 0x58426784d108a2)) (q (w 0x1ddc41387390cde 0x139c02088211436 0x1a44414881f138e 0xb6409881ad095e) (w 0x215c2c9808a815f 0x2bc1cd81ad026e 0x6b409b87bc815f 0x2bc0458001144a))) (q (q (w 0x4c6173890c824b 0x28142ed821f02fd 0x15cc34081618b6e 0x87e49b81738d46) (w 0x24fc442892f07ca 0xc8407f83df118e 0x409883030522 0x3fc07086eb023e)) (q (w 0xc042c98b3c8263 0x164c0b988b48443 0x3c2c9830482e7 0x88466c83e502e6) (w 0x1bac469829107be 0x8c070811f0002 0x271c2738131026e 0x12bc3488829103e)))) (q (q (q (w 0x3fc09281ad0116 0x5ec05781d505b2 0x139c07f8131026e 0x1a44414881f138e) (w 0x2bc09281ad095e 0xbaa011c2d90116 0xc44d41318826 0x133c2a188270e1a)) (q (w 0x286c25784d10782 0x77433788291042 0xb4c14b82ea82e7 0x5cc659835b0a92) (w 0x209c386814b075e 0x134426786eb0082 0x20a44108a1b095e 0x4414341738cde))) (q (q (w 0x286c011810283ab 0x4486866f1042 0x49425788290dd6 0x976008825c8443) (w 0x163c24c85870642 0xc8449742878a36 0x24fa143cb95050e 0x231c10f4291876e)) (q (w 0xf941488321110a 0xa1a10fc3df050e 0x32cc2a482d30042 0xebc0b98221043e) (w 0x1bac413870d0296 0x1a4440f89c709ce 0x133c04580af035a 0x286c257802309a2)))))) (q (q (q (q (q (w 0xb6409288291042 0xd645ea408b8cde 0x4cc30a82ef004a 0x8c268808b059e) (w 0x286c4e384e70082 0x209c410881f0e1a 0xebc0928829035a 0x12bc16c80af0296)) (q (w 0x8e00086910cde 0x32da020c9f10c55 0x51440a408b878a 0x1a0407e40af8282) (w 0x7f2092cbcd0bfa 0xa3c49c417384e2 0x21ca0d6c0231242 0x24840d6839b064e))) (q (q (w 0x6b600080231212 0xb3c65185ed103d 0x15641b487d883fb 0x1bbc5b4421f9672) (w 0x21cc4a780f913ea 0x8c0d681fd14ae 0x12bc33786910002 0x8e65485da8003)) (q (w 0x6b644c80f310ed 0x21ba0feca171629 0x215a110c89301e6 0x2f92138c87b01e6) (w 0x80456a4287953e 0xa3e30e85d88403 0xa460b787df1635 0xa5e2c385711061)))) (q (q (q (w 0x12ac2d882b38b1e 0x2fac46042b783be 0x6fc5438abc85b3 0x1f7439c89d285cf) (w 0x6b443b8abd037e 0x16c2181c899095e 0x165c41843058956 0x1544526889886cb)) (q (w 0x330c3f3439b8a86 0x16f40198c54876f 0x86c18844138b82 0x153c551442f87da) (w 0x7244ee44318ce6 0x101429382b710a2 0xf7215bc87709ca 0x1bec2de8459040a))) (q (q (w 0x10f633d86d90cbe 0x24f2225c7c30821 0x114e19480010636 0x260a231c5f10e61) (w 0x1a6425784c7056e 0x21dc181812f134e 0xb0458c42b78002 0xf342df43038c42)) (q (w 0x163c418447d8bfe 0x129e23e847f8b0e 0x254c4d382b70406 0x6fc5ee42b78002) (w 0x29cc44c81ad0a43 0x26e443b89a70d7e 0x8bc5198953056e 0x254a15bc00108a6))))) (q (q (q (q (w 0x14be00085278dda 0x2fe21b2c59d06c9 0x2b743cd88990782 0xc9c43b812f0406) (w 0x114c15b852f1372 0x14d42be42b78002 0xade19482b688a7 0xb9e4418ad105cd)) (q (w 0xb5437c873b02d9 0x484217819f01ee 0x6cc1c38cad1772 0x244c2a385931146) (w 0x1e6417381770d32 0x2c543f387490e72 0x2fa2217c4af025e 0x228c3088bb90c8e))) (q (q (w 0x1f7c19f85930dce 0x1a6448888c306fa 0x18ca1becc8d025e 0xdf416282850b56) (w 0x4bc58a87e70f32 0x554036884486fb 0x67a297c1a903be 0x62c0d9838702c6)) (q (w 0x3842c985a91146 0xdf4297842f162e 0x2c543f387390e92 0x1a6c339891f12b2) (w 0x28cc42f812f05ce 0x2ec428c8917095e 0x8bc191890f0cf6 0x249c48886ed123a)))) (q (q (q (w 0x7a415b8001124a 0x58e00082b7124a 0x1b2c067c5a1019d 0x420c5c2b702c6) (w 0x188402042e787ea 0x230c1b8817f06d6 0x2fc444140418d96 0x73435f8c250082)) (q (w 0x28cc42f818b123a 0x58c191890f045e 0x244415b8001124a 0x15bc1394041856e) (w 0x16c0a941638abe 0x10a423884028317 0x271c4e042b7884a 0x10be4e2837d8f0a))) (q (q (w 0x297c659452f825e 0x325a299c2cf1552 0xf045cd4549870e 0xa4e14983368aaf) (w 0x152419bc5931171 0x169633b8c848ab7 0x18c22e8c593134d 0x277c17745df8486)) (q (w 0x1ccc3988a55138e 0x8bc51545eb82a2 0x17be24f85b08bdb 0x17c62ac81ab1545) (w 0x20c22f9c34f1389 0x1a6421745fb8b0e 0x324c433442f825e 0x18560d981508c1b))))))) (q (q (q (q (q (q (w 0x1f72320c54910ad 0x4bc551464b959e 0x1ad616788668cab 0x1ae634a8699126d) (w 0x1aee4f38aa110cd 0x1af60d98387139d 0x24d2366c523188d 0xa4a367c6ed085e)) (q (w 0xcb443c429386ce 0xc8c5ee893e8dc3 0x8a378c0f9039a 0xfac60c46f78d3a) (w 0x286c1ca43eb87da 0x27021cac67714aa 0x271c64c471b91a2 0x24f45388731119a))) (q (q (w 0x7345ee89fb02a2 0x15bc418471f81f2 0xfb438547238abe 0xe145cb47258436) (w 0x280c24c43858702 0x20c224cc9a71306 0xd92393c5910b12 0x952395c6191816)) (q (w 0xe8457142558702 0x2812396c6a30c4e 0x1d362b9874b82fe 0x1a045e6865f15bd) (w 0x1d661c383368eaf 0x21dc0ed84990e4d 0x79c6594499934e 0x15cc44c81e781fe)))) (q (q (q (w 0xf82393c6770a86 0x21223aec567030a 0xdc61b8817f06d6 0xdc442c836b08e9) (w 0x159c418875f8bfa 0xa3c0b747678af6 0x124c24f81d28edb 0x1d5c47581250d82)) (q (w 0x4c44624777979a 0x1b62098ca551436 0x1a0430483cd01fa 0x4c633b813081fb) (w 0x16fa38fc1290e3d 0x1e060fb877f88be 0xe9c3f3870d1389 0x3e45ee89c10e36))) (q (q (w 0xe9e09782cf0d32 0x6fc6598ae117f9 0x704551471b859e 0xcb443047898aa2) (w 0xf042a180028f1f 0x148a001c4d1099e 0xc8c3c7479d865a 0x157c2b7825c8f1f)) (q (w 0x185609486148f3f 0x24bc3d0c69b1969 0x1e8e33c8323126a 0x1e962cb859d04b9) (w 0x271c0b083df13d5 0x2a8c39888850a86 0x229409486150f12 0x12bc30c8c0b0f4a))))) (q (q (q (q (w 0x24dc463869b039a 0x11f20b0c6790646 0x17f451087a503ee 0x164c32047b18cee) (w 0x1ede17182990c83 0x1b7442b834f12e9 0x1edc43785a90b26 0x1a6c35f832d0d66)) (q (w 0x1aca2d4c6790cee 0x164c43747b79406 0x1b742ce8c308f77 0x135417747bd82fe) (w 0x1afc5d787bc89ab 0x30c407e47bd90b6 0x1f162cb859d18c6 0x17b23e7c85510ae))) (q (q (w 0x15ec1f745ed8d5e 0x1b7438685f287df 0x2c3c27585430fce 0x1a6407c8677095e) (w 0x1f6633c85f38d7e 0xf723efc1f715e1 0x31fc52186f7000a 0x185c18681f7041a)) (q (w 0x24a45f685f28def 0x8bc02085ed0646 0x13aa020c6790d5e 0x4e43924345868a) (w 0x19dc26a8b168bdb 0x17ce53084ce89ab 0x1c963c68a691551 0x1fa610983e70e15)))) (q (q (q (w 0x25823f6c69d156d 0x1a6c6034819869e 0x167464b88a6904b 0x187c35f86e706fe) (w 0xfbc34d83251252 0x30fa414c0ff110e 0x20a436e483b8d7e 0x325a466c6bf0cf2)) (q (w 0x1cb437388a706fe 0x229a467c6bf0c4e 0x182409b88d18856 0x25341f282150e16) (w 0x24a436c82cf119e 0x1afc33c83251052 0x23e441289450d36 0x23340bf84af0082))) (q (q (w 0x20a646580ff110e 0x32bc36e853516a9 0x221a466c6bf0cf2 0xd3c0bf82ef0e4a) (w 0x1474312894b119a 0x233c2db86b3082e 0x12bc1928929059e 0x1a6c46586770cf2)) (q (w 0x150c3eb84ce8e4b 0x1a5435f84af0dba 0xbbc61687848faf 0x1a541928929059e) (w 0x25341f287d7069e 0x20a441289450e4a 0x19e4257867710c6 0x184463680c08e4b)))))) (q (q (q (q (q (w 0xf9434a86bf0dce 0x20960de89108faf 0x6d44fd47258e4a 0x72c65348298252) (w 0x16f42b781e4919f 0x237e2fe88c917c2 0x185c39c823302a5 0x27041be83450fce)) (q (w 0x3e4257812f059e 0x248e1db89c091db 0x7521dbc3b71629 0xec4045492d8abe) (w 0x2c3c31d83448117 0x2586257812f042a 0x23b23ecc12f0fb1 0x324418648ed8d32))) (q (q (w 0x20ea4b2c12f059e 0x30941f7817f073a 0x1afc46586cb00e6 0x150c61a842a9303) (w 0x1afc4148b0f114e 0x189c0bf88cc931f 0x23364658be70c4a 0x23344a68695131d)) (q (w 0x19e42578789110e 0x1e063c08a208f13 0x229c21586090db2 0x12bc35f87890252) (w 0x1c9407c86770cf2 0x16dc3ef8ae88f13 0x1ccc4a68a551436 0x248c0a983b70c7e)))) (q (q (q (w 0x12bc65a894500e2 0x3e433b88f90cf2 0x1e244a580410e4a 0x1f7c0948cb88fbf) (w 0x1e2641287250f12 0x24a410a89651049 0x1a3434e86a1129a 0x10439288f90f12)) (q (w 0x1a3634a8a8c8083 0x1794392c1e91299 0x1acc515851f128a 0x10433c86af10c6) (w 0x24443ec89288f13 0x192a3ecc3290646 0x28842678abb046a 0xcbc33b80f91302))) (q (q (w 0x6f42fe85431222 0x1afc3ec88f900e6 0x1b2c25787890296 0x24ba325c0410cf2) (w 0x237a3c4c9350a32 0x16dc33c822f037a 0x32441be86f6837b 0x16dc33c84e5098e)) (q (w 0x2fb437bc699059e 0xca419189111252 0x1abc26381bd11f2 0x252c28c851d10c6) (w 0x6f633c864b0d66 0x3e429788191451 0xc8c48889290cee 0x1a542f288f90652))))) (q (q (q (q (w 0x218c4a281bd129a 0x1acc4a5851d0a32 0x10602086790c96 0x6f642e851f11fd) (w 0x102297c27d0415 0x14d441840418d36 0x4e410983448c97 0x177614f85dc868b)) (q (w 0x1a042dd814d0b81 0xf4c10485c0829b 0x82440883dc87a7 0x16dc2fe85bd0b76) (w 0x122c2d347d9880a 0x20663408ade8fbf 0x18ca466c1ef03ea 0x17f45228c6108b6))) (q (q (w 0x126445c48df8d02 0x263e09488b89303 0x259634a821512c9 0x27124e7c4a518a1) (w 0xbaa0b9c61702e6 0x1f644d649d395c2 0x2d523ecc6850bca 0x309431586c10c36)) (q (w 0x16ec13e82771022 0x17f42db85bd160e 0x8bc2f1894d0d02 0x117c0e888ea93bb) (w 0x16ec10283dd08b2 0x17f434085b715be 0x232c20285e1129a 0xfba0e8c9dd11f2)))) (q (q (q (w 0x289a102c8cb06e2 0x133c3ee870d18f2 0xd3c102888701fe 0x1cc2fe8c250a86) (w 0x244433786cb095e 0x435f89dd11f2 0x23421b8c04112a6 0x1f7423e87390706)) (q (w 0x81426781f7110e 0x17f461285431442 0xdc407c80730d02 0x244433786cb095e) (w 0x1afc4a289dd11f2 0x1044a9800103a2 0x180c31941d1898e 0x18742488628840b))) (q (q (w 0x2164360816f16aa 0xdc62fe88cb184a 0x18a431584150bb9 0xf341b8819b0c3a) (w 0x25342db88410b76 0x232c2f385e3128a 0xdb21b8c5fd0d0a 0x18ac3198b5d083e)) (q (w 0xdbc2f082c1128a 0x16dc612894d0336 0x80c3cd85bd0cbe 0x232c2fe837111f2) (w 0x1a1402089530002 0xb0c318404183a2 0x181413c862a83a3 0x24f43498c948587))))))))) (q (q (q (q (q (q (q (q (w 0xdfc45c82c3038a 0x139430c8c030e56 0x2804197436d91de 0xc641548a8a86e3) (w 0x25220fc16f057e 0xdc435940958cf2 0x216c1bc875c86e3 0x288407c82e50f7a)) (q (w 0x19dc25784e50dae 0x179e31081c48bbb 0x179a2eec5dd0db1 0x18a22f3c17f06f2) (w 0xa1c3cb472b8c46 0x71430f864a850f 0x28d436e86050c06 0x18ca325c6bf11de))) (q (q (w 0x16f420e875d84ee 0x16dc5f087bd960e 0x14d423e857c91d7 0x28d451085e703ee) (w 0x131c29189e78d7e 0x1a8435985fd09ca 0x19dc2578681064a 0x280a4fac2311192)) (q (w 0x168465a8cd90c2a 0x1a84359804113ea 0x133c3ee87390d02 0x23242a18677095e) (w 0x21c4475886893eb 0x1acc19289f501f2 0x27d62fe86810d42 0x2f8453b88eb05f1)))) (q (q (q (w 0x9f42de42f98b6e 0x19646128b0711d7 0x27e62fe86810cae 0x173420e86110c51) (w 0x8cc11a86470b7e 0x1b542ee82ef03ee 0x7340ab8b1f069e 0x1ce434a80410bfa)) (q (w 0x1f5440187dd0e1a 0x150c33b84af099e 0x131c2d085231192 0xc9434086b309ca) (w 0x216c4f34a0193f2 0x23242fe84af1402 0x131c2d085230cee 0xc9434086b309ca))) (q (q (w 0x32d466c49e793f2 0x117c0fa85e708a6 0x28840fb85bf0b7a 0x17f426386bf146a) (w 0x1bea500c6770d02 0x6fc44947bd8f7a 0x280c30a8a00941f 0x133c3ee873913ce)) (q (w 0x1acc4648543095e 0x27d433b868113f2 0x188c0bf49e78082 0x124432f8629184a) (w 0x21a442d8c310f7a 0xc944f380f905ca 0x27e435988c90bfa 0xe040d349e78d02))))) (q (q (q (q (w 0x1e6465e8bbf16a6 0x17cc3ee81f903f6 0xb3c33b84af099e 0x2ebc0bf41a7842a) (w 0x17f434086bf146a 0x183444688ad0be7 0x235449782cf0a66 0x1ae41b8832f0a3e)) (q (w 0xbe402084af13ce 0x1acc26385fd1192 0x82a1b8c68113f2 0x2edc13e822b000a) (w 0x15f446ac11f08fa 0x179c5d7853513f6 0x228c4f3cc25098e 0x247c34a88c31052))) (q (q (w 0x27d6020891d039a 0x30944fa85e715a1 0x32d43de865f0cce 0x230c48b832f10be) (w 0x27e435983711476 0x1a0426388c905f2 0x113c1f543718bfa 0x282c50e852d05a6)) (q (w 0xf042be85a509a6 0x29c40e385bf08fa 0x22640fb81fb135a 0x28842a1834f06da) (w 0x1afc60e8a350bce 0x17f434084af098e 0x19dc477896f1362 0x16f21f5c5a10082)))) (q (q (q (w 0x2e44227cb070eba 0x1b7c36d85670cbe 0x2492296c5fd0d02 0x163c39143eb87d6) (w 0x9dc2de457d983a 0x15f44d345a5960e 0x22642f3852c8e47 0x23bc39183eb01fe)) (q (w 0xfae1b88983124a 0x159c5c8872b1061 0x2c1c32f8bcd0af6 0x1a04296837902fe) (w 0x22e2296c8ef0bfa 0x3fc1ad849912ea 0x14b444c85330e36 0x10425783eb127a))) (q (q (w 0xdc449286771306 0xfae33c87a086e3 0x197c33389e71141 0x3e40e68829065e) (w 0x6f428f87bd0d2a 0x27e417c86b3120e 0xfac48285fd1192 0x23fc47a88bf0cf2)) (q (w 0x10426383711216 0x1acc1928522837b 0xb443d643718d42 0x5ba24cc64705a6) (w 0x197c361852d9706 0x216c2f382e48e47 0x16f440881e48e57 0x19e4612865f0df6)))))) (q (q (q (q (q (w 0x17cc45a475d8bfa 0x24dc2998549112a 0x1e8602084af11ca 0x1f54414c9c71375) (w 0x239633b84af099e 0x9744bac4730c51 0x5fc2bd85670c42 0x22162fe88c7110a)) (q (w 0x7dc2e783a505d9 0xe962dd85bf0b66 0x271c40189bd0439 0x132c3ee87d50f32) (w 0x2e3c40b83a50782 0x221416782150bda 0x19e42a185fd095e 0x3fc1c88677069e))) (q (q (w 0x1e842f283e511ca 0x13942d083710d72 0x10143ae86790a86 0x1204063421d898e) (w 0xf74017802b0016 0x9e416581f70b7e 0x97c31486331442 0x15cc2d685af05ca)) (q (w 0xdc4192856f0abe 0x1acc2fe84af09ca 0x1d7436a89f90cf2 0xbe33b88c9098e) (w 0x3fc45985f31125 0xf9416781a70d76 0x23844d189a1126a 0xe4419786b90a3a)))) (q (q (q (w 0x150c020821d005e 0x1acc2fe88c905f2 0x131c20289f90cf2 0x131c0678370834f) (w 0x19e420286cb09ca 0xf04572880a819f 0x18cc2df80c10906 0xb0c13c827d0c22)) (q (w 0x4dc45185f306f6 0x1f5c1bf833f0622 0x1794067890f042a 0x230c48f89590d2a) (w 0x27e417c875d034e 0x12bc26385fd1192 0x30633c81bd080a 0x754067c62312e9))) (q (q (w 0x22042bd856702fe 0xcbc28e89050a66 0x1d7401786b311ee 0x22fc2fe88c913f2) (w 0x131c33c80c111ea 0x6f42028041095e 0xd462b88de805f 0x16ec2de85a504fa)) (q (w 0x17f434085b7160e 0x2aa42f388988183 0x12bc4dd87e11436 0x320c4d689a711de) (w 0x249426384050182 0xbc19881bd005e 0x1eb20d3cc730183 0x2f7c4d685e507ca))))) (q (q (q (q (w 0x7dc0fc81fb1006 0xb4c1688a210faa 0x1c9c36a84cf0c8e 0x25bc4d884af0a86) (w 0x17f434080410cee 0x23ac1bd421d9906 0x8745e6865f0d86 0x3fc64185fd0d02)) (q (w 0x307210ec9251132 0x69c10e863f0e4e 0xbc492890b0182 0xbe02084af037a) (w 0x30603581c916fd 0x19dc07e86090f01 0x18242bd86d881fb 0x6f60e68bdc834f))) (q (q (w 0x16d210ec38701a1 0x322217cc3790c16 0x8f21d2c7330c7e 0xe9430a45a5842e) (w 0xdea1d2c677195a 0x9ac56a45ad867e 0xb3c659426b8c16 0x1b563138a908b5f)) (q (w 0xbb2393c09d08cd 0x84411e478183f2 0x70c41d85fa8423 0x281436c825f0c12) (w 0x17ee35f868111de 0x13120bac53d02e9 0xd3406ec0dd0a7e 0x1fa21a6c2e1153a)))) (q (q (q (w 0x19e4657453d8272 0x16e634485b88a7f 0x328a3d0c69916a5 0x1a241e947ad8ce2) (w 0x1fa63388c7887a7 0x2a3a0d3c681034d 0xec437943b5876a 0x1b8e33b86e28de7)) (q (w 0xa42405c6971979 0x164c21942918302 0x205e340874c8867 0x822fbc6950bed) (w 0x19d410f40218766 0xece35787b6843f 0x2fa235ec1270d79 0x3c41c947b78d2a))) (q (q (w 0xd1634c83448727 0x1ef2442c6951621 0x19dc51047bd8cf6 0x183634c860c91bf) (w 0xba472c07116fd 0x1cb40cd48eb863e 0x1afc20c87a493cf 0x10465688a5118e)) (q (w 0x1ae41718a7b125e 0x1040de89a08f4b 0x6f60de8040918f 0x150c52685211125) (w 0x10446381bd12c2 0x2232463c6bf0d72 0x231c5398b030a42 0x1e9435f869b0082))))))) (q (q (q (q (q (q (w 0x318c0cd853e8a43 0xe862ce85970742 0x150c2a88a4d10a9 0x165c20c8c62918f) (w 0x2c3c09b88570b3a 0x231e35f88c710b6 0xf3429f82f70b7d 0x165c63149618c12)) (q (w 0x18344fac8570b3a 0x231e02088c70c76 0x231a4fcc63b161d 0x21ba463c86912c2) (w 0x148443488c71606 0x148634d86b90f4a 0x21740de8b031209 0x1a6c29088ff11ee))) (q (q (w 0x148601781e911d6 0x14821ccc3990371 0x1aca290c02f0656 0x139426385a10a46) (w 0x1e960a584050cf2 0x22943d285931269 0x12bc03883b70252 0xb8c49b8a7b0d36)) (q (w 0x1c40978922876f 0x21c23d2c3b70d72 0xe8442b48c78656 0xc4409b832b10b6) (w 0x1a6c25787d706fe 0x231c10a85e507ca 0xe861c38cba8623 0xc461db87a50621)))) (q (q (q (w 0x24140df8a731101 0x1afc02081bd0fb6 0xedc195885c876f 0xc4448388f707ca) (w 0xbc0f488eb0a42 0xede2fe8c668623 0x218449a867702c1 0xcb4191890f125e)) (q (w 0x22920b0c5c70082 0x218465686bf0f62 0xc8c48786b9125e 0x10433c84af065a) (w 0x16843d1416182c2 0x24720b0c31102c2 0x6f60de8041074e 0xb3c299860d0f9d))) (q (q (w 0x6f442f886910de 0xc4402084af065a 0x1af466c452182c2 0x19e45d88519122e) (w 0xeca3d1c6990082 0x14842d087a30d36 0x18c20b0c1610cf2 0x5821d9c4910c46)) (q (w 0x30720b0c3110652 0x148c290c58f0f3e 0x1394263869b0d66 0xc8c0a584050cf2) (w 0x6f62d081bc8f3f 0xdf41a784d50129 0xb3c217871b0dee 0x4bc34c84050cf2))))) (q (q (q (q (w 0x1afc365833b0082 0x16a204ac79f037a 0xcb442f86cd0b42 0x10420284e5098e) (w 0xc440b080950f1e 0x7240368156812b 0x10f4160863282c3 0xc441948094837b)) (q (w 0xc466158628812b 0x180c615845f0db1 0xe7c1b28ae30936 0xd3c1b683a51172) (w 0x139435386bf0c96 0x25402083a7127a 0x139426385250d02 0xe921b6c09510ee))) (q (q (w 0x174432588b9069e 0x168402083a7127a 0x254492887706da 0x117c3cd436d8d02) (w 0x192c2ee836503ee 0x1afc35385fd183a 0xdf62c98095124a 0x17ea1d2c3a70081)) (q (w 0x1c7c36a89a70e9a 0x271c2a18b15135a 0x6cc3988aa30d4e 0xdf445c81290c2a) (w 0xbc33b88ef095e 0x24f41b689830082 0x2544928877074a 0xdb601783210d02)))) (q (q (q (w 0xdf647787671839 0x12bc2998899005e 0x24941b6893d134e 0x2542be80950082) (w 0x5bc32f884086db 0xa8c0cd8859184a 0x18740cd43a58c52 0xf7424f88110c52)) (q (w 0x16dc5ef85bb0412 0x173a217c5fd0d0a 0xad40e2443d9732 0xdd434288ef0c96) (w 0x135620c8364856b 0x1041cd89f90c19 0x4dc27286930d7e 0x2541b682b5127a))) (q (q (w 0x1afc47784d48737 0xdb41cd84d59172 0x2602292c0951306 0x2c3a299c137025e) (w 0x24f429986bf1836 0x13941b682b50d26 0x219c26a45a9812a 0x1f9c3cc85a90c76)) (q (w 0x12bc292853309d6 0xad4349893d0082 0x2544c184e506da 0x1f644f389ac89ab) (w 0x300a292c8ef0bca 0xe6635f872d0732 0x173c31b8a1b0205 0x26ec3f087e30fca)))))) (q (q (q (q (q (w 0xe644d683e5042a 0x23bc25784c70a4a 0xdb415a8693127a 0x26b2081c09509ca) (w 0xe6c38489a7085e 0x131c08188b9026e 0xdb415a893d11de 0x40e26a8405012a)) (q (w 0xe66477842d06c9 0x1a4c6568a1510ed 0xe6445c84e5056a 0xdb4081890b0082) (w 0x6fc0a84095812a 0xdb638787308207 0x100a1ccc3a5139d 0x2cd425285fd01d6))) (q (q (w 0x71c0e6885481d7 0xe9602584228737 0x1a6416c86470e15 0x112437942d9825e) (w 0x3cc43f442d8b4e 0x188457e442f90b6 0x10bc0dc85bf0a46 0x2b741b782f70d66)) (q (w 0x1afc26385fd184a 0x254272869b0d0a 0x6e6017832b005e 0xa9660182a5017d) (w 0x18a44c185351721 0x114a26ac6210bca 0x1afc56e8bcd0832 0xa74128862e8833)))) (q (q (q (w 0x17dc22f845b0ec2 0x22e461c865906ca 0x10644c183e50742 0xa944d6821509aa) (w 0x2f3449e819b0c42 0x131c15a85fd184a 0x23bc02086bf095e 0x6e60dc802f1216)) (q (w 0x9462db8625082d 0x22021d0cae710d1 0x2caa26ac85d01e6 0x1312292c2150bca) (w 0xb742af8669002a 0x66c0b78a050a7e 0x94420b88410c4e 0x1a6c35f86790b6e))) (q (q (w 0x2d7c0798870882f 0xe1c09b8525082e 0xeac1d0859304e2 0x1b2c272842f09aa) (w 0x1042d084af098e 0x1a6c58186bf14e6 0x254017831f0656 0x3fc48b402f8372)) (q (w 0x3fc44a4271911a 0xcfc1d143a1923e 0x1e643f28260882f 0x6e2130c7e70fc6) (w 0x17ca017c02f0afa 0x3e446182e50d36 0x25417287c5012a 0x10be291881a8373))))) (q (q (q (q (w 0x6e626384e50372 0x5b403a80bb1471 0x1be437a873b0e26 0x2b4c45e819f0076) (w 0x1fc43cc874916fa 0x321c16a87e70e62 0x1a641c3860d09d6 0x8bc25783230516)) (q (w 0x1040dd82e502ee 0x4a407380f70532 0xbc48981b9051a 0xa2a01dc09501f2) (w 0xbc42f85490646 0x2540dc828d0082 0x1d4202803a80eb 0xee26384e5085e))) (q (q (w 0x14643598657199d 0x3e417285730d96 0x1d633c803b012a 0x161c0d0801504a5) (w 0x1b2c4f881bc8177 0x230c40b8573098e 0xbc07c807505ca 0x6f203ac0950076)) (q (w 0x216c1f588170bfa 0x131c01d857300ea 0xcb404a82e5005e 0xee0178329005e) (w 0x3fc44c837d005d 0x6b203ac03b012a 0x1d4492832706fa 0xbe01d802f012a)))) (q (q (q (w 0xee48285e31341 0x1d642e85e310e1 0x614601841911c5 0xccc00088cd06ea) (w 0x131c01786af066a 0x210439183b6812b 0x6e634286ab0b6e 0x6e447184a50731)) (q (w 0xcd400088cd0bfa 0x25401786af0666 0x176432886da812b 0x61418a86050586) (w 0x1aac35f8c030c32 0x11641ee41b9919a 0x894564862d082a 0x5bc30e828f0bae))) (q (q (w 0xbdc61286570d86 0xd40dc83311082 0x131c2db8bdf0b76 0x1a0401788cd0d5e) (w 0x157c13341b98bfa 0x3f4377803b0b1e 0x104257891f0742 0xbc00088e30d02)) (q (w 0x24b20decc1d0d7e 0x3f437789050b1e 0x178c5288a5301fe 0x307461285e7037a) (w 0x233402084af0d7e 0x40dc88e30d02 0x25418e8301005e 0x66c3108628812b)))))))) (q (q (q (q (q (w 0x1afc20c8c25094a 0x25419881bd8bfa 0x1abc26381b911c6 0x2560178001119a) (w 0x6e601786ef0081 0x16dc5ef827d160d 0x94e2fe895c844b 0x88407e428b812a)) (q (w 0x10cc2f3897b0642 0x26842f086bf146a 0x1a0400084af0372 0xa2c04a88cd0bfa) (w 0x297c26540fd805e 0x16ec0fb83c105da 0x8862fe86811032 0x19642f981e71125))) (q (q (w 0xb3c2a1834f0442 0x6e449a8c1d146a 0x1a0433784af01fa 0xbc02088cd0bfa) (w 0xe0c190886e81fb 0x3fc26787dd0e72 0x28d42f385431126 0x12bc0dc88b3183a)) (q (w 0x23342fe86810cde 0x79e07e802f012a 0x6e449a85491165 0x3f602080fd03ce) (w 0x10407e86ef1239 0xefc40c4041805e 0x7dc0058011002a 0x237c2af856f0b1e)))) (q (q (q (w 0x1a0425786bf183a 0x1caa07ec0410bfa 0x3f407c8a350642 0x3f604a85fd0d02) (w 0x15bc0dcc58f04cd 0x14820f3cc1d0abe 0x133c3ee870d0fd2 0xd3c60e85430cde)) (q (w 0x8862fe8681146a 0xa6c04682e701d5 0x3fc17282711482 0x157c2b785730442) (w 0x3f40f385e1183a 0x25400084af09ca 0xbc02085a10516 0x1ddc30f816281d7))) (q (q (w 0x273c31482c1102e 0x247c2f08917094a 0x2334145804101d6 0x25401780010bfa) (w 0xdac524819a805f 0x206432f8c2506de 0x254466802f0406 0x10600a88aa805f)) (q (w 0x7c40fa86191651 0x5400583be812b 0xafc18c40eb8022 0x185409489da81fb) (w 0x79e509897a82c7 0x1ef2110c4ef02a1 0x9c62db8a770bfa 0xf6c307803109b5))))) (q (q (q (q (w 0x1afc4a189e28517 0xd44158428d8d06 0x157c2b78c16851f 0xb0e2db8a7e857f) (w 0xb9e2b185751061 0x1cd2150c2a102dd 0x15d400b43318896 0xdd62bc80178ac6)) (q (w 0x223a1bec60913c5 0xbba1ccc56b0ae6 0xe3c44342d185a2 0x8fe15d823e871f) (w 0x111400880150771 0x13aa1d0c3db07aa 0x72463443b7895a 0xfae2f38a5a87b7))) (q (q (w 0x10562bc80e11955 0xc3a1e5c3cb09c1 0x159c60b430f825e 0x1bd439481048833) (w 0x2c40634105875e 0xef41dc8a088163 0x440058015088a 0x16c443e889d093e)) (q (w 0x2f7a219c5110ad6 0x26fc36e444b8d02 0x1356341834f06b6 0x17f41e7892b1479) (w 0x12ec26c44ef8d06 0xdf2290c6830ac6 0xdf62ce836505ce 0x27a2292c21511ad)))) (q (q (q (w 0xe0c0b1873314aa 0x384277416381e2 0xf9431c898305de 0x295454f84e909d6) (w 0x4dc43387930f2e 0xe0e16786bf09aa 0x2eb41c183651171 0xe0e53889ad12a6)) (q (w 0x1a9c26ac89d07c1 0xb9a299cbad06ca 0x70c302827908ea 0x192c47786bf030a) (w 0x97c29982e78d06 0xe0c49e864b0bce 0xb8c2d0868309ca 0xf7c38a438391de))) (q (q (w 0x1e5c54f84e908eb 0x300c1bf84e3026e 0x2eb41b288b909c7 0x24f41ce82e68a67) (w 0xe0c60185330a93 0x54457087e88707 0x13a42e487ac8a67 0x29544e388d71042)) (w 0xedc52745738f0a 0x207c44380e1138e 0x1a4463d839316d6 0x3938ce2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,841892323336743878966412484628),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,9335047913926496059420),(16,262470492369558262365773406226),(17,74357461319992925010313350),(23,16979255381),(29,8486511172590022500448),(30,98967322140813),(32,65894058146376852752597022),(33,11363433064927097757716),(34,128450951049373550557331463),(41,1035941177416278159),(42,9076770979996205637767),(49,99135754523020228232028167),(57,14764965952),(58,8486258962214796730392),(69,262470492295739760873408970758),(74,1892515),(84,47522050948155554692703369871835144196),(87,8264965591174996852832),(88,62870046294216368882516103),(93,1013423179547705396),(95,1892518),(96,257511174986999933356833144849),(97,14610298723676822274079),(103,15839387823),(104,123707138146334),(105,102762974726246477106176019),(106,126033542186047456325828627),(110,117661972979867),(111,7748447747163028619411),(117,124809201172684),(126,609121814252470065181958070422),(129,10330469431197724491796),(130,25388475337673277540712452),(131,117111478493331),(132,6678405983748827086872),(141,7969952822025367494789),(144,10330559504839942021139),(146,16980345028),(152,69287733488148979809892869787776860166),(154,103367511400510442348732423),(157,1134975279509610535),(158,1040449724912705683),(166,9335070422577039343748),(167,134156258173124),(176,10330505479785952739345),(177,35666521704863501033644057),(183,102266259734690),(185,762659318920820336917485920260),(186,102265185853586),(189,123705527353372),(190,8302007725051375820960),(191,1139514621251829917),(192,851279847053607069),(194,105015642783906),(197,1261083213888143380),(205,1139514621721690274),(208,15101165703),(210,8117283551094752051340),(211,139104999809181),(214,9150287705672744869909),(220,1035951623984742502),(221,711652310518341665),(222,1139527267447644322),(225,76473782561661418252648610),(226,1139541559890772130),(232,130855843782801),(233,981897982156251301),(234,981897982156013608),(242,954875284611965093),(243,9187586551327100764232),(244,2040039),(245,995412079304810661),(246,16711950549),(254,13245226163519336554518),(255,1040433780048076967),(256,139103388934313),(258,139102181236912),(261,810742502202318980),(264,89464348038147043567673352),(270,8301845516840581128244),(271,37783433354946641343717405),(272,3210048738393241862164),(274,9003074084488598683816),(276,819750800968704134),(277,1035923583082487942),(278,69520282076803788751044742),(280,1335398),(283,139103322087600),(287,89464347867006408698503176),(296,16711999695),(297,16980435113),(298,14905446628856175190060),(299,15503999174),(300,1806001728584532012),(302,981897982156128310),(303,103915929854108),(304,849262534098836176721727119398),(305,11363487112520941248532),(306,1135026966690889852),(307,1035947774888738918),(309,139103389319341),(312,76473745668179318818635944),(313,981897982156111924),(314,134155586609316),(317,1121523314164293729),(323,1400676114800222230),(325,1017934476562047109),(326,139102986608813),(327,122105418783588687511167017),(328,6678505075586893078685),(329,309517048717031858147919454238),(330,14905446628856040955950),(331,9150598491985956544632),(332,8264952076524132671509),(333,1013420430365892761),(334,9335070436322008604836),(336,860289795288826018),(338,16980435119),(344,14905446628855839596585),(345,1117016417478353016),(346,1139547057448984696),(347,69521204585161854402232454),(351,9335065932723455115348),(353,127007888842916),(360,11363716799951167463444),(364,257522661221316976361771155481),(370,810733705034899477),(371,76473708635057591510483064),(373,1387141674136010772),(377,19275672069133640936976286897315938316),(378,136905640345652),(380,139104932438173),(385,123708548440233),(386,1013430876934242449),(387,1396149973036613654),(391,819741999438700567),(392,71335109832432208917897412),(393,62870636653085369849487502),(408,10367538587771379171336),(411,136354542321694),(412,83571273310232),(413,98964368785460),(414,123153691910240),(416,1135011022027194523),(418,3210102794234831904775),(420,9076897086833086128283),(421,136905708183705),(422,41543324348218522390642658449754120375),(425,100063947726902),(427,127006747828393),(431,657599221734547577),(434,136353133355128),(437,102266461036706),(438,10367601624420723245078),(440,75264635291042614890528951),(442,1139532216055480348),(446,1139547059462070392),(449,626472621249171298648152793141),(450,2150098845719631841347876782391300),(455,1013398431139610652),(456,1491011),(457,2821338306972293335089952354693664548518567958),(458,69287733488148979809861342941117825030),(460,1139534415614607388),(461,702645111263600673),(464,119861063303365),(466,7674750867053080797319),(467,3210116310531607797785),(469,6715317487940734992405),(471,548888),(473,113812943798447),(474,32039670540121858879045636),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(483,648571676950536217),(484,1459212463857246212),(485,73752592523266994969583764),(489,124258304303237),(493,10330505479785952755729),(494,954875284611965060),(496,76473634897635738060832926),(501,1139523417948831901),(503,1139532215585316928),(504,118211795869897),(511,963883583378350214),(512,1035941177416278150),(513,1035945575865442438),(518,123707272380446),(521,9003029038047702581397),(522,9335011883479874117653),(523,860291444891828382),(524,76472712506382259313680468),(527,4989987801776456564631918716641430),(533,13691510848),(534,7139648368660959846051815759069188),(535,76473745578097981160751256),(536,309514329408786528776199782420),(537,1139534415078359193),(538,15053020595190753755202),(540,923326993851793540),(542,93998336375069806460190758),(543,932334193106534532),(545,986377388634980484),(546,119860593524899),(549,139104060498084),(551,9003074081741094682792),(553,1008927826794610844),(561,10367534088020646502422),(570,1892423),(574,13758963876),(575,136354543009912),(583,262472305868950137102397882384),(588,3991994021428548795075370103158827757202644996),(595,1117016416136233080),(607,74357940935341591244529842),(610,981902380739747986),(614,1531274456545656852),(617,19275672131039408277628379748389519372),(618,76473634897633538970468510),(621,990910679573102740),(625,9335092880643402932255),(628,188022327394326),(631,1139529467276370068),(632,11474406286437630132246),(633,3210048751039504760857),(642,1540295951599198230),(651,1121515609998917656),(656,1139531116745236676),(658,15237474523478155927574),(659,136347831435361),(662,74357461319977530706722978),(663,851279296895164548),(665,299599625423736802445373915156),(668,134155586871460),(670,26297162171439285639913479),(671,139104932700348),(676,9335169511115428134966),(683,15385471830377737371668),(685,614086265990512376832523165749),(697,93393984141214535523934230),(703,1135030266232471708),(705,126458200121478),(722,89464348038147043164749831),(726,860291444757594268),(727,11363577191111229612061),(730,139104932954300),(732,139102516584605),(735,15839297700),(738,130857387319462),(745,13893181616),(746,131404995559591),(751,130855843733671),(755,1139514621855809693),(756,200118431744044),(757,287228385464632839180407455764),(758,3800421137435417001991),(759,1013430876934611104),(760,2535588428238272083683674381533204),(761,1139545956527890589),(762,2150190453584401461496005454520324),(763,15237479035876024066086),(775,124259109470341),(778,10330568530181138620436),(779,11363577185613537116185),(794,10367606130769331109908),(800,557118960069682790144852533272),(809,950367285595668612),(810,2352987321288095171584585923502100),(821,15384967400829514850329),(838,108202919607636519910301769),(841,136353804632183),(858,11437373174605322559519),(860,126456051982423),(861,26297272838398426908868639),(862,35666447917888307183476761),(866,11437373172956055117849),(870,9187487472685860585624),(871,4543710399174416032651941222195225),(872,1013430875927584921),(879,139104060407996),(880,1135044006637436952),(881,11363577188362718978073),(888,41875732605677372820332281885561888793),(889,2804229396311381688324),(892,1787965337157812228),(893,136905037201604),(894,855784546461073558),(895,1823994134176776196),(896,105015642783808),(897,1842008532686258180),(898,2150158270771006118234128973406212),(899,10367592619970448998420),(900,3800421132487614603286),(901,26297162157928486757777430),(902,3547445),(904,1769972931565568044),(906,1892550),(907,9076820505846399418518),(908,12618036865012607426579),(910,732948758678933967724783665156),(912,3318031),(914,16710942784),(915,71334740861516989099909265),(919,3514653),(923,3514649),(924,3547417),(927,3416349),(928,2793757),(929,139104663568468),(930,3547421),(931,3514655),(932,3547423),(933,9335151500564068843677),(935,9076838540037124972679),(936,3252517),(938,138551753670758),(939,16980344996),(940,9150598436451156222007),(941,138553565610014),(942,1139547609151111356),(943,1139524516520935581),(946,3481897),(948,3547433),(949,126941269622481847775969294),(950,74357461319977529968476322),(951,1783483730447679532),(952,14352044320389790793794),(953,1819512527466643500),(954,14942340130748496445506),(956,123709353959560),(957,1040455222470844551),(959,129757204816036),(960,93091568025196665124528169),(961,119688268305299409180672066),(963,10367601642015057035286),(964,9187455929888497270838),(968,7379409246058533036055),(972,3547447),(973,16980148388),(974,75263897389754469116870825),(976,1396163716931960851),(979,136905573982409),(982,1693419987324559413),(983,3547457),(986,3252549),(987,33249297426094277419122710),(989,87421375741976),(990,75264340152146283321524392),(992,12581147876616525348872),(993,3481929),(996,2990417),(997,14610298737421724516418),(998,80273342496875),(1000,299617156656046268773577433113),(1001,900800198816596040),(1005,26297272838392927807021076),(1007,12986944727637813362705),(1010,3481959),(1012,11363739317949035880468),(1013,954843394345042004),(1014,1121530463137636505),(1015,80273342496832),(1018,15385107004170954899476),(1019,1134987379439861884),(1021,963850593599782998),(1022,819735405523927094),(1023,1035908187637710950),(1024,684627416702812184),(1025,3383655),(1027,3449191),(1028,207263780880406),(1029,11437445230550093045801),(1034,1008886589873487968),(1036,16980394148),(1037,16980582616),(1038,26296534901074886576562205),(1041,1121527164602957921),(1042,139104931545140),(1044,1860043276791988297),(1045,419247152002633912475140212974032112369668),(1046,419247152002633912475140212974033521770502),(1047,1013430876733325513),(1048,1117012568181407864),(1049,3416445),(1050,123708548259973),(1051,1873515038850056200),(1052,16980492496),(1053,139104731390142),(1060,129756265054383),(1061,900803498021822473),(1074,8301958157414907936913),(1075,11437373174605322534943),(1082,99135754491495030840434713),(1090,8296352310013454361379438493581316),(1092,13960339632),(1093,1040455772025577638),(1102,16980336853),(1108,130857723093168),(1109,711649014467035166),(1120,12617964804669589348377),(1122,15384967400829514850324),(1124,1139547609687818408),(1126,2072739),(1127,10330613552982870097937),(1128,13690732574),(1129,123706332741662),(1130,313093843111887701839381304822678456360983),(1131,1860034478551121942),(1133,123314344747336099095494722),(1138,257513592838639162615652360212),(1139,17613609726801645310645872814238875652),(1142,3210116305033915342873),(1144,129756332138641),(1150,37782732284096247601995805),(1162,15973753037),(1174,76472860120867245636517928),(1181,15089828501747556081668),(1192,990910679572783237),(1196,8486403092793753395252),(1199,16980394180),(1202,31133049971381735164026905),(1203,7932955736241568268438),(1204,7379517371482253041727),(1205,1071986467646464175),(1206,287228385538451353318900097044),(1208,1116972980930379896),(1210,15973843151),(1223,9150296695277598482455),(1229,119989097627488584571437060),(1234,102770058298488782395449373),(1237,130881604994736979389620253),(1241,119989023840511190087385094),(1243,10330568516986596392967),(1245,1540287703248683081),(1246,1540287703248683087),(1248,1540295949585915926),(1249,3210048738393241862152),(1250,11363577188362450542617),(1251,3383639),(1252,2810185),(1253,3383607),(1254,18740379517029239962648584),(1256,7969952819276588228756),(1257,1265544484197007380),(1258,16980386005),(1259,139102180974737),(1260,2810137),(1262,9334863215757460242473),(1263,188022327238678),(1264,139104932954332),(1266,12544308438262644121620),(1268,11363568183911840456729),(1269,1540278906014392345),(1270,84120693112872),(1271,8707854093673298853940),(1272,130304208502836),(1273,130306355986516),(1274,112160386826264),(1275,1139546511787262172),(1277,35666521794923948306251796),(1278,977365239832674376),(1279,977347095474798616),(1281,977347096280104984),(1282,139104597278908),(1283,8302025742199402438809),(1286,120954601242688),(1287,8264843959344669401113),(1288,12654988898856275050516),(1289,136905708282069),(1293,3416405),(1295,972894630990889096),(1297,977365237416656960),(1298,84116934934568),(1300,2353014557480190524965911041089556),(1301,65974992961560),(1302,99510097608728),(1303,1139528917520589001),(1305,84120693014568),(1306,139104597409980),(1307,15503646889),(1308,12986944727088527310875),(1310,972894631594893460),(1314,16980345020),(1315,262470492037476332793191841836),(1317,9076901584935490994326),(1322,3416373),(1324,139103322087612),(1325,139101979771037),(1326,7674624745369370738828),(1329,287227781813447336650000859156),(1330,977365239832690760),(1332,3514709),(1333,25692699239112873404039188),(1336,136354877857879),(1340,1121512861085368344),(1341,136892821962776),(1342,116556621946964),(1343,124259109773476),(1345,11363716812595618291732),(1346,1121531563521777865),(1348,851279847052804124),(1352,130857387352239),(1354,11363716799950899028004),(1355,12618104419006816870422),(1356,11437512784544503603238),(1359,3514711),(1361,287229897544375165541547163668),(1363,762644817013601832336900923442),(1364,12544222866021097578525),(1365,139104597016740),(1366,83571273113624),(1368,134155586871492),(1369,16712122584),(1370,100063947530294),(1371,1121531563521679513),(1372,1540278907021344823),(1373,85768416796697),(1375,15973613741),(1376,16711868629),(1377,170979897163798),(1378,2072637),(1379,12618104435500632293398),(1381,3579060201952221798408),(1384,810733700538114069),(1385,11437373174605322436639),(1387,99135754459968184181399577),(1388,7969952822025031950489),(1389,10330415389651463372805),(1392,2531609),(1393,139104731644094),(1397,12138480064792407605268),(1398,756683907134595081),(1402,2810165),(1403,972894631460675720),(1404,257506036793998641153001570312),(1408,1139540462392541341),(1409,136905708282057),(1412,118207701319704),(1413,963857191877664901),(1417,1013428676904648840),(1418,12618036865013211799574),(1419,287233222348656069942127542292),(1420,130856984846512),(1424,1108012517093875847),(1425,27808430103891370167156756),(1426,135255903985854),(1427,15503769766),(1430,886400735498763035596462563366),(1431,129757473218736),(1432,1139544861311533220),(1433,74357940935336641697374386),(1434,1013428676904665224),(1435,134155586871497),(1436,12544348966810663952413),(1437,27808430103891370167140360),(1439,3579051193653321211912),(1441,10921224683490514436137),(1442,9261373529272213880982),(1443,10330320812410021150725),(1446,1117010918913966200),(1447,9335169512215812751480),(1450,119860593524800),(1451,1008927826928844958),(1452,10330505466592283009046),(1456,93696104699460627078701094),(1457,10330307299411780313096),(1458,129757875929264),(1459,14428930078),(1462,299617157098853675141968347144),(1463,138552894521374),(1464,15503851696),(1467,1022438075987951764),(1468,99135754491495030974652441),(1469,108312969494662),(1470,10330568530181138620424),(1472,16912425057),(1474,981902380337037398),(1475,886400735277397600362400391175),(1476,71949455215093599784251209269962375176),(1477,9335169515514481582200),(1478,89464348038150891455676424),(1479,15089819494550180372486),(1480,1117012568382709880),(1481,544759510679549850211432243333),(1486,19647073881740212246355976),(1489,9297978721614351212598),(1490,74357461319984127709347974),(1491,972891882211819653),(1492,73752444949314404689027219),(1493,16711999585),(1494,16980287693),(1495,137455463686303),(1496,16712106200),(1497,7895918079571503816727),(1498,12544348966810663755801),(1499,824256599485046934),(1500,93696104744499372198453273),(1501,7424248315671788772765056908181550),(1502,130855843766437),(1503,11437445232199360462895),(1504,93696104915636158038458375),(1505,108203214755541699263078479),(1506,178283314408939000453610389508),(1507,11437274089914821238809),(1508,9187451443338951557268),(1510,16980590812),(1511,13960323248),(1512,63778253305456582278062212),(1515,16577495204),(1516,9003002020299101733012),(1517,134155586674861),(1519,134156258173092),(1520,136905037242564),(1521,1134999471584190504),(1523,136905171460193),(1525,103669742931986839857840166),(1527,1035925232349929606),(1528,3210116305032505958425),(1529,1008926177124515936),(1530,9224480056519031406770),(1531,1126036811544150194),(1533,16711868617),(1536,10330613566177009647636),(1537,16980435134),(1538,12544222866020157857817),(1540,7563957791726800871560),(1542,12581201908815595192340),(1543,1544801200561356904),(1544,5608368697541545656344),(1545,1108012517094449353),(1546,127008761307337),(1547,981901280825409620),(1550,2072796),(1551,2072669),(1554,16980590780),(1555,93091568137790504300855325),(1556,188024407908419),(1557,72241804197143180798927044),(1560,9335047910074916995096),(1561,9335065929974743187604),(1563,1860034480564650039),(1564,139104731127967),(1565,122105418783589787157012521),(1566,9002984002601856114836),(1569,972890232944361608),(1570,108203214782563847118413862),(1571,2040024),(1573,8302007727800557535380),(1574,102763306875732796166021140),(1575,16711868569),(1576,16980246704),(1577,139104932790487),(1580,135255434215622),(1581,136905574064343),(1582,73752813879688980986101892),(1583,16711999704),(1585,981897982155882520),(1586,1099008066618630325),(1588,10330505461644010897425),(1589,1932100870829916233),(1591,11363757332347545362452),(1592,972891332455989384),(1594,954848886466486293),(1595,51177630760659505729110241412768743430),(1597,1693419988264484917),(1598,9003002018649833898131),(1599,134155922342052),(1600,15839584464),(1601,2072764),(1603,1860034479021023257),(1606,138551150149807),(1607,1932109117167149078),(1608,1400684361137430550),(1614,31133418915280303409061913),(1615,35666521794923948708929556),(1616,16711999714),(1618,959382182840967316),(1623,139104597156028),(1624,16711852233),(1625,11363577191111095369757),(1631,93695551328666361425813529),(1632,10330559516384411435016),(1635,137454927274174),(1637,1013431426018943040),(1653,1013423179547475992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612836 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13bc1a780e10a65 0xe4c2f08945184a 0x287a1c9c137036a 0xf7c1f28945011a) (w 0x1ac440f89c709d2 0x1fa21dbc1370d22 0x3094277834f01c2 0x23e2299c5e1128a)) (q (w 0x1ac41db881f0a4a 0x15cc1c988630a66 0xe4e3388691026e 0x23421dbcbad0855) (w 0x2eb435f894d0726 0x1b5c454859e8727 0x22a2299cc1d0ac6 0x70c38086d704f2))) (q (q (w 0x1afc5aa83e10c3e 0x28322b9c6a71196 0x28d22bec6cb0ac6 0x1c041ce86050ae6) (w 0xbc272857d07c2 0x1a9c5d685a10d06 0xe4e1db83931252 0x229a1dbc47707fd)) (q (w 0xe4c5d6842b09c6 0x138e2b1857287c3 0xe74302828d146a 0x10ac1f089290e02) (w 0xe0c37783931806 0x168434184e5175a 0x271c28282ee851b 0x544399873114aa)))) (q (q (q (w 0xb3c09781c101e2 0x277c31c82ee8707 0x1cc452a89c709d6 0x8921c9c1510e66) (w 0x3c41c942258bfa 0x4dc29243e18252 0x14141f288fe8a0b 0x14964e3813709d2)) (q (w 0x15f609b88090f59 0x179c12f84e300e5 0x139436585251252 0x232c17185a10d06) (w 0x2532271c8a7175a 0x1a0c28a84e3044a 0x23e44ee86b1103e 0x138e338869105c6))) (q (q (w 0x54444384ad0829 0x4a40da83e109d6 0x271c27188630a52 0x1ac4413881f0e72) (w 0x168427288f913ba 0x229c338869105c6 0x22742b94415869e 0x15f449485e704be)) (q (w 0x13944a683e50bc2 0x2eb446582e30d06 0x2f62129c253114e 0xecc3188b55083a) (w 0x15e43a582c10c42 0xf841c9888701c2 0x25144318129036a 0xd3c20a82531446))))) (q (q (q (q (w 0x1a442d08683005e 0x30944538bad1196 0x1bbc5d6842b0d7e 0x2b0c4334253851a) (w 0x13521d9c2cf026e 0x1a9c2f3825f05ce 0x26b41f283b3127a 0x254c47782e309ca)) (q (w 0xa941d142e79172 0xcfc2a48c030602 0x15e460e43a39806 0x27fc0b1889907c3) (w 0xbc1d18a7105ce 0x168461288b912a6 0x94c5d683650d7e 0x17f40674163851a))) (q (q (w 0x1cc5d6856316aa 0x232c488819b0d96 0x1bbc0b186bf184a 0x2b439082b080e7) (w 0x13a40b3846f007e 0x2a7c15d819f0346 0x1ea43cb83ad0e8e 0x4dc10a850515a6)) (q (w 0xa944d6403f870e 0xd3c0cd8289007e 0x22640d888ef1362 0x24f44a9890b0b72) (w 0x1afc61288b9056a 0x1394299403f924a 0x66c310836f06d6 0x260a056c8ef124a)))) (q (q (q (w 0xfa067c85100da 0x58c64185a1015a 0x1cc1be403f80e6 0x12ec334403f807e) (w 0x1ce0f981f5088a 0xd2a056c5630b3d 0x2b40e141638d36 0xcbc2f3825f09aa)) (q (w 0x1cc0b185a109ca 0x1a0c35f869b175a 0x97c20b84d480e7 0x1394039832307c2) (w 0x1b72039c69b0b42 0x1a0c2728073015a 0x18ba039c6bf0b42 0xdea056c60504f2))) (q (q (w 0x20ec19f80ad07c2 0x1cc30f84730d36 0x1ce01f86bf184a 0x215a0cfc4730159) (w 0x18d20d1c137025e 0x70e1c981510c7e 0x441dc83bf0299 0x167422280150016)) (q (w 0x94e60e8563175a 0xd2c12e838318c5 0x10ac1ad82530646 0x99c34a8579002e) (w 0x441df869b1942 0x158c2ce80150016 0x16741398bad183a 0xfc5d68c1d0ac6)))))) (q (q (q (q (q (w 0x3c40e1401780e6 0x94e198815680e7 0x3c4133c9d302ad 0x1c1c600428986b6) (w 0xa36167835b01e2 0x2f3409286c10741 0xc34322843c824b 0x135c2df42b58e16)) (q (w 0x17f46128bb105ee 0xb9e35f8683183a 0xb6616c86490569 0x5e01f82e7002d) (w 0xfe30f819f0389 0x18bc45982af1039 0x24d430f84730b3a 0x158c4498bf3007e))) (q (q (w 0x17f460e8c250af2 0x23844a586bf175a 0x30ca0cfc017123a 0xcd4288843302b2) (w 0x7160388b7c82b3 0x19840ac42e79306 0x5660cf856b179a 0x213a0cfc84902dd)) (q (w 0xaec3178331892e 0x272c3d483ad055e 0x22cc0d7838715a6 0x268449a82150b3a) (w 0x2fcc31082a5007e 0x28d42b1834f0336 0x17f44a58bad183a 0x1a0c47089051126)))) (q (q (q (w 0x27540ac85b9002e 0x158c2ba8bf282b3 0xdac0cf42a5824a 0x17f432f86c30402) (w 0xa9430f8974833f 0x70a00bc0170bfa 0x67c09242a58252 0x15ac092c8cd179a)) (q (w 0xb620acc159002e 0xb6610a83e5025e 0xd96643873116f9 0x2914464865f18c9) (w 0x284a1b5c5fd179a 0xdbe2b58bcd0cae 0x5a1bec4450779 0x206a00bc15906de))) (q (q (w 0x1a6416c41598f3a 0xdbe377894685b3 0xb621c9c02f002e 0x7e41c242d98bca) (w 0x8f411c83ad00d2 0x169c2418633055e 0x17dc3d487610fe2 0x223c0e382150bca)) (q (w 0x4e409988af0be6 0x8944c58709026e 0x148c0a5832b14f2 0x24c44a3869b1762) (w 0x1d741b88543069e 0x256c27285fd06d6 0x25dc34088d9131a 0x262448083931322))))) (q (q (q (q (w 0x2642034c02f002e 0x2624034836f02b2 0x1a600b802f09ca 0x4e660e858f057d) (w 0x1a600b802f00d2 0x4e601780170271 0x7420acc12f1011 0x235460b41d18c42)) (q (w 0x139429a8b570386 0x97c078834f1232 0x179c01f8667111e 0x246419782710f7a) (w 0x30740de85fd184a 0x206c4fe89ff039a 0x1bbc3a189910d7e 0x1a420288d9128e))) (q (q (w 0x1a600b802f1312 0x1062112c6990705 0x894447875f034e 0x246460e8c25069e) (w 0x1afc194886b1262 0x1bbc4c8832d0646 0x23644c48069128e 0x61200bc02f002e)) (q (w 0x4e400b4069957e 0x4e6037823e802f 0xe8400a83bf0539 0x15d42b180110016) (w 0xf3c28a84d8844b 0x9c6032893a847f 0x2b6a14ec065168d 0x4cc4cd42bf80ca)))) (q (q (q (w 0x102c00f83c886df 0xf940ac43718822 0xe0e1e7842282b3 0x10821c2c3e515ad) (w 0x2f02026c429009a 0x9543b786ff06de 0x126c00543818702 0x7f42e743938922)) (q (w 0x1714151824c83fb 0xee40ff816f1642 0x7fe32e82df05ba 0x4b402f83ed1385) (w 0xb7e377894e85bb 0xb7c1d1c58d1345 0x105633e8a8487c3 0x4400580150f99))) (q (q (w 0xbe40c2883b0b2a 0x286c4d28897034e 0x1c40ab873314aa 0x3e40e686ad11d2) (w 0xbe637689b50d7e 0x25fc20bc5071035 0xbe637689b505f2 0x253c17c8ac11319)) (q (w 0xc8c18f89091242 0xbe416f89b085f3 0xe8c43989391332 0xf844d842df9332) (w 0x266416f8939064a 0xbe65d383b885bf 0x5421d1ca83099d 0x83c47343e181f2))))))) (q (q (q (q (q (q (w 0x1e0c2a581048833 0x4161d786f90f96 0x139a21ec13f0631 0x8a2237cbc30c8a) (w 0x8a62ec85d700b2 0x19cc07f8c0d1671 0x7ec1e28a6289ab 0x1924169813089c7)) (q (w 0x7240d9883e8263 0x141602c831889d3 0x149648c802f1235 0x23fa299c5931161) (w 0x9ca2a4caed1096 0x19344fb4573893e 0x167e32b8b448afb 0x167c2be8a4b0db1))) (q (q (w 0xede1db87148b3f 0x6e0aa801b02a1 0x16a638a8059017d 0x1e022dcc56909b1) (w 0x7c1da45c586ce 0x55c26684cf0072 0x35c0a443b582a2 0x271c4f48b148b93)) (q (w 0x40c399873114aa 0x12bc551410381e2 0x165413945d18ab2 0xbe22f9c5990bbb) (w 0x4f4284842100aa 0x246a02ac3f70d52 0x19ec62d413d802e 0x17ee33d8ab685f3)))) (q (q (q (w 0x242fd834b07b9 0x7bc2e085bd08c2 0x23bc34d81f50cf6 0x17ee28f8c468697) (w 0x112a1a5c34b10b5 0x3c011444b8bfa 0x23ca011c1f503e2 0x1fbc46e80170dd6)) (q (w 0x1836009800f0012 0x18342c686ef11c1 0x4c00780090fde 0x18761f1840a8c1b) (w 0x1a0459846259786 0xd2a313c1f503de 0x3b44d9434b8c1a 0x18d62f186b08c5f))) (q (q (w 0x18de0fa81ef14fd 0x7d60fa81ef0a71 0x136a29ccaf51181 0x3dc37f464b8ada) (w 0x1c4660465d81ce 0x13ee27d84d88d07 0xf82354c68b09b1 0x15b426c46c3836a)) (q (w 0x144432546d58cfa 0xbc33989b88c97 0x1b6e00b89b88daf 0x305a36ec11109bd) (w 0x15c42b685610b1e 0x1e603c80b08deb 0x2c625785391389 0x135229cc0f90549))))) (q (q (q (q (w 0x6fc14444d586d2 0x28f41e786528513 0x8541f282b48def 0xdb40aa42b58d32) (w 0x2e32380c0610436 0x1594005470980e2 0x1a2c5d4470f8aee 0x17be2b485ee8e27)) (q (w 0x642389c4bd0e25 0xf221a0c1890682 0x19dc00143c98892 0x1c6e33d8c7e8007) (w 0x1b7238fc69b1605 0x159426e43d187a2 0x192e087864a89bb 0x87e3218649043d))) (q (q (w 0x1b763fc89ab0fe5 0x1c422ac4550de5 0x61c26680d300be 0x29a40a8829d02ae) (w 0x17e07987370e5e 0x34e01880d90775 0x36621b84410b01 0x14d4239845b04e5)) (q (w 0x11ce1ea8c4a853b 0x2da390c51d188d 0x78418242ad855a 0x249c560813c8e47) (w 0x61441d85dc827b 0x1a6c46186090c16 0x29ec56888e48bbb 0x245c15781f70bca)))) (q (q (q (w 0x6c420b86330b7e 0x15ec5f08883123e 0xa74451827308be 0x1a6c41d859b0b2a) (w 0xc8c47a858d123a 0x2cfa0d8c90f0bba 0x16fc53d83c100e2 0xc8c47a8919122e)) (q (w 0x17762928417121e 0x142e359850b065d 0x8b2304c69b045e 0x2cfc1ee805b000a) (w 0x217c2db83c108be 0x23d419682010b7e 0xbd42d682790c12 0xc040bb84171232))) (q (q (w 0x16d435789ef0bba 0x5de493813d0a4a 0x20ec2ca877f04e5 0x4f4292869b02ee) (w 0x5de49386af13de 0x69c2b3859904e5 0x1abc4f781771106 0x249c09e85250d7e)) (q (w 0x69e155816e82ef 0xc0428582470c65 0x1a6c17a85ad0362 0x17cc2bd829d1232) (w 0x14942da817704fa 0x1abc4f78927027a 0x163448e417793e2 0x249c09e852502ee)))))) (q (q (q (q (q (w 0x5de002822a827b 0x4720d8c4a30409 0x124c2b94201800a 0x18c414281a6840b) (w 0x208a0d3c33f0c66 0x1062116c69b164a 0x126c5e7429d85aa 0x10662ff814e85eb)) (q (w 0x120415645258742 0x19c03086f8855b 0x1c542d483fe80c3 0xfa41f1808a8903) (w 0x20e0418bd087d3 0xe0e03e83f50705 0x8022b9c6ed1239 0x72c6344201801a))) (q (q (w 0x10441e4840e8b6b 0xe842ff84668793 0x2a0c55445dd813a 0x286c3fc870d01fe) (w 0x1b8448645f38fe6 0x11ae235846e8c13 0xa8619f82790541 0x54a03cc49d00f1)) (q (w 0x3c4448433f8a92 0x264233446f90da 0x1144379409987ae 0x1d3a228c4d1099e) (w 0x37a1fcc6ab07f2 0xaac18c40df862e 0xaae35582231522 0xc5e00a8b3707fd)))) (q (q (q (w 0x1a242db888b08f2 0x127626184c1001a 0xf742a4cc130029 0xbdc2e085bd08c2) (w 0x1a242db86ab069a 0x130425e8661000e 0x12742ec40078986 0x16dc3558007062a)) (q (w 0x11e40a18316800f 0x3444585d90632 0x1c33483470d92 0x1a2435585b705b6) (w 0x16f423085488287 0x43417d84130b82 0xd24364814301be 0x16dc35580070cd2))) (q (q (w 0x5ba003c68905b6 0x1a242db822317b6 0x9d206fc0070026 0x35c155816f05f6) (w 0x1c009868905b6 0xa1417f40d78b6e 0x43634482070b7a 0x1c06f80d70eda)) (q (w 0xb6c2db86ab0026 0x5bc2628b32800f 0x104c300844105fe 0x8241e985bd07fe) (w 0x265206bc689000a 0x35c1dd40df8dda 0x175c54881f1044e 0xb6c2db86ab0bb2))))) (q (q (q (q (w 0xee206bc619000e 0x1704019841307f2 0xb6c2db8207021a 0x8a019c0070d12) (w 0x1a245ed40238c6e 0x170430783b8821b 0x89c1dd82090287 0x1a242db85d90bae)) (q (w 0x1aac06b8023000e 0xeec62c40238c32 0x16dc00381430412 0x171c11886890d56) (w 0x1aac1fe874e81af 0x16dc3558c588287 0x2c25f852c8447 0xeec10485c107b2))) (q (q (w 0x1a2416d86ab0066 0x16dc0a180d7000e 0x1e011822307f6 0x240f781f518b9) (w 0x35c11183f7000e 0x1a242db80230286 0x8e1d085ba800f 0x8a019c4af09a9)) (q (w 0xbc4ce40238d0e 0x159410040d79322 0x50e25d84df09b2 0x8261dd83b90849) (w 0x112a111c0f116c5 0x7ae2fe814f03d6 0x20c2113c68717e9 0xc1a13ac55d0ad2)))) (q (q (q (w 0xa16257812f09e2 0x34a155c66f0dad 0x1a1c11f40d383de 0xbee356843c847f) (w 0x2ac218ac50f0da9 0x23343af43178cf6 0x67e466819e868f 0x18d21a6c67b06d5)) (q (w 0x19d42e2436b8d1e 0xe162f2838487b3 0x9820d3c2a1034d 0x7c402a42618d2e) (w 0x7c634a846a80ab 0x3021fcc5e50e11 0x16a41db40c18576 0xad62f282b4876f))) (q (q (w 0x7fa19fc14b067d 0x40427141f383e6 0xfee07985d083ff 0xe021fec12b0e01) (w 0x17844d743818d2a 0x3e44934413930a 0x9f40c8443d90f2 0x602220c03d0682)) (q (w 0x2a22225c89b0606 0x25422586eb0606 0xbc07080f305fe 0x16dc1e9810d03e6) (w 0x7ce344820306ae 0x112e49484751181 0x112c37586150eb5 0x1f743ea8739138e)))))))) (q (q (q (q (q (q (q (w 0xaac01781f309a2 0xf0400384af0d5e 0x161c13241f386ae 0x7cc51686eb182a) (w 0x16dc017820308fa 0x305467541f3845e 0xfcc2c380148557 0xa6c41a877b0412)) (q (w 0x11f4155851b011a 0x2fa104c34b0b6e 0x824120cb710482 0x12941204209894a) (w 0x97427982728483 0x30542c383df041a 0x16dc51b8715017e 0x90423e820903e6))) (q (q (w 0x8261e6841883e7 0x4400583bb0e29 0x16dc60a8241802a 0xa7c114425d812a) (w 0x193430c862d0bb2 0x129412e85ff0412 0x32020f9c1f30b6e 0x1aac60982410bfe)) (q (w 0x2542db84a503e6 0x7ce10f84d4812b 0x23e204ac5870129 0xbd210fc94d0bc6) (w 0x994114c47d048e 0x178c48685870b1e 0xbc0008095135e 0x1c3430b89108483)))) (q (q (q (w 0x12bc46087e70dd6 0x108c1ef83530672 0x80c0fb83cd0492 0x174c5aa425d88fa) (w 0x90437582f50b0e 0x1bac2c78b5484e7 0x1294120825d0b0e 0x163c0ea425d84e6)) (q (w 0xa7e37588f884e7 0x87a12ec25d0482 0x412e822f0dd6 0x253210fc241012a) (w 0x254120825d8dd6 0x9dc23e81d48557 0x2afc597861f058a 0x1bf219cc4a50c02))) (q (q (w 0x52421182e1048a 0x2c2c183b902de 0x164c0d08445002a 0xce425282290b1e) (w 0x6120a4c3030bc6 0x52414f42298c1a 0x25427283390452 0x178c10f82410b0e)) (q (w 0xc420a4c0010556 0x2d5210fc3cd0bfe 0x87c139829b08ee 0x427285e30dd6) (w 0x9042c38095094a 0x6e2114c1490a36 0x52428d8229043e 0x129427280950b0e))))) (q (q (q (q (w 0x52612e89ae812b 0x6e64c286eb1289 0x13941db81490bc2 0x5260008095005e) (w 0x286050860708cd 0x254c4a381491291 0x8a65b08238843f 0x31f203cc09d00f1)) (q (w 0x324465f42418216 0x9ce00b8996848b 0xa6e2578a111629 0x19ec4c9850f1761) (w 0xaac35e875a8557 0x24fc17c899f0d32 0xca41918955124e 0xd92155c90d0c12))) (q (q (w 0x1202181c38700e2 0xaac16c89af04a2 0x2ec2128c40509ca 0x19ec12888790a3a) (w 0x24fc581898504a3 0xbe44cf869b064a 0x94462d899e8623 0x94633d871f130a)) (q (w 0xce649f831f0279 0x2764341435384a2 0x1cc21abc4af162a 0x2bac1c243659052) (w 0x4a43ad43b7895e 0x267c15589af06ae 0x264c18888790a06 0x17fc22744198a1e)))) (q (q (q (w 0x8bc255858904ca 0x16dc33d82e30556 0x16444c283530832 0x7240d988531176) (w 0x2e4a225c31110f2 0xd240ec8bf70a82 0xc40c7844101ba 0x82c166889b069e)) (q (w 0xa04178828905d6 0x1c6c5f081f7007a 0x13444f283c10a86 0x55c3998a551436) (w 0x10642db89550896 0x24fc350822f0cf6 0xaac4c2807104a2 0xb8c281899f095e))) (q (q (w 0x19dc188887901f2 0x2acc287899306a6 0xf6128893f0d42 0x2c0a06ec17d1625) (w 0x94449f817d8d42 0x1574417403d807a 0x7c228418f8976 0xf40a489b883b3)) (q (w 0xaae5c089a884a3 0x26e2166c9b904a2 0x2eac4d443119702 0xc1a1a4c2cd04a2) (w 0x24fc10a812f050e 0xc5a1a9c2cd063e 0x14ec2ce8265079a 0xe1c37388bb0cbe)))))) (q (q (q (q (q (w 0x21e434d835306fe 0x255433d8bb10a3e 0xd4e166831f127e 0x11f417a82770521) (w 0x165c5f882651136 0xa1c5e3437f91e6 0xdfc45d4287825e 0xd4c30f8621050e)) (q (w 0x255449f81cd042a 0x21e412889a9063e 0xb3433d8bb10a3e 0x82c0bb86fc850f) (w 0x18a413b82a30cce 0x11f424d82f50f7a 0x16742cb82650bfe 0x47c09488bb073e))) (q (q (w 0x24fc4aa81cd13f6 0xa1c493843d12ca 0x19ec5d8851f10f2 0x26bc34a85e5130a) (w 0xb3412889a90692 0xffc5d24177921a 0x8ea151c3dd000a 0x1d9453487a103b2)) (q (w 0x1e143c5878d1396 0x85433b8a6b05e2 0x76625782cf0bda 0xad44c2851f1761) (w 0x2efc1c04349859a 0xe543c989551016 0x7e40fd84af0bda 0x259443c83490266)))) (q (q (q (w 0xb3433d89b512e6 0x9544aa4353859e 0x1bfc0fc89b51016 0x1e5a1bfc97303f6) (w 0x4cc1a9837f18d6 0x17b44b288790692 0xb3433d84af059e 0xf9455b89848693)) (q (w 0x17045eb85b30b9e 0x26f446d84cb0782 0x1e5c50d87e5153e 0x2e3c1bf87930f2a) (w 0x19ec1a4843d01da 0xb344b989b503ee 0x85433b869902ee 0x249c16785ed121a))) (q (q (w 0xd2625782511352 0x1bfc147c28f12a9 0xbb417882390202 0x1e4c3ca8a550eca) (w 0x19dc0bb8973136a 0xb3c2f6890d042a 0xd4e1a484af124e 0x26d44aa835904a9)) (q (w 0x8e461d895486b3 0xd6454a878b0eca 0x25cc4da81010dfe 0x17dc0ec43598cee) (w 0x202c1ac82f10f0a 0x85433b817706a6 0x249c16785ed121a 0x7621a9c349095e))))) (q (q (q (q (w 0xd4c09980ed056a 0xb3c0bb890d0692 0xf7c59341d9924e 0x1e84276820d0693) (w 0xbc43c289cb138e 0x1a64257813301da 0x1fb21a9c2cf0cee 0x842ed89850ca2)) (q (w 0x4bc43c8ab907be 0x29a426785451382 0xbc43c2878d138e 0x26a425789b514d6) (w 0xb3c33b869904a2 0x26bc1a982cd0d3a 0x271c1a48ab88043 0xbb414a89548693))) (q (q (w 0x19dc4da83490f0a 0x40437f820d059e 0x834109820f0042 0x249c4d7835312e6) (w 0xbb414782388427 0x1e4c3ca8a550eca 0x4041ac86ff0612 0xb3c33b8973136a)) (q (w 0x261428f84248473 0x2ae411d805b0812 0x1e2c13d89c70eca 0xbc401083c10f0a) (w 0xd4c109823914d6 0xb3433b869902ee 0x21e416784af068a 0x249c0ec89af11da)))) (q (q (q (w 0x8612889a9121a 0x186c23087ed0545 0x2f9c2db8bdf0e36 0x21e401081f70cf6) (w 0x7644d7869d11da 0x26a426384e5124e 0xc0448682cd04a2 0xb340f489ae8043)) (q (w 0x2614143802082ef 0x5de0bb890d05b2 0xb340bb832b10f1 0xb3419c80218042) (w 0x1a541ef875482ef 0x8b20ecc9fb0442 0x2afc20f42138c32 0x198c36382650936))) (q (q (w 0x167447986e70b2e 0xe94115422d873e 0x1bec38b82398baa 0x99424d85ff079a) (w 0x84c11686210b2e 0x22ec350839f0b3a 0x7340ec811f0252 0x9444d48879087a)) (q (w 0x5dc1718021127e 0x24fc19282cd12aa 0x24fa0bbc2cd0042 0x1b341668021064a) (w 0xb3412884c709ca 0x155c399402182ee 0x76607c8c9e82ef 0x84e16686e10041))))))) (q (q (q (q (q (q (w 0xb3412886f11351 0x84e4aa82130042 0x84c16683290279 0x1a8c11340218042) (w 0x12ec2ae8a068427 0x14440898472844f 0x8b42c78264845b 0xc42113c9a9044e)) (q (w 0x22a113c2270656 0x133426784b10966 0x267c2c682aa845b 0x89e11389930042) (w 0x89e113832b1371 0x9460a8827102ad 0x331a138c1b301a1 0x161c32f820500d2))) (q (q (w 0x1a64618ca10c32 0x7a44ac821d0509 0x24644878699080a 0x1a6c376891d1426) (w 0x2cd2102c911027a 0xa144e683df00b6 0x245c28c8271043a 0x4bc5098919040a)) (q (w 0x1bb448e890f0d32 0x81609e89110d36 0x272c4e38a970615 0xf5c26d427b8d32) (w 0x171c5818958850b 0x2c9c2d585de850f 0xa1c48f8c5f0c32 0x2ea143c69b07be)))) (q (q (q (w 0x12ac3188bcf0c3e 0x24441ed88450592 0x23043f38739025e 0x7b448c84af050e) (w 0x2ee487872110be 0x1dcc1b082b90759 0x39c5e2830b05aa 0x55400d821d0cba)) (q (w 0x86405d82710fb6 0x1ce40f4891f0436 0x1f9c10287af0f32 0x4bc34c82871182) (w 0x4f44898921121e 0x8bc390885f1222 0xc8c0f68919095e 0x4a43c38b7c8037))) (q (q (w 0x1a5425780d10177 0x24442028959123e 0x6c47a885f00e2 0x1a8450989190e42) (w 0x6c390832f00d2 0x6c0be832e80d3 0x6e03489170e42 0x6e00d82f91235)) (q (w 0x15ca034c65d0ee5 0x6e488813d0036 0x1994329802914fd 0x4f630088f081a3) (w 0x249437586ef0675 0x1ed41b8401b8036 0x87604e80c8840b 0x245200dc01b1221))))) (q (q (q (q (w 0x11ec02942719856 0x1e643b4822880a7 0x163c5c2420f841e 0x2f342af856f0453) (w 0x267c4ca82878d7e 0xa3e4a486eb0dde 0x264a114c5870451 0x5c4bc42958aa2)) (q (w 0xaae2cc8b4c8547 0xae6343852516a9 0xa12003c0070035 0xb5c14e42858ad2) (w 0x267c0108992853b 0x7660da81d8859b 0x12bc097869909d5 0x3e462687d5138e))) (q (q (w 0xbe44bc42d78cee 0x1ccc32487f48623 0xce607c83e10862 0x265a19dc3f50841) (w 0x23721a2c6910d1e 0x223a04ac8d9012a 0x11121a4c8910292 0x17a21a9c5850b16)) (q (w 0xd66226848d0f92 0x223a1b8c22710f1 0x26521bfc54f0aa6 0xd443714381802e) (w 0x19d407c8c4c86a3 0xf601e89a8872b 0x3721d2c32510c5 0x6040c840dd894a)))) (q (q (q (w 0x159c2bd8c168303 0xa8e151898487af 0x31321fac3290035 0xffe01780210ce6) (w 0x1362195c32b0035 0x102633e84b909fe 0x19cc4438abb07f5 0xbba1fdc02f0042)) (q (w 0x1e34362830d0526 0xb3c09786990f2e 0xa7418342938cea 0xa7618083910616) (w 0x137220cc4970c61 0x15e4448441f8976 0x11060978bb28863 0x25221bec00b06f9))) (q (q (w 0x2732222c94b0a06 0x441be444b8366 0x144c27f82a286fb 0xb3428389848547) (w 0x144c27f8978889b 0x25dc2838986889f 0x144c4c2444f889e 0x1674458444d889a)) (q (w 0x1186376899e88a3 0x11ae0a88ae118dd 0x1a6c5098b0312ed 0x11de581894488eb) (w 0xca400d8475074e 0x1c7c18843298d36 0x2c0c49743118652 0xc46191869b0622)))))) (q (q (q (q (q (w 0x1abc1888a031565 0x132a188c69b0b42 0x27b2194c4af0a9e 0x1abc2c988a10d76) (w 0xb3c0f4890707ca 0x11d419288f688eb 0x234a23ac6af1466 0x156458b847b8252)) (q (w 0x1684017803d0ce6 0x123607c81e9120e 0x1ce419f81df0609 0x13b458b87e70a86) (w 0x1a54246888108f6 0xbc01e8673095e 0x241c1f284050b42 0x23e2182c0f903d2))) (q (q (w 0x5442c988a10366 0x11ec27687e70e72 0x241c1f284af0d2a 0xc7c00d433f83d2) (w 0x217419f80f9063f 0x7562ca81d4867f 0x5ce37f875302e5 0x3292062c2ad0189)) (q (w 0xf2c294410f821e 0x86c03442ad987a 0x52448040698432 0xf2e28c850d1216) (w 0x6a23dcb0311fd 0x6cc4fd448d8232 0x240c45081290d2a 0x6c07c858d0b26)))) (q (q (q (w 0x2ec420a867f1202 0x1a6c47c81e9120e 0xc1400d449d90ba 0x2ec42c6867f1206) (w 0x241424e88ff10ba 0x243447c86ed1202 0x1a6c5098903002e 0x240423a847a860b)) (q (w 0x240c34d830503da 0x151c0b6819c860b 0x9bc06586d3014a 0x1cec1b083ad055e) (w 0xb5402d806100d2 0x2b4c30a81210c86 0x6cc35d83870176 0x1ebc09786730d2a))) (q (q (w 0x1f9c3a487390f32 0x1f8450d8bb51066 0x234c25783e51182 0x210c44084ab03be) (w 0x1ce450d83db176a 0x4bc46087e70fc2 0xf9447c890911f6 0x240425781e9120e)) (q (w 0xcfc47b40699206 0x23fc480885d00d2 0xc141e5850f0a3a 0xbe44818017121a) (w 0x30742b7892c80d3 0x243400b89030b32 0x1a6034890b053e 0x1a448286ef11f1))))) (q (q (q (q (w 0x18844b586e6814b 0x1b9c05685ac8177 0x116c0d340ad8d7e 0x180c4f0853f117e) (w 0x2fba0b6c0a51216 0x13dc2978967000a 0x6c428585bf0cce 0x19e40f483171036)) (q (w 0x278422f853f0d3e 0x169c24588430c06 0x66c00d86dd02da 0x116c44081c70176) (w 0x24044f085430af6 0x22fc5d686030a7e 0x105c47f86bf0d3e 0x242c034890511f2))) (q (q (w 0x29600b8903014a 0x5c481859903a9 0x241447c8be3014a 0x4640c0406980d2) (w 0x4663438524814b 0x44628881110509 0x6a0b6c1370569 0x44c00d418186e6)) (q (w 0x67617f801a8227 0x6a08ec2e30239 0x45400d41d58d12 0x9be33f801a822b) (w 0x6a142c6850035 0xc9c00d429f8d16 0xbfe18d801a85ab 0x6a182c31d0035)))) (q (q (q (w 0xb8c1bd42db85b6 0x80e101801a8637 0xcd2103c2070035 0xb8c197431d85c6) (w 0x82e171820a864f 0x6a17bc2f70035 0xddc00d42fd85fa 0xcd656c801a865f)) (q (w 0x6a0cdc19b0035 0xb8c464411b8236 0xd861718c8c867f 0x97a1b9c2e30ca5) (w 0xb8c14c425f85c6 0xb9617182e48533 0x6a084c1090035 0xb8c0a642918522))) (q (q (w 0xdde1e9801a829b 0xd020dec1bd0035 0x1aa400d434185c6 0xf2e389801a86f7) (w 0x6a1e9c2e30879 0xb8c0a1410d821a 0x80617182008287 0x342113c2270035)) (q (w 0xdc400d40d185c6 0x10f617186f686e3 0x6a056c2e30159 0xa3c4ce401b814a) (w 0xb8e25180cc814b 0x11d64c881e91315 0x119a23dc2cf184d 0xbaa24ec09d079a))))))))) (q (q (q (q (q (q (q (q (w 0x1b411144bf83f2 0x130626b86b28447 0x30942fe865f0df5 0x261c2bc833e8987) (w 0x16fa19fc0f908de 0x13162ff863308b2 0x106008800b0081 0x19cc07f836912d9)) (q (w 0x135637689b889a3 0x2d52010c02f0041 0x226226ec5690aba 0x1c1c0a843498692) (w 0x295450d83a289bf 0x66454c43a38cee 0x6540cb830a8333 0xb3c0cc830c832b))) (q (q (w 0xc4140820a832f 0x196c5eb86fb1792 0x10c44cf40318cb2 0x10a20ccc35d06b6) (w 0x1c844ce430b8726 0xe4e196899c861b 0x10c64ce8a651761 0xa8657182a10c55)) (q (w 0x29a42e686451551 0x32cc1d1878d100a 0xb3c0bf889101fe 0x18443108697042a) (w 0xd3c15089330a2e 0x3094192881b0a86 0x52c46e834d0bfa 0xe4c48181e9132e)))) (q (q (q (w 0x265435f899d0d36 0xc344ca8461061a 0x179433d8430861b 0x26740f48997061a) (w 0x267419583931206 0xe4e147830d9292 0x2672218c017051d 0x6644a44461802e)) (q (w 0x20c28a8af68333 0x1602271c1070c6e 0x11c41be44eb88b6 0x1a1c2dd842508ba) (w 0x12ec3328515079e 0x138c08386370106 0x10c400b830c8107 0x108403d83ba8863))) (q (q (w 0x14d4008407b8852 0x1ec248823f08b6 0x18dc083868707a2 0x11761e785150106) (w 0x10942c0808d0299 0x11741dd8443077e 0xf4403d845b094a 0x20c19a810f047e)) (q (w 0x1a1c31b81070a2a 0x17f4011407b879e 0x14d4041c58101d6 0x108422d84a50922) (w 0x34c10940eb879e 0x34e25d8537147a 0x100c16182090b02 0x139400b810781b2))))) (q (q (q (q (w 0x43e2d080eb0d0e 0xf3c51785210105 0x16845c0814d87e2 0xe02087c10f051e) (w 0x1a1c08342138ad6 0x41e087821301d6 0x5412484790c61 0xa4140811d0416)) (q (w 0x196c5eb85bb147a 0x1ec1e786870cb2 0x1de42b4818f094a 0xa400a83ba821f) (w 0x18dc2db82c31826 0x63c2b4810f0b06 0xa607581070ef2 0x21401380d11479))) (q (q (w 0x9241054027879e 0x160423e82f504ee 0x16340a680270a6a 0x14d427540858052) (w 0x16340a680850852 0x149a014c3cf0052 0x26e44d386871762 0x1a1c2c6814d1762)) (q (w 0x82420140858052 0x92458c40d1886e 0x36423c8bbd0416 0xadc201841b004e) (w 0x41e04280eb079e 0xfcc13a80d30105 0x1a1c07580d1020e 0x267400b80850052)))) (q (q (q (w 0x160a014c0850052 0x21407580290586 0xc4401884148053 0x362018c3cf080a) (w 0x106c23c80311072 0xa40f482b70806 0xa61e780eb010a 0x1f459b87790b01)) (q (w 0x28f4277843d0cca 0xa400282010286 0xa603d83cf0d0e 0x199425e828b0239) (w 0x1a1c01484d909b6 0x42014c07b079e 0xef459b807d18e2 0x90433284bb06e6))) (q (q (w 0x1a1c31b84d912a2 0xe0a018c029079e 0xdf41b983bd0922 0x1f61e78637097a) (w 0x21600884910675 0x29fc254824b011d 0xeec1df84250842 0x18dc03e8a3d0216)) (q (w 0x15dc2b2808500f6 0x1ee1e780290062 0x159403d80270615 0x9e1e780290062) (w 0xdf40428377087d 0x274451e841f0cca 0xf2c3438637091a 0x20a014c3cf004e)))))) (q (q (q (q (q (w 0xef4210837b094a 0x18dc1dd8439087e 0xa41e780270796 0x21424d804c8053) (w 0xddc332811a8063 0xf3c0188028809b 0xdea014c027009a 0x12ec1e780270a6a)) (q (w 0x110449940278052 0x158c0414029861e 0x5c4aa40318af2 0x13f4374828f0dde) (w 0xcf44d4404d804e 0x13f403ec38100f7 0x136013850d009a 0x1b9a041c12f08d5))) (q (q (w 0x15c2824085830a 0x180410385be80af 0x143429389a6811f 0x346013804d0a26) (w 0x26b2069c6ed134d 0x3661068215017e 0x1344ce80d10db5 0x9e01384fd0a26)) (q (w 0x7041b480f10105 0x8cc2fa82f0809b 0xab418e848c81a3 0x3ae2bb864f0cc2) (w 0xe82083c2070339 0x13fc629410b8b32 0x46e07c8160821f 0xa0a1c2691529)))) (q (q (q (w 0xe07f8cb30c92 0x53633b862f0459 0x63e26684490769 0x180c52d80bb02fd) (w 0x6fc32a419d8936 0x842ac84af01e6 0x82616c89768403 0x21aa109c43301ad)) (q (w 0x88211fcc7505ca 0x123c1024221825e 0xbfc03442058f96 0x92e5d189308483) (w 0xa2e1bf82951135 0xa5631d86491545 0xab61178301064d 0xade35986a1064d))) (q (q (w 0x19607a806504cd 0xc34117833f10d9 0xf0411c42c38d5e 0x22441708c050632) (w 0x2b8c193817f02de 0x69c4eb869b03a2 0x113c0a884a9023e 0x1cdc534884d12f2)) (q (w 0x99c3c6806b00e2 0x7340f488dd05d6 0xadc4368287132a 0x19e4357830d045e) (w 0x1ae1618c83158a 0x1844177863f0b99 0x8cc3ee86290e1a 0x133420e8805046a))))) (q (q (q (q (w 0x148c33b83a31676 0xf0426b85b3130e 0xd342df85bd0a86 0xb0c03581f70bfa) (w 0x265c33c82b7158a 0xa1c4ca81cd03d2 0x1abc186886d045e 0x135c0de852280d7)) (q (w 0x16fc2de86590d66 0xd342fe867911ba 0x8bc14386af061a 0x9c0de41a780d6) (w 0x74603588dd037b 0xc211cc2f70eb9 0x22c411c85750b3a 0xfe43b089cb178e))) (q (q (w 0x69c0fb81d112f2 0xc7c1a68933042a 0x7a44cb822f00d6 0xa1c357830d10da) (w 0x69e101806880d7 0x66452241d180d6 0x1a20ccc1d1069e 0x1142101c06b024a)) (q (w 0xbac3c289cb1772 0x15d42b1846f170a 0xb3c0cc82030af2 0x265c34b81f703a2) (w 0x1a4191893303d2 0x1abc186886d00d6 0x1e6c32c84c08333 0x4940cc86791032)))) (q (q (q (w 0x2e12092c06b00d2 0x197c360819f166e 0x19e41a78c250eba 0x666092806b00d2) (w 0x1bec0e983cd0a45 0x1b040cf86b31032 0x17f433c86570cbe 0x1e6c1238bce833f)) (q (w 0x11520e8c45f08b6 0x55c0c38c050032 0x48c202872f14d2 0x148c3c687330256) (w 0x19dc4e283a3051a 0x3cc0e683f50d66 0xc3443689950d36 0x2e12079c9870d5e))) (q (q (w 0x3cc44883470ace 0x67c5e6854303a2 0xa1c357830d0cf2 0x1ac03483231266) (w 0x1ae4a48199024a 0x3ce33b80f909bd 0x292091c3a31041 0xaa4373412580d6)) (q (w 0x66619480208257 0x1a20cfc0271321 0x1ba440a41d187ea 0x80e192893483a7) (w 0x2652143c13711ad 0x6cc0e688b10b26 0x1a4c0f48996851b 0x6a154c3010d2e))))))) (q (q (q (q (q (q (w 0x3ae2bb80eb0256 0x166c436800110d6 0x165c2ce8c63013a 0xd2c35382db0632) (w 0x4ae43b8075073e 0x6962ce870f0349 0x2004000809710d6 0x5140a0886d0212)) (q (w 0xbfc03a812b028e 0x20f41cd831f10ee 0x71c0e783050376 0x21da03ac1a90b42) (w 0x1eea084c31f0dd6 0x128410e412b80ea 0x51625081a08283 0x514063809d0341))) (q (q (w 0x6bc0848c10818f 0xc1403a812b10ae 0x6fc0d9817a80eb 0x504020410980ea) (w 0x2fbc15385870b1e 0x22ba095c5930456 0x1040a485710036 0x16342c3858f051a)) (q (w 0x61404d839d0352 0x22e427481b3113e 0x6a409586fd063e 0xb6c084859309d2) (w 0x297200dc0750366 0x15c400884950166 0x632059c09b0ac2 0x60404d80b302ea)))) (q (q (q (w 0x164c44f8185072e 0x144063400d801a 0x6c00683190096 0x6a416d859309d2) (w 0x42403a81b30d4e 0x3ac4c4400d85fe 0x265401d809d0002 0xbfc2cd89a717e6)) (q (w 0x2edc2cb831f0b3a 0x238442788b3073e 0x6a416d800d1126 0x7340e4814b0d4e) (w 0x3603a81bf0366 0xec00081a51311 0x25c08a831f134e 0xbfc0a38995015e))) (q (q (w 0x6449884f1166 0x6cc0df800d0b26 0x6e03a81c9039a 0x21942c3858f0081) (w 0x2c2c45585c901b6 0x13c02480c68077 0x6c274858d0076 0x6cc0df800d0002)) (q (w 0x1d40a581c9039a 0x34000817b0352 0x7240e681b3037e 0x6cc437400180ea) (w 0x21ba006c1bb1166 0x200dc39b141e 0x7344274001800e 0x73c437403b907a))))) (q (q (q (q (w 0x6cc43b40418392 0x6fc43b40499172 0x15e41eb404b9132 0x1f4c16c8230809f) (w 0x252028c3b900d2 0x1fec02883b90c6e 0xc9c1378bb080eb 0x14403a88ef0a32)) (q (w 0x52c18083b90ff6 0x5c37587f680a3 0xee446581ed12e2 0x1ff203ac58d0ff6) (w 0x2c0c18886a100a2 0x19ec0fa83dd080a 0x1fac0a488ef0696 0xee42c687fb00ea))) (q (q (w 0x1d637687ee80a3 0x1fdc0288095902a 0x1461df8b7b1032 0x257a04bc7f70c4e) (w 0x2be3fb8051077e 0x1aa059c6990551 0x4c04b40c7802e 0x36e2c68228812f)) (q (w 0x1e201dc0410075 0xe54010404183ae 0x3ae21b811880f3 0x11ea084c68103d5) (w 0x1a9c04241158cee 0x46647e8020810b 0x82095c6770be5 0x15ac018414189a2)))) (q (q (q (w 0x51633b81fe8063 0xce20a3c69707f9 0xcb403441758ce6 0x8433984ce82f7) (w 0xb14034418d895e 0x69619180688343 0x1a20e7c2c900d1 0x90c03441eb8582)) (q (w 0x7fe124806883eb 0x1a2043c08700d1 0x1fc034408d811a 0x1de03b806880ff) (w 0x1a210ec32100d1 0xb540344229848e 0x1a612680688463 0x82a115c22f0455))) (q (q (w 0x8bc165420b845e 0x91e11783328487 0xc9a124c22f0639 0x1ba4057422f845e) (w 0x110c21c858d17e6 0x69c2e0424d887e 0x1bac4b8428d83aa 0xa06140820a854f)) (q (w 0xaa633d86fb0b82 0xa062e082810b75 0x2fcc03ac075015d 0x10e421f844305f2) (w 0x2ba126c24d12e2 0x7ec24c42b786be 0xadc0bd89708583 0x19ec140832a8587)))))) (q (q (q (q (q (w 0xadc4b883bf00a2 0xd4c40a42818586 0x17fc4b880af0dd2 0x7bc2e085bf0cf6) (w 0xb0e1df8051049a 0x2f24162c65b0d65 0x47437589710cfa 0x1fbc1408051015e)) (q (w 0x19f41628314823b 0x1fbc1538051023a 0xadc4b8411d815e 0x205208ec11d0a1e) (w 0x22aa03ac11d00ea 0x1ffc34a86bd0b26 0x205416187fb03d2 0x200403a87eb0dda))) (q (q (w 0x1ff208ec0af0502 0x4763f7811d034a 0x1fec057814903a5 0x1d603a87eb0586) (w 0x1d44b882a90239 0x108203ac3bf00a2 0x14425285190b06 0xc7c3fe411d83d2)) (q (w 0xa04400807505b2 0x1ffc272811d0fa6 0xefc028828d03d2 0x25c4057809500ea) (w 0x9340f785c0812b 0x25c413783bf00a2 0xadc04a87fb00ea 0x2560e782e280a3)))) (q (q (q (w 0x64179864909a5 0x6633b801d003e 0x25544a484171289 0x6840f5816e803b) (w 0x2be1ae8c6e803f 0x16fa08ec08d084d 0x13ea0e9c5ff07aa 0x5c0dc41eb8972)) (q (w 0xf5434381eb12f2 0x104a0dcc50d0ad2 0x10ec075827304ba 0x15a41ea868703d6) (w 0x6e60dc85e10a1a 0x18ca075c43b01d5 0x1cdc0b08851039e 0x254c1ae82eb0f1a))) (q (q (w 0x26e4070849f10ee 0x8c32f8b770db2 0x74c2ff81f7034e 0x3ac4d685e50047) (w 0x10ec21b81b91306 0x14442b483d50d0e 0x8120b0c50f0a1a 0x61c208854b03e2)) (q (w 0x271c40187c306c6 0x1cc439a89b90e7e 0xbf40ab8a590e66 0x26c42d0844701c2) (w 0x6e603883e512de 0x3f20f7c36502ad 0x8ec45c811f041a 0x1ce43b482e702aa))))) (q (q (q (q (w 0x1c0c3dc83c90f8e 0xdc0f780ef01c6 0x196c25684bd077a 0x82c16d81b909c2) (w 0x23bc0b084c703ee 0x1c44a983e512de 0x144443b82d9127a 0x26744d6850d1306)) (q (w 0x15a41ea868703d6 0x11b410240378a1e 0x1f0c25a868d0822 0x1cc439a81ef1006) (w 0x16cc5bb80e102ae 0x12c44c80370b86 0x119c048809d013e 0x131c2d084470132))) (q (q (w 0xf944b789b102c2 0x1a1c0f5899d135a 0x1c44a9856907aa 0x144443b850d1306) (w 0x17fc25080b90a1e 0x164c4c789c2806f 0xdc42881c90097 0xf94288887700e2)) (q (w 0x1a1c0f5899d135a 0x14344c1856907aa 0x8a01bc50f12a6 0x1a1c288843b086e) (w 0x14344c1856907aa 0x322011c0370a1e 0x8a01bc0cd008e 0xb4105402381d6)))) (q (q (q (w 0x17fc2e1846704fe 0x1e444344047893e 0x26600b88788123 0x21204fc59517e5) (w 0x2eb45f940858c22 0x32622d86de8173 0x1a2071c3cd1885 0x98455c40eb83ee)) (q (w 0xb3c10a83d904aa 0x30dc3c240ef8042 0x14f409986ff01de 0x258c1678145056a) (w 0x26841f285e51346 0x262419584af03d2 0x17ec4bd894b02c6 0x2fac09a40ef82f6))) (q (q (w 0xf942f28695042e 0x3be077820281fb 0x269a099c35505a1 0x1f627280ef00fa) (w 0x4b41f68787136d 0x165405c40ef8d2a 0xcf44d480b98b32 0x18a415080c8825b)) (q (w 0x18642ca8bf30c06 0x3262cc86a311c2 0x55619e89a90702 0xa84310817f08a5) (w 0x320c47086a50bfa 0x10a427a842282c3 0x6e617a847d03fe 0x30740b0849b079a)))))))) (q (q (q (q (q (q (w 0x17844bd85e300f6 0xe0409681551342 0x1ee4a586eb1352 0x1b640cd845b0175) (w 0xa1435f8603195e 0x5fa04fc09f025b 0xc15088930c42 0x1c3450d85fd1906)) (q (w 0x19c435888271042 0x1a3c352894b11c2 0x2e44c480c91342 0x1a9404f89a90702) (w 0x1bac4d483810b32 0xe470807b1296 0x1a94096859516a9 0x1fa4512407b8b32))) (q (q (w 0x133443187dd0e1a 0x1a3c2df83c10fa2 0x19c4091836a813f 0x27c11486328173) (w 0x53c07f894d0172 0x2eb422f845b128e 0x1a042fe859516aa 0xfbc443834f0a86)) (q (w 0x320c03d8599183a 0x117c22d81b880f7 0x17844a2802708a6 0xa8430c894d0bc6) (w 0x166435283ef00f6 0x1ee64185fd183a 0x25e004800f012d 0x1bbc00b807b051d)))) (q (q (q (w 0x2e0400186e9012e 0x1ee2c680038006 0x79204fc017051e 0x7c2dd8819046e) (w 0x29145e683430cbe 0x1a042fe86cb012e 0x25e10d822c803f 0x18ca01ac0350415)) (q (w 0x87a05cc6010342 0x1abc03d82cd0dd6 0x16e2064c09f0006 0x139c13283a1095a) (w 0x1444343858f0b0e 0x26bc1f280c90006 0xa3c63d881f138e 0x1ec1a286eb044e))) (q (q (w 0x1bac4c28413013e 0x11c05c4123813e 0x119c08986650146 0xe8423985ff09b2) (w 0x127c08887230d0e 0x11e28885ef03ba 0x163c2c384dd16aa 0x28e06480030246)) (q (w 0x1f9c3cc88670eb5 0x1ac431d863909da 0xd14001812f02b2 0x26bc03d828f07ca) (w 0x2b1a05cc09f0dd6 0x4a43988b6d138e 0x31ec120411196fa 0x4444e38071103e))))) (q (q (q (q (w 0x164c45d81b313d6 0x2641f280b9127e 0x1bac4d789850826 0x28c1a2809f0006) (w 0x27aa04cc07b051e 0x17842c988a7181e 0x253443183e50cda 0x28c04c894512aa)) (q (w 0xd14147809f0006 0x1ee064802700f6 0x163404cc58f0901 0xb32051c00300f6) (w 0x1bac051858d004e 0x87a04fc09f0006 0x27c2c6858f0572 0xc357807b0b0e))) (q (q (w 0x26bc16c893e8007 0x27e2c988ae80f7 0x142051c5930345 0x2e00a80110016) (w 0x2a008c07d1329 0x2d400540158c06 0x2c2498888816b 0x2a05cc1a7098a)) (q (w 0x1afc2cc8595033a 0x165400540c98d4a 0x48e2cc83eb0223 0x53e2cb859d0015) (w 0x21ba0aac1270d85 0x42460e41598022 0x58637689348213 0x4462cc812d0221)))) (q (q (q (w 0x161c05f81f50171 0x4b6317882a817f 0x66e5b381b510c5 0xa741c5838d0edd) (w 0x7540c08106833b 0x60623e800a820f 0x30e1c4812d0185 0x1a94088412d842e)) (q (w 0x161c48a800a8223 0x1d20d1c6190343 0x1dc03f818902e2 0x73c6048577013a) (w 0x24007805080eb 0x44c61e40098026 0x3e14f84b90a02 0x32a009c1cd0335))) (q (q (w 0x1460eb8c09016a 0x302402884970015 0x16c028c1d7039e 0x1fe5d682aa80ef) (w 0x16644f085950029 0x135205ac543002b 0x1af45b74171983e 0x26bc0d2824b0d2e)) (q (w 0x1824560899303d2 0x62660f81710dda 0x1bea064c0090191 0x2f3432f8819006a) (w 0x1d2c12d80358bfa 0x11d42a888950337 0x150c4d78679021e 0x5c40f486ed0312)))))) (q (q (q (q (q (w 0x544c9410f8012 0x150c37681711582 0x150c33c819a8373 0xac4108419b8012) (w 0x10441f18775148e 0x1f0c1a882630b46 0x1ccc39a8a550eca 0x11342f2807102ae)) (q (w 0x21e433d81cd0d66 0x66c4b989b507a6 0x313c2a685450d3e 0x66c00a828a8337) (w 0x5c408781b9098e 0x43e2a181890dda 0x43c56082f91311 0x62634b86bc82e3))) (q (q (w 0x173432f86010109 0x191c2fa85c10b7e 0x200c17783c10c7e 0x1ccc3988a55118a) (w 0x55c0fb81f903f6 0x8bc2cd800d04ce 0x25ec03885e50cf6 0xd7433b8c470a0e)) (q (w 0x26844b189a3007a 0x24437829903d2 0x6240d28934810b 0x2140cdc59b1166) (w 0x2d443781e91342 0xbe4627810f02e2 0x1b6432f826a810b 0x5c633c80350c0a)))) (q (q (q (w 0x2140dcc58d134d 0x87449e4085821e 0x252c2a78954821f 0xd9c25f41d7928e) (w 0x10242ca810a83cb 0x21405a854303ae 0x2162c6808512a6 0x2d625984b107d1)) (q (w 0x19e1e28067167d 0x42e2bb85650015 0x7ae1aa83670edd 0x7be376807f1371) (w 0x14c2cf41f192a6 0x2545b280cb08ca 0x78c41886030946 0x73c2cd85990b2a))) (q (q (w 0x55c428811f00b6 0x26e4399822307c2 0x264429586ed0746 0x22641ad80f103e2) (w 0x21dc4a981cd010a 0x3072029c983134e 0x1bb44dc85991716 0x14c4d38953012b)) (q (w 0x63c3a0818680a7 0x2f142d38487017a 0x642cd88b90242 0x1ccc1f081570072) (w 0x264433b812b0746 0x3c437689b900fe 0x25bc4d8808506b6 0x662028953039a))))) (q (q (q (q (w 0x226437680c91371 0x269c43b80530032 0x5a4382401992a6 0x99c0c1818703f6) (w 0x1ccc52a80430e7e 0x6201cc0f102ae 0x240b740198492 0x14e004817e8087)) (q (w 0xa4205ec0090309 0x243a540c98012 0x48600485e68197 0xfa0b4c0090379) (w 0x24150403f8012 0x48e004812282df 0x8f2004c0090221 0x163400c41118bea))) (q (q (w 0x29a404b83088033 0x169c3c68793090a 0xb3c09581150746 0xe1c07f86770d2e) (w 0x71c4d8859b1172 0x2644042898306b6 0x6e444c895303de 0x7c44d34097935a)) (q (w 0x5fe242861c822b 0x61600c8097021d 0x8ac002820b0b7d 0x2d3c170845f05f6) (w 0x17f400c80bd0086 0x116c5a64043983a 0x3360ae815f019a 0x13e437280570801)))) (q (q (q (w 0x170c05686670cca 0x1654005845f08b6 0x17f42cc813f0d5a 0x21440668c83183a) (w 0x9e4141827d0fbe 0x3074641825f0086 0x24f40e385990d02 0x6140958019012e)) (q (w 0xd6c4d38983010a 0x226408a899112a6 0x10e4a989a709aa 0x1354021807f0211) (w 0x10e2c68953134e 0x1df437c80930579 0xeb413687110ede 0xe1c0b381650436))) (q (w 0x2efc34b835b032e 0x60c0c38057859e 0x29544e5872f0f56 0x3fc2d787850f1a) (w 0x25bc04281ef1322 0x22640e3835b1362 0x642cd88b9021e 0x1fe4d38953135a))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,100609676443681),(1,121),(3,15503646772),(4,16980303924),(5,14631420108),(6,1008893188150665249),(7,968391031631585332),(8,123159664861280),(9,968357489278197785),(10,139104932823255),(11,2072663),(12,1117010915289399349),(13,1008892088639037473),(14,1121464482708127808),(15,9335065932173699252264),(16,8322211925),(17,1013429227465842808),(19,1745097),(20,963870386418819095),(23,16979255381),(24,1139532216055480524),(25,4612077878327770497053),(26,9335174018562070585385),(27,7674638256168252833927),(28,79327021365469935418116363277563995498527570048188424),(29,1008889889078911009),(30,138555176222816),(31,139102113996983),(32,7564070381167729320071),(33,9150553444441455001653),(34,128450951049373550557331463),(35,68010194902617153861165209),(36,9150296712871999447073),(37,614086265990512368583971119112),(38,37782510923150869070585881),(39,1139532215585316948),(40,8043496574799511093288),(41,139100905914525),(42,69823399128566814393819289),(43,239480746036598123187275830573427041131905893185839117),(47,8701440949864110887964668818858009),(48,14647043593583743614985),(49,99135754523020228232028167),(50,18135842833758628912242693),(51,3579051196402100281349),(52,792724804889280552),(53,139104932773974),(57,26296350424615404079095830),(58,4320660849356812362560594879356968),(59,8043496574799510306825),(60,12544222867120810532889),(61,623991299749632836744430034969),(62,123155570753623),(63,614087780985286162239235465256),(65,309511306171778702873188311060),(66,118205553811509),(67,84122371432488),(69,262470492295739760873408970758),(70,110511187370024),(71,13154754612),(72,7379409281793667956759),(74,9150553420799538896961),(76,127008694255816),(79,123709285892126),(80,8117504253867792375965),(81,1013393484880994327),(82,16644751446),(84,47522050948155554692703369871835144196),(87,11363757335096324431892),(88,26297272838395678129823769),(89,14362271799),(90,32040334631918460255920197),(92,1013429774737375272),(93,1126035162612236463),(94,12819292332),(95,127008692928552),(96,31434469571377318393446417),(97,28135200106135243912296250429981552584910954348548),(98,591788537418144567137638875270),(99,16980582614),(100,783720903834050612),(101,1139544860908699805),(103,9150485859658302169097),(104,3434472669206327475006964134113043764199104516),(105,1117015861279785025),(106,126033542186047456325828627),(107,1139547059529613432),(108,1116958681976872999),(109,15101165654),(110,8302007721203084820616),(111,1008923972664475713),(113,118761014763656),(117,792724803009445925),(119,31133049957863237821300743),(121,25691887514817985297719318),(126,255045269985471699173832384519),(129,255041944922882352690147565590),(130,20771337599837721755763337266649415684),(131,801735851965055028),(133,121510330744989),(134,15168020532),(136,3300654586388159899672982579552849538878341124),(137,117108257234996),(140,3800421139085892427805),(141,84627943648315083336130577),(142,7969930299079226761256),(144,139100905988253),(145,139102650818717),(146,16980295766),(150,1888121317535616381885529853486892657586012077948072615940),(152,8457975276292525074958909565992966),(153,11363757363134139375636),(154,103367511400510442348732423),(156,89464347903048400192700433),(157,1134975279509610535),(158,13960061073),(160,26297272802364132197392413),(161,93091568025197764837515309),(162,25692699261630871540932613),(163,31132533327436932286980103),(164,123703179010133),(166,65969835572562788519445135619644628998),(167,1671327),(170,84628386424210550335725593),(172,123159664394264),(176,1008906380478259254),(177,16711852185),(180,16980189236),(182,31133049917338539434254367),(183,1139545961628795069),(184,1139547609686777897),(185,51177002005960281370007534318399832068),(186,309514329408655926586499080214),(187,10367957442328739332116),(189,16711360552),(190,136904298799287),(191,99135754595091017147949124),(192,119860593500324),(196,31132976094333447778328601),(197,1261083213888143380),(198,1531274456680013844),(202,93696104699460626004828187),(204,12544308441011423191108),(205,41376765160902074793032257701631295513),(206,65803073630516355561479434714822656004),(207,136352931709012),(208,15973753038),(209,15503990990),(210,16711606312),(211,11073388584),(214,9150287705672744869909),(216,139101979672721),(221,711652310518341665),(225,26296350424615403810635796),(226,84628017435291377369079833),(231,11879456808),(232,16710533160),(233,14295867556),(234,2007092),(235,1135030265627516992),(236,35666890738841760689283097),(242,11363757328498583478292),(243,9187586551327100764232),(244,2040039),(245,14610384314609596538926),(246,16711950549),(249,4612172453921891459101),(254,19608222563471558884526943829047427094),(256,35062058885134777674080281),(259,11611185204),(260,524947026748403106550892535833),(261,774709854475821097),(263,1072091741169988442425332670500),(265,76473708689113429878972536),(270,12282175528),(271,1117016417009041472),(272,3210048751038095368212),(274,9335047913926496329892),(275,138548733771828),(276,11879620648),(278,6896306499370610955911931900362758),(279,100065759109161),(280,10268082216),(284,9335174014165904039988),(287,954848893110493205),(288,12281348136),(289,797232803100098601),(290,19608202241443944044351785069986390038),(291,136351656902697),(296,1012719580152844817852717539348),(297,257515709381291294091886362632),(298,14905446628856175190060),(299,15503999174),(300,1806001728584532012),(305,11363487112520941248532),(307,18135842811238431282331656),(312,569520428118585573870426202308),(313,139103657705574),(314,9150598491986426708088),(317,15237402456538739040278),(323,1860034478551121951),(324,2398315440155648008200),(329,71116233338163040485664876147972972564),(330,27808430027330176501858324),(331,9150598491985956544632),(332,8264825944947502260245),(333,287233222164179615408371974164),(337,1121515618522071112),(338,26296350424615404213313556),(341,136353871921272),(342,83566575132713),(344,14905446628855839596585),(345,1117016417478353016),(346,31133049917338539434254358),(351,10330415394599735599109),(352,3991994021428548795075370103158827757202645029),(358,138552828133500),(363,37782510923167361879416857),(364,3800421132487614603289),(365,12282388532),(366,3800421114893884923911),(367,7181353014),(371,5679688767732671858479633814249497),(373,1387141674136010772),(378,13758963888),(380,16711950551),(385,26296830094017161244958745),(386,12282175540),(387,1396149973036613654),(390,117658012811350),(391,819741999438700567),(393,62870636653085369849487502),(395,136904365940932),(397,851282595698409525),(399,16711606324),(405,16711360564),(407,139100905775156),(408,1008921229388414992),(411,136354542321694),(416,623988277066311086771828523061),(420,9150598488138068492316),(427,255041945365640239257001074710),(428,4021755042524284944400),(432,138551150108725),(438,10367601624420723245078),(439,14647106643980540108804),(440,138546787024920),(442,1139532216055480348),(450,99135717629532080812924953),(455,1013398431139610652),(456,1491011),(457,14362550358),(460,1139534415614607388),(461,702645111263600673),(464,119861063303365),(465,15384998935372755279892),(466,136901479104536),(467,3210116310531607797785),(469,6715317487940734992405),(471,548888),(473,3210048756537197240351),(475,2353014555968959409425384487460884),(483,648571676950536217),(484,812186592599899355134134648836),(493,10330505479785952755729),(494,954875284611965060),(503,1139532215585316928),(508,89464311009554755215458329),(509,47151686025180738587140118),(511,1531277205459083284),(513,1035945575865442438),(518,123707272380446),(522,136905708183753),(524,130855776682129),(533,13691510848),(534,7139648368660959846051815759069188),(535,76473745578097981160751256),(536,16980295833),(538,15053020595190753755202),(544,963857185367072791),(546,1121515610670022720),(549,160950945486616464427092983816),(553,1008927826794610844),(560,139104865665144),(561,10367534088020646502422),(565,309503145738019844644566908948),(569,1013428677710028948),(571,1121531562245554240),(574,13758963876),(575,136354543009912),(576,127007955992776),(590,71334740861516989435453585),(595,1117016416136233080),(609,139104932626620),(614,1531274456545656852),(618,1135043453593067585),(633,3210048751039504760857),(665,123709420126238),(668,26297272793355832021737497),(685,614086265990512376832523165749),(702,139104798736604),(703,1135030266232471708),(705,126458200121478),(722,89464348038147043164749831),(730,10330613570575056158737),(735,15839297700),(750,544759511601986155631854461073),(756,200118431744044),(757,287228385464632839180407455764),(758,3800421137435417001991),(759,1013428677710028960),(760,2535588428238272083683674381533204),(762,2150190453584401461496005454520324),(765,16711753881),(778,10330568530181138620436),(786,7261914762440218286556985017573444),(800,557118960069682790144852533272),(805,1013427027301343385),(821,15384967400829514850329),(858,11437373174605322559519),(860,126456051982423),(870,9187487472685860585624),(871,4543710399174416032651941222195225),(872,1013430875927584921),(877,136347764326487),(878,13023838211936405069853),(890,123709890469972),(894,855784546461073558),(895,1823994134176776196),(901,26297162157928486757777430),(902,3547445),(906,1892550),(908,12618036865012607426579),(910,732948758678933967724783665156),(911,16711950537),(912,16711950489),(913,1013430876934185105),(914,16710942784),(915,71334740861516989099909265),(919,3514653),(923,3514649),(924,3547417),(929,139104663568468),(930,3547421),(931,3514655),(936,3252517),(939,16980344996),(940,9150598436451156222007),(942,1139547609151111356),(946,3481897),(948,3547433),(949,126941269622481847775969294),(952,14352044320389790793794),(953,1819512527466643500),(964,9187455929888497270838),(979,136905573982409),(983,3547457),(987,33249297426094277419122710),(992,12581147876616525348872),(993,3481929),(1005,26297272838392927807021076),(1007,12986944727637813362705),(1010,3481959),(1025,3383655),(1027,3449191),(1038,26296534901074886576562205),(1042,139104931545140),(1046,419247152002633912475140212974033521770502),(1048,1117012568181407864),(1049,3416445),(1051,1873515038850056200),(1082,99135754491495030840434713),(1090,8296352310013454361379438493581316),(1122,15384967400829514850324),(1127,10330613552982870097937),(1162,15973753037),(1204,7379517371482253041727),(1245,1540287703248683081),(1246,1540287703248683087),(1249,3210048738393241862152),(1251,3383639),(1252,2810185),(1253,3383607),(1269,1540278906014392345),(1270,84120693112872),(1273,130306355986516),(1274,112160386826264),(1279,977347095474798616),(1281,977347096280104984),(1282,139104597278908),(1289,136905708282069),(1293,3416405),(1300,2353014557480190524965911041089556),(1301,65974992961560),(1308,12986944727088527310875),(1322,3416373),(1340,1121512861085368344),(1342,116556621946964),(1354,11363716799950899028004),(1361,287229897544375165541547163668),(1363,762644817013601832336900923442),(1365,139104597016740),(1366,83571273113624),(1370,100063947530294),(1373,85768416796697),(1376,16711868629),(1381,3579060201952221798408),(1385,11437373174605322436639),(1404,257506036793998641153001570312),(1408,1139540462392541341),(1409,136905708282057),(1412,118207701319704),(1418,12618036865013211799574),(1425,27808430103891370167156756),(1427,15503769766),(1430,886400735498763035596462563366),(1435,134155586871497),(1437,27808430103891370167140360),(1441,10921224683490514436137),(1452,10330505466592283009046),(1459,14428930078),(1463,138552894521374),(1467,1022438075987951764),(1468,99135754491495030974652441),(1470,10330568530181138620424),(1475,886400735277397600362400391175),(1476,71949455215093599784251209269962375176),(1480,1117012568382709880),(1486,19647073881740212246355976),(1494,16980287693),(1495,137455463686303),(1496,16712106200),(1500,93696104744499372198453273),(1501,7424248315671788772765056908181550),(1533,16711868617),(1540,7563957791726800871560),(1550,2072796),(1556,188024407908419),(1560,9335047910074916995096),(1564,139104731127967),(1570,108203214782563847118413862),(1571,2040024),(1575,16711868569),(1576,16980246704),(1595,51177630760659505729110241412768743430),(1601,2072764),(1607,1932109117167149078),(1608,1400684361137430550),(1614,31133418915280303409061913),(1624,16711852233),(1625,11363577191111095369757),(1637,1013431426018943040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612836 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbd4044827d0485 0x2ec071847d1906 0x20c426a86bf0c06 0x1fc2cc85951722) (w 0x10c28489530d4a 0x15203fc9a70032 0x2c9c2ca86651722 0x10c03f83f704ae)) (q (w 0x254c04a858d0032 0x2e1a00cc58d134e 0x1f0426640438c8a 0x133c05a8b7880ab) (w 0x1ccc39a8a1b0f86 0x5ca02ac07100aa 0x1ccc5518a550966 0x1fe33b8155024e))) (q (q (w 0x6fc044c3a3106d 0x24a2049c0f906b6 0x1fc5b34095834a 0x2aec167814700ce) (w 0x6941f78929110e 0x251c2cc801501f2 0x1c94431894112aa 0x7656084e5003a)) (q (w 0x5d4591802500fd 0x3e40da8127028e 0x25044a28b67059e 0x218c4a68095128e) (w 0x7656081e9003a 0x21400e858d1295 0xbe4437401d8032 0x8b431e8042804b)))) (q (q (q (w 0x200c2428407099e 0x1ccc39880551436 0x3e40da8b3b02ae 0x166c4a388a70cee) (w 0x139462384ff088a 0x17944318071129e 0x744a281e9129a 0x18a200ec019010a)) (q (w 0x1ccc311811b0662 0x15ec2b383a30016 0x17f40b8834f00a6 0x1c404988930eba) (w 0x10e17c898912f6 0x2612033c161127d 0x8a42df407f8dda 0x114c22d845f18a2))) (q (q (w 0x17f40b7862100a6 0x168434f80150eba 0x1bb44d740539582 0x2b63768992812f) (w 0x2b437681891175 0x14c03380970b36 0x2b042d081e9034a 0x5fc244803880a7)) (q (w 0x16fc3ef83c110ea 0x1ce40fb87c30ff2 0x17940ab82670e6a 0x256c457888f00e2) (w 0xe60e689771316 0x34411a863f1889 0x1e3417582631966 0x255c4be888d00be))))) (q (q (q (q (w 0x201415f815700e2 0xe433b83a30e66 0xd3c0b7823f0c22 0x7a43ae85fd0246) (w 0x166c56081cd0d3e 0x14c117830105be 0x1694116403989ca 0xe8c3b284850752)) (q (w 0x1ccc39a80551436 0x2b433b80f902ae 0x1fc04b80710bca 0x8bc18082df0072) (w 0x2b040e681e909ca 0x21400c801d00a6 0x26840cd89888073 0x222029c1e905f2))) (q (q (w 0x166c01e800d06ba 0xa6402980710086 0x2b0417c898912f6 0x6400e80850072) (w 0x15c2cd88568073 0x1e3439781870306 0xe8c17787ab0f26 0xd3c11f839b10aa)) (q (w 0x166400a875d1862 0x7a44388873075e 0xb3c560886b0cee 0x21e2021c1a510c2) (w 0x10e02180538dda 0x1bf41578b430b7d 0x114c17081b108be 0x17f405e831b09ee)))) (q (q (q (w 0xac06240558246 0x6c42df83dd000a 0x15413c827d0506 0x1b743b187df107a) (w 0x8fc42a81e30746 0x17f4091834f02de 0x21ac34f80150eba 0x21a42f28ac10b42)) (q (w 0x6ec62381e910e2 0x14c021822f0b36 0x21400e8039004a 0x313c00c8bfb0032) (w 0x1b6c4ce40058032 0x11ca00cc005002b 0xd6c039401d8046 0x142304023839a))) (q (q (w 0x122c0e58252804b 0xe616b80208057 0x115c0c18a390869 0xda4128818706b2) (w 0x1d142a781c103e6 0x1ce44678a1b0fe6 0x843ee870d03ca 0x1f544e389bd01f2)) (q (w 0x70a021c4af00f2 0x4a407881ab06d2 0x254c01284d480ab 0x281202bc9a7004b) (w 0x15419b405f8242 0x21dc002899d1132 0x15a00cc01900ae 0x1c544d640558b26)))))) (q (q (q (q (q (w 0x4a44e183df07ca 0x267402a88b90092 0x21dc002898312a6 0x77c604847e80cf) (w 0x33c03881cf0032 0x260c02b806700b6 0x9c06b401990ee 0x15e00c80051372)) (q (w 0xa92033c5ff0939 0x26742c988b90092 0x15c1ae8877000a 0x12601289a712a6) (w 0x21dc02480f9033d 0x14c40b540198032 0x1bfc25b80d502f2 0x12612c87730e7a))) (q (q (w 0x17a02bc9ed0031 0x17e26387430af2 0x1ce2d8845908fd 0x29c02e820d0089) (w 0x214463b806907ce 0x2a4428404583c2 0x644d8896f010e 0x1e5c3a38137070e)) (q (w 0x2a5413480af01f6 0x19d435a879314aa 0x20741ad80171372 0x24f402b80551172) (w 0x11202ec005133a 0x944d3801912de 0x7dc3ca8137059e 0x1ad43c98a55152a)))) (q (q (q (w 0x24f402b8005133a 0x1142f7847e808b 0x2a54074826900ba 0x26e452a8675015e) (w 0x207400b8793055e 0xd6c02a88b90d6a 0x24f402b8005133a 0x944d385111306)) (q (w 0x1cc32540458032 0x11444c81dd0ada 0x944d380190a22 0x1142ad8990808b) (w 0x1401289a7133a 0x372022c93d00ae 0x234252811d03b6 0x269c00c80450a36))) (q (q (w 0x9c0224055804a 0x22640ee80dc80bb 0xe1c02e89910282 0x23408e80551172) (w 0x15c022851b094a 0x64002899d127a 0x6410e8025134e 0x15609b8336808b)) (q (w 0x26c1898037016d 0x6441a0836104f2 0x15e08c8990806f 0x6423f8587008d) (w 0x15c01289a70b1e 0x260c44c8005133a 0x11c2c78274808f 0x15c01289a7135a))))) (q (q (q (q (w 0x26b444c8005133a 0x163c4d340479306 0x944d381a3004a 0x7ec0964047808e) (w 0xeb409c823d03f2 0x1f9c3d787690e1a 0x12044d685e51376 0x16c42888991095e)) (q (w 0xaec0db847f093e 0x26744d8896f00de 0xd7433a8983008a 0x254c00282131372) (w 0x7742c785931172 0x6401289a7008e 0x2740ad8036808b 0x12ac2c387231062))) (q (q (w 0x84c2c7804510a2 0x164c002801903ba 0xacc01289a7008e 0xde01289a7008e) (w 0x163c1e681a304e1 0x6428d800508fe 0x944d38037094a 0x9615986d08033)) (q (w 0xde00c8005018d 0x134097810312a9 0x11e0fd8064808b 0x640f4800504e5) (w 0x13600c81e9135e 0x168400280c70079 0xc3443640578032 0x196035899e80bb)))) (q (q (q (w 0x5b2035c0c712a9 0x2522037c8a7059e 0x284c06f4073800a 0x261c03280730d36) (w 0xc5a042c019000a 0x167400583a116ee 0x62429940878b2e 0x1cc06f81e9132e)) (q (w 0x64002808500ca 0x2240d289328113 0xbba044c019000a 0x7e452a87650222) (w 0x30402387330e6a 0x3e40e482bb0236 0x36a046c0710bca 0x19ac1e085bf0bfe))) (q (q (w 0x55c133873303ee 0x1c42c988b10366 0x37c1ae808901f2 0x64032808500e6) (w 0x5f41174085800a 0x1cc06f808512f2 0x6400280650112 0x31c49f40738296)) (q (w 0x1aa042c019000a 0x211a035c019000a 0x1cdc2da815300ee 0x253c0c985970526) (w 0x6d41104077825e 0x211a03bc077114e 0x22602d806d00a2 0x1cc09783e51385))))))) (q (q (q (q (q (q (w 0x211c03a842a8137 0x22404d81a90396 0x221c03b80e10b2e 0x25341f286cb008a) (w 0x226039801903d2 0x7ac54a81cf01d5 0x83410c870d108e 0x1f9c02d806d00c2)) (q (w 0x229c4f58acb09e6 0x221c03b80e50112 0x253c49483e5008a 0x251c1c8894b129a) (w 0x6403981e9034a 0x11603586750d96 0x1144a28cb1128d 0x7b44a340458032))) (q (q (w 0x252022c019008a 0x114039894b0072 0x86402440398032 0x1f841e2835506ce) (w 0xa6c05887db0e16 0x19dc1f28a29162a 0x17b409780f90042 0x16c2024c4af059e)) (q (w 0x146425285911996 0x229c1c78049128a 0x640f4894d1282 0xb3c0198887129e) (w 0xce03980211252 0xf140ca80d502e5 0x1f6c3f087970f1a 0xf9458a8c8f0536)))) (q (q (q (w 0x4bc34a80f90cee 0x11dc25782cf0bda 0x1cc49480330d36 0x640f4894d1282) (w 0x640d28039008a 0x1b402888528067 0x4bc2cb89c300b6 0xecc45d403987ca)) (q (w 0xf444d81cd0072 0x13408183e5006e 0xcc039812f0032 0x11621789928073) (w 0x6433e82a31761 0x30e402780ca8093 0x13634d86790b3a 0xe402480c71325))) (q (q (w 0x14201cc019000a 0xec39b85970316 0x20c3c6801b001a 0xd74097814b015e) (w 0x12637680328037 0x95413d878518ed 0xb3c0a383e5025e 0x1b4028884e809f)) (q (w 0x1462cb89c300b6 0x1ea417682690759 0xe1c3c989cb14aa 0x13c02888b31772) (w 0x4bc16781470dfe 0x224c4d180e501ea 0x1062028c3e501e2 0x73c03a800b0c3e))))) (q (q (q (q (w 0x6a4006803b0b2e 0x1244d0889300a2 0x52c00d80e101e2 0x7a403986b90722) (w 0xcc1ae86750032 0x1054376897a8037 0xcc00c801b0d36 0x6c05689888037)) (q (w 0x6e01980390d96 0x6c49a86ed010a 0x15ac2be401b8066 0x40c1cc40399426) (w 0x17f401c8273003e 0xcc00c81e9000a 0x7e2028073025e 0xeb201cc1ed0031))) (q (q (w 0x9ec3d487850286 0xec1c3809e8077 0x3d407286ff009e 0x4bc167814708d6) (w 0xf944c6835d0cea 0xec0d9809e8077 0x7c01e80391316 0x640f483910066)) (q (w 0x7e039801b0b42 0x160a01dc0570035 0xabc213806900b2 0x2df41d681f700b6) (w 0x295439b87a9152a 0xe1c3c987971396 0x142c988af1772 0x1cc16781e90d72)))) (q (q (q (w 0x1464019835d0cea 0xe44bb84a50032 0xee00d801f0076 0x6fc2d886f5111d) (w 0x1464252803b0352 0xcc00f803912ee 0x6200fc01b0032 0xe4498403b988e)) (q (w 0x640d2801b003e 0x841ae86ce8037 0x17aa00fc0730066 0x3e433b8593061e) (w 0x6c00f802106ba 0x103201cc0730066 0x7c1d380390366 0x69400d803300e6))) (q (q (w 0x1c9400c401b8032 0x2c1d08316803f 0x52c117801a8067 0x2c041bc80348073) (w 0xd62fe80190af2 0x252a01ec02703cd 0x12d444240499606 0xf243d987b90ee2)) (q (w 0x12144e387c30e32 0x94c39887350912 0x3c40e0804702ae 0x11e1f285e500e2) (w 0x229c4aa804d110d 0x7c64e8047009b 0x13e00c80730036 0xe141e084c312a9)))))) (q (q (q (q (q (w 0x640ab87350f86 0x14600d807100e6 0x13202bc1c10099 0xd3c02b805101e2) (w 0x7c64e8019009e 0x1772026c0730036 0x1674005810b0946 0x229c42388870b2e)) (q (w 0xf942f280710056 0x1cc00d802b993a 0x16740858086809f 0x14607088a7110e) (w 0x644a38047009e 0x1cc00d801f193a 0x6c015801e809f 0x13c1b4805100e6))) (q (q (w 0x327400c8947009a 0x253c039801b003e 0xac0f6894a8057 0xae00c89471282) (w 0xac4a28415128d 0xae00c80390d42 0x229c026c5930d99 0x101400f83570252)) (q (w 0x6c0a58019000a 0x7e0158073098e 0x100c10580810845 0x10423e83cd058e) (w 0x16742cb800b05ea 0x6400d81e9000a 0x76445380418952 0x1f7439c88cf108e)))) (q (q (q (w 0x6c0218079110e 0x25044a7802b01f2 0x7c4a68695128a 0x124039801903d2) (w 0xe4350801f128a 0x2eb404b401f8032 0x7c2ce85970016 0x25a015c01903d2)) (q (w 0x4a40118895006a 0x6c039802b116a 0x262c00c81e9003e 0x11a015c01903d2) (w 0x1674112404386b6 0x7dc45b8aab183a 0x1bb41448043136a 0xac64e8071003e))) (q (q (w 0x6433e80730036 0x30742ce83748087 0x282023c87b1136 0x45c129820b0906) (w 0x2c04381d301c2 0x165c2ce83a10216 0x1c402380351176 0x73402180190036)) (q (w 0x17941f286ed193a 0x1cc00d801f0056 0x6400286ed008a 0x1684202801f0296) (w 0x1efc4e38c28806b 0x1a5401a83b1070a 0xae00d80730056 0x7a44c581ed1341))))) (q (q (q (q (w 0x203201ac02b0032 0x1edc2e5811f1712 0x74c37381f70c22 0x2c32f86670b66) (w 0xe7c2cb859d0066 0x1a5435081ed1166 0x1c401a83e50bca 0xac039801b0072)) (q (w 0x6cc4e140338032 0x7c01980438252 0xd41f2801b00e2 0x164c4c4403380e6) (w 0x22ba015c02b0066 0x7c019802b0086 0xd41f2801b00e2 0x1564049402b80e6))) (q (q (w 0x22d40d985388067 0x640f489a10b26 0x1cc01086ed06ba 0x13201ac01f0056) (w 0x10140a58019000a 0x17fc3934043898e 0x161c2c7800b0ae2 0x22dc046883f0956)) (q (w 0xec402188b310f6 0xd5c1db81290782 0xd743768033006a 0xac33b802101f2) (w 0x7c00d807300e2 0x2c5d6807e8057 0x105400f85970b3a 0xac00c80390d42)))) (q (q (q (w 0x223402f807e8067 0x105401980910046 0xe4350802b0296 0x8e00c801f00e6) (w 0x9dc32f80bb0485 0xbd423e8b370bfe 0x1a8400d867b0082 0x165c2ce800b0936)) (q (w 0xb32019c0390032 0x8c01b80358dda 0xf2011c01f000a 0x6401c86a10056) (w 0x1c7c4c440378046 0x64011803712ee 0x164c4bd40238056 0x1cc01086ed0056))) (q (q (w 0x119a01bc023003e 0x15fc13b820b005a 0xcc17a847d079a 0xdc24d85930bfe) (w 0x6c2cb859d0016 0x8c039802f098e 0x3cc09887328017 0x3bc0d9802d8c2a)) (q (w 0x25f44ab88ad0122 0xd7407c84af0296 0x2c0c4d0402f8042 0x4a4016403383d2) (w 0x52c4b1800d1166 0x84376835d01f2 0xbc01980ef1606 0x12bc07c86ed0016)))))))) (q (q (q (q (q (q (q (w 0x7a401580230042 0xe4350801b00e6 0x28ac005c01f0032 0x7e0d288608037) (w 0x5ec438402382f6 0xecc4fa402b83d2 0x14005805d175a 0x28ac0bd802300a6)) (q (w 0x17400c802b07ca 0x21aa011c0050016 0x64005802302f6 0x58c00588628047) (w 0xc2015c019128e 0x2eb460e8c83007e 0x2c156886100a6 0x8c015801902c6))) (q (q (w 0x8c06380348047 0x8e00280190056 0x2c01189ff0075 0x8c0f681588047) (w 0xae00c80050016 0x64005872110d5 0x2c01181590056 0x1b3400c4023800a)) (q (w 0x142d08405098e 0xac0bd80188057 0x17fc0a7402b8046 0x6640fb83c10b7e) (w 0x19dc52a8a1b152a 0xac00c872500de 0x2c002805d0046 0xbe3f089ba805b)))) (q (q (q (w 0x1f9c4dd4031895e 0xffc0f582e9041e 0xdbc0188a1b005a 0x253c39285e5056a) (w 0x2cc01083af0032 0x2c02e84af028a 0x8c01582cf000a 0x2c02e80210dda)) (q (w 0x24a2015c023000a 0x2c00c802d874a 0x17401086ed0056 0xae01180050016) (w 0xac0ac817b0c81 0x174011801b0032 0x5ec00f80050016 0x1ba00dc0190016))) (q (q (w 0x17400c87250b26 0x2c01581590036 0x64005802d000a 0xac4055876a803f) (w 0x20b406188070c26 0x3f42e7808b0dfe 0xf1432382d30bea 0x231417782630266)) (q (w 0x12bc33b83af14aa 0x8c010801f06ba 0x1741f2869510e6 0x7a443885e5000a) (w 0xb600d800b0032 0x1a5409a89c900c5 0x8cc17640338bca 0x18942368647165a))))) (q (q (q (q (w 0x1f0c3f2840b081e 0xcc08289bb0fc6 0xb407681010992 0x164c42b803114aa) (w 0x12bc33b85550a8e 0x7c1ae802b02b2 0x1a5443980230042 0x1794002805d07ca)) (q (w 0x2c00c81e910e2 0x98c160402d8036 0x201438682ef05d6 0xebc0c683a30fba) (w 0x8400f835d0cee 0xf9434a88730046 0x21c42f2800500ba 0x6c005801903d2))) (q (q (w 0x1f942d98bba8063 0x17a43f185bb049e 0x1adc36989bb0bf2 0x534045880f1026) (w 0x8400f835d075e 0x17941f2869510e6 0x19ec00d81e910e2 0x20cc01880ed0032)) (q (w 0x286c26583c30782 0x1402e84af0cee 0xc6011800b005a 0xce32385b3154d) (w 0x1f942e586110341 0xc423489bb0fc6 0x132c1e0803301fa 0x12bc33b8a551436)))) (q (q (q (w 0x1a54010801f06ba 0x21c42f2805d07ca 0x6433d801b03d2 0x8c016859310ae) (w 0x2c002802b02b2 0x17401184af005e 0x640f48871000a 0x56400c87210016)) (q (w 0x6e002800b0056 0x845d886ed1405 0x218c002805d0046 0x64005867b0036) (w 0xae3768158803f 0x6400d85fb1289 0x7c03e86ed003e 0x14005805d0042))) (q (q (w 0x6400f87210046 0x4944cf40058006 0x662c781a28017 0x89c00dc0050011) (w 0x10c4113401f800a 0x26e200fc005003e 0x8e00d80031582 0x5601180030029)) (q (w 0x54016c00503a1 0x261418f807a805f 0x5403281e9004e 0xbc00f88790046) (w 0x8c00a80c7000a 0x7e1c9886c802b 0x8c2011c00310ed 0x3c155402f800a)))))) (q (q (q (q (q (w 0x42007c00500ba 0x11fa008c4e50dda 0x44c00a8011003a 0xc007800512a6) (w 0x1bb400a400f8046 0xc4d389530023 0xc600889a6803b 0x740d381d308fd)) (q (w 0x26b200ec0050006 0xc0412340198032 0xce00e800f0296 0xc4ce858d0061) (w 0x12a018c00312a6 0xf94007801d00e2 0x26b401389830062 0xcc49e8001000e))) (q (q (w 0x140018011134e 0x2b04000c00312a6 0x766238000801f 0x7428780111329) (w 0x2522008c00f0002 0x2007c011001e 0x7f2008c00503a2 0x85415a86470c92)) (q (w 0x143c015403187ca 0x3c2728015003a 0x1bb401e401d8002 0x7434d801505b2) (w 0x76000800f0022 0x7b400e86ed1341 0x7600081e9002a 0x7400a81ed02c1)))) (q (q (q (w 0xb644a640158002 0x41958862803b 0x2514008801d000a 0x3c00081e9004e) (w 0x3e00a8929002a 0x14007831f0001 0x3e00189528003 0x140868667020d)) (q (w 0x26e4004899c8023 0x26444a986ed0042 0x5600180050002 0x760a8829506d9) (w 0x9e002800114f1 0x8402e800906e1 0x5400286af004e 0x75459b814e8057))) (q (q (w 0xcac00a4033800a 0xae0158aad000a 0x1400081691325 0x845fd8064806b) (w 0x114a01ac015006a 0xcbc3ab85bf08be 0x27cc4c9875d0472 0xde00280010b42)) (q (w 0x261201cc3c11675 0x2dba01dc0050012 0x1c4004813b173a 0x1940e6802d0076) (w 0x2600280370042 0x14004882512a9 0x2aec03880388013 0x7442df85430756))))) (q (q (q (q (w 0x17f411c8757065e 0x24c4497893f0eba 0x52c00080350012 0x2600280150056) (w 0x7201ac00114f9 0x1074070813d078e 0x46002808f0022 0xcc064865f175d)) (q (w 0x10b40cc4033800a 0x1f543f880f701ce 0x6d4143801d05ba 0x311c0088033114e) (w 0x252409783fb0d36 0x1a5c016821517f6 0x19cc2a786ed129a 0x2ad420281e9006a))) (q (q (w 0x4600480150056 0xd600281d10029 0x672009c14b0025 0xfe438e82690ea2) (w 0x1cd407b89cb0eca 0x2d6400e8af90e62 0x8540388697024e 0x4c5b380050bca)) (q (w 0x75c01a82d91292 0x25144a3894f129a 0x2436581e90dda 0x168400a802b0022) (w 0x260048ab50002 0x2642008c02100c9 0x401380138006 0x7600281d4802b)))) (q (q (q (w 0x81a013c00505b5 0x1418f402b800a 0xde0028304806b 0xdc2003c005000d) (w 0x141954039800a 0xf6002808e8077 0x90201fc005034d 0x1405c4041800a)) (q (w 0x11600281068087 0x269a002c005017d 0x6c00540478006 0x2e00a80390042) (w 0xe601780091611 0x21b40a4802d10ed 0x24017886f0072 0x313c4d3402f802a))) (q (q (w 0xe600481590006 0xabc024c2f508fd 0xd241b181af075a 0x2b4c4e587a9004a) (w 0xec2c988b9070e 0x15401840258002 0x1a5c01d89830bca 0xc02e8215004a)) (q (w 0x2c01780390b1a 0x2c01d821e8017 0x2e00080390b1a 0x21da012c0091612) (w 0xc201cc149188e 0xe450185e50146 0x21bc012886d0292 0x54004802f0016))))))) (q (q (q (q (q (w 0x7a4023400b8d2e 0x5600580091342 0x5401d800b0031 0x7a401140158006) (w 0x2e005801510e2 0x52c459800d1739 0x1e9c4bd80710b36 0x744a5802d042a)) (q (w 0x269c0f489a10016 0x602006c0090006 0xcc2ce85970056 0x5634d83871166) (w 0x5400ccc91060d 0xb410a82d912f6 0x268434b82011126 0x2624097867303d2))) (q (q (w 0x26544a580010012 0xc4d3800d0022 0x2c00480011312 0x261a00ac58d001b) (w 0xb4253401d8412 0x161c0214023807e 0x1ce41ed8851039e 0x144d68b150fce)) (q (w 0x26744c1812f095e 0x4011802d1322 0x3643ac8018800b 0x44c8899d025e) (w 0x6638f80050166 0x260c16c80991359 0x112c4584023933a 0x164c45883870882)))) (q (q (q (w 0x25e44cb8071042a 0x25a4122402583d2 0x7416c8593115a 0x7609780b30002) (w 0x25f42c983031169 0x8c0f48025003a 0x5400180050032 0x87a002c00d0016)) (q (w 0x11da00cc94d03d2 0x87c016869b05b2 0x2c00689490002 0x5400c8015000a) (w 0x160068001000a 0x229401484630389 0x24a425785931266 0x24dc49988610f12))) (q (q (w 0xbe401d802d188e 0x24d4001893d03d2 0x2400080051262 0xb3400880d6800b) (w 0xd240d685f08013 0x12bc00486730296 0x104002400b933a 0x260018008801b)) (q (w 0x26e2008c0010025 0xc06980030036 0x38402281ac802b 0x5200cc005004e) (w 0xd400240158b1a 0x5c1664015802a 0x1bb400a801f0002 0x21da00bc01502b2))))) (q (q (q (w 0x7c0088149006e 0xd400b8005002a 0x540524017800a 0x7600180488037) (w 0x245403386210485 0x163c14b800d08fe 0x7600e8003094a 0x4a44c1846305cd)) (q (w 0xf40bb8614803f 0x2c00f801d0032 0xc4d686ed134e 0x19cc0528129095e) (w 0x1c00080130012 0x5c0a58015000a 0x60028035001a 0x1e00280350035))) (q (w 0xc00880d30041 0xc45c8593000e 0x3c00280350002 0x5006a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h44 h64 h92 h96 h111 h114 h116 h120 h127
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2612836 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u114 Z922 114),Z1814,(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨Z180,Z3943,Z180,Z180⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z479,Z4023,Z479,Z479⟩,Z1341,Z2253,Z3326⟩,⟨⟨Z690,Z4109,Z690,Z690⟩,Z1554,Z2379,Z3559⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,Z971,(R Z1865 u116 116),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z293,Z3963,Z293,Z293⟩,(R u85 Z1157 85),Z2052,(R u121 Z3029 121)⟩,⟨⟨Z513,Z4044,Z513,Z513⟩,(R u92 Z1428 92),Z2270,Z3388⟩,⟨⟨(R Z748 u47 47),Z4134,(R Z748 u47 47),(R Z748 u47 47)⟩,(R u127 Z1599 127),Z2435,Z3608⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3898,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1016,(R u101 Z1895 101),(R u57 Z2923 57)⟩,⟨⟨Z375,Z3983,Z375,Z375⟩,(R u120 Z1215 120),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨Z550,(R Z4065 u96 96),Z550,Z550⟩,(R u85 Z1481 85),(R u101 Z2322 101),Z3454⟩,⟨Z790,Z1712,(R (R u114 Z2591 114) u116 116),Z3653⟩⟩,⟨⟨⟨Z150,Z3924,Z150,Z150⟩,(R u85 Z1068 85),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨Z459,Z4000,Z459,Z459⟩,(R u121 Z1274 121),Z2168,Z3209⟩,⟨⟨Z613,Z4084,Z613,Z613⟩,Z1515,Z2359,Z3508⟩,⟨Z821,Z1770,Z2655,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u114 Z929 114),Z1822,(R u114 Z2796 114)⟩,⟨⟨Z185,Z3947,Z185,Z185⟩,Z1129,Z2022,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z491,Z4028,Z491,Z491⟩,(R Z1363 u28 28),Z2258,Z3335⟩,⟨⟨Z719,Z4115,Z719,Z719⟩,Z1561,(R u111 Z2412 111),Z3566⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3865,(R u65 Z64 65),(R u65 Z64 65)⟩,Z983,(R Z1870 u116 116),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z308,Z3967,Z308,Z308⟩,(R u85 Z1168 85),(R u120 Z2056 120),(R u121 Z3039 121)⟩,⟨⟨Z519,(R Z4050 u96 96),Z519,Z519⟩,(R u92 Z1435 92),Z2274,Z3412⟩,⟨⟨Z777,Z4139,Z777,Z777⟩,(R u64 Z1621 64),(R u111 Z2462 111),Z3614⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3904,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1027,(R u37 Z1906 37),(R u57 Z2928 57)⟩,⟨⟨Z403,(R Z3987 u96 96),Z403,Z403⟩,(R u120 Z1227 120),Z2135,(R u121 Z3150 121)⟩,⟨⟨Z560,(R Z4069 u96 96),Z560,Z560⟩,(R u85 Z1490 85),Z2336,Z3467⟩,⟨Z794,(R Z1737 u50 50),Z2604,Z3661⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,(R u21 Z1077 21),Z1958,(R u121 Z2945 121)⟩,⟨⟨Z465,Z4007,Z465,Z465⟩,Z1305,(R (R Z2192 u44 44) u47 47),(R u64 Z3276 64)⟩,⟨⟨Z622,Z4090,Z622,Z622⟩,Z1519,Z2366,Z3515⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,(R u37 (R u21 Z2710 21) 37),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,Z943,(R Z1843 u44 44),Z2806⟩,⟨⟨Z247,Z3951,Z247,Z247⟩,(R u21 Z1133 21),(R u120 Z2043 120),(R u57 Z3002 57)⟩,⟨⟨Z500,(R Z4035 u96 96),Z500,Z500⟩,Z1367,Z2262,Z3345⟩,⟨⟨Z723,Z4121,Z723,Z723⟩,(R Z1577 u63 63),(R u111 Z2417 111),Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3872,(R u65 Z69 65),(R u65 Z69 65)⟩,Z990,(R u37 Z1879 37),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z331,Z3971,Z331,Z331⟩,Z1187,(R u57 Z2070 57),(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z525,Z4054,Z525,Z525⟩,(R (R u92 Z1442 92) u96 96),(R u37 Z2285 37),Z3432⟩,⟨⟨Z781,Z4156,Z781,Z781⟩,(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3915,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1046 21),(R u37 Z1910 37),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z420 1),Z3992,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),(R Z2141 u44 44),(R u64 Z3174 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4074 u96 96),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1501,Z2342,Z3491⟩,⟨Z798,Z1753,Z2619,Z3689⟩⟩,⟨⟨⟨Z161,Z3933,Z161,Z161⟩,(R u21 Z1081 21),(R u101 Z1985 101),(R u57 Z2950 57)⟩,⟨⟨Z471,Z4013,Z471,Z471⟩,(R Z1312 u28 28),(R Z2196 u47 47),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨Z645,Z4098,Z645,Z645⟩,Z1536,Z2370,Z3522⟩,⟨(R u85 (R u65 Z868 65) 85),Z1796,(R u101 (R u85 Z2736 85) 101),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,Z1849,(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z286,Z3958,Z286,Z286⟩,(R u21 Z1144 21),Z2048,(R u57 Z3015 57)⟩,⟨⟨Z504,Z4039,Z504,Z504⟩,Z1393,Z2266,Z3372⟩,⟨⟨Z736,Z4127,Z736,Z736⟩,(R u127 Z1595 127),(R u127 (R u111 Z2425 111) 127),Z3579⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u28 28),(R u101 Z1890 101),(R u57 Z2917 57)⟩,⟨⟨Z353,Z3978,Z353,Z353⟩,Z1196,(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,(R u21 Z1456 21),(R u111 (R u101 Z2313 101) 111),Z3439⟩,⟨⟨Z786,Z4165,Z786,Z786⟩,(R u101 (R u65 Z1692 65) 101),(R u114 Z2586 114),Z3641⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3920,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z440 65),Z3996,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1256,Z2164,(R Z3205 u128 128)⟩,⟨⟨(R u92 Z603 92),Z4080,(R u92 Z603 92),(R u92 Z603 92)⟩,Z1511,Z2348,Z3500⟩,⟨Z807,(R u114 Z1757 114),(R Z2642 u116 116),Z3710⟩⟩,⟨⟨⟨Z174,Z3938,Z174,Z174⟩,(R u85 Z1104 85),(R u101 Z1996 101),(R u121 Z2973 121)⟩,⟨⟨Z475,(R Z4019 u96 96),Z475,Z475⟩,(R u92 Z1326 92),Z2220,Z3321⟩,⟨⟨Z675,Z4104,Z675,Z675⟩,Z1546,Z2374,Z3539⟩,⟨Z894,Z1801,Z2753,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u114 Z924 114),Z1817,(R u120 Z2793 120)⟩,⟨⟨Z182,Z3944,Z182,Z182⟩,(R u85 Z1110 85),Z2011,(R u121 Z2978 121)⟩,⟨⟨Z480,Z4024,Z480,Z480⟩,Z1353,Z2255,Z3327⟩,⟨⟨Z694,Z4111,Z694,Z694⟩,Z1556,Z2381,Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,(R Z1867 u116 116),(R u120 Z2842 120)⟩,⟨⟨(R Z294 u69 69),Z3964,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1159 85),(R u120 Z2053 120),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z515,Z4045,Z515,Z515⟩,(R u92 Z1429 92),Z2271,Z3390⟩,⟨⟨(R Z749 u47 47),Z4135,(R Z749 u47 47),(R Z749 u47 47)⟩,(R Z1600 u96 96),(R u64 Z2449 64),Z3609⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3900,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u92 Z1020 92),(R u101 Z1898 101),(R u57 Z2925 57)⟩,⟨⟨Z377,Z3984,Z377,Z377⟩,(R u120 Z1218 120),(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨⟨Z554,(R Z4066 u96 96),Z554,Z554⟩,(R u85 Z1482 85),Z2329,Z3456⟩,⟨Z791,Z1723,(R u114 Z2592 114),Z3656⟩⟩,⟨⟨⟨Z151,(R Z3925 u96 96),Z151,Z151⟩,(R u85 Z1073 85),(R u101 Z1939 101),(R u121 Z2941 121)⟩,⟨⟨Z460,Z4003,Z460,Z460⟩,Z1288,Z2169,(R Z3210 u128 128)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,Z1516,Z2361,Z3509⟩,⟨(R Z826 u96 96),Z1771,Z2656,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z930,(R Z1839 u44 44),(R u114 Z2797 114)⟩,⟨⟨Z186,Z3948,Z186,Z186⟩,(R u21 Z1130 21),Z2029,(R u121 Z2982 121)⟩,⟨⟨Z492,Z4031,Z492,Z492⟩,(R Z1364 u28 28),Z2259,Z3337⟩,⟨⟨Z720,Z4117,Z720,Z720⟩,Z1565,(R u111 Z2413 111),Z3568⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,Z985,(R u37 Z1873 37),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z320,Z3968,Z320,Z320⟩,(R u85 Z1170 85),(R u120 Z2057 120),(R u121 Z3040 121)⟩,⟨⟨Z520,Z4051,Z520,Z520⟩,(R u92 Z1436 92),Z2275,Z3424⟩,⟨⟨Z778,Z4149,Z778,Z778⟩,(R u64 Z1626 64),(R u111 Z2466 111),Z3615⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3906,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u92 Z1029 92),(R u37 Z1907 37),(R u57 Z2929 57)⟩,⟨⟨Z404,(R Z3988 u96 96),Z404,Z404⟩,(R Z1229 u96 96),(R Z2138 u44 44),Z3158⟩,⟨⟨Z565,(R Z4070 u96 96),Z565,Z565⟩,(R u85 Z1493 85),Z2339,Z3470⟩,⟨Z795,Z1749,Z2615,Z3665⟩⟩,⟨⟨⟨Z158,Z3929,Z158,Z158⟩,(R u21 Z1078 21),(R u37 Z1959 37),Z2946⟩,⟨⟨Z466,Z4008,Z466,Z466⟩,(R Z1309 u28 28),(R (R Z2193 u44 44) u47 47),(R u64 Z3277 64)⟩,⟨⟨(R Z642 u5 5),Z4092,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1524,Z2367,Z3517⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u37 (R u21 Z2716 21) 37),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,(R Z1844 u44 44),Z2825⟩,⟨⟨Z258,Z3952,Z258,Z258⟩,(R u21 Z1140 21),(R u120 Z2045 120),(R u57 Z3003 57)⟩,⟨⟨Z501,Z4036,Z501,Z501⟩,(R u92 Z1369 92),Z2263,Z3351⟩,⟨⟨Z724,Z4122,Z724,Z724⟩,(R Z1579 u63 63),(R u127 (R u111 Z2418 111) 127),Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,(R u37 Z1885 37),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z333,Z3972,Z333,Z333⟩,Z1188,(R u57 Z2074 57),(R (R Z3099 u116 116) u128 128)⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,(R (R u92 Z1445 92) u96 96),(R u37 Z2296 37),Z3433⟩,⟨⟨Z783,Z4157,Z783,Z783⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3632⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3916,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1048 21),(R u37 Z1911 37),(R u121 Z2933 121)⟩,⟨⟨(R u1 Z421 1),Z3993,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),Z2142,Z3183⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4076 u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1503,Z2345,Z3495⟩,⟨Z803,(R u114 Z1754 114),Z2636,Z3694⟩⟩,⟨⟨⟨Z163,Z3934,Z163,Z163⟩,(R u21 Z1082 21),(R u111 (R u101 Z1986 101) 111),(R u57 Z2952 57)⟩,⟨⟨Z472,Z4014,Z472,Z472⟩,Z1313,Z2198,Z3317⟩,⟨⟨Z647,Z4099,Z647,Z647⟩,Z1543,Z2371,Z3524⟩,⟨(R u85 (R u65 Z873 65) 85),Z1797,(R u101 (R u85 Z2742 85) 101),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,Z1851,(R u120 Z2838 120)⟩,⟨⟨Z287,Z3959,Z287,Z287⟩,(R u21 Z1145 21),(R u120 Z2049 120),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z505,Z4040,Z505,Z505⟩,(R u92 Z1422 92),Z2267,Z3375⟩,⟨⟨Z741,Z4128,Z741,Z741⟩,Z1596,(R u127 (R u111 Z2427 111) 127),Z3598⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3892,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u28 28),(R u101 Z1891 101),(R u57 Z2918 57)⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,Z1199,(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨⟨Z533,Z4060,Z533,Z533⟩,(R u21 Z1462 21),(R u111 (R u101 Z2316 101) 111),Z3445⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R (R u114 Z2588 114) u116 116),Z3642⟩⟩,⟨⟨⟨Z141,Z3921,Z141,Z141⟩,(R u85 Z1060 85),(R u101 Z1933 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),Z2165,(R Z3206 u128 128)⟩,⟨⟨(R u92 Z607 92),Z4081,(R u92 Z607 92),(R u92 Z607 92)⟩,Z1512,Z2353,Z3501⟩,⟨Z810,(R u114 Z1758 114),(R Z2644 u116 116),Z3713⟩⟩,⟨⟨⟨Z176,Z3940,Z176,Z176⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z476,Z4020,Z476,Z476⟩,(R u92 Z1328 92),Z2250,Z3322⟩,⟨⟨Z678,Z4105,Z678,Z678⟩,(R Z1547 u96 96),Z2375,Z3543⟩,⟨Z897,Z1808,(R (R Z2776 u50 50) u56 56),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u114 Z925 114),Z1818,(R u120 Z2794 120)⟩,⟨⟨Z183,Z3945,Z183,Z183⟩,(R u85 Z1111 85),Z2016,(R u121 Z2979 121)⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,Z1355,Z2256,Z3328⟩,⟨⟨Z695,Z4112,Z695,Z695⟩,Z1558,(R u111 Z2409 111),Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,(R Z1868 u116 116),(R u127 Z2849 127)⟩,⟨⟨Z300,Z3965,Z300,Z300⟩,(R u85 Z1166 85),(R u120 Z2054 120),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z516,Z4047,Z516,Z516⟩,(R u92 Z1430 92),Z2272,Z3399⟩,⟨⟨(R u111 Z757 111),Z4136,(R u111 Z757 111),(R u111 Z757 111)⟩,Z1608,(R u64 Z2451 64),Z3610⟩⟩,⟨⟨⟨Z113,Z3901,Z113,Z113⟩,(R u92 Z1023 92),(R u101 (R Z1904 u69 69) 101),(R u57 Z2926 57)⟩,⟨⟨Z400,Z3985,Z400,Z400⟩,(R u120 Z1221 120),Z2112,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z555,(R Z4067 u96 96),Z555,Z555⟩,(R u85 Z1484 85),Z2330,Z3458⟩,⟨Z792,Z1727,(R (R u114 Z2593 114) u116 116),Z3658⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,Z1294,Z2170,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z619,Z4086,Z619,Z619⟩,Z1517,Z2362,Z3512⟩,⟨Z830,Z1773,Z2657,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R Z1840 u44 44),(R u114 Z2798 114)⟩,⟨⟨Z187,Z3949,Z187,Z187⟩,(R u21 Z1131 21),(R Z2034 u56 56),Z2999⟩,⟨⟨Z495,Z4032,Z495,Z495⟩,(R Z1365 u28 28),Z2260,Z3339⟩,⟨⟨Z721,Z4118,Z721,Z721⟩,Z1570,(R u127 (R u111 Z2414 111) 127),Z3569⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,Z988,(R u37 Z1875 37),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R Z323 u5 5),Z3969,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1171 85),Z2064,(R u121 Z3041 121)⟩,⟨⟨Z521,Z4052,Z521,Z521⟩,(R u92 Z1440 92),Z2276,Z3425⟩,⟨⟨Z779,Z4151,Z779,Z779⟩,(R Z1627 u28 28),Z2472,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3908,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1038 u116 116),(R u37 Z1908 37),(R u121 Z2930 121)⟩,⟨⟨Z405,Z3990,Z405,Z405⟩,Z1235,(R Z2139 u44 44),(R u64 Z3161 64)⟩,⟨⟨Z566,(R Z4072 u96 96),Z566,Z566⟩,Z1496,Z2340,Z3471⟩,⟨Z796,(R u114 Z1750 114),Z2616,Z3668⟩⟩,⟨⟨⟨Z159,Z3930,Z159,Z159⟩,(R u21 Z1079 21),(R u37 Z1961 37),(R u57 Z2947 57)⟩,⟨⟨Z469,Z4011,Z469,Z469⟩,(R Z1310 u28 28),(R Z2194 u44 44),(R u64 Z3280 64)⟩,⟨⟨(R Z643 u5 5),Z4093,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1532,Z2368,Z3519⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R u37 (R u21 Z2719 21) 37),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,Z1845,(R (R Z2827 u56 56) u63 63)⟩,⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1141 21),Z2046,(R u57 Z3013 57)⟩,⟨⟨Z502,Z4037,Z502,Z502⟩,(R u92 Z1372 92),Z2264,Z3352⟩,⟨⟨Z725,Z4124,Z725,Z725⟩,Z1591,(R u127 (R u111 Z2420 111) 127),Z3577⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1005,(R u37 (R Z1888 u5 5) 37),(R u57 Z2914 57)⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,Z1193,(R u57 Z2076 57),Z3105⟩,⟨⟨Z530,Z4056,Z530,Z530⟩,(R (R u92 Z1446 92) u96 96),(R u111 (R u101 Z2304 101) 111),Z3436⟩,⟨⟨Z784,Z4158,Z784,Z784⟩,(R u37 (R u1 Z1677 1) 37),(R Z2511 u50 50),Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1050 21),(R u37 Z1912 37),(R u121 Z2934 121)⟩,⟨⟨Z429,Z3994,Z429,Z429⟩,(R u57 Z1248 57),(R Z2143 u44 44),Z3194⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4077 u96 96),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1507,Z2346,Z3496⟩,⟨Z804,(R u114 Z1755 114),Z2639,Z3707⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,Z1102,(R u101 Z1987 101),(R u57 Z2953 57)⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,(R Z1314 u28 28),(R u111 Z2201 111),Z3318⟩,⟨⟨(R Z670 u69 69),Z4100,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1544,Z2372,Z3528⟩,⟨(R u85 (R u65 Z875 65) 85),Z1798,(R u101 (R u85 Z2745 85) 101),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z962,Z1855,(R u120 Z2839 120)⟩,⟨⟨Z288,Z3961,Z288,Z288⟩,Z1154,Z2050,(R u121 Z3027 121)⟩,⟨⟨Z506,Z4041,Z506,Z506⟩,(R u92 Z1423 92),Z2268,Z3384⟩,⟨⟨Z745,Z4130,Z745,Z745⟩,(R u127 Z1597 127),(R u127 (R u111 Z2428 111) 127),Z3604⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3895,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),(R u101 Z1892 101),(R u57 Z2921 57)⟩,⟨⟨Z366,Z3981,Z366,Z366⟩,(R Z1205 u56 56),(R u121 Z2100 121),(R Z3129 u63 63)⟩,⟨⟨Z542,Z4062,Z542,Z542⟩,(R u21 Z1467 21),(R u111 (R u101 Z2317 101) 111),Z3446⟩,⟨Z788,(R u101 (R u65 Z1703 65) 101),(R (R u114 Z2589 114) u116 116),Z3651⟩⟩,⟨⟨⟨Z148,Z3922,Z148,Z148⟩,(R u85 Z1064 85),(R u101 Z1934 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z450 65),Z3998,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1268 121),Z2166,(R Z3207 u128 128)⟩,⟨⟨(R u92 Z610 92),Z4082,(R u92 Z610 92),(R u92 Z610 92)⟩,Z1513,Z2356,Z3505⟩,⟨Z816,Z1760,(R Z2645 u116 116),Z3715⟩⟩,⟨⟨⟨Z177,Z3941,Z177,Z177⟩,(R u85 Z1107 85),(R u111 (R u101 Z1998 101) 111),(R u121 Z2975 121)⟩,⟨⟨Z477,Z4021,Z477,Z477⟩,Z1331,Z2251,Z3323⟩,⟨⟨Z684,Z4107,Z684,Z684⟩,(R Z1548 u96 96),Z2377,Z3546⟩,⟨(R Z906 u50 50),Z1811,(R u120 (R u114 Z2790 114) 120),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u114 Z927 114),Z1819,(R u120 Z2795 120)⟩,⟨⟨Z184,(R Z3946 u96 96),Z184,Z184⟩,(R u85 Z1112 85),Z2020,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z489,Z4027,Z489,Z489⟩,(R Z1362 u28 28),Z2257,Z3331⟩,⟨⟨Z697,Z4114,Z697,Z697⟩,Z1559,(R u127 (R u111 Z2411 111) 127),Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R u65 Z63 65),(R u65 Z63 65)⟩,Z982,(R Z1869 u116 116),(R u127 Z2850 127)⟩,⟨⟨Z305,(R Z3966 u96 96),Z305,Z305⟩,(R u85 Z1167 85),Z2055,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z518,Z4048,Z518,Z518⟩,(R u92 Z1434 92),Z2273,Z3403⟩,⟨⟨(R u111 Z763 111),Z4138,(R u111 Z763 111),(R u111 Z763 111)⟩,Z1609,(R (R Z2457 u44 44) u47 47),Z3613⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3903 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 Z1026 92),Z1905,(R u57 Z2927 57)⟩,⟨⟨Z401,Z3986,Z401,Z401⟩,(R u120 Z1224 120),Z2117,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z557,(R Z4068 u96 96),Z557,Z557⟩,(R u85 Z1488 85),Z2335,Z3465⟩,⟨Z793,(R Z1735 u50 50),Z2594,Z3660⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,Z1076,Z1957,(R u121 Z2943 121)⟩,⟨⟨Z463,Z4006,Z463,Z463⟩,Z1296,(R (R Z2191 u44 44) u47 47),(R (R u127 Z3259 127) u128 128)⟩,⟨⟨Z621,Z4089,Z621,Z621⟩,Z1518,Z2365,Z3514⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,Z2667,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,(R Z1842 u44 44),Z2799⟩,⟨⟨Z188,Z3950,Z188,Z188⟩,(R u21 Z1132 21),(R Z2035 u56 56),(R u57 Z3001 57)⟩,⟨⟨Z498,Z4034,Z498,Z498⟩,(R Z1366 u28 28),Z2261,Z3341⟩,⟨⟨Z722,Z4119,Z722,Z722⟩,(R Z1575 u63 63),(R u127 (R u111 Z2416 111) 127),Z3570⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3871,(R u65 Z68 65),(R u65 Z68 65)⟩,Z989,(R u37 Z1876 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z326 u5 5),Z3970,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1182,(R u57 Z2067 57),Z3052⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,(R (R u92 Z1441 92) u96 96),(R u37 Z2284 37),Z3428⟩,⟨⟨Z780,Z4152,Z780,Z780⟩,Z1659,Z2474,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3909,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1044 21),(R u37 Z1909 37),(R u121 Z2931 121)⟩,⟨⟨(R u1 Z408 1),Z3991,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R Z2140 u44 44),(R u64 Z3162 64)⟩,⟨⟨Z567,(R Z4073 u96 96),Z567,Z567⟩,Z1500,Z2341,Z3488⟩,⟨Z797,(R u114 Z1752 114),Z2618,Z3670⟩⟩,⟨⟨⟨Z160,Z3931,Z160,Z160⟩,(R u21 Z1080 21),(R u37 Z1971 37),(R u57 Z2949 57)⟩,⟨⟨Z470,Z4012,Z470,Z470⟩,(R Z1311 u28 28),(R (R Z2195 u44 44) u47 47),(R u64 Z3283 64)⟩,⟨⟨(R Z644 u5 5),Z4097,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1533,Z2369,Z3521⟩,⟨(R u85 (R u65 Z862 65) 85),Z1788,(R u37 (R u21 Z2720 21) 37),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,Z1846,(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z284,Z3955,Z284,Z284⟩,(R u21 Z1143 21),(R u120 Z2047 120),(R u57 Z3014 57)⟩,⟨⟨Z503,Z4038,Z503,Z503⟩,(R u92 Z1375 92),Z2265,Z3359⟩,⟨⟨Z727,Z4126,Z727,Z727⟩,(R u127 Z1592 127),(R u127 (R u111 Z2424 111) 127),Z3578⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,(R Z1010 u28 28),(R u101 Z1889 101),(R u57 Z2916 57)⟩,⟨⟨(R Z352 u69 69),Z3975,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1194,(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,(R u21 Z1449 21),(R u101 Z2310 101),Z3437⟩,⟨⟨Z785,Z4159,Z785,Z785⟩,(R u37 (R u1 Z1678 1) 37),(R u121 (R u114 Z2516 114) 121),Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3919,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1057 21),(R u37 Z1915 37),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z434 65),Z3995,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),Z2154,Z3204⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4079,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1510,Z2347,Z3498⟩,⟨Z805,Z1756,(R Z2641 u116 116),Z3708⟩⟩,⟨⟨⟨Z173,Z3937,Z173,Z173⟩,(R u85 Z1103 85),(R u111 (R u101 Z1995 101) 111),(R u57 Z2956 57)⟩,⟨⟨Z474,Z4018,Z474,Z474⟩,(R u92 Z1325 92),(R u111 Z2203 111),Z3319⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,Z1545,Z2373,Z3534⟩,⟨Z883,Z1799,(R u101 (R u85 Z2746 85) 101),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,Z1857,(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z289,Z3962,Z289,Z289⟩,(R u85 Z1156 85),(R u120 Z2051 120),(R u121 Z3028 121)⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,(R u92 Z1424 92),Z2269,Z3385⟩,⟨⟨(R Z747 u47 47),Z4131,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u127 Z1598 127),(R u111 Z2430 111),Z3606⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3897,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1015 u28 28),(R u101 Z1894 101),(R u57 Z2922 57)⟩,⟨⟨Z370,Z3982,Z370,Z370⟩,(R Z1206 u56 56),(R u121 Z2102 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,(R u85 Z1475 85),(R u101 Z2320 101),Z3452⟩,⟨Z789,(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2590 114) u116 116),Z3652⟩⟩,⟨⟨⟨Z149,Z3923,Z149,Z149⟩,(R u85 Z1066 85),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨Z455,Z3999,Z455,Z455⟩,(R u121 Z1271 121),Z2167,(R Z3208 u128 128)⟩,⟨⟨(R u92 Z611 92),Z4083,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1514,Z2358,Z3506⟩,⟨Z818,Z1765,Z2646,Z3716⟩⟩,⟨⟨⟨Z179,Z3942,Z179,Z179⟩,(R u85 Z1108 85),(R u111 (R u101 Z1999 101) 111),(R u121 Z2976 121)⟩,⟨⟨Z478,Z4022,Z478,Z478⟩,Z1339,Z2252,Z3325⟩,⟨⟨Z689,Z4108,Z689,Z689⟩,Z1553,Z2378,Z3547⟩,⟨(R Z908 u50 50),Z1813,(R u120 (R u114 Z2791 114) 120),Z3773⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2723159 : Store4 := (node (node (node (node (node (lf 1106053) (lf 999917328870719638) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 16980484269) (lf 15100813457) (lf 15100813457)) (node (lf 12282405043) (lf 3359031) (lf 12282405043) (lf 12282405043)) (lf 1630403)) (node (node (lf 13355901063) (lf 14832738461) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 1153052362061512880) (lf 1368103) (lf 1368103)) (node (lf 101717107974313) (lf 14362632278) (lf 101717107974313) (lf 101717107974313)) (lf 127008023109831)) (node (node (lf 1237015) (lf 9371950412022486253726) (lf 1237015) (lf 1237015)) (node (lf 8560118009301034123400) (lf 16577650871) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 139101174472877) (lf 123157516910646) (lf 139101174472877) (lf 139101174472877)) (lf 14832771277)) (node (node (lf 12349341846) (lf 9076870068535266394278) (lf 12349341846) (lf 12349341846)) (node (lf 12819226791) (lf 9445881521099733975230) (lf 12819226791) (lf 12819226791)) (node (lf 140200551768223) (lf 15772418144) (lf 140200551768223) (lf 140200551768223)) (lf 15101206733))) (node (node (node (lf 1597575) (lf 794711) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 17114718439) (lf 1368227) (lf 1368227)) (node (lf 103366442524850) (lf 3539303) (lf 103366442524850) (lf 103366442524850)) (lf 15369609413)) (node (node (lf 1122439) (lf 140202833862875) (lf 1122439) (lf 1122439)) (node (lf 8486285992611741450374) (lf 2023603) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12953526441) (lf 2064547) (lf 12953526441) (lf 12953526441)) (lf 127557309087940)) (node (node (lf 14429642899) (lf 1013431976714698912) (lf 14429642899) (lf 14429642899)) (node (lf 1532079) (lf 17114816731) (lf 1532079) (lf 1532079)) (node (lf 7084401006900703232156) (lf 15302393920) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 13758931085)) (node (node (lf 981886983952629915) (lf 15638257833) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1450033) (lf 8658083905) (lf 1450033) (lf 1450033)) (node (lf 9371810785588483047582) (lf 2064612) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 1794259))) (node (node (node (lf 11074084997) (lf 9224371956933029675162) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 16040714415) (lf 99517413531813) (lf 99517413531813)) (node (lf 1499191) (lf 123154966773776) (lf 1499191) (lf 1499191)) (lf 15369609413)) (node (node (lf 1187977) (lf 123710025097375) (lf 1187977) (lf 1187977)) (node (lf 1333091880732491784) (lf 1859795) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1548349) (lf 16912810024) (lf 1548349) (lf 1548349)) (lf 127557309071496)) (node (node (lf 14429642887) (lf 15504023779) (lf 14429642887) (lf 14429642887)) (node (lf 15906250925) (lf 1153060609606910172) (lf 15906250925) (lf 15906250925)) (node (lf 69823350956063) (lf 1867971) (lf 69823350956063) (lf 69823350956063)) (lf 14966972615)) (node (node (lf 35736342749213) (lf 1908905) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953460911) (lf 17249067233) (lf 12953460911) (lf 12953460911)) (node (lf 11806492703664705601568) (lf 17047715966) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 14698569875))) (node (node (node (lf 10134560903) (lf 15101305037) (lf 10134560903) (lf 10134560903)) (node (lf 125906229502117) (lf 17248886961) (lf 125906229502117) (lf 125906229502117)) (node (lf 9076653869361651925158) (lf 123155906297886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15503843527)) (node (node (lf 7674638247921714299016) (lf 140202699579599) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318121808009) (lf 17114783975) (lf 97318121808009) (lf 97318121808009)) (node (lf 139100906021021) (lf 15033860192) (lf 139100906021021) (lf 139100906021021)) (lf 1925327)) (node (node (lf 7896026205551422750854) (lf 1062977070778040484) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15906349229) (lf 2089087) (lf 15906349229) (lf 15906349229)) (node (lf 140200686117039) (lf 16913186902) (lf 140200686117039) (lf 140200686117039)) (lf 14966972559)) (node (node (lf 12953329823) (lf 16980484325) (lf 12953329823) (lf 12953329823)) (node (lf 12953460909) (lf 17249050817) (lf 12953460909) (lf 12953460909)) (lf 9445602264933595545776) (lf 14765670596)))) (node (node (node (node (lf 1335429) (lf 1108007568553951382) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 139104127590605) (lf 15101075617) (lf 15101075617)) (node (lf 12550840499) (lf 3522871) (lf 12550840499) (lf 12550840499)) (lf 1728707)) (node (node (lf 7305658333200028598407) (lf 16980353181) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540153895) (lf 1153051262549885104) (lf 56628540153895) (lf 56628540153895)) (node (lf 12416639157) (lf 15033720928) (lf 12416639157) (lf 12416639157)) (lf 118211393151111)) (node (node (lf 47832447049751) (lf 123710025212065) (lf 47832447049751) (lf 47832447049751)) (node (lf 8560118009301034107016) (lf 17114833147) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 139100905971885) (lf 15302311990) (lf 139100905971885) (lf 139100905971885)) (lf 15906513101)) (node (node (lf 12349259912) (lf 15638257893) (lf 12349259912) (lf 12349259912)) (node (lf 16040452263) (lf 9445881521099197104318) (lf 16040452263) (lf 16040452263)) (node (lf 7084410014100092207262) (lf 16913268832) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1843409))) (node (node (node (lf 1335443) (lf 14967087323) (lf 1335443) (lf 1335443)) (node (lf 1466531) (lf 16040911055) (lf 1466531) (lf 1466531)) (node (lf 101167217918116) (lf 3449251) (lf 101167217918116) (lf 101167217918116)) (lf 1876165)) (node (node (lf 9731907717) (lf 123710025195679) (lf 9731907717) (lf 9731907717)) (node (lf 8486322024707295297670) (lf 2056419) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12819341499) (lf 17046986878) (lf 12819341499) (lf 12819341499)) (lf 114362498449544)) (node (node (lf 10671546503) (lf 1153045214564941984) (lf 10671546503) (lf 10671546503)) (node (lf 1053944579064430754) (lf 17114816699) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 9298023808194401632412) (lf 16913006656) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 14027448519)) (node (node (lf 1286173) (lf 1908965) (lf 1286173) (lf 1286173)) (node (lf 35737416572945) (lf 8657838145) (lf 35737416572945) (lf 35737416572945)) (node (lf 9371806279240076607646) (lf 17047519358) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1728659))) (node (node (node (lf 13221568645) (lf 15101305051) (lf 13221568645) (lf 13221568645)) (node (lf 125905692598437) (lf 9372022478413690945710) (lf 125905692598437) (lf 125905692598437)) (node (lf 170428463505446) (lf 16912613392) (lf 170428463505446) (lf 170428463505446)) (lf 15369543813)) (node (node (lf 1384585) (lf 140202833862815) (lf 1384585) (lf 1384585)) (node (lf 97318121824421) (lf 1859763) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115557187765) (lf 12886376512) (lf 106115557187765) (lf 106115557187765)) (lf 1695949)) (node (node (lf 14429905047) (lf 8634112179769926238370) (lf 14429905047) (lf 14429905047)) (node (lf 12684992677) (lf 1153060609606910140) (lf 12684992677) (lf 12684992677)) (node (lf 106115691405495) (lf 2064579) (lf 106115691405495) (lf 106115691405495)) (lf 16040714439)) (node (node (lf 35736342749201) (lf 1941739) (lf 35736342749201) (lf 35736342749201)) (node (lf 11879702673) (lf 17249067201) (lf 11879702673) (lf 11879702673)) (lf 11806492703664705503264) (lf 14765670596))) (node (node (node (lf 13355786375) (lf 16980386013) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 1153052362330144976) (lf 125906229436549) (lf 125906229436549)) (node (lf 9076653869361651925142) (lf 16912728094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 13893165191)) (node (node (lf 7674638256168252850312) (lf 122609976598687) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 128104447385737) (lf 17114783959) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115557138605) (lf 1867956) (lf 106115557138605) (lf 106115557138605)) (lf 1794243)) (node (node (lf 12416458903) (lf 1044961022799544484) (lf 12416458903) (lf 12416458903)) (node (lf 11879702695) (lf 1720445434923302974) (lf 11879702695) (lf 11879702695)) (node (lf 105015911309471) (lf 139652339056726) (lf 105015911309471) (lf 105015911309471)) (lf 1712335)) (node (node (lf 15100813471) (lf 15906676941) (lf 15100813471) (lf 15100813471)) (node (lf 11879686289) (lf 141304224555201) (lf 11879686289) (lf 11879686289)) (lf 9445602264933595545760) (lf 1802436)))) (node (node (node (node (lf 1597573) (lf 1108003719927611542) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 139104127590573) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12148170899) (lf 3375425) (lf 12148170899) (lf 12148170899)) (lf 1859779)) (node (node (lf 1122313) (lf 9298167940976811278492) (lf 1122313) (lf 1122313)) (node (lf 96218610196615) (lf 2056439) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953526453) (lf 1867939) (lf 12953526453) (lf 12953526453)) (lf 127008023044231)) (node (node (lf 10671546515) (lf 141302345474209) (lf 10671546515) (lf 10671546515)) (node (lf 1433773) (lf 16980599003) (lf 1433773) (lf 1433773)) (node (lf 139100905971869) (lf 16912924726) (lf 139100905971869) (lf 139100905971869)) (lf 14832738501)) (node (node (lf 12349341832) (lf 15638257893) (lf 12349341832) (lf 12349341832)) (node (lf 16040583343) (lf 9445881518900173848766) (lf 16040583343) (lf 16040583343)) (node (lf 9371810785588751548574) (lf 139653010145376) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15101206673))) (node (node (node (lf 1597587) (lf 16846135515) (lf 1597587) (lf 1597587)) (node (lf 1859747) (lf 17114718415) (lf 1859747) (lf 1859747)) (node (lf 103366241173668) (lf 3359103) (lf 103366241173668) (lf 103366241173668)) (lf 1613957)) (node (node (lf 11342520453) (lf 123710025162959) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 2056403) (lf 1384489) (lf 1384489)) (node (lf 12685107379) (lf 123156577386536) (lf 12685107379) (lf 12685107379)) (lf 127556637982856)) (node (node (lf 14429708439) (lf 1153045214564843680) (lf 14429708439) (lf 14429708439)) (node (lf 11879686309) (lf 141304224522429) (lf 11879686309) (lf 11879686309)) (node (lf 35738356211743) (lf 14362894422) (lf 35738356211743) (lf 35738356211743)) (lf 14966989007)) (node (node (lf 1302559) (lf 15638241449) (lf 1302559) (lf 1302559)) (node (lf 106114751783081) (lf 17249067261) (lf 106114751783081) (lf 106114751783081)) (node (lf 1581121) (lf 16913317990) (lf 1581121) (lf 1581121)) (lf 14698602707))) (node (node (node (lf 13221601413) (lf 16980353243) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 16040960233) (lf 99517145063557) (lf 99517145063557)) (node (lf 170428463505430) (lf 123155772080156) (lf 170428463505430) (lf 170428463505430)) (lf 1630279)) (node (node (lf 918828892453707908) (lf 140202699612375) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 92919941079177) (lf 1728691) (lf 92919941079177) (lf 92919941079177)) (node (lf 139101174472891) (lf 1597620) (lf 139101174472891) (lf 139101174472891)) (lf 1679555)) (node (node (lf 118208171532435) (lf 130307766132933) (lf 118208171532435) (lf 118208171532435)) (node (lf 11611185293) (lf 1153060609606779068) (lf 11611185293) (lf 11611185293)) (node (lf 140200686117051) (lf 17047249022) (lf 140200686117051) (lf 140200686117051)) (lf 13893165199)) (node (node (lf 35736342732817) (lf 1958123) (lf 35736342732817) (lf 35736342732817)) (node (lf 106114751766697) (lf 141304358772929) (lf 106114751766697) (lf 106114751766697)) (lf 106115557105825) (lf 1802450))) (node (node (node (lf 10134610055) (lf 15101304989) (lf 10134610055) (lf 10134610055)) (node (lf 8412490009117514285188) (lf 1153052362330144944) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9076626847213796245654) (lf 1474723) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15503909063)) (node (node (lf 7674638256168252833928) (lf 140202699514015) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 6789194545579406164104) (lf 17114783927) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 106115557138589) (lf 2064564) (lf 106115557138589) (lf 106115557138589)) (lf 1925339)) (node (node (lf 12416376969) (lf 196819494158374) (lf 12416376969) (lf 12416376969)) (node (lf 12819243183) (lf 9445881521099734106334) (lf 12819243183) (lf 12819243183)) (node (lf 140200551866551) (lf 15302656096) (lf 140200551866551) (lf 140200551866551)) (lf 15101206735)) (node (node (lf 12953329821) (lf 15906676909) (lf 12953329821) (lf 12953329821)) (node (lf 12953460905) (lf 3547567) (lf 12953460905) (lf 12953460905)) (lf 9445602263833815416992) (lf 1761367)))) (node (node (node (node (lf 1335431) (lf 1108007568553853078) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 9298226494919463764140) (lf 1351843) (lf 1351843)) (node (lf 846777897163571364) (lf 3440961) (lf 846777897163571364) (lf 846777897163571364)) (lf 1679557)) (node (node (lf 11342520455) (lf 69825364418591) (lf 11342520455) (lf 11342520455)) (node (lf 8486322024707362447522) (lf 2023635) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12416622761) (lf 1925283) (lf 12416622761) (lf 12416622761)) (lf 8486466157489704943750)) (node (node (lf 12282159251) (lf 1153045214564942032) (lf 12282159251) (lf 12282159251)) (node (lf 1532077) (lf 16980598971) (lf 1532077) (lf 1532077)) (node (lf 139100905906333) (lf 123158187999296) (lf 139100905906333) (lf 139100905906333)) (lf 15906480325)) (node (node (lf 120407060603027) (lf 1908967) (lf 120407060603027) (lf 120407060603027)) (node (lf 8781505959783715618958) (lf 2105473) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9371810785588751483038) (lf 1925348) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1761491))) (node (node (node (lf 873787397950718084) (lf 14832853147) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 17114718383) (lf 1351717) (lf 1351717)) (node (lf 103366442524836) (lf 3383707) (lf 103366442524836) (lf 103366442524836)) (lf 15369543813)) (node (node (lf 1122437) (lf 140202833862863) (lf 1122437) (lf 1122437)) (node (lf 1333091880732508168) (lf 2056371) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12685107355) (lf 15302197288) (lf 12685107355) (lf 12685107355)) (lf 127557309087880)) (node (node (lf 12282159239) (lf 1153045214430625952) (lf 12282159239) (lf 12282159239)) (node (lf 12685025453) (lf 139104127525053) (lf 12685025453) (lf 12685025453)) (node (lf 69823350956087) (lf 15033983072) (lf 69823350956087) (lf 69823350956087)) (lf 16040730831)) (node (node (lf 1318945) (lf 15638241449) (lf 1318945) (lf 1318945)) (node (lf 11879702697) (lf 141304359002305) (lf 11879702697) (lf 11879702697)) (node (lf 11806208975238779502624) (lf 17047576702) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 14430134419))) (node (node (node (lf 13221798021) (lf 14832853149) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 15906709681) (lf 125906229469349) (lf 125906229469349)) (node (lf 1396149973036613654) (lf 16912711708) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14430101703)) (node (node (lf 113809185431687) (lf 140202699612319) (lf 113809185431687) (lf 113809185431687)) (node (lf 128104447402149) (lf 1126035161941164210) (lf 128104447402149) (lf 128104447402149)) (node (lf 139100906021045) (lf 14362771542) (lf 139100906021045) (lf 139100906021045)) (lf 1695939)) (node (node (lf 118208171532423) (lf 1062977070778040516) (lf 118208171532423) (lf 118208171532423)) (node (lf 15906218149) (lf 1153060608667254972) (lf 15906218149) (lf 15906218149)) (node (lf 106115691372719) (lf 15302574166) (lf 106115691372719) (lf 106115691372719)) (lf 16040845519)) (node (node (lf 10805829777) (lf 1925347) (lf 10805829777) (lf 10805829777)) (node (lf 11879686313) (lf 17249050849) (lf 11879686313) (lf 11879686313)) (lf 141300197728417) (lf 1720516))) (node (node (node (lf 11208417415) (lf 16980353229) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 1153052362329948336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115288719541) (lf 1597603) (lf 106115288719541) (lf 106115288719541)) (lf 14430036103)) (node (node (lf 945853788618670227) (lf 8265145767599913156766) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8560081976655523119240) (lf 16577781975) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 139101174472885) (lf 17047126142) (lf 139101174472885) (lf 139101174472885)) (lf 1053962173398220994)) (node (node (lf 10738647176) (lf 9076870068535266394310) (lf 10738647176) (lf 10738647176)) (node (lf 16040468655) (lf 9445881521099734106302) (lf 16040468655) (lf 16040468655)) (node (lf 140200551833775) (lf 126458870415456) (lf 140200551833775) (lf 140200551833775)) (lf 14027448465)) (node (node (lf 15100813469) (lf 16980484301) (lf 15100813469) (lf 15100813469)) (node (lf 7084346957107568115856) (lf 3424553) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1614019) (lf 1108007568553951430)))))
set_option maxRecDepth 65536 in
private def p2723159 : Prog := (q (q (q (q (q (q (q (q (w 0xdce038814d02e1 0x32a1bac1010235 0x4220aac15502b2 0x8e40ff4159824a) (w 0xc3c18043778576 0xd401b80388603 0xab416e4037837e 0x7a40fa4039854e)) (q (w 0xdee15681f486f3 0xb0c168437d85a2 0xc36187830c86ff 0x80610082a7040d) (w 0x7da103c22d032e 0x78c123430f831a 0x8e0cf80228703 0xb4a1c1c18703e5))) (q (q (w 0xc0418243858586 0xaa61548108870f 0x7ea07ac0f50195 0x78c1274389830e) (w 0xe360cf800e8717 0x46a1c7c1e703e9 0x51416a4391857a 0xe4e11181f4828b)) (q (w 0x7ea066c0cd0195 0x32a1cac1870442 0x6041c6415d82ba 0xe5e1628210871b) (w 0x8ce03d82330499 0xa6a149c1d30525 0x19c1084399838e 0x1f4032406783e2)))) (q (q (q (w 0x9c407e80c08423 0x5c61c381708737 0x17a106c20d056d 0x5c408940318062) (w 0x62c12d4171829e 0xb7616182dc84b7 0xbfa1cec1430195 0x4dc1ce42ff8616)) (q (w 0xa0e14182568617 0x4e609c81470195 0x4240ad80d30195 0x51e08083750216) (w 0xa1c15080d10535 0x36c0bc40d18536 0x70c143415b81c2 0xc0a0e1c29d0542))) (q (q (w 0x34c08442fd85fa 0xa1614282588607 0xb7a1cec14d022d 0x79c101439f8586) (w 0xe8601980648407 0x45a069c0d30295 0x7da1c3c173070e 0x54416d43a383ce)) (q (w 0x8b40ff4227844e 0xe9607c817c85b7 0x42a1d3c1e30361 0xe921d4c0650022) (w 0x77412643a58276 0xeb601780648757 0x42c084812b01a5 0xebe13c82d281a7))))) (q (q (q (q (w 0x43c08180dd0199 0x42a066c17d0212 0x37c16f417d8566 0x59e095816681bf) (w 0x46414782890151 0x572054c2bd05be 0x3240a5411982be 0x26e04d810a82bb)) (q (w 0x4041ba80e10239 0x59e1ba816702bf 0x192159c3030215 0x4641ba4245848a) (w 0x57c0a3816685bf 0xb7a0a3c1010212 0x62c04e415f857a 0x7d20b3c10b03ee))) (q (q (w 0x4d406542df8436 0x4c0fb41358282 0xabc13982d28283 0x4fc0bd8109019a) (w 0xb8c15282e4819b 0x4040828058854b 0x29e04480a680b3 0x94a0d3c181034d)) (q (w 0x2240554185830a 0x94e13982868157 0x27a04ec0870139 0x9d4149409f810e) (w 0x846092821084eb 0xda143c0430739 0x6dc00740378012 0x60e0c1800e836f)))) (q (q (q (w 0x3a0bfc17f001d 0x6d400741818302 0x6ee0dd800e836b 0x3a149c351001d) (w 0xd5400742e386a6 0xc0e1a6800e85cb 0x3a1a6c34f001d 0x340df400f866a)) (q (w 0xc7e18f81be801b 0x6fa002c005037d 0xc9c18f40098012 0x6160468184837f) (w 0xb8a149c3250525 0xcac17242e38652 0xc0e190830285cb 0x3a18fc3230699))) (q (q (w 0x401b400f863a 0x2400281828003 0x7ac01c828d006f 0xc9c1178036864f) (w 0x7ac0f4827304fe 0xde10d81f506fa 0x7ec0f5818d0305 0x6c2193c21b03ea)) (q (w 0x78c19ac26b0316 0x78c0c781b0869b 0x10c08a418f84d6 0x9f40a54043829a) (w 0x43c08582590206 0x5f6136809702fa 0x9f6114822f0011 0x4221a7c0d905a9)))))) (q (q (q (q (q (w 0xabc16582b30296 0xb2e08c83908297 0xd460f18271035d 0xdc21a9c0950215) (w 0x774123435585d2 0x7ac0bf4247845e 0xe4616182e086eb 0xb521cec1030211)) (q (w 0x72401a43b1858e 0x7260cb8376806b 0xb921bbc21f0705 0xb961b780050012) (w 0x7fa177c2ef0709 0x4220cec2bf033a 0xb7208fc101023e 0x4fc08f438385da))) (q (q (w 0x21c00b817e823f 0x7dc0e282248767 0x6060068180876b 0xc3c08282b302cd) (w 0x456180811482cf 0xb4a0cec1e70339 0xa0416943b7858e 0xeca1dcc0cb0616)) (q (w 0xbf418443bb8012 0xdbc00682e485fb 0x3e407880ca85cb 0x22c043810681e3) (w 0x65c0cf818081f3 0x6060f3830e820f 0x3420c2c2770309 0x87c1bf419f851a)))) (q (q (q (w 0xa9c0fa430984fe 0xef611a81fe86df 0xeaa1dfc18b0139 0x3240b442318462) (w 0x7440d3416582ca 0xbd41d2815482d3 0xeae15e839e874b 0x2721e0c2f705a1)) (q (w 0x35e16980d704f2 0xb42169c21b03f5 0xa40c143c384f2 0x18400c8064878b) (w 0xefe0c683be878f 0x7ea1e4c1e70409 0x62c0f943cb877e 0xf2e1e5810a879b))) (q (q (w 0x43c08481050765 0xf3e14782a48767 0x63a1e8c18d03f5 0x66412f418f805e) (w 0x49c04b810e8333 0xf4e0c381f684bf 0x4241d982b503ed 0x1f603e806087ab)) (q (w 0x7da1ebc2bf0409 0xf6e0f383d98316 0xa921eec03300c5 0xc21efc28d047a) (w 0xed40fa407780ee 0xf860758172876b 0x15c0d1c1a30401 0xf8e0c5825680af))))) (q (q (q (q (w 0xb521f2c1e706ed 0x14402f43e7855a 0x62c0fd43e98052 0xfb60f383cc87d7) (w 0x12408281ef007d 0xede13c83b6807f 0x68a1a8c03306a1 0x7ac1ec41a380a2)) (q (w 0x104012805e87df 0x7340e782a4804b 0xfc603d8240839f 0x6a21f9c1db0541) (w 0x65c0ed826b0316 0xfde148829c87eb 0x80a0e4c1e70391 0x95a101c2c100a6))) (q (q (w 0xbb416843f98562 0x7ca1fdc2c304f2 0x40408543fd8436 0xae01581aa87ff) (w 0xbc40d981dd033d 0x3b607680f4833f 0x6c40e9801b034d 0x4641d540f58352)) (q (w 0x36409580ca8233 0xef206cc2d505a2 0xea0d4c2bb03da 0x33201dc1e50102) (w 0x6ae09282fb0106 0xe7a0d9c2b50215 0xe820e9c2890572 0x7ac0b341ed8106)))) (q (q (q (w 0xb4614683f282cf 0xbee10d83e705bd 0x9321d5c1cd049d 0xb7a1dec08103ca) (w 0xbb40e943e783ce 0x91e178824683a7 0x52a1f9c21506f1 0x2c0b3414b8586)) (q (w 0x67e0dc819e82cf 0xf2a01bc2f1006d 0x341dd41b98566 0x88c1bd81448777) (w 0xa040a182d6828b 0xd4c15a830e8287 0x8940fc437b824a 0x6ee0da81bb02fe))) (q (q (w 0x1920fcc0a50179 0x30205cc1750172 0x2e609280b90066 0x30606580e30385) (w 0x9c07681f90195 0x4141da81bb037a 0x4cc09e808b056a 0x43c085813b027e)) (q (w 0x6ea071c37b024a 0x6f406040ed8306 0x5dc07681eb076a 0x21c1bd813f0266) (w 0x2dc0598091012e 0x18c00f80650422 0x25e09280e3016a 0x4241d983a300b1))))))) (q (q (q (q (q (q (w 0x18c03c801f012e 0x38c09280b500ca 0x5fc013839a803f 0x42415a810503ee) (w 0x38c043837b024a 0x2ec1cd4027803e 0x38c00f80270172 0xeac125401f824a)) (q (w 0x6400d8200804f 0xae0c6802a8033 0xc7a04bc26b04b5 0xd8400680050012) (w 0x31406481488167 0x2de1318260816b 0xf8a05cc3c707a9 0xd9c135827704e6))) (q (q (w 0x2be05180ae8177 0x182060c1ed003d 0x2aa026c079009a 0x2ae06180bd04d2) (w 0x32a05ec02905c5 0x4740a981570112 0xd12044c0bb0236 0xba41a540c38246)) (q (w 0x3b6092810e81c7 0xae41288289016d 0x46e02782e2816f 0xacc043815f008e) (w 0x30c08083ff0136 0xcf41b4834506e2 0xaac12b409b8176 0x4ee1318256823b)))) (q (q (q (w 0x49404183a502f5 0x94409d41538176 0x55605d81548277 0x2065c0bb0195) (w 0x2ec09c40018176 0x34605d80d08273 0xc2a09ac0bb0269 0x2ec0a341578176)) (q (w 0x57e05d82ca828f 0x22002c0bb0009 0x2ec00640098176 0x5d605d827c801b) (w 0xe920bbc0bb0771 0x2ec078417b8176 0x41e05d810681e3 0x46206cc0bb01b1))) (q (q (w 0x2ec1dd41198176 0x6ee02282e28177 0x332007c005001d 0xb8a066c13f01f2) (w 0xbc411941bd801a 0xcc13883a68387 0x34004800e83db 0x5860b083ce801f)) (q (w 0x6f600280090379 0x7e604580870215 0x3de07780f70195 0x8fa05fc271017e) (w 0x75e1c8839f03ae 0xb4208dc11b0689 0x9e408e421184e2 0x51a08ec3c304da))))) (q (q (q (q (w 0x22608082b30112 0x32a049c0930509 0x42408781030122 0x6ee02581ba8123) (w 0x552119c2810195 0xa2c150423f8502 0x2ec0ed82a28497 0x95c16280f10312)) (q (w 0xebc1db82ab04b2 0xa0a05dc26b04f2 0x76c12542578312 0x66614581988497) (w 0x30200ac0150069 0x99c0cc4035824a 0x24607c80908183 0x51a07cc2f502a5))) (q (q (w 0x1ec118414783f2 0xb5c163823282a7 0xa44150419985aa 0x3d414d423183b6) (w 0x8ce01481ae81eb 0x44e08982fd04b9 0x2da12cc1370739 0x33205bc1d301c2)) (q (w 0x242066c083024a 0xec4065409182ae 0x7ac1c940e182ae 0xb0c1a7837e84bb) (w 0x944132825a84c3 0xddc15683c084a3 0x340bf425b84fe 0x64c0c881bf0012)))) (q (q (q (w 0x85410f800e8323 0x60c0bf83fc84cb 0x24002800d037e 0x93c01383f303c2) (w 0x272013c2f70436 0xad40bb830f018a 0x43c0848259055e 0x4fc09280bb8176)) (q (w 0xfe41ec4177803e 0x78613c818b04d6 0x7ce10a81e903e5 0x8fe177823f02f1) (w 0x93e09480330735 0x2340df81e9056d 0x4b415b408b8116 0xfec13081850292))) (q (q (w 0x74c0eb821503d2 0x33c14f412d8586 0x58a067c1cd0502 0x6420a4c0c5018e) (w 0x4761e1811d058a 0xce20b1c083004d 0x74e0b181918412 0xaf408c80cf05b9)) (q (w 0x86c12340cf851a 0x4641bc800e8233 0xccc174833f0612 0x64410d81d305ce) (w 0xf0c15683cc801f 0x5de19181768233 0x5820c8c20906b9 0x77c1884161847a)))))) (q (q (q (q (q (w 0x5bc07480eb053e 0x5341438301060a 0x28c0b0831900e2 0x2dc067835f0682) (w 0x4c40ab80b3051e 0xc241fd8385042a 0x5dc1a382e906ca 0xcb418a819104f2)) (q (w 0x3c0a282090646 0x3c06680b785ce 0x91c045400f85ce 0xdac045c21b006e) (w 0xdf415382ad038e 0x33610d81f505a6 0xb9c06682e90691 0x6e2007c00f016e))) (q (q (w 0x33e10d82df056a 0x2dc10d8119001d 0x9c4118400f85ce 0x9fc08cc0b3016f) (w 0x51607e837d06f2 0xc8c0a281350331 0x2cc07e80b6828b 0xa8205bc21f042a)) (q (w 0x76c12581af04ea 0x4d411f82710066 0x2cc1918129016e 0x82407e821f042a) (w 0x3c173814505ce 0x2940c140b78412 0x2d405f839304ba 0x4b2052c0330192)))) (q (q (q (w 0xb540fe806d06de 0x8dc1cb40b58586 0xc641ef80b303d2 0x364065812f016a) (w 0xf4404f80a50272 0xb5413083090646 0x7a408c409f8586 0x27c07080ef03ea)) (q (w 0x27e184832304c2 0x49c04880ef0421 0x27c10a80b30672 0xba41b283090646) (w 0x3c17380b7068e 0x87c05940918412 0x32a04fc11d042a 0xb1c04980f707ee))) (q (q (w 0x24e13682790556 0x29607e83f70269 0xa740e7812b01ed 0xba41b2828d0536) (w 0x24c1d780a5068e 0x24413c826d013e 0x3c10482e70646 0xdc1bc82e48123)) (q (w 0x24e10d81ed030e 0xc240df82290701 0x86c17380930656 0x1ec1bc82408127) (w 0x7f41c58381013f 0xb9c04982d90436 0xe040e883508127 0x24410d82e70126))))) (q (q (q (q (w 0x6fc0c1400f801e 0x24e0a180e08123 0x7d402f81eb0789 0x1140bf405f87a2) (w 0xf4402f81fb0096 0x17e07980ca808b 0x2e2052c1e10321 0x9bc0d840b3824a)) (q (w 0x95a05ac18b0066 0x69c00483770562 0x2d40f981ad0396 0x90205ac18b0066) (w 0xdc0f482330336 0x78c0fa807b064e 0xbdc10d83810716 0x2de19281fd014a))) (q (q (w 0x2fe05281630691 0xbdc00781710199 0x76407380a10686 0x4c414a82970482) (w 0xdf401b81e902ca 0x7f40fa807b05f6 0xbdc049816d00de 0x86c1c0838b0436)) (q (w 0xbdc05b80bf0676 0x3e0f08325014a 0x3d201bc123019d 0x1be13c818b04d6) (w 0x1bc00780370675 0x7f405282f703c6 0xde10d825a801f 0x1be1c0816906a1)))) (q (q (q (w 0xd44037819b013d 0x9c17b821b0702 0x24c0ba806e8127 0x86c17b80370702) (w 0xde00781fd0322 0x3c0fe826f0169 0x22c1f8400f806e 0xbdc01383810182)) (q (w 0x7a416981870436 0x7d415382ad0562 0x29410d800f03fa 0x9e0f381fe801f) (w 0xde11582130491 0xc12037c18b0525 0x3c19b408b822a 0x27e00783288127))) (q (q (w 0xc0c0f3806f03ed 0x27c00380030016 0x23404380968007 0xc7409281f8800f) (w 0x23610e81fa8017 0x44122801703f5 0x88410b8004802f 0xafc0d082da812f)) (q (w 0x2861ed836a813f 0xf72052c21303e9 0x7ac0fb40b5824e 0xd6c0078370816f) (w 0x35400a40a18142 0x2fe1ce80f0802b 0x1940fa801306e9 0x1fc10e808d078e)))))))) (q (q (q (q (q (q (q (w 0x1ce03983e08027 0x81203fc2190711 0x65c00240c18092 0x73c12640c9820e) (w 0x2360c5808c819b 0x9a067c27b0275 0xfd41324027857e 0xf12049c09307da)) (q (w 0xaec1c140d5805e 0x24e049833a81c3 0x386146823901c1 0xcf2073c1a507ad) (w 0xbb418440938126 0x36407282dc81df 0x36617682c305c2 0x6bc0d3834d033d))) (q (q (w 0x23418b40e583c6 0x236007836906c6 0xc3402182270135 0x832021c3050602) (w 0x57c0a3409b83e2 0x302078c1010566 0x7e404440c183de 0x3c60fc80f08113)) (q (w 0x342067c189019d 0x3140ae40d18732 0x1d603a83e081e7 0x3d61b481930745) (w 0x3f6080812106a5 0x192083c3db06d1 0xbc05e411580f6 0x11e023811a805f)))) (q (q (q (w 0xda205ec34501fa 0x10c1b9813104be 0x3f618b80bd0696 0x344010828901c9) (w 0x9c40f681e306a2 0xbac1aa83630066 0xd2c0be80fd05ce 0x860fe831b024e)) (q (w 0x40c07980f70155 0xb404a8353021e 0xd401081bb0096 0x49c19480bd0222) (w 0x8241b14021816a 0x50415a83a8805b 0x11c1a240358376 0xeb41e382e2808f))) (q (q (w 0x7a41ec404b82ce 0xbc0d881db037a 0xbe067818b07de 0x256028804905c5) (w 0x4c405c80810059 0xc04189830506e6 0x5341c3811701d6 0x1ac010833100e2)) (q (w 0xda4131802e805b 0x10401680a306da 0x8419881bb0636 0x11c035809506b2) (w 0x2dc00a810c805b 0xf400e82e300b2 0xc4c07481e50076 0xdcc03a81730262))))) (q (q (q (q (w 0x174104808b06c6 0x84198802d00b6 0x534038809506b2 0x10402381bb0636) (w 0x204018401580d6 0x53402180750626 0x4941a580c30662 0xdb40478250803b)) (q (w 0xbfc05780b106d2 0x54c14c803a805b 0xac0de83a703aa 0x1741e88219031a) (w 0x79403b80370376 0x94016402b80f6 0x53c03a83070116 0x8741b88355062e))) (q (q (w 0xca40f180450386 0xac18980eb00f6 0xcc4092834b0186 0x7a40524025824e) (w 0xacc01083be8057 0x7ec19480130216 0xe3c1ac81f5056a 0xd5400a801c8027)) (q (w 0x1fc0de8247002b 0xd2c1c783590056 0x9418d8127024a 0xe3c1ac808d0026) (w 0x64c1b4401386c6 0xda2009c1fb0026 0x37407f401d831e 0xa8412a82528043)))) (q (q (q (w 0x5240fb8021053e 0xa341de82a50072 0x860ee82f1045e 0x1fc0de801d002a) (w 0xc6c09381230056 0xc5c092834b004a 0x561b18013043a 0x25200ec0a30225)) (q (w 0x740ca820101ea 0x27c116801d86da 0x53400a835903ce 0x941a583310636) (w 0x6f40618125024e 0x561b1802b00fe 0x1fc0de81110041 0x2a2010c06d0056))) (q (q (w 0x13c069810b002e 0xaf40788101008e 0x52c1948021068a 0x541b18013043a) (w 0x45401a8060802f 0x8600a836300f6 0x20c17a817b0199 0x6f4194822f002e)) (q (w 0x541b1802b00fe 0x12a00bc0210636 0x741a24025802a 0xd6410181e7013e) (w 0xc4c0a880730086 0x204121834b01c6 0x5c1b880250106 0xac03f81bd0662)))))) (q (q (q (q (q (w 0x8418d801306c6 0x20c0be8368802f 0x87400a80170742 0xd62009c3630026) (w 0x4e0098209020e 0x460a080110365 0x2fa00ac0fb00bd 0x4fc05d4017827e)) (q (w 0x7c190812505f2 0xd6404983210356 0x7e09f8092803b 0xe32010c05101cd) (w 0x96164823500ce 0xd5a015c3b30745 0x414086402d801e 0xae0158092805f))) (q (q (w 0xc600480050121 0xf4201ac13d0125 0x1541004037812e 0xee08280928073) (w 0x24a01ec1250125 0x42404940418166 0x11609980928087 0x24a023c1270125)) (q (w 0x40c049404b8246 0x15609b8092809f 0x24a02cc0990125 0xecc049405b823e) (w 0xfe01f809280bb 0x24a02fc0f90125 0xaa404940618112 0x1ae0ac809280cf)))) (q (q (q (w 0x24a036c0ed0125 0x4404940138026 0xbe01780928023 0x1a200bc0170125) (w 0x1241034069841e 0xe3c10c8213001a 0x79c18781b68093 0x12411681a30006)) (q (w 0x86c1098219037a 0x35419a4049871e 0xc2003c3ef000e 0x7a400381c103b6) (w 0x1e1ec83eb07de 0xc60f581e90061 0xd5a038c007065d 0x1a401f4073800e))) (q (q (w 0x1740bf8035008a 0x1341d1838f0016 0x7c112400b807a 0x641e4820b00ce) (w 0x18c03e80830036 0x71401e8051078e 0x10a00cc38f0746 0x440054035803e)) (q (w 0x10a00cc03d0032 0x6400e4045856a 0x2c0c0801c8033 0x18a005c01d00a2) (w 0x2e00c800b007a 0x18c00d80450409 0x1e4020401980a2 0x7615780428037))))) (q (q (q (q (w 0x55406580df02f1 0x10402c81908083 0x19c00e804f05e6 0x21c02f806b007a) (w 0x35a005c00b00da 0x5ac0ad824f061e 0xd40bc82b5009e 0x4c17c801700b6)) (q (w 0x21c01e801d0036 0x4a005c00b00da 0x1c2005c00b003e 0x8ec02b401784e2) (w 0x7601881f68037 0x1c200fc03300e1 0x2b40534031808e 0xd6056809c8067))) (q (q (w 0xc0da81b70039 0x5c0d7401d80de 0x85c0124017803e 0x7e0e480370352) (w 0x182012c00706b9 0x3400e40378096 0xaa002c0050012 0x261c782cd0032)) (q (w 0x364006c2150009 0x6615d80ef01c2 0xc00f83950191 0xec04d83b4803f) (w 0x6141c6801f03ea 0xaec003818103fe 0x674001801903ce 0x79c1e940198092)))) (q (q (q (w 0x8e411a8005003f 0x36c01940058032 0xee00180c88033 0x5a001c0030029) (w 0x3200ac1db032e 0xe400e400d843e 0x63401d823b0036 0xe3c0fb8215001a)) (q (w 0x7200bc3e503ce 0xafc01081a10182 0xb0402980368037 0x640628000806f) (w 0xa401180850066 0xd4017400187d2 0xfc03480c7025e 0x200cc007071e))) (q (q (w 0x7402881a303b2 0x7c0c081db0032 0xe3c10a800d0003 0xe3c00a800c8033) (w 0x88c00940158032 0x60400d4019871e 0x85401881e70002 0x64009838f001a)) (q (w 0xa7c00180848003 0x1541678065039a 0x240158011004e 0x8400d828b0342) (w 0xe4c0068015057e 0x40f3838f0026 0x5c009400180e6 0xdc000800706ae))))))) (q (w 0x824005807305b2 0xe00780128003 0x26003802d06d1 0xd5c1f380010049) (w 0xc0038369000e 0x1400440018142 0x2 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2723159 : (runProg 5 (evenMask 217) (s2723159,get4 s2723159 0) p2723159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h60 h74 h76 h100 h106 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u65 := Z2
  have u85 := Z1043
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u52 := (R u60 (R u58 (R u44 Z3066 44) 58) 60)
  have u69 := Z3894
  have good : Claims4 f s2723159 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z2218 u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z821 76),(R u120 Z2794 120),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨(R u121 Z1265 121),Z3572,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u101 (R u65 Z1698 65) 101)⟩,⟨⟨(R u65 Z129 65),(R u106 Z2373 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,(R u120 Z2910 120),Z936,Z936⟩,⟨Z1422,Z3998,Z1422,Z1422⟩,Z1808⟩,⟨⟨Z512,Z2434,Z512,Z512⟩,⟨Z1040,(R u121 Z3041 121),Z1040,Z1040⟩,⟨Z1541,Z4056,Z1541,Z1541⟩,(R u101 Z1933 101)⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z2642,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u85 Z1166 85),Z3260,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1599,Z4136,Z1599,Z1599⟩,(R u120 Z2051 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u60 (R u44 Z2229 44) 60),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u120 Z2837 120),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1337 u74 74) u122 122),Z3792,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,(R u100 Z1750 100)⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z2411,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z985,(R u121 Z2938 121),Z985,Z985⟩,⟨(R u76 Z1437 76),(R Z4014 u62 62),(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R (R u100 Z1865 100) u108 108)⟩,⟨⟨(R u76 Z542 76),(R Z2483 u108 108),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u85 Z1066 85),(R u121 Z3143 121),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1547,(R Z4071 u50 50),Z1547,Z1547⟩,(R u101 Z1938 101)⟩,⟨⟨(R Z668 u69 69),(R u120 Z2680 120),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1182,(R u60 Z3271 60),Z1182,Z1182⟩,⟨Z1604,(R (R Z4146 u50 50) u62 62),Z1604,Z1604⟩,(R u121 (R u106 Z2096 106) 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2325,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,(R u120 Z2842 120),Z920,Z920⟩,⟨Z1341,Z3909,Z1341,Z1341⟩,(R u106 Z1755 106)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z2417,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u121 Z2942 121),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1500,(R Z4032 u62 62),Z1500,Z1500⟩,(R (R u100 Z1870 100) u108 108)⟩,⟨⟨(R u76 Z547 76),(R u121 Z2516 121),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u85 Z1106 85),(R Z3205 u122 122),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1563,(R Z4088 u50 50),Z1563,Z1563⟩,(R u101 Z1995 101)⟩,⟨⟨Z780,(R u120 (R u100 Z2692 100) 120),Z780,Z780⟩,⟨(R u120 Z1217 120),(R u120 Z3298 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z1629 u28 28),(R Z4167 u62 62),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R u121 Z2109 121)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u106 Z2366 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R u120 Z2903 120),Z927,Z927⟩,⟨Z1389,Z3972,Z1389,Z1389⟩,(R u100 Z1797 100)⟩,⟨⟨Z402,Z2425,Z402,Z402⟩,⟨Z1027,(R u121 Z3036 121),Z1027,Z1027⟩,⟨Z1536,(R Z4041 u26 26),Z1536,Z1536⟩,(R u101 Z1896 101)⟩,⟨⟨Z564,(R Z2589 u122 122),Z564,Z564⟩,⟨(R u85 Z1111 85),Z3211,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1588,(R Z4131 u62 62),Z1588,Z1588⟩,(R u101 Z1999 101)⟩,⟨⟨(R u76 Z809 76),(R u120 Z2790 120),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨(R u120 Z1223 120),(R u120 Z3305 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z1654,(R (R u106 (R Z2168 u74 74) 106) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2219 u108 108),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z822 76),Z2796,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨(R u121 Z1268 121),Z3579,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u101 (R u65 Z1703 65) 101)⟩,⟨⟨Z139,(R u106 Z2374 106),Z139,Z139⟩,⟨Z945,(R u120 Z2911 120),Z945,Z945⟩,⟨(R u76 Z1423 76),Z4000,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z1809⟩,⟨⟨Z531,Z2465,Z531,Z531⟩,⟨Z1041,(R u121 Z3132 121),Z1041,Z1041⟩,⟨Z1544,(R Z4057 u50 50),Z1544,Z1544⟩,(R u101 Z1934 101)⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R u120 Z2674 120),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u85 Z1168 85),Z3261,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1600,(R Z4139 u62 62),Z1600,Z1600⟩,(R u120 (R u100 Z2054 100) 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u101 Z2304 101),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2838 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R (R Z1338 u74 74) u122 122),Z3861,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,(R u106 (R u100 Z1752 100) 106)⟩,⟨⟨(R u100 Z180 100),Z2412,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z988,(R u121 Z2939 121),Z988,Z988⟩,⟨(R u85 Z1475 85),Z4016,(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R (R u100 Z1866 100) u108 108)⟩,⟨⟨(R u76 Z543 76),(R Z2484 u108 108),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z3144 121),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1550,(R Z4077 u62 62),Z1550,Z1550⟩,(R u101 Z1985 101)⟩,⟨⟨Z671,(R u120 (R u100 Z2685 100) 120),Z671,Z671⟩,⟨Z1199,(R u60 Z3283 60),Z1199,Z1199⟩,⟨Z1605,(R Z4147 u50 50),Z1605,Z1605⟩,(R u121 (R u106 Z2100 106) 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u106 Z2356 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,Z2858,Z922,Z922⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z3916 u62 62),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R u106 Z1758 106)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z2418,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1016,(R u121 Z2943 121),Z1016,Z1016⟩,⟨Z1527,(R Z4035 u26 26),Z1527,Z1527⟩,(R u101 Z1889 101)⟩,⟨⟨(R u76 Z548 76),Z2537,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u85 Z1107 85),(R Z3206 u122 122),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1580,(R Z4100 u62 62),Z1580,Z1580⟩,(R u101 Z1996 101)⟩,⟨⟨Z785,(R u101 (R u85 Z2736 85) 101),Z785,Z785⟩,⟨(R u120 Z1218 120),(R u120 Z3299 120),(R u120 Z1218 120),(R u120 Z1218 120)⟩,(R Z1631 u28 28),(R (R (R u106 Z2164 106) u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u106 Z2367 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,(R u120 Z2906 120),Z929,Z929⟩,⟨Z1390,(R Z3979 u62 62),Z1390,Z1390⟩,(R u100 Z1798 100)⟩,⟨⟨Z404,Z2426,Z404,Z404⟩,⟨Z1031,(R u121 Z3037 121),Z1031,Z1031⟩,⟨Z1537,(R (R Z4042 u26 26) u50 50),Z1537,Z1537⟩,(R u101 Z1898 101)⟩,⟨⟨(R u76 Z597 76),(R Z2591 u122 122),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u85 Z1156 85),(R (R Z3234 u59 59) u61 61),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1591,Z4132,Z1591,Z1591⟩,(R u120 (R u100 Z2043 100) 120)⟩,⟨⟨(R u76 Z810 76),(R u120 Z2791 120),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨(R u120 Z1224 120),Z3306,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z1655,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2220 u108 108),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z827,Z2797,Z827,Z827⟩,⟨(R u121 Z1271 121),Z3614,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u101 (R u65 Z1704 65) 101)⟩,⟨⟨Z141,Z2379,Z141,Z141⟩,⟨Z968,(R u121 Z2935 121),Z968,Z968⟩,⟨(R u76 Z1432 76),(R Z4002 u50 50),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z1811⟩,⟨⟨(R u76 Z539 76),Z2477,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u85 Z1060 85),(R u121 Z3137 121),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1545,(R Z4063 u62 62),Z1545,Z1545⟩,(R u101 Z1936 101)⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R u100 Z2676 100),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨(R u85 Z1170 85),Z3262,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1602,Z4140,Z1602,Z1602⟩,(R u120 Z2057 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u101 Z2310 101),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u120 Z2840 120),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1339 u74 74) u122 122),Z3880,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,(R u106 (R u100 Z1753 100) 106)⟩,⟨⟨(R u76 Z181 76),Z2413,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z989,(R u121 Z2940 121),Z989,Z989⟩,⟨(R u85 Z1478 85),Z4025,(R u85 Z1478 85),(R u85 Z1478 85)⟩,(R (R u100 Z1868 100) u108 108)⟩,⟨⟨(R u76 Z545 76),(R Z2486 u108 108),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u85 Z1103 85),Z3200,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1559,Z4084,Z1559,Z1559⟩,(R u101 Z1986 101)⟩,⟨⟨Z724,(R u120 Z2686 120),Z724,Z724⟩,⟨Z1213,(R u120 Z3292 120),Z1213,Z1213⟩,⟨Z1606,(R Z4152 u62 62),Z1606,Z1606⟩,(R u121 Z2102 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u106 Z2361 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z923,(R u120 Z2886 120),Z923,Z923⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z3952,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,Z1765⟩,⟨⟨(R Z298 u69 69),Z2420,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1018,(R u121 Z2944 121),Z1018,Z1018⟩,⟨Z1530,(R Z4037 u26 26),Z1530,Z1530⟩,(R u101 Z1890 101)⟩,⟨⟨Z551,Z2579,Z551,Z551⟩,⟨(R u85 Z1108 85),(R Z3207 u122 122),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1583,Z4102,Z1583,Z1583⟩,(R u101 Z1997 101)⟩,⟨⟨Z791,(R u101 (R u85 Z2742 85) 101),Z791,Z791⟩,⟨Z1219,Z3300,Z1219,Z1219⟩,Z1646,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u106 Z2368 106),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z932,(R u120 Z2907 120),Z932,Z932⟩,⟨Z1391,(R Z3984 u26 26),Z1391,Z1391⟩,(R u100 Z1799 100)⟩,⟨⟨Z405,Z2428,Z405,Z405⟩,⟨Z1036,(R u121 Z3038 121),Z1036,Z1036⟩,⟨Z1538,(R (R Z4048 u26 26) u62 62),Z1538,Z1538⟩,(R u101 Z1901 101)⟩,⟨⟨(R u76 Z599 76),(R (R (R Z2618 u49 49) u52 52) u59 59),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u85 Z1157 85),Z3258,(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1592,(R Z4133 u50 50),Z1592,Z1592⟩,(R u120 Z2045 120)⟩,⟨⟨(R u76 Z815 76),(R u120 Z2792 120),(R u76 Z815 76),(R u76 Z815 76)⟩,⟨(R u120 Z1226 120),Z3339,(R u120 Z1226 120),(R u120 Z1226 120)⟩,Z1658,Z2170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2221 u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2804,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1336 u122 122),Z3616,(R Z1336 u122 122),(R Z1336 u122 122)⟩,(R u106 (R u100 Z1749 100) 106)⟩,⟨⟨(R u76 Z175 76),Z2401,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z984,(R u121 Z2937 121),Z984,Z984⟩,⟨(R u76 Z1434 76),Z4008,(R u76 Z1434 76),(R u76 Z1434 76)⟩,Z1817⟩,⟨⟨(R u76 Z541 76),(R Z2482 u108 108),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u85 Z1062 85),(R u121 Z3138 121),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1546,Z4070,Z1546,Z1546⟩,(R u101 Z1937 101)⟩,⟨⟨Z651,(R u120 (R u100 Z2679 100) 120),Z651,Z651⟩,⟨Z1180,Z3264,Z1180,Z1180⟩,⟨Z1603,(R Z4143 u50 50),Z1603,Z1603⟩,(R u121 (R u106 Z2093 106) 121)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z2311 101),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z883,(R u120 Z2841 120),Z883,Z883⟩,⟨(R (R Z1340 u74 74) u122 122),Z3881,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,(R u100 Z1754 100)⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z2416,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u121 Z2941 121),(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,⟨(R u85 Z1481 85),(R Z4026 u50 50),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R (R u100 Z1869 100) u108 108)⟩,⟨⟨(R u76 Z546 76),(R Z2487 u108 108),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u85 Z1104 85),Z3204,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1560,Z4086,Z1560,Z1560⟩,(R u101 Z1987 101)⟩,⟨⟨Z777,(R u100 Z2689 100),Z777,Z777⟩,⟨(R u120 Z1215 120),Z3294,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R Z1627 u28 28),Z4161,(R Z1627 u28 28),(R Z1627 u28 28)⟩,(R u121 Z2106 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u106 Z2362 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R u120 Z2898 120),Z924,Z924⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z3959 u62 62),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,(R u100 Z1796 100)⟩,⟨⟨Z333,Z2424,Z333,Z333⟩,⟨Z1019,(R (R u121 Z2945 121) u122 122),Z1019,Z1019⟩,⟨Z1533,(R Z4040 u26 26),Z1533,Z1533⟩,(R u101 Z1894 101)⟩,⟨⟨Z556,(R Z2588 u122 122),Z556,Z556⟩,⟨(R u85 Z1109 85),(R Z3210 u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1584,(R Z4125 u50 50),Z1584,Z1584⟩,(R u101 Z1998 101)⟩,⟨⟨(R u76 Z808 76),(R u101 (R u85 Z2745 85) 101),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨(R u120 Z1221 120),(R u120 Z3304 120),(R u120 Z1221 120),(R u120 Z1221 120)⟩,Z1648,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u106 Z2372 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,(R u120 Z2909 120),Z934,Z934⟩,⟨Z1421,Z3992,Z1421,Z1421⟩,(R u100 Z1800 100)⟩,⟨⟨(R Z455 u74 74),Z2430,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1038,(R u121 Z3039 121),Z1038,Z1038⟩,⟨Z1539,(R Z4049 u26 26),Z1539,Z1539⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z2641,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u85 Z1159 85),Z3259,(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1597,Z4134,Z1597,Z1597⟩,(R u120 Z2047 120)⟩,⟨⟨(R u76 Z816 76),(R u120 Z2793 120),(R u76 Z816 76),(R u76 Z816 76)⟩,⟨Z1229,Z3510,Z1229,Z1229⟩,(R u101 (R u65 Z1692 65) 101),(R Z2217 u108 108)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2723159 ok2723159)

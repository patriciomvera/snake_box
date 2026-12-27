import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s2695758 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9663963152) (lf 57349) (lf 57349)) (lf 95119098552453) (lf 1925339) (lf 16175194319)) (node (node (lf 756688309946753156) (lf 136350046027806) (lf 756688309946753156) (lf 756688309946753156)) (lf 7449485359) (lf 5704933395) (lf 2072701)) (node (node (lf 117110136348821) (lf 125357211287616) (lf 117110136348821) (lf 117110136348821)) (lf 8120705077) (lf 139103053766813) (lf 3408169)) (node (node (lf 1302559) (lf 16912449643) (lf 1302559) (lf 1302559)) (lf 4362592305) (lf 13134550210374361710628) (lf 3539287))) (node (node (node (lf 1409359877) (lf 86871619387416) (lf 1409359877) (lf 1409359877)) (lf 1433767) (lf 8707854109071898083468) (lf 132507192107217)) (node (node (lf 87420906365063) (lf 14362632278) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688745) (lf 1540295950055694418) (lf 141304224751857)) (node (node (lf 1302675) (lf 1925187) (lf 1302675) (lf 1302675)) (lf 12685107355) (lf 53332690001999) (lf 3424565)) (node (lf 35736342749209) (lf 1597507) (lf 66527500738633) (lf 3424613))) (node (node (node (lf 4764803079) (lf 136349643374616) (lf 4764803079) (lf 4764803079)) (lf 483375) (lf 14966972615) (lf 1007715)) (node (node (lf 1220755) (lf 105564391079976) (lf 1220755) (lf 1220755)) (lf 106114751783057) (lf 1117015867454570708) (lf 3195139)) (node (node (lf 14563942553) (lf 16643981384) (lf 14563942553) (lf 14563942553)) (lf 95507501207548606221221916) (lf 1008928926708908190) (lf 3473729)) (node (lf 88521357631633) (lf 117111747289221) (lf 1117024664621449384) (lf 3457393))) (node (node (node (lf 40134925950981) (lf 131951865233436) (lf 40134925950981) (lf 40134925950981)) (lf 4094009381) (lf 53331750363153) (lf 1745077)) (node (node (lf 83417800140907063963435012) (lf 12080185396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 53332555767885) (lf 3277077)) (node (node (lf 981871590655615122) (lf 138552827412566) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362592315) (lf 141302345441489) (lf 3293515)) (node (lf 123705863905425) (lf 44535120437257) (lf 110016382146554406048989228) (lf 3391869)))) (node (node (node (node (lf 9518817198302440767492) (lf 105562780467216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 6241787981) (lf 1974385)) (node (node (lf 9887797121271134789636) (lf 12080021539) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 11879702695) (lf 51132995625029) (lf 1711436586065690684)) (node (node (lf 7822230220957885309074) (lf 136352327729216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4362412057) (lf 139103322218701) (lf 3522857)) (node (node (lf 86441664369572614550798350) (lf 138555109113976) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115691421857) (lf 16040927399) (lf 3318163))) (node (node (node (lf 9463472261) (lf 98966247473176) (lf 9463472261) (lf 9463472261)) (lf 3288670245) (lf 7449747535) (lf 132507057856721)) (node (node (lf 927837191354310790) (lf 15302156388) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416605713) (lf 14564384967) (lf 141304224686273)) (node (node (lf 14429708423) (lf 16107724912) (lf 14429708423) (lf 14429708423)) (lf 35738222026805) (lf 6510338079) (lf 3211577)) (node (lf 53330676293663) (lf 811075) (lf 66528037642281) (lf 3195245))) (node (node (node (lf 11208302727) (lf 10940022812) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 16040714383) (lf 811059)) (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 1794139) (lf 3350935)) (node (node (lf 17044376608787) (lf 125358553464916) (lf 17044376608787) (lf 17044376608787)) (lf 103916399665309) (lf 1585320401457348688) (lf 3178821)) (node (lf 106113677910169) (lf 1630279) (lf 876643) (lf 3506547))) (node (node (node (lf 40134926082057) (lf 10940039198) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 101553901350691461298487312) (lf 2039929)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (lf 33538661834773) (lf 68725987057693) (lf 3473689)) (node (node (lf 51131384602653) (lf 131956428636256) (lf 51131384602653) (lf 51131384602653)) (lf 4228243487) (lf 9445746397716005126304) (lf 3293521)) (node (lf 1335331) (lf 12101532530700077023240) (lf 132507057823917) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 117657408552976) (lf 1597573) (lf 1597573)) (lf 8412526037914533249156) (lf 7315628109) (lf 62129722695761)) (node (node (lf 112710479126669) (lf 548899) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 1531274456545771540) (lf 1711436585126035516)) (node (node (lf 1253523) (lf 14227767363) (lf 1253523) (lf 1253523)) (lf 1405189058732654632) (lf 121510330736797) (lf 3260715)) (node (lf 12819095707) (lf 106115557105825) (lf 15973810342) (lf 3473761))) (node (node (node (lf 10000375941) (lf 10201137176) (lf 10000375941) (lf 10000375941)) (lf 89464347790445215167578120) (lf 5302181903) (lf 8892402629997261095088)) (node (node (lf 6493974569610265067656) (lf 1925283) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446953) (lf 136903762043093) (lf 141303956119745)) (node (node (lf 1253401) (lf 16913031292) (lf 1253401) (lf 1253401)) (lf 35738221977645) (lf 6376054863) (lf 3178813)) (node (lf 35736342732817) (lf 46734412161093) (lf 16712016101) (lf 3211631))) (node (node (node (lf 1630343) (lf 10469531676) (lf 1630343) (lf 1630343)) (lf 1925295) (lf 62127843434569) (lf 2040037)) (node (node (lf 29139004497941) (lf 11275165736) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 14832853147) (lf 3547567)) (node (node (lf 10404369013426366930962) (lf 136353669906516) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 139101174472885) (lf 1585320401457250336) (lf 3408201)) (node (lf 123708011454623) (lf 12027628456416746422278) (lf 1941613) (lf 3424633))) (node (node (node (lf 92919001325703) (lf 13087522846) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 132506252353741) (lf 16712016089)) (node (node (lf 86321931657349) (lf 136351522422836) (lf 86321931657349) (lf 86321931657349)) (lf 33538661720085) (lf 68725718491165) (lf 3326235)) (node (node (lf 85837127663781805736230924) (lf 15772450916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12953575599) (lf 1876069) (lf 3473749)) (node (lf 1351843) (lf 1695949) (lf 9298240007368016167116) (lf 3408255)))) (node (node (node (node (lf 1335443) (lf 131951059927056) (lf 1335443) (lf 1335443)) (lf 11745435815) (lf 14027432077) (lf 111225344864161882050265136)) (node (node (lf 918828892453732493) (lf 1335368) (lf 918828892453732493) (lf 918828892453732493)) (lf 16040583343) (lf 990910679573102740) (lf 1720442135784439870)) (node (node (lf 14429708441) (lf 15033172035) (lf 14429708441) (lf 14429708441)) (lf 4094124083) (lf 9298167940976408625308) (lf 3326257)) (node (lf 18144022470673) (lf 1153027620231151776) (lf 1908841) (lf 3309923))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (lf 1044928033423917192) (lf 14027448519) (lf 1007735)) (node (node (lf 7674638256168252833928) (lf 16644333688) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494582086001678942224) (lf 136903762043033) (lf 1157563658807279808)) (node (node (lf 1261025489527668744) (lf 15301640264) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 68723839311901) (lf 123710025162959) (lf 3309887)) (node (lf 53328528744465) (lf 55530236715013) (lf 16712016041) (lf 3342703))) (node (node (node (lf 40133315338247) (lf 117658213859356) (lf 40133315338247) (lf 40133315338247)) (lf 1417261) (lf 62127843418185) (lf 2072789)) (node (node (lf 46732801155093) (lf 138549740404776) (lf 46732801155093) (lf 46732801155093)) (lf 7084346957107568115856) (lf 68725987057755) (lf 3375377)) (node (node (lf 102814874558611) (lf 14362173526) (lf 102814874558611) (lf 102814874558611)) (lf 103915996946589) (lf 141302345474265) (lf 3162443)) (node (lf 106113677893777) (lf 963883583311200390) (lf 68727060930637) (lf 3539321))) (node (node (node (lf 92919001391241) (lf 123155906297886) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 1008921229322190992) (lf 8389615707)) (node (node (lf 117108257235077) (lf 12885491776) (lf 117108257235077) (lf 117108257235077)) (lf 1564839) (lf 139103322218715) (lf 3440927)) (node (node (lf 8117288054694580748428) (lf 16107044971) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12819226783) (lf 59930430971941) (lf 3408215)) (node (lf 55528894308389) (lf 1695939) (lf 7584211023) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 10939924496) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 1053962173398220994) (lf 16175194287)) (node (node (lf 1155085) (lf 138549069316126) (lf 1155085) (lf 1155085)) (lf 7449468967) (lf 6107619411) (lf 68727732019261)) (node (node (lf 117110136283269) (lf 12885778496) (lf 117110136283269) (lf 117110136283269)) (lf 3557105689) (lf 123709890928845) (lf 3424553)) (node (node (lf 34636831121423) (lf 16913358972) (lf 34636831121423) (lf 34636831121423)) (lf 4362592289) (lf 13134568224772871192612) (lf 3359067))) (node (node (node (lf 4630585349) (lf 10200834072) (lf 4630585349) (lf 4630585349)) (lf 1368199) (lf 1695823) (lf 132507192107185)) (node (node (lf 96217938927759) (lf 15033172003) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446959) (lf 1540295949585891398) (lf 141304224751841)) (node (node (lf 14429708435) (lf 1597547) (lf 14429708435) (lf 14429708435)) (lf 12819325083) (lf 6510338135) (lf 3473717)) (node (lf 53328528793625) (lf 565315) (lf 66527500738601) (lf 3457381))) (node (node (node (lf 4764852231) (lf 138548666662936) (lf 4764852231) (lf 4764852231)) (lf 10994736881380318609442) (lf 16040714439) (lf 1007699)) (node (node (lf 1269907) (lf 11274838056) (lf 1269907) (lf 1269907)) (lf 132504104607919) (lf 1008925627905638552) (lf 3227907)) (node (node (lf 14563877001) (lf 16912449608) (lf 14563877001) (lf 14563877001)) (lf 106115557187765) (lf 1004422578034032798) (lf 3506497)) (node (lf 106113677910173) (lf 1026937276964839618) (lf 1925227) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 62127843385361) (lf 991351)) (node (node (lf 83418980732527781374738436) (lf 116560312827956) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11289668610479358230546) (lf 68725987057749) (lf 3326229)) (node (node (lf 981886983952621714) (lf 125359358771296) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592303) (lf 9445746397716005191888) (lf 3342667)) (node (lf 123708011454617) (lf 12101532530700077023300) (lf 110016824881924623630434348) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 13087408144) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 7315529805) (lf 62129856946281)) (node (node (lf 86321394720901) (lf 12080930868) (lf 86321394720901) (lf 86321394720901)) (lf 12819243183) (lf 51132995624981) (lf 1711436586065559612)) (node (node (lf 7822230218758660702340) (lf 138551351017536) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 8120705065) (lf 123709890863261) (lf 3162411)) (node (lf 10551960982613844549646) (lf 141300197744829) (lf 15637995687) (lf 3375457))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 2751766537) (lf 5436465167) (lf 132507057660081)) (node (node (lf 82209907429028706310520840) (lf 876579) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446957) (lf 14967038151) (lf 141304224555201)) (node (node (lf 1761439) (lf 16643981379) (lf 1761439) (lf 1761439)) (lf 68723839311931) (lf 6376087639) (lf 3309881)) (node (lf 18143888220177) (lf 1614019) (lf 62129453998121) (lf 3260781))) (node (node (node (lf 13355786375) (lf 92369446043676) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 46731190509587) (lf 117659019165736) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766673) (lf 6376104027) (lf 3416479)) (node (node (lf 32437673631771) (lf 14227955796) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021021) (lf 12986944728738600452128) (lf 3227973)) (node (lf 123705863954585) (lf 47834058006599) (lf 1007723) (lf 3252619))) (node (node (node (lf 79790579942186610048679940) (lf 92369580261406) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686285) (lf 132506252353743) (lf 206716307161192)) (node (node (lf 99516339626131) (lf 12080472116) (lf 99516339626131) (lf 99516339626131)) (lf 4094074917) (lf 68725718556749) (lf 3490073)) (node (node (lf 33537050976269) (lf 136354475212896) (lf 33537050976269) (lf 33537050976269)) (lf 11732417495893935505438) (lf 9445746397715736690848) (lf 3375445)) (node (lf 303139) (lf 12101532530700077006856) (lf 139104396091565) (lf 3539325)))) (node (node (node (node (lf 1204359) (lf 123154966773776) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 7315496973) (lf 62129722499121)) (node (node (lf 112711552868493) (lf 1597475) (lf 112711552868493) (lf 112711552868493)) (lf 11745419407) (lf 1531270608053633044) (lf 1153060608667254972)) (node (node (lf 14429659283) (lf 14228676692) (lf 14429659283) (lf 14429659283)) (lf 1405189058732654616) (lf 139103053717661) (lf 3309867)) (node (lf 8191210140627843104910) (lf 141300197728433) (lf 15570878630) (lf 3490145))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (lf 128104984289447) (lf 7449862223) (lf 9445818464107209818288)) (node (node (lf 7674566190327676371080) (lf 16107044899) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695639569) (lf 119311441764505) (lf 141303419248833)) (node (node (lf 2214797333) (lf 14227767368) (lf 2214797333) (lf 2214797333)) (lf 35738221977629) (lf 6376054815) (lf 3309885)) (node (lf 53328528777233) (lf 55530505183301) (lf 15638241449) (lf 3244399))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (lf 1532067) (lf 44535523123217) (lf 2040021)) (node (node (lf 46731190542357) (lf 15771959336) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 122060556427418) (lf 3383707)) (node (node (lf 87421711769747) (lf 138552693194836) (lf 87421711769747) (lf 87421711769747)) (lf 106115557073053) (lf 1585320401323032608) (lf 3424585)) (node (lf 88521223381137) (lf 12027664488512300269574) (lf 68727060930661) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 10603790366) (lf 84122371432581) (lf 84122371432581)) (lf 15906218149) (lf 123709085556881) (lf 141303956185305)) (node (node (lf 99516339658901) (lf 138550545711156) (lf 99516339658901) (lf 99516339658901)) (lf 11363464594523139899412) (lf 105181121531399715726917660) (lf 3440925)) (node (node (lf 103914654638235) (lf 131956697071716) (lf 103914654638235) (lf 103914654638235)) (lf 12953575583) (lf 59930162520133) (lf 3490133)) (node (lf 1368227) (lf 1679555) (lf 8855504637150434525356) (lf 3441023)))) (node (node (node (node (lf 1597587) (lf 136349106503696) (lf 1597587) (lf 1597587)) (lf 11342766215) (lf 13758931085) (lf 13577312605488242360368)) (node (node (lf 17043571204103) (lf 14227767331) (lf 17043571204103) (lf 17043571204103)) (lf 16040452239) (lf 1761367) (lf 1720442135247568958)) (node (node (lf 1253511) (lf 15033983072) (lf 1253511) (lf 1253511)) (lf 4094124059) (lf 1826911) (lf 3309875)) (node (lf 35736342749213) (lf 9445602264933595480224) (lf 66528037642341) (lf 3342691))) (node (node (node (lf 13221798021) (lf 10201423896) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957384) (lf 14966989007) (lf 974947)) (node (node (lf 1204243) (lf 16912449571) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 123709622493337) (lf 1157561459784024256)) (node (node (lf 10268876937) (lf 876616) (lf 10268876937) (lf 10268876937)) (lf 68723570810925) (lf 123710025162911) (lf 3350935)) (node (lf 53330676293657) (lf 55531042086981) (lf 132506789388457) (lf 3375473))) (node (node (node (lf 40134925950983) (lf 123155772080156) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 44535388905489) (lf 2072757)) (node (node (lf 46731190509573) (lf 105565196386356) (lf 46731190509573) (lf 46731190509573)) (lf 8855301943827497320616) (lf 68725718605909) (lf 3522833)) (node (node (lf 120407060603027) (lf 15772336214) (lf 120407060603027) (lf 120407060603027)) (lf 139100905906333) (lf 123709890961569) (lf 3195211)) (node (lf 123705863938193) (lf 57729259987013) (lf 68727060930605) (lf 3187075))) (node (node (node (lf 684626317392527492) (lf 125354929586206) (lf 684626317392527492) (lf 684626317392527492)) (lf 8707709976289488437388) (lf 1080978823360118928) (lf 8389615675)) (node (node (lf 117110136316053) (lf 116561118134336) (lf 117110136316053) (lf 117110136316053)) (lf 1556646) (lf 123709890977949) (lf 3522847)) (node (node (lf 8117414157133615939732) (lf 16108052592) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864796144299262110) (lf 59930162274341) (lf 3424599)) (node (lf 55528894341157) (lf 1794255) (lf 7584210991) (lf 83572547584016))))) (node (node (node (node (node (lf 155655) (lf 92368640737296) (lf 155655) (lf 155655)) (lf 99517145063557) (lf 1679437) (lf 16040714415)) (node (node (lf 24740957921293) (lf 11274616867) (lf 24740957921293) (lf 24740957921293)) (lf 7449600047) (lf 5839151123) (lf 68726792364093)) (node (node (lf 6641530511650192507012) (lf 15772155968) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120606761) (lf 139103322218709) (lf 3457321)) (node (node (lf 10551960966121102983182) (lf 136355548954736) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 11806208975238779502624) (lf 13134568226422339960868) (lf 3178845))) (node (node (node (lf 1409392645) (lf 10939990040) (lf 1409392645) (lf 1409392645)) (lf 1384489) (lf 5436465223) (lf 141303419363537)) (node (node (lf 113810124972175) (lf 15033720928) (lf 113810124972175) (lf 113810124972175)) (lf 62125695688721) (lf 1540295950055694406) (lf 141304224751809)) (node (node (lf 1761427) (lf 1925315) (lf 1761427) (lf 1761427)) (lf 104466222637210) (lf 53332690001951) (lf 3506485)) (node (lf 35736342749201) (lf 581699) (lf 57731139051561) (lf 3506533))) (node (node (node (lf 9597689991) (lf 86871887822876) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 13893165199) (lf 1007667)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 132503030849681) (lf 1117012018962530456) (lf 3252619)) (node (node (lf 972865490711117960) (lf 117661971955796) (lf 972865490711117960) (lf 972865490711117960)) (lf 106115557187741) (lf 1843297) (lf 3522881)) (node (lf 123705863954589) (lf 954875284410613892) (lf 893035) (lf 3359091))) (node (node (node (lf 40133852274697) (lf 138548935098396) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 62128917192721) (lf 8121147479)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 53332555767837) (lf 3375385)) (node (node (lf 1286173) (lf 15033262176) (lf 1286173) (lf 1286173)) (lf 4362592287) (lf 8302034753247350751392) (lf 3359055)) (node (lf 123708011454609) (lf 99135754491495030974873608) (lf 110016824868412175078228012) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 9664266256) (lf 1204357) (lf 1204357)) (lf 8412526040113757855906) (lf 6241755205) (lf 62129856946257)) (node (node (lf 95117487743109) (lf 12885426211) (lf 95117487743109) (lf 95117487743109)) (lf 11879702671) (lf 51132995510293) (lf 14020088513050138345532)) (node (node (lf 7822230220957885309060) (lf 589891) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8120705049) (lf 139103322218653) (lf 3195179)) (node (lf 10805829787) (lf 106115691323553) (lf 16040648871) (lf 3408225))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 3288670217) (lf 6375989319) (lf 9445818464107210014928)) (node (node (lf 82209907429036952849055752) (lf 1925155) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672337) (lf 122060287959238) (lf 141303956250849)) (node (node (lf 1761415) (lf 16644595832) (lf 1761415) (lf 1761415)) (lf 68723570860085) (lf 52232909938719) (lf 3326265)) (node (lf 35736342732825) (lf 1630403) (lf 66527500509225) (lf 3309933))) (node (node (node (lf 11208351879) (lf 98966515908636) (lf 11208351879) (lf 11208351879)) (lf 1433763) (lf 1712209) (lf 13651140118577370775602)) (node (node (lf 46732801122323) (lf 123156577386536) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607917) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 50029859676187) (lf 15772319828) (lf 50029859676187) (lf 50029859676187)) (lf 106115557138605) (lf 1585320401457348640) (lf 3227975)) (node (lf 106113677910161) (lf 47833655336967) (lf 1941739) (lf 3375481))) (node (node (node (lf 84122371432583) (lf 98966650126366) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 123709085573265) (lf 17249018089)) (node (node (lf 117108525670547) (lf 15772057652) (lf 117108525670547) (lf 117108525670547)) (lf 4094074901) (lf 51132995575837) (lf 3522841)) (node (node (lf 85837127663781805736280084) (lf 138553498501216) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12953575611) (lf 9445746396616225063072) (lf 3391829)) (node (lf 417827) (lf 647245) (lf 132507057627309) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 125353990062096) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 14832771277) (lf 13577312605488510992464)) (node (node (lf 95118293049477) (lf 1335363) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 12544200348022960848916) (lf 1720442135784570974)) (node (node (lf 10671562887) (lf 14362001475) (lf 10671562887) (lf 10671562887)) (lf 1405189058732556312) (lf 9298167940976811344076) (lf 3326251)) (node (lf 1318945) (lf 869299194305052832) (lf 130857454583974) (lf 3514795))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 7449731087) (lf 9445818464106941382832)) (node (node (lf 7674638256168252850316) (lf 16107462768) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62126769446929) (lf 136904298930391) (lf 1157563659344281824)) (node (node (lf 1677893641) (lf 14362001480) (lf 1677893641) (lf 1677893641)) (lf 68723839311925) (lf 6375989279) (lf 3326269)) (node (lf 53330676293661) (lf 55531042054213) (lf 16712081641) (lf 3285391))) (node (node (node (lf 1122313) (lf 10469572636) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 62128917192783) (lf 2039989)) (node (node (lf 29138736029701) (lf 131952670539816) (lf 29138736029701) (lf 29138736029701)) (lf 132503030800529) (lf 1810525) (lf 3211529)) (node (node (lf 102815008792731) (lf 123159664394326) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472877) (lf 123710025212065) (lf 3457353)) (node (lf 106113677893785) (lf 14430101703) (lf 62129722662989) (lf 3473785))) (node (node (node (lf 92918464454789) (lf 116558836432926) (lf 92918464454789) (lf 92918464454789)) (lf 12684992653) (lf 132506252353681) (lf 140754200363224)) (node (node (lf 117108525703317) (lf 12885450816) (lf 117108525703317) (lf 117108525703317)) (lf 12148056213) (lf 105181121517887267174711324) (lf 3522845)) (node (node (lf 121508719730837) (lf 136354743648356) (lf 121508719730837) (lf 121508719730837)) (lf 106115691307167) (lf 55531981545509) (lf 3539285)) (node (lf 1351717) (lf 1794253) (lf 9298226494919463764140) (lf 3473791)))) (node (node (node (node (lf 873787397950718084) (lf 138548129792016) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384615) (lf 14832738445) (lf 13577312604388730732592)) (node (node (lf 25840603766799) (lf 14228414548) (lf 25840603766799) (lf 25840603766799)) (lf 8781505959783715618958) (lf 12618104422856248672326) (lf 1720439936224313406)) (node (node (lf 14429659271) (lf 15301640259) (lf 14429659271) (lf 14429659271)) (lf 94905178124558541550665754) (lf 53332690034775) (lf 3326259)) (node (lf 53328528793629) (lf 1153027620231053472) (lf 62129454227529) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 15771828248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1044931881915941000) (lf 16040730831) (lf 974931)) (node (node (lf 3422724115) (lf 16912769148) (lf 3422724115) (lf 3422724115)) (lf 97318524493969) (lf 136903762026649) (lf 3162371)) (node (node (lf 14563877013) (lf 1925192) (lf 14563877013) (lf 14563877013)) (lf 68723570810909) (lf 122610245099679) (lf 3375425)) (node (lf 53330676293649) (lf 55531042021381) (lf 136904835899561) (lf 3408241))) (node (node (node (lf 13745036271621) (lf 125354795368476) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 62128917192781) (lf 1876181)) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (lf 8855234388183685070992) (lf 51133398294557) (lf 3522835)) (node (node (lf 120409073885339) (lf 131955757547606) (lf 120409073885339) (lf 120409073885339)) (lf 9298010295745849426076) (lf 141302345474257) (lf 3244363)) (node (lf 123708011454621) (lf 57729796874311) (lf 68726792429645) (lf 3219847))) (node (node (node (lf 756688309476966532) (lf 15771877406) (lf 756688309476966532) (lf 756688309476966532)) (lf 4228259887) (lf 5839167571) (lf 1007707)) (node (node (lf 99516339626117) (lf 117660629778496) (lf 99516339626117) (lf 99516339626117)) (lf 4362510377) (lf 139103053766869) (lf 3227941)) (node (node (lf 8117414157133615939724) (lf 16643981419) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1581121) (lf 13134568226422340206660) (lf 3473751)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 7449731119) (lf 85771570872336))))) (node (node (node (node (node (lf 286739) (lf 98965710602256) (lf 286739) (lf 286739)) (lf 125906229469349) (lf 5436448837) (lf 1080995317913600174)) (node (node (lf 42333143965709) (lf 11275624488) (lf 42333143965709) (lf 42333143965709)) (lf 7449468943) (lf 1744981) (lf 1711436586065690716)) (node (node (lf 7822122132367603810436) (lf 131954281152576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120606745) (lf 123709890928797) (lf 3506473)) (node (node (lf 10551960982613844549658) (lf 138554572243056) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 106115691421873) (lf 1062977070777794724) (lf 3277149))) (node (node (node (lf 4630683653) (lf 92369177608216) (lf 4630683653) (lf 4630683653)) (lf 2751782949) (lf 6376005711) (lf 141303419363505)) (node (node (lf 927837190414786694) (lf 15301640227) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695672361) (lf 122610110881991) (lf 141304224686305)) (node (node (lf 1302663) (lf 16107044931) (lf 1302663) (lf 1302663)) (lf 1548349) (lf 6510338127) (lf 3522869)) (node (lf 53328528793617) (lf 680003) (lf 66528037642313) (lf 3178861))) (node (node (node (lf 1122439) (lf 10469269532) (lf 1122439) (lf 1122439)) (lf 1417379) (lf 16040845519) (lf 811091)) (node (node (lf 15944596496403) (lf 11274879016) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 1117015867454554264) (lf 3326211)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 139101174472891) (lf 53332690051153) (lf 3547567)) (node (lf 88521357598865) (lf 1026932878448541828) (lf 909419) (lf 3391859))) (node (node (node (lf 40134926016521) (lf 10603487262) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 101553901283135817486237712) (lf 974935)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 3557187621) (lf 68725987057741) (lf 3408153)) (node (node (lf 51129237069845) (lf 15772418144) (lf 51129237069845) (lf 51129237069845)) (lf 4228341791) (lf 9445746397716005191840) (lf 3178833)) (node (lf 7084274890716363292816) (lf 12101532526851584983048) (lf 139104396091621) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 116557896908816) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 7315497029) (lf 62129856716849)) (node (node (lf 95118293082253) (lf 12886237248) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 1531274456545771588) (lf 14020088513050138345532)) (node (node (lf 10671562899) (lf 1597512) (lf 10671562899) (lf 10671562899)) (lf 8120508441) (lf 139103053717709) (lf 3244331)) (node (lf 10671579279) (lf 141300197744817) (lf 15973810374) (lf 3440993))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 7046832169) (lf 7449731143) (lf 9445818464107210014896)) (node (node (lf 114910844559497) (lf 1335403) (lf 114910844559497) (lf 114910844559497)) (lf 35737416572945) (lf 123709622509781) (lf 141303956250817)) (node (node (lf 963857191877623942) (lf 16912449603) (lf 963857191877623942) (lf 963857191877623942)) (lf 68723570860061) (lf 6376087583) (lf 3522875)) (node (lf 53328528777241) (lf 1613893) (lf 16175145189) (lf 3342701))) (node (node (node (lf 1368199) (lf 105563585773596) (lf 1368199) (lf 1368199)) (lf 1532079) (lf 53331750412361) (lf 2072825)) (node (node (lf 15944596496389) (lf 125355600674856) (lf 15944596496389) (lf 15944596496389)) (lf 132503030833297) (lf 14967087323) (lf 3482023)) (node (node (lf 10404368998033204142098) (lf 131955623329876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557138589) (lf 12986944728738600452128) (lf 3375433)) (node (lf 123705863954577) (lf 47834057990151) (lf 1958123) (lf 3408249))) (node (node (node (lf 92918464454791) (lf 105563719991326) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 132505178595473) (lf 17249018073)) (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (lf 3557072917) (lf 68725718556701) (lf 3277083)) (node (node (lf 85837127663781805736280076) (lf 15301697636) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115691405471) (lf 13060772240729089523746) (lf 3424597)) (node (lf 811043) (lf 12175328519692063703106) (lf 139104127590573) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 15771762704) (lf 1597575) (lf 1597575)) (lf 11745435815) (lf 15906513101) (lf 13577312605488510992432)) (node (node (lf 918828891648401540) (lf 589859) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226767) (lf 1531274456545656852) (lf 1720442135784570942)) (node (node (lf 1302681) (lf 14362894422) (lf 1302681) (lf 1302681)) (lf 4228358203) (lf 9298167940976811344028) (lf 3178801)) (node (lf 18144022470681) (lf 1153027620231151792) (lf 15973531814) (lf 3539297))) (node (node (node (lf 11074183301) (lf 123155503644696) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957412) (lf 100949364644900102929432590) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850312) (lf 16643981347) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 91880723694654925561987088) (lf 123709622509721) (lf 1157563659344150720)) (node (node (lf 2214797321) (lf 15033172040) (lf 2214797321) (lf 2214797321)) (lf 68723839311917) (lf 123710025195735) (lf 3211583)) (node (lf 35736342700049) (lf 46734143692805) (lf 16175145129) (lf 3309935))) (node (node (node (lf 13745036271623) (lf 116558702215196) (lf 13745036271623) (lf 13745036271623)) (lf 1053944579064430754) (lf 53331750395977) (lf 2072805)) (node (node (lf 46730922074117) (lf 136350717116456) (lf 46730922074117) (lf 46730922074117)) (lf 132504104607889) (lf 53332555817045) (lf 3244301)) (node (node (lf 120407194837147) (lf 125358687682646) (lf 120407194837147) (lf 120407194837147)) (lf 139101174472861) (lf 123709890961617) (lf 3490121)) (node (lf 123705863938201) (lf 14430036103) (lf 62129722662957) (lf 3506553))) (node (node (node (lf 92919001325701) (lf 117658348077086) (lf 92919001325701) (lf 92919001325701)) (lf 15906349229) (lf 1080987069898670284) (lf 1024123)) (node (node (lf 99516071190661) (lf 13087801408) (lf 99516071190661) (lf 99516071190661)) (lf 103366241058964) (lf 123709890978005) (lf 3359007)) (node (node (lf 6936696433977169445004) (lf 138553766936676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12819325087) (lf 59930430971973) (lf 3359063)) (node (lf 55528357437477) (lf 1925325) (lf 1957999) (lf 3506559)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 11342766215) (lf 15906480269) (lf 132507192107241)) (node (node (lf 43432789811215) (lf 14362001443) (lf 43432789811215) (lf 43432789811215)) (lf 1450033) (lf 1540282755446358086) (lf 14093861976347205419070)) (node (node (lf 1761433) (lf 15302418532) (lf 1761433) (lf 1761433)) (lf 12819341499) (lf 6510338139) (lf 3391797)) (node (lf 18144022437905) (lf 1153027620096835744) (lf 62129454227497) (lf 3391845))) (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 368675) (lf 14027448463) (lf 974899)) (node (node (lf 10109185075051814354963) (lf 98967321215016) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 132503030849705) (lf 136904298930329) (lf 3187075)) (node (node (lf 10805780617) (lf 16107044936) (lf 10805780617) (lf 10805780617)) (lf 68723570745373) (lf 122609976598687) (lf 3408193)) (node (lf 88521357631641) (lf 97926681079912863791333380) (lf 136905372803241) (lf 3441009))) (node (node (node (lf 40133315338245) (lf 15771861020) (lf 40133315338245) (lf 40133315338245)) (lf 7315267629) (lf 62128917192777) (lf 1876149)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 68725718605853) (lf 3178773)) (node (node (lf 837756402579759250) (lf 136353804124246) (lf 837756402579759250) (lf 837756402579759250)) (lf 1564735) (lf 123709890896033) (lf 3260747)) (node (lf 106113677861009) (lf 57729796874309) (lf 68726792429613) (lf 3375485))) (node (node (node (lf 756688309946753158) (lf 131951999451166) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288719375) (lf 6107603027) (lf 1007675)) (node (node (lf 117108525670533) (lf 123158187999296) (lf 117108525670533) (lf 117108525670533)) (lf 4362510361) (lf 121510733455517) (lf 3375401)) (node (node (lf 8117414157133615890572) (lf 16644923512) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356260897) (lf 13134568226422340206628) (lf 3490135)) (node (lf 99517413531813) (lf 1794243) (lf 13503521126143666798638) (lf 86871082516496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x262e03680730039 0x3f4105835905ed 0x3f410282f6931b 0x264633b8698931f) (w 0x5da4c9c47d0941 0x123a4cac26f04e2 0x1dc44cbc6870c86 0x1e8c36686cf0fca)) (q (w 0xed42ce85850f42 0x190c34c49998ba6 0x1f8c3cf499b8c7a 0x129431e849e933b) (w 0x1dda252c525093f 0x1f8c3f0499f8fde 0x1a1c4d1c78d1343 0x139c4d3c54d134b))) (q (q (w 0xa6c05349a98bba 0x5fc1908162814f 0x11f424849ab82f2 0x39c07b801c935b) (w 0x26c63f787ec935f 0x1a2c34c89b38fbe 0x19dc3338533136b 0x43c08a801c936f)) (q (w 0x26ee4d087bc9373 0x26f632a865b1311 0x26fe35286a311fd 0x26fc4b686b11215) (w 0x242c0e888829383 0xdd412b49c392da 0x12f4499436f86de 0x250425f893686eb)))) (q (q (q (w 0x1f324e3c831138b 0x1daa4e4c7ed0fde 0x24224e5c7770fde 0x27364b5888103a2) (w 0x1eaa4e7c7dd0eb5 0x72443c47ab8f6a 0x12ec46649d183c6 0x1fbc3c549d39192)) (q (w 0x124a4ebc7ed13ab 0x11f424e89d99396 0x1b4c3e2864c93b7 0x24dc25d89328f8b) (w 0x1c863e9872093bb 0x1db24efc6470b01 0x278e3c689e18fc6 0x152c4eac9d50eed))) (q (q (w 0x279e3ca879293cb 0x1dba4f4c6770d29 0x190c34a49eb8fa6 0x154a4f7c49d13db) (w 0x27c63b686cb0f1a 0x276a4f9c9e30a95 0xb1c12b49db8cca 0x27de169839e93eb)) (q (w 0x23ca4fcc7ef0f75 0x27f632a89fb8c9e 0x27fe47880fb12a1 0x2542500c5e70d25) (w 0x28163278a038cb2 0x238a503c2d30c5d 0x1ef2504c65b0cb2 0x1e243b04a0b8fc6))))) (q (q (q (q (w 0x90c1f78a0d8e26 0x196c32788f0941f 0x284e32a88e09423 0x10d44f74a159282) (w 0xb4c1cb44318862 0x90c364871493df 0x95a50bc7630e2b 0x1f8c38f4a1984ce)) (q (w 0x22e4496801c8e3f 0x1dcc3ca87249437 0x250425c8934943b 0x1e8c3e18770943f) (w 0x20fc2cd88389443 0xbcc32584949447 0x27c64f884968c97 0x210a512c7950ee5))) (q (q (w 0x78c46d4a2789c6 0x78c47d4a2991ce 0x78c47e4a2b928e 0x75447f4a2d92aa) (w 0x6fc43c4a2f83ae 0x7cc11c4a3183ae 0x1f4c3e84a3383e2 0x28de4f087ce946b)) (q (w 0x1a6251cc67d0d31 0x13542b646458c8a 0x27e64fc87ec9477 0x134a51ec21f0475) (w 0x28dc335415b82b6 0x2906169839c947f 0x1ddc3f6899b0941 0x290e2a8878b0da6)))) (q (q (q (w 0x29160ea80f30289 0x291e43488710039 0x44e08c811d0226 0x228448b89b910ed) (w 0x44400e49b98226 0x148c5214a498236 0x7541ab839e9487 0x1c8639087e49497)) (q (w 0x1a2a526c7d30fc9 0x19dc3454a4f89d2 0x294e33b868894a3 0x1a2252ac6390d15) (w 0x174c4a74a579366 0x138c47d89490d5e 0xe5252cc68b0d12 0x7252dc2910512))) (q (q (w 0x51252ec0f101ca 0x148c24e4a5f81e2 0xfbc4e787b094c3 0x1f4c3bd49cf8bfe) (w 0x1d4a532c7f314c7 0x29a63c78a678fa6 0x90a535c55107d2 0x1b0a536c36706d2)) (q (w 0x243878a6f8f96 0x29ce10e882694e3 0xfbc0048a6f0eb9 0x26964d2854894df) (w 0x29d636587e10d15 0x154c53bc9a30d15 0x29ee3e5875c94f3 0x298253ec6410afd)))))) (q (q (q (q (q (w 0x1b4c3bb8a7f8cce 0xed4247876b1503 0x1944421883909c6 0x1d42541c47d0c9e) (w 0x2a0a542c76d0fc6 0x2a0e32988330792 0x134a543c0750479 0x95a544c1570a02)) (q (w 0xd6c12b4a8b8442 0x7e42c0434b8696 0x2a364eb869886b7 0x2a3e1b285290aa2) (w 0x15f2363c6c90d8d 0x1e7c24786c98c8e 0x1532548c6cb0eda 0x6a429486cb0f1a))) (q (q (w 0x4ac52888210fc2 0x20fc357882b066a 0x20a441c81f91332 0x87441386550ca2) (w 0x20d4327884309c6 0x2a0e32988331506 0x1a1c549c99f0fbd 0x1a1c3068694952b)) (q (w 0x1e2c3ef87f30a92 0x1ddc3bd86d30d9a 0x1e543bf4a97893a 0x1a2c1bf89909533) (w 0x1e2c3ef87f30a9a 0x1ddc3bd86d30d9a 0x2a0c418437f893a 0x11f4333837e8da7)))) (q (q (q (w 0x1a1a1bfc4e30cee 0x193c4214a838cee 0x139406e84909537 0x2a7e316883e953b) (w 0x1602539c2fd14e5 0x281a550c1f90b4a 0x26642c1883f0ba2 0x2a8441382ef076a)) (q (w 0x1e8424b848f0c8e 0x162c3f286cd0ede 0x29cc41586d30b1a 0x20e42718831076a) (w 0x210c32a88290ca2 0x281e32988330c9e 0x95c551c36d0731 0x20fc3178289059a))) (q (q (w 0x1a1c19385d10ba6 0x281c41e81f30d16 0x19dc369858d0b16 0x20e42718a731056) (w 0x210c32a88290ca2 0x281e32988330c9e 0x113422f85d1153d 0x1e343f285530d0e)) (q (w 0x1db43b786cb0d9a 0x1e7c5508826953f 0x15443c686cb043a 0x20843fd852908c2) (w 0x191c40f81c303b2 0x2a7c24b848f01ba 0x29cc4158a07032a 0x20e42718677076a))))) (q (q (q (q (w 0x195432888431052 0x16342c588310c9e 0x1b4e36986531066 0x281e48083b511f1) (w 0x1532539c9e30a99 0x9b43164a9f94ee 0x2a9631685f50c6a 0x1d5a553c5db0d11)) (q (w 0x1b443764aa98f2a 0xe741a9836e8ddb 0x1542555c1c3073e 0x8744644aad88ca) (w 0x194c557c8e30606 0x2852558c6d30caa 0x123a559c497076a 0x34c4264ab5876a))) (q (q (w 0x2ae62268552956f 0x2255dc9eb0fc9 0x255a361c6c50d86 0x2982362c1f90ca2) (w 0x11f433384911396 0x2af618186d294c3 0x23541f1844d0c59 0x1a1c2e885d30af2)) (q (w 0x1b2c36687510fca 0xed424b876d0ede 0x154a2bcc651119e 0xb5c22688050372) (w 0x1744460862f0c5a 0x1f943458687066a 0x1dbc36586cd0f1a 0x266424b88d50eda)))) (q (q (q (w 0x2afe06c84e3076a 0x2afc560c651119d 0x19dc55e88c70af2 0x16342c583c901b2) (w 0x1b4c558821d09c6 0x2acc54283e68af3 0x23a403483b50b4a 0xf243348655117e)) (q (w 0x18d420b85f49567 0x194455944178c5e 0x1b4c558821d09c6 0x4cc55c45f58af2) (w 0x17442e988ef0c5a 0x1b343f0878f0d0e 0xf9c3a887530d96 0x1a42d28677076a))) (q (q (w 0x195432888bf11d2 0x16342c583c90bea 0x1b4c558821d09c6 0x174c49f41338af2) (w 0x14a443b45f59272 0x4cc5094ab18a46 0xed447441338af2 0x1c543dc457991c2)) (q (w 0x2ace20786869427 0x87446383b5119d 0x2afe2308806957b 0x22fa561c6d10e11) (w 0x195417f8309043a 0x2b1e10c8256958b 0x2b262be85a5117d 0x23a2562cac50da5))))))) (q (q (q (q (q (q (w 0x125c06c88e11592 0x1f94366876f0f42 0x1abc4774ac98d0e 0x2b2e47488db0ba6) (w 0x2b3649f8aa111a9 0x1abc47c8aa11181 0x25ca567c5d3159a 0x1a435783e70b56)) (q (w 0x2b3c46789391202 0x1b2c36787510f46 0x36424b876d0ee2 0x191c3288ac91596) (w 0x1b3e10e86770792 0x233c35785d311a9 0x2b2c1818acf9182 0x1b343f286870ca2))) (q (q (w 0x19dc367848f0ede 0xd7c34b46cd843a 0x117c2d583e88d9f 0x2af2569c06915a3) (w 0x1b3432885790606 0x1b4439346cd89c6 0x2af616880b88da3 0xf8a538ca710485)) (q (w 0x167422f86cb0ea2 0x1abc34388ef0fc2 0x238446d8acb0af2 0x1b343694ad589c6) (w 0xf8a099cac50266 0x1c3c12146cd88be 0x1a1c55d84908e1f 0x2b5e10e88c6958b)))) (q (q (q (w 0x25ca56cc6410af9 0x1d741f74adb8b4a 0x2b761a182568ebb 0xbda099c6550265) (w 0x2b862c08adf83ea 0xd261ac834904ad 0x1a2a1acc905109e 0x1db43f0848f0c86)) (q (w 0x1f0c3e04ae38d96 0x18743c8c7910f83 0xed42ce83e295cb 0x2ba64ce875095cf) (w 0x1d52575c3e70b0a 0x36455b4aed8f86 0x117c232880c956f 0x2bc6045817e95df))) (q (q (w 0x1b9a579c4770171 0x13842474af593c2 0x1afc35e800895ef 0xc0c10e88d88d7b) (w 0x7e44bb46bf93fa 0xe5257cc65113fa 0x193c35f4afb86e6 0x29fa099c6d30266)) (q (w 0x13942a646bf88fa 0xdfe291837e95fb 0x2bd42484aff91b6 0x1b2c3f08a509603) (w 0x2c0e0e683948d97 0x1b4c0998655155d 0x127c4ea85508267 0x2abe29188ca8da7))))) (q (q (q (q (w 0x4ca582c21d1181 0x19dc34641338ca6 0x2c1e2728a608d1b 0x117c2e8862d130d) (w 0x1d3c3ce83e30b0a 0x169435f87770fde 0x23644bb8af9076a 0x19444a989611286)) (q (w 0x23f2584c66f0c9e 0x2322585c8cb05fa 0x2b9a586c8fb05fa 0x261c3f7845f0e9e) (w 0x242c35f86af0eee 0x250c46c897705fa 0x193c328895312c2 0xf6421c8b090cea))) (q (q (w 0x47c02983ad0792 0x2c3e03980b29613 0x2c22583c0dd160d 0x163409989fd043a) (w 0x193c4c14b098b16 0x2c263298b089623 0x2dc058841908ed 0x2c4e25c86748833)) (q (w 0x2c5619a81a9153d 0x7bc44d83b51541 0x1da412185e108ce 0x1f743c4870d0f52) (w 0x18342ff87b10f6e 0xcb40d383690852 0x1a542e2840b04ca 0x1a2c2a685490d32)))) (q (q (q (w 0x1e2c3ce87f30d0e 0x1dec3f787d30fbe 0x19dc333849f0eee 0x266449a44678a52) (w 0x255c35781f912ba 0x2c54233894511fa 0x47c29486770792 0x1ea6014817e8ed3)) (q (w 0x29640ea8327028a 0x1fcc34c836511f6 0x1dec3f787d30fbe 0x2974333849f0eee) (w 0x138c2748857128a 0x47c524876909aa 0x14a433b83ad0792 0xcf40ce8a9e8ed3))) (q (q (w 0x138c5678a9494b3 0x232c464837f093e 0xf24294811f0ed2 0x19dc33786530ca2) (w 0x1da62e986868cdf 0x1abc3f7887f0fbe 0x148c24f886f0eee 0x19dc08f887706fe)) (q (w 0x19bc43a887b09c6 0x1944329821d022e 0x4cc02983c903e6 0x7bc509466f9612) (w 0x10a4142864d0bfe 0x994306832d05d2 0x152434a89910b8a 0x1fcc3e486870d16)))))) (q (q (q (q (q (w 0x1f4c3ca87df0f16 0x1ddc3bd877f0fde 0x199c23e86bf14c2 0x148c3bfc4e30cee) (w 0x176c19d86888f93 0x1c4c12185ff1427 0x1e241b483670f62 0x1d8434a89910fba)) (q (w 0xfbc3ef87f30eb6 0x139c26c87ef0fa6 0x127c23387770ef6 0x24444a586670cee) (w 0x119e294877f1136 0x127a389c4570a91 0x1e2c3bfc7ef0eee 0x127254ac45f0a92))) (q (q (w 0xa4c0584b1594c6 0x2c3e0458b0e962f 0x213a58cc2b50709 0x266c2474b1b867a) (w 0x1e543f187f70eda 0x6a42a687930f1a 0x464436852906ca 0x195427186510af2)) (q (w 0x194456a88e88f27 0x19541e486770f26 0x2b5632988e28f27 0x2c2409986550f26) (w 0xf241bf47938cde 0x239432988e31612 0x2a5a1bfc66f0f26 0x23bc33b85230cce)))) (q (q (q (w 0x11f41bf88db0d5e 0xf2447288e309c6 0x194c3c9866f1612 0x19be1a68adc86ff) (w 0x1e4e1a683431515 0x255a1bfc65506fd 0x2a2e50f895d1332 0x174c33b84e91349)) (q (w 0x253c42b852308be 0x2a5e4a289331292 0x1f244708a9511dd 0x232a54ac4e30a46) (w 0x2a544728a8b0d8a 0x138c25c83c90cd2 0x1a544fc86168d8b 0x21d2545c5fb0542))) (q (q (w 0x2514464811708ce 0x10e455286c511c6 0xf641fe83f10846 0x19d432886550972) (w 0xeb41e4821d0ca6 0x4cc2c6858b00a6 0x4ce1bf8b090d02 0x15f21bfc7c915fd)) (q (w 0xd9434c44678c76 0x19242bf458d8a66 0x2a5655d868a8d8b 0xcf406e84ef135a) (w 0x16141758688954b 0x2a256ec79f0fc2 0x540974aff8526 0x14cc24f4b098032))))) (q (q (q (q (w 0xe64160866e963b 0x13bc4d64b1f873a 0xfa2591c0d31643 0x2a542484b2588c6) (w 0x2ca633b8b2789de 0x34c19383511312 0x1242595c34f10c6 0x5345074b2d89de)) (q (w 0x27e430d4b2f8296 0x28345364b318d2a 0x21c0428a0d87de 0x2bd657a813894db) (w 0x1704166861f04f5 0x197c01885930b2e 0x49450d820b05ee 0xdc412b866f025a))) (q (q (w 0xbec1b688b912fe 0x264c532869e8c3f 0x19dc4a8869f8bee 0x199c4de86610b2e) (w 0x220430f895f0a66 0x23c417d835f06e6 0x164a30fc2251212 0xdc412b4b338b62)) (q (w 0x2c0974b3586da 0x19dc34f4b37801a 0x19544fe859711c6 0x14cc33383030ca6) (w 0x2ce61af82fa8d3f 0x1954436469f8d3e 0x2a1654283ea9677 0x195417d837311b5)))) (q (q (q (w 0x1a7e181869f1676 0x65c0698af50925 0x2cfe52687a0967b 0x12b25a0c5850d12) (w 0x19c43038b438a72 0x236c47283710b6a 0xbec2c9859711da 0xc0c30f869f0caa)) (q (w 0x191c564461f861e 0x95a34fcb3d09de 0xe741cc8269068a 0x1a7c4268ac983ba) (w 0x28542bc85d300d2 0x89411085b511de 0x23b432988e303e6 0x1ac4328865511d2))) (q (q (w 0x4ac43689fd0cee 0x1ac425a867505f2 0xc0c32a88db11ca 0x12b234fc61f061e) (w 0x277c2494b458a6e 0x49450d4b47876a 0x5fa5a5c04f1693 0x34c26a886303ba)) (q (w 0x16043238493091e 0x1f0c3f187710f3e 0xed411887050e02 0xcc4a080690b4a) (w 0x1e4a5a6c2f703ea 0x2d3e478897f03e6 0x162631985890c6d 0xb5c40d81ab0271)))))))) (q (q (q (q (q (q (q (w 0x174c4c286b30b12 0x190434345898ba2 0x11342c4857d16a3 0x1d443f287a507d6) (w 0x1f8c3e987950dce 0x125c3b6876f0ee6 0x250403485a5076a 0x31407e886309de)) (q (w 0x25445a58b4f169a 0x26f432f866112ea 0x1a7c48488f112be 0x187c10a830f0606) (w 0x1f4c3f989908b13 0x254434fc9930ef6 0x14cc33389bd0cc2 0x23c41af83731102))) (q (q (w 0x2b123b7c30f0606 0x19dc5a5c0d309de 0x7744c288630ba6 0x25d41cb83950d66) (w 0x26f432f820f04ce 0x2cdc09780c105ee 0x2d2c4314b4d8262 0x95c2e9832502aa)) (q (w 0xbdc32f820b12ea 0x174c5624b4b92fe 0x218c32f84ef12ea 0x19dc5a580c501fa) (w 0x1aac3598989130a 0x4841cc8a5b1436 0x13c0f98b4d03a2 0x2d360698b289697)))) (q (q (q (w 0x126c23e8b2b1695 0x19844a84b2b9212 0x2d3e1128b2b1697 0x2d4e4c989cb0921) (w 0x2424478876f169d 0x162430f830f0606 0xd444c1866e8edf 0x1fbc3b58490969f)) (q (w 0x264c55b877709de 0x213432988e308fa 0xd4c1aa88f316ab 0x21b412b86670a66) (w 0x2d5e476837306da 0x2d661a2835304ad 0x27f4299866716a9 0x2d560f988ed16b2))) (q (q (w 0x238c23e8ab7164d 0x23cc33b884d0ca6 0xe741348257068e 0x1ac45aa886d03a2) (w 0x23b45ac8b57064e 0x2c9e181865503e6 0x2c9a5aac6ed0271 0x13ec0b14b278442)) (q (w 0xe7c135817702fe 0x1a7c471426b83ba 0x14cc333865313fa 0x2d5e1af837310da) (w 0x2adc580cb010271 0x27f447184ef08fa 0x213440380630ca6 0xe640ca81dd03ca))))) (q (q (q (q (w 0x1ac432a8b2716ae 0x195446d40638606 0x16243b78063164f 0xe7a2c4c61f0606) (w 0x3f450d461f83ba 0x125c277886301d6 0x34c431476f818a 0xe7c32381dd0926)) (q (w 0xbdc0fa82670b02 0xdb41b882570cde 0x2b7a5adc8b912fe 0x85411082310cde) (w 0x1dc43b78b5b05f6 0x1e543e187070f4a 0xed41f387570eaa 0x19844ba89510b4a))) (q (q (w 0x25fc1e489bd0cbe 0x1a402886551172 0x8c43b78ade96b7 0x1e543e187070ee2) (w 0xed41f387570eaa 0x197c330897512a2 0x884337870780d2 0x22e44bf83c9042a)) (q (w 0x181a3b7c5ab00a2 0xed45754b5d8886 0x89c32f89750ba6 0xe2c330870712a2) (w 0x26142d5876f05f6 0x2d6c35586b31312 0x19541e4830f00d2 0x13bc528422780a2)))) (q (q (q (w 0x195411389408e0f 0x158a113c30f0b12 0x1874343844d09aa 0x19d42da88ef0ba6) (w 0x2d5c47284b50956 0x194447486b105f6 0x19d23b7c9fd0cee 0x162c4728aeb896a)) (q (w 0x23c4358858900c6 0x18e1878303044e 0x1f4c3f287bf0edd 0x1a42d283e70ea6) (w 0x23a447188e10af2 0x18c1e486510ca6 0xc3c181822711e2 0xc0c59340638b12))) (q (q (w 0x18e031830f1212 0x192a113c7d30f7d 0x162606e833d09de 0xe741cf837116b1) (w 0x95c5ac8aa28b17 0x192e2c582cd0586 0x1a3a3b7c14d0999 0xeec2ee84951576)) (q (w 0x2d6e3e987a09547 0x15f25afc7950f49 0x19dc5984b619442 0x11ac29c856a9663) (w 0x28ee2268a3a96c7 0x26da5b2c09d165d 0x2da619e8b6789de 0x52404d809d14e1)))))) (q (q (q (q (q (w 0x6640c3818b0296 0x2762e986888137 0x13bc4c989cb091d 0x17dc1e485968297) (w 0x18641f282151397 0xf9603384630462 0x187230cc44d0ad9 0x28ee33b86871476)) (q (w 0x1f8c3e987bd0fca 0x3145944a718f42 0x2d6423e8145109a 0x237c47688e51316) (w 0x195432989fd11c6 0x2d6442e4b6b864e 0x1f7c34485d312e2 0x2a9425087770fde))) (q (q (w 0x19dc193847d0cce 0xed42e98b4096db 0x2db44ab81f91683 0x21825b6c3270cee) (w 0xed423e86670296 0x25ec4b9895d16b2 0x1b14179414b96da 0x1d1c3e987270f42)) (q (w 0x1a2406e87eb0fca 0x7e45ac867710aa 0x52c49c893d0bea 0xf842c2414b864e) (w 0x1e84118861d07c3 0x1f8c3e987010f7a 0x19dc34487e10fca 0x252449981f90ba6)))) (q (q (q (w 0x52e193814b129e 0x219425080dd13b1 0x2d641da847d0cce 0x254c4bb894312c2) (w 0x220a0a5c14b1306 0x21122fac9610a66 0x19dc2998875154a 0x1c9e505861c8d8b)) (q (w 0x255c1da85d315ba 0x1b144a2895d126a 0x5140ba85f50cee 0x15ac2b3844d015e) (w 0xb745b5814b0a36 0x7cc1108111023e 0x45c17d8269042a 0x78c112839d0732))) (q (q (w 0x193c2d885b50b32 0x1ac425f86750ca6 0x52e165858a815f 0x174c56e8a710b09) (w 0x5d633b81f9076a 0x25c20a5c14b04ad 0x16223d0c97b02ea 0x12522c4c7710e46)) (q (w 0x192432382f3143a 0x16243e187a3159a 0x5d443084ef01ba 0x1c8e11281f9076a) (w 0x52c4eccaa510b9 0x282e33b897112ae 0x1c8e430833d0e45 0x28763d081750296))))) (q (q (q (q (w 0xcf427789b71269 0x24f4439814b10aa 0x295a505ca0b143a 0x14cc42b8991067a) (w 0x21d40a585d30cce 0x25344a78949128a 0x2262505c6771416 0x22a444e88b502ea)) (q (w 0x1f7c3dd8a3a943b 0x14cc4c887ed0fde 0x24d443987bb8cce 0x24fa51dc1750ba6) (w 0x1872391ca3b0e46 0x1b14231899113f2 0x251440785d30cce 0x1b16391894f1266))) (q (q (w 0xfe41d686070b2d 0x2d641354723924a 0x1e8449e426b84ae 0x27644ab47a1929a) (w 0x1b1633b86c51292 0x1e843628a5d04d5 0x44408d82f90e46 0xd7c0f18a1d1416)) (q (w 0x1b161b8836d06e6 0x21943e986f90135 0x9ac00f877b103a 0x44452489931316) (w 0x24bc45d81e3028a 0x96444189311302 0x9ae45e898304ae 0x2a84391c6410d31)))) (q (q (q (w 0x1f8c3ca87f10f4a 0x314249876d0ee6 0xed4333847d04d6 0x25dc4a189610bea) (w 0x16d42cc86c512a6 0xd7c329864f0b62 0x2bc1b8836d06e6 0x12fc3588675023e)) (q (w 0x21b42e987ba84d7 0x27f447788e911ca 0xd7c1b9811f04d6 0x16d42d88655015e) (w 0x1ac40f186750b32 0x4444c540af897e 0x202406281d7028a 0x16241f28493109e))) (q (q (w 0x1c043a887bd0ee2 0x1e7c3d187e30f86 0x23f42e9858508fa 0x23ec46d81f9076a) (w 0x240447c811f1216 0x16c432786530caa 0x23dc25f86750b32 0x118c404426b911e)) (q (w 0x514088898b11f2 0x213a362c88f11ee 0x1b1452e87a1954a 0x185c2fb858f00a2) (w 0x174c44788f70c3a 0x1f8c5038adc8d8b 0x24042e986c50f7a 0x1b140eb87a08d8b))))))) (q (q (q (q (q (q (w 0x26fc4858677097e 0x23ec135866d0a8a 0x1e8a135c0af0ca6 0x47c47e466d8f86) (w 0x9ae057826b0d8b 0x3e452e87a111f5 0x19d23d0c88f11ee 0x260635687bb8b6a)) (q (w 0x1c9e3f084630e4d 0x241c2cf826b164d 0x12fc32889011302 0x89c3a940af815e) (w 0x118c1f5861d04d7 0x8ac1f549bf80ce 0x1f4c3cf87530b0a 0x18743de87bf0fc6))) (q (q (w 0x2766144839c8ea7 0x27e61a6866f06de 0xe641cf82cb06dd 0xb04051829c940f) (w 0xd3433789f906de 0xc8c12b429d940e 0x207c3e1858893f3 0xed42c281dd0f46)) (q (w 0x20fc41885d302ea 0x1ac42cc85b50ce2 0x194c419864f1086 0x20a4328883903f2) (w 0xa2c4fc41758caa 0x162c0bd82cb0732 0x1fec26a80c503ba 0xf942478493103e)))) (q (q (q (w 0x1d443de87710b12 0x1e8c3f187c30e02 0x20942e985850f3e 0xed42d281f9107a) (w 0xdc4166825687cb 0x1c061cc839f06da 0x8544fcc3c90b25 0x1c143aa823107ce)) (q (w 0x1fec2c480670f86 0x1c040ee81e5103e 0xed423e83e5107e 0x12d44e388350b4a) (w 0x20cc0fc81750cea 0x194432988431072 0x209433485450c9e 0x195441486b1107a))) (q (q (w 0x192439282f287cb 0x1e8c3b98aa10f2a 0x13bc06e87c3091e 0x16260fc83b50b12) (w 0x1c162c582c316b1 0xe1c3aac22105f5 0x7743d1c58b16b2 0x20d423e8589103e)) (q (w 0x20cc33a84b5138e 0x194c0ba88431072 0x19a42a2864f0ca2 0x20a4358883d104a) (w 0x20ac1f283270caa 0x1f420bac063015e 0xf96335868b149a 0xdc43aa47c38cee))))) (q (q (q (q (w 0x20f450ec66f1417 0x21041828829104a 0x29364cf87cc9477 0x1f0a538c4d50f85) (w 0x1f0a566c66309de 0x2b7626a87c38cc6 0x12824e4c9c90cd5 0x11f4593c66b149a)) (q (w 0x2db61b6825696d7 0x20ca5b7c1550649 0x196c33088430d3e 0x27244c84b718cc6) (w 0x2dd62998b738cc6 0x20d45b8c53316e1 0xd7c1b9812d1042 0x2dde182882905f6))) (q (q (w 0x19aa5b8cb711041 0x1f843f18b798f9e 0x174c5bdc6870fc3 0x2dea5bec2cd107e) (w 0x168c5be827b0ba2 0x20e4419867709de 0x197c33080311086 0x82c40f82f70cb6)) (q (w 0x20d4092801d131a 0xdcc1b6825716e2 0x198c5bb82fb06be 0x20a441e882f104a) (w 0x20fa5b8ca0b060a 0xbe45b84b778d66 0xbda5bec8411476 0x2c7a5bfc02b005a)))) (q (q (q (w 0x1fec2e981e516ee 0xf9c11580670b0a 0x1f8c3ca879f0eae 0x198c33587cf0fae) (w 0x20941e48831076a 0x168c1828829107a 0x185c2fb858e8457 0x20e441f85c10ba6)) (q (w 0x2e060628ade96ef 0x13bc03384970462 0x7740f2881f0ff6 0x1db45bb86b30e02) (w 0x1d1c3f187bf0e12 0x1f443ec87cf0fa6 0x209411286630cd6 0xed442085a3107a))) (q (q (w 0x85411588391062 0x1984419865b1086 0x20a45be865f1072 0x210451d8b71060a) (w 0x28ee2e989be8457 0x5d4031822b1055 0x2dc651f89ac8457 0x28625bbc5af12e9)) (q (w 0x12c2c94a198516 0x1e543eb866a96fb 0x245c52447578eae 0x1db45964b83823e) (w 0x14cc3e788450fc6 0x199423e8b730cd6 0x2e1e5ba8874970b 0x2daa526ca4d0cd5)))))) (q (q (q (q (q (w 0x26ec30e4b6b8cca 0x1c9c3444b898d0e 0x2dfc03983271036 0x2b1427788628e4f) (w 0x1a1a5c5c0c501e6 0x16125c6c48f1576 0x14cc5b54b8f95be 0x2e4e23183ea9723)) (q (w 0x2cba363c6c70011 0x6640b68171010a 0x5b633b8b88810b 0x19ba5cac06707d5) (w 0x276417d4b978586 0x2dfc33789d986e2 0x29225ccc1451492 0x2e764968b9b81ee))) (q (q (w 0x19dc4ba85d30e4d 0x25044c2865f0b56 0x5145cc8a490d66 0x24b44bf81e3173a) (w 0xbdc33b8b8a8e4f 0xdb44c28a190ba6 0x19bc1cc839f0e02 0x2e325c5c97f13b2)) (q (w 0x114422c83ef09b6 0x26142e986770ea6 0x16941da8b8b0d66 0x257c32f847d12ea) (w 0x12ec25b89c712a2 0x1ca43ee875b0e4e 0x15144be892b0626 0x5d40f1813105ca)))) (q (q (q (w 0xdb450c472786fa 0x19bc1cc839f05ee 0x2e123a9c1e313b2 0x2e0c489891f0b46) (w 0xe641af83731492 0x19bc06280f301ee 0x2764330865f0ea6 0x256a3a9c1e30e4e)) (q (w 0x45c08f887d1722 0x25344b885a31717 0x198432f8753171b 0xed451d47538e4e) (w 0x24d44ab895d1022 0x16a42d189729477 0xe2c3aa866e973b 0x2e0c5c88870973f))) (q (q (w 0x2e745cf8b7f1492 0x2e7c5bf4ba1822e 0x5145d089131492 0x21c45c889129743) (w 0x21c608b8a491706 0x2e2c4a64b8381ee 0x2e745c18ba11747 0x197c33087530d66)) (q (w 0x28ea3a9c72703c6 0x251251dcb9d170a 0x3140798a3b170e 0x2e7412b82f70596) (w 0xd7c1b9836d1432 0x19bc1cc839f0e02 0x28ee32f89d9171a 0x2cc0b083fb15fd))))) (q (q (q (q (w 0x296c12b82dd064a 0x5fc59a839505f6 0x2e7c17b820b0066 0x50c0888871166b) (w 0x2e7411281170236 0xf841184b87827a 0x8544d782f703ea 0x17dc2c7859100a2)) (q (w 0x1a2430b861d064e 0x1f943df87090f3e 0x1f3c3e987470fc6 0x174c33587d10fb2) (w 0x25244a786650cee 0x2e7448989dd128a 0xf845c58b8687c3 0x15642b08b9d0b82))) (q (q (w 0x12dc32f8a3b0d66 0x151439387530976 0xdf40ba81e3044a 0x260c5cd8b9887c3) (w 0x78c1f0865b1262 0x286409e82f68e13 0x2d3c1cc839f06da 0x1c2432d89d91306)) (q (w 0x2582384c1e307c2 0x45c08f85f516d6 0x16a433089530e4f 0x1c2435586b3130e) (w 0x25fa1f0c3e1137a 0xd341b882570caa 0x1c261cf839d0686 0x26bc3a9c98b0289)))) (q (q (q (w 0x206c3dfc11b0222 0x1acc49689850566 0xa7c0f187090d62 0xe741b8866e8e13) (w 0x1ef430a4a3b873e 0xfbc3f185f908a2 0x161427584db0f3e 0x2e1e1da85d31332)) (q (w 0x2e1c5c6c65f12e9 0x26144de892b12fa 0x25fc4a88a3b0d66 0x1c2425f84bb138e) (w 0xc4c39487dd0eb6 0xdf409882e50a8a 0x8bc114829f03c6 0x19845d1431387c2))) (q (q (w 0x271e566894c8e13 0x2e660f187091475 0xe2c17d87090f25 0x2e0c0a2887116fe) (w 0xc4c5cc81e30cc2 0x1e4e1f0829f045e 0xd3c42f89c71305 0xe7c51d832706a2)) (q (w 0x8945c58b34938f 0x4f4088811b022e 0x253459a4b838286 0x46c08b82251706) (w 0x21c40888143027a 0x21d2438c29f138e 0x1acc4384b358a66 0x12ec4e385610ab2))))))))) (q (q (q (q (q (q (q (q (w 0xf8414f822f0626 0x1632189c79303c6 0x47c4af43e18cce 0x1fbc3f683e10f27) (w 0x19dc1b283850e7a 0x26da39ec8811212 0x21c627787ed86ca 0x47c4af866112a2)) (q (w 0x13bc34549c78672 0xc4c4e389089707 0x75c43181cb1102 0x206c0d2873c938f) (w 0x22044d781451316 0x242408b811b0222 0x51239ec327125a 0x46c52489af16fe))) (q (q (w 0xc4c49689c70e7a 0x262e14a82fa8e7b 0x1efa39ec73d1379 0x1cf4157881b03c2) (w 0xabe1898909125a 0x14cc3308b6b11f5 0x197c48085a311fa 0xc4c08f811710de)) (q (w 0x2cb2157c2af0616 0x1f4239ec47d147e 0x19541574227844e 0x1efe1938ade855f) (w 0x21c239ec6650e79 0xce459447d18672 0x1d163a3874490e3 0x21ba4d7c7f9070a)))) (q (q (q (w 0x23f42d681171722 0x23e425d88fb096e 0xc4c15784bf1212 0x271e231861c8627) (w 0x14cc2c68a650941 0x220456fc6670cee 0x257c5c5c47d022e 0xc2c4a889bd096e)) (q (w 0xabc25d84bf0626 0xd3c566881e855f 0x77440f4313864e 0x20fc27786b30e02) (w 0x161432385d3091e 0x1f8c3b6879f0b02 0x20c41da866b0f9e 0x198441c88330626))) (q (q (w 0x196c42186630cbe 0x28dc24b4313907a 0xacc41f479f8cd6 0xc4c4154a378ff6) (w 0x8ac1178229061e 0x19544844313855e 0x25fc50e4b998626 0x2e6e1898b990caa)) (q (w 0x2e7e40782b3129d 0x1a7a595cb2b05f5 0xd7c1b988810a66 0x2d2c33388411656) (w 0x2cae32d8989044a 0x1acc40d82b31309 0xa7c1ca839703ca 0x16145af86ea9697))))) (q (q (q (q (w 0x17444a083b50272 0x34c0cb803104f6 0x2634105886305ee 0x197c330897512a2) (w 0x4ac0928881003a 0xa7c595895f025a 0xdc412b892d1082 0x19544bf8b4b06da)) (q (w 0x8bc114822d1736 0x2e6418982af0456 0x7441b7839c8457 0x1bae1bc87548627) (w 0xc2c18486551081 0x2b32115c2af0456 0x1984454889d0b46 0xd3c45e88490cbe))) (q (q (w 0x2e12157c32706a2 0x22741af85a3022e 0x3cc17d88bd1152 0x196c32f8661018a) (w 0x7cc0f882af05ee 0x22e2157c11f1142 0x223c15787558caa 0xc3c3aa42af8456)) (q (w 0xabe11582af104a 0x8ac157830b0ea9 0x45c5c8886c8457 0x2cae2d688e0855f) (w 0x5140178a710931 0x199446f8a4901f2 0x2d2e28d856694e3 0x29c647184bb14e1)))) (q (q (q (w 0x2d7e1aa834704ad 0x8ac1828b2b055d 0x23bc2d482ae9657 0x168c53842af8d66) (w 0x282432e88f311d2 0x15145148b2b11c6 0xc9c11583050616 0x2cae08f88e494e3)) (q (w 0x29c6115830514e2 0x135424786570af1 0x23cc3f186930eda 0x11f43358b730f9e) (w 0x2dcc4794b858cca 0x51401784990a0a 0x238c52484bb01f2 0x16a4299826d170a))) (q (q (w 0xdc4477886d04ae 0x1c041af837306da 0x28a446d839f0732 0x23b446f830b0a8a) (w 0x29c6538822b060a 0xc1418588db055e 0x197447442af8456 0x13540b685d3170b)) (q (w 0x201c24c84630566 0x514039802f11c2 0x16a446f8a4901f2 0x23bc15788e30976) (w 0x29c435586b311e6 0xc2c2a28a2911b6 0xc14595822b060a 0x27645af42af8456)))))) (q (q (q (q (q (w 0x24240f1897f1312 0xabc11588f105fa 0x29c606e8b2c9453 0x2e66122824f06b9) (w 0x218a3d1c97f0f45 0x23c40f187a3154a 0xbf44848a290cee 0x1e8e157822b11e2)) (q (w 0x28a63f7876b1359 0x218c06e809b0dee 0x25f434984d50a1a 0x26225cdc8b71256) (w 0x9b440d8b9b0d3e 0xdc412b82590596 0xe7c1cc835f06da 0x25fc33385330f46))) (q (q (w 0x23c417e890903c6 0x7c08b88810456 0x1a7e157892d1492 0x136c2ed85f91419) (w 0x1a244c8869509d6 0x1f4c3ef87f314a2 0x25f43bb877b0fde 0x1acc4c288b71256)) (q (w 0x264c35589890cee 0x45c44085330cce 0x1ddc26a8a288f47 0x514014899302fe) (w 0x24b408d8a5d1492 0x26440c180ac941b 0xacc23180670156 0x1f4c40d86d90fe6)))) (q (q (q (w 0x1dec041808b0fde 0x15644c9817f0eee 0x218c52e8a0d138a 0x1e8c193833d05da) (w 0x26244c286670a66 0x151434f86ab0d66 0x23c417e890903c6 0x24b4524811b0456)) (q (w 0x2ae15781171102 0x18cc1b6827704ad 0x2ddc3164183873a 0x1a3c11885d103f2) (w 0x1dba34fc7df0dfe 0x2cbc0b78a6d0906 0x177c2ee809b06d2 0x1f4c3f286f30d1e))) (q (q (w 0x1bdc3c182310e06 0x1a7c4ba87ef03f2 0x8542c785990b5e 0x60c14f838705f6) (w 0x11ac2b58441088e 0x22dc495897f12fa 0x23c419e82fd1212 0x14cc21188630332)) (q (w 0x8ac5cc89890cee 0x174c32e897482df 0x16ac159846302da 0x25fc0b787008307) (w 0x8ac47882fd1212 0x24240c189850d66 0x8ac478898905fa 0x141c28184f70806))))) (q (q (q (q (w 0x206c24c84d50a0a 0x154039802f1282 0x254425d80f9028a 0x2924440801f0156) (w 0x78c496897f022e 0x8ac47882fd1212 0x11f45a940ab855e 0x60e32b897482df)) (q (w 0x2c5210ac6771549 0x1e4a223c7f30a66 0x238a055c2af0156 0x21b442689fd0fa2) (w 0xabe329822b11b6 0x20241598981120d 0x72c15782fd015e 0x12fc0f181e103ae))) (q (q (w 0x26bc2c642af8156 0x1a7e33383650cee 0x23cc08b8adf10d9 0x238c23e864f0db3) (w 0x236c11580ab0ca6 0x162447c46f38456 0x514078884f067a 0x162237bc47d00e6)) (q (w 0x1bdc52446ff867a 0x260448382b31012 0x2bc47b890b1202 0x89437982fd161a) (w 0x194c328864f055e 0x2132379c0ab097e 0x238c436858b16ce 0x193c11588ed11e6)))) (q (q (q (w 0xe741b9835f0ca6 0x2bc14f839f064e 0xabc37980ab06fa 0x1c0e25f89808def) (w 0x1e941f586130b09 0x1dcc3f187950ea2 0x219406e84930eda 0x261c4a1858b076a)) (q (w 0x11f414f898312ee 0x162c2c488608edf 0xc9c4bd893f12e6 0x21522c4c47d073e) (w 0x24f4439858b16d2 0x1dce1ce837306be 0x2d023bbc0dd1651 0x1e5642e877b8cee))) (q (q (w 0x1e542c5877b12e1 0x1dbc2c487730eee 0x1944327847d0e06 0x8b425f86750b32) (w 0xa7c1cf83270452 0x1bcc055837d015e 0x1bea2c4c6f7055e 0x295c4c846f78e8e)) (q (w 0x19dc381894f0ba6 0x21d44a486670a66 0xdcc193858912a6 0xa7c1ce839f06be) (w 0x194c379837d015e 0xabc055864f0ca2 0x1bce08b886c8b13 0x1ac411586d911b5))))))) (q (q (q (q (q (q (w 0x11f405585890d46 0x2e1c1968a168db3 0x240237dc6771682 0xa9c47c86fb0ca2) (w 0x241c114822f0542 0x223447a89031216 0x1ac436c82fd015e 0x2ac2c486ad0d46)) (q (w 0x1b6632888e88543 0xa84055822b15a9 0x29243d087528543 0x202447b811b0222) (w 0x242c48386770566 0x1ab415082fd015e 0xabc2c486b10d46 0x2caa150c0ab097e))) (q (q (w 0x2c2a157c2a10456 0xa8411282af023e 0x19dc5a08934855f 0x2514193870312ba) (w 0x194c4b0839f12ae 0x8a4117864f0ca2 0x1ac4057811f053e 0xa84157837d03c6)) (q (w 0x13545a540ab8156 0x20a418788f0815f 0xc1418188408543 0x27f2150c2a1055f) (w 0x1b9c3f1876d1646 0x7744268ab70272 0x236c031822d032a 0xe722c4c22b0612)))) (q (q (q (w 0x1ac4031829f16ae 0xa84414830911b6 0x238c2c4822b0156 0x2ac15088290ca6) (w 0x260447745898456 0x79440382b30ea7 0x12d418488db00c6 0x1dec3a9476d8456)) (q (w 0x1db41cf832711c2 0x12d432889fd11d2 0x194c471858911ca 0xa7c114822f0d62) (w 0x20a4184806311b6 0x18e11580ab0542 0x194442186ff1071 0x77440f88310c9e))) (q (q (w 0x20ac329883308fa 0xc0c11582a105fa 0x210a2c4c0ab00c6 0x207c4108b5f16d2) (w 0x162c1af837306e2 0x20f42c4839d073e 0x194c4198175053e 0xa8417e882b0d62)) (q (w 0x18c05583030456 0x7944c08a368b13 0x20fc3bd88308ea7 0x1d4c1cf83271302) (w 0x193c32888431072 0x20cc2c48835096a 0xa7c114822f0ca6 0xc0c41581750d62))))) (q (q (q (q (w 0x2ac150806305fa 0x1dec44c40638456 0x22f44548703116a 0x193c3288327113a) (w 0x8a4117839f0ca6 0x20940f186b1053e 0xc0c45c888f02ea 0x18c445830505fa)) (q (w 0x19dc2c640638456 0xfbc53d874a8157 0x16a449f4175877e 0x2e5c380422b8b5a) (w 0xb341cf422f9476 0xed44bb4589869a 0x14cc4c8458d9286 0xcc138820e8e97))) (q (q (w 0x29e22480a6841f 0x83a026c04d15fd 0xeb41ec420f83e2 0xf0e1d583c284e3) (w 0xf1a1e2c3ab0789 0x173c30343c78756 0x17c62e685f087b3 0x8422f9c5cd0be5)) (q (w 0x7c4109421183e2 0x8360f8820c8427 0x2862303c64f15f1 0x173c5ae475383e2) (w 0x17962e285e48edb 0x17822f1c5c50bc5 0x7b417145e18b8a 0xefe1d183be85c7)))) (q (q (q (w 0xf421e9c3a507a5 0x7ac0fe43d1874a 0x17fe2e385fe83fb 0xd622b7c5c90add) (w 0x74c5874359911e 0x2ae33380aa8edf 0x281a3a5c6670e95 0x13ac5514773839a)) (q (w 0x10c629884308eef 0x29623bdc6651485 0xacc4df479589d2 0x1e8e2ce8b408f43) (w 0x52a14ec1cd0539 0x1b04004414b83b2 0x2fe36e80be8013 0x90a360c70b0485))) (q (q (w 0x1c4412146dd8e1a 0x1c2e38d82e28487 0xc72171c71d05c5 0x1d641f7431d8e5e) (w 0x1c463ad83ee8e1b 0xfba38dc75f07dd 0x1d8c1f7471d8ec2 0x10de3b2843687df)) (q (w 0x15ba266c7830999 0x1e642b7472f8f36 0x19363e3864c8adf 0x133221bc7ef086d) (w 0x1f8c32644cd8fde 0x1bd63a386f48c9b 0x2fa36dc7470db5 0x1d1c18e40bf8e8e)))))) (q (q (q (q (q (w 0x1b063ed86c0863b 0x22386c7db0e19 0x1f7436e40098fba 0x1c463ee87108dbb) (w 0x1d3237ec7cb0df9 0x1ed412147478f96 0x1c6e3da871a8487 0x1bc238ec7890e39)) (q (w 0x1cec37146f18e76 0x1cd639d87348dc7 0x1cb238cc73b0e31 0x1cec171472d8e76) (w 0x1cee492801c85c7 0x721fcc3f90039 0x224c00e43ab8756 0x1d66491801c8e9b))) (q (q (w 0x721d0c3a10039 0xfcc00e43ad875a 0xffe1ff801c87e7 0x723adc8c50039) (w 0x243c00e475f923e 0x1d8e489801c8ec3 0x723b2c8f70039 0x24a400e47839262)) (q (w 0x1e6648b801c8f13 0x723cdc82f0039 0x237c00e47b59236 0x1f2e405801c8f8f) (w 0x100a00ec8530039 0x44201401b8036 0x5e00b84028023 0x1d32201c8b10e75)))) (q (q (q (w 0x22bc3ac473b83d2 0xe8644a83a08e9b 0x15ba397c1ef0e5d 0x221c3ad456f83de) (w 0x1d6e454875e8eb3 0x1d8a3afc8990ec1 0x223c3b24763913a 0x1e0e45e87828ecb)) (q (w 0x1e623c4c8b50f11 0x20943cd47999142 0x1ed645287b48f37 0x1f2a3e3c88b0f8d) (w 0x212400e47cb9006 0x10c63338430803b 0x1e823e9c1a9151d 0x167437d47a18b56))) (q (q (w 0x46c08887648df7 0x1f760fc85848fb7 0x1f8e2d685a31271 0x4400b801b1435) (w 0x26742bf47ef92fe 0x46c08883aa9007 0x46c0888a1a9017 0x214e10e8592905f)) (q (w 0x224e07480f90eb1 0x231615a85d3138d 0x127c24283cd0d85 0x166c47448df8942) (w 0x168443948f791de 0x169c49c490390f6 0x1684499490f8b36 0x19944c949139292))))) (q (q (q (q (w 0x25242cd894e922f 0xcd419c884c9237 0x23842d088e8923f 0x61c5b2818a9247) (w 0x1d6204fc18b013e 0x1f1a492c11b0222 0x1872494c11b0222 0x169c231866b044e)) (q (w 0x24b610e8590844f 0xe6416082cb16d9 0xdc41ce4931873e 0x24c45af82c1137f) (w 0xbdc107817e938f 0x26845a8857e940f 0x11fc5374a0d933a 0x34c24b4a178902))) (q (q (w 0x28a622f83ea9433 0x28de27280d313e1 0x123c062864715c1 0x28ee4f0899d092e) (w 0x290e16582c104ad 0x28e2524c35f0729 0x3ac3b14a578a3e 0x29762ea861494b3)) (q (w 0x1532536c53d1511 0x147c52b8a6f93ae 0x4ac4404a7b89ae 0x2a3e26b848e9513) (w 0x27844d8899b0921 0x2a8e2a6878d0f16 0xfaa570c5730f89 0x6c3b2426b84d6)))) (q (q (q (w 0x2e257cc011002e 0x13845074aff8116 0x1a642a485f90cfe 0xfaa586ca570d3a) (w 0x1a62587c069076a 0x4ac4374b1586ce 0x1fe437b81869653 0x24bc2e9857c965f)) (q (w 0x2d061d183a9123a 0x25245a5c6770139 0x1cc41a04b5192a6 0x174c2718a0c8e63) (w 0x106c01a83c696a7 0x2d5e33d868a8837 0x174c5414b5d865e 0x2d260968b4896cb))) (q (q (w 0x2d9e13e82810d2d 0x2da61d383a3091d 0x9f613e82810d39 0x171438687a70bc5) (w 0x1d9e386876696db 0x19322e4c5c90afd 0xcac5ab43198632 0x2dde33687d496af)) (q (w 0x2e1e1a8834f10c9 0x16120c4c1510311 0x1a52206c40d0822 0x15f25cbc5cb0b8e) (w 0x19844a94b998822 0x1a603483e89737 0x149c2a884290d29 0x17262e285c89743)))))))) (q (q (q (q (q (q (q (w 0x9762ef825d0d11 0xfaa5d1cad90d11 0x29f412e4ba588c2 0x14a42a6425d8bbe) (w 0x6c00b875a94fb 0x14a45b94ba78022 0x2e6e32d8b9a9753 0x2d3e1a888bd169d)) (q (w 0x2be25d5c51b16e5 0xc9c3e14af9920a 0x101c2058a90975b 0x1ece3d985fe880f) (w 0x112a367c5f70d9d 0x294237860107aa 0x1eb42f0444b8a7e 0x1ee42ff47ad8e3a))) (q (q (w 0x2ebe11085908f73 0x5c3cc4bb18c06 0x2ece4ad801b0022 0xfaa5dac373072d) (w 0x1a6a534c55114d2 0xc9c5284bb78bfe 0xd8433f8bb69773 0xd863888a0f0f62)) (q (w 0x1a6a5dbc47f091d 0x15f234dc69d0c72 0x29bc4c8469d967e 0x2cfe294888294df) (w 0x14a45ddc677153d 0x149c28f875c977b 0x13940698aa2977f 0x2a3e23f8a8e9783)))) (q (q (q (w 0x2b6a5e1c5f70d35 0x10e423b4adb8b56 0x2c7c14c866e978b 0xa760e68773053a) (w 0x95a5e3c4e30a99 0xe7a166c2cd0586 0x1e342a54bc983b2 0x28ec1938ae29797)) (q (w 0x138c2e98a909477 0x404081801c979b 0x40e1a782f68203 0xe7a586c5fb1619) (w 0xb1405a4bcf85ae 0x18743c8854e97a3 0x2f5633c868697a7 0x1242077c0ef0201))) (q (q (w 0x2f5e2a6810193c6 0x1a525ecc9e70a99 0x26624ebc54d13ae 0x1945d24bdb89c6) (w 0xecc2ee857c974b 0x7f637e81fc97bb 0x27842ee83bb132d 0x22c3b245dd9342)) (q (w 0x28605b80b90142 0x1bf605b80290169 0xf925efc21705f5 0x9c21f2c63d0c86) (w 0x110602884410956 0x145a0b1c0c302c5 0x21aa255c51907ea 0x279c3eb45178a4a))))) (q (q (q (q (w 0x269a5f0c54d0a33 0x19d25f1c1af09d2 0x11842a84be58d5e 0x6d457e4be78372) (w 0x1a8c3e888d897d3 0x2fae299816e8d47 0xed45f6c657119d 0x264c3bc89e10926)) (q (w 0x21ac299847d118e 0x2fbe45f80dd1196 0xdc45f8c26d05b9 0x14341cc87010d26) (w 0x1aac4e38a4b06ae 0x2fce469888703c6 0x198c425811f17dd 0x23225f7c64f11ae))) (q (q (w 0x2fbe5f78bf58cb2 0x2fc61cf8bf10d25 0xd1c5af82cd137d 0x45c5f74bf78e02) (w 0x235c18088c117e6 0x2fbe32d88bf0c9e 0x16d43e088c511a9 0x166427789ad0ee2)) (q (w 0x47c4654bf381ba 0x22fc4678bf317f3 0x12fc33a86550ca2 0x212c5f788d9118e) (w 0x23040f0880503ae 0x1fa452a4bf383c6 0x27843e78a250cd6 0x168432f88ce94ab)))) (q (q (q (w 0x235c18088bf159a 0x230419c88c717e6 0x23640eb884b03c6 0x198445f4bf397de) (w 0x78c460830117f7 0x235a5fecbf31192 0x23245fe8bff8ca6 0x2745604bf397e6)) (q (w 0xad41c2873f1342 0x1ab446a867706ca 0x300633088c897fb 0x197c46785a1159a) (w 0x2ff446b8301117e 0x2014460833917e6 0x7840f1886b1096 0x231c0ca81cb03ae))) (q (q (w 0x22fa5f9cbef11b2 0x2e444654c019802 0x300e46385a1023e 0x300c602c11710d5) (w 0x22fa601c8cf1802 0x197c6014c078cbe 0x22fa601c301117e 0x1b2424a4c098caa)) (q (w 0x1a443f289eb16b6 0x9ac4624c0b89de 0x260446a426b88c6 0x232446783b504d6) (w 0x19d432985990ca2 0x1cc40281a517fa 0x2e8a5fec4bf00aa 0x233c46a83b50ba6)))))) (q (q (q (q (q (w 0x19444c0866d0fd2 0x19d43b88a250b32 0x232427786a3135a 0x31407880f91096) (w 0x232c4358bfd028a 0xcd4492811f022e 0x300c46b84bf1812 0x2fcc5f788d9118e)) (q (w 0x2ff626a85668d47 0xbac4c980af0d1d 0x15f42c2863b0c82 0x28944cf866d0fd2) (w 0x11f4249876b0ee2 0xcf460540af876a 0x4743ac80f11096 0x195445f80af1196))) (q (q (w 0x1ac40a280c50182 0x23045f985c1097e 0x236446a85d30d46 0x231c46783b517de) (w 0x12fc3588674815f 0x2d6c233866a823b 0x3cc4254467946a 0x1a1c45f84ef05ee)) (q (w 0x161432081f505d6 0x2fe2347c3270afa 0x1f3c601c66b0cca 0x1f945a5868f133a) (w 0x2bc08e88d708ce 0x1a8c46088c7076a 0x236446a88cf0ba6 0x3e449240af97de)))) (q (q (q (w 0x23244e9814508cf 0x2fcc2a280af0d1f 0x2fcc2a2868e815f 0x232c39e884a8d1f) (w 0x2364492811f01e2 0x21aa605c0c517de 0x303646581171722 0x235c6058145096e)) (q (w 0x2fcc057868f0ca2 0x169c08e88d6815f 0x231c46a80af0b32 0x212a057c6a31182) (w 0x8bc45f8aa50e0a 0x1acc5f9888711a6 0x236433b86a31182 0x221c469870117de))) (q (q (w 0x1a8c46086b317e6 0x12dc4e9868f9196 0x2bc5f98545028a 0xe431085868e0b) (w 0x11041d6856b006e 0x3042c9859100a2 0x1a3e08f868e981f 0x303c02788931192)) (q (w 0x1acc5f98887027a 0x47446b85a1119e 0x231c35188c10b32 0x235a382c0af0e0a) (w 0x1c1405789811816 0x2322057cbf3028a 0x2fcc0a280af08ce 0x274c60688d6815f))))) (q (q (q (q (w 0x1c1405784bf096e 0xdcc1cc40af8a8a 0x3341e680088e0b 0x2784576849307ce) (w 0x7c4c987790efa 0x233c1da892508fa 0x195439488bf0ca2 0x4c44618885062a)) (q (w 0x235c299866700aa 0x2bc08b886b1722 0xc565fc86a3118e 0x2352024c04916f9) (w 0x47446b85a70d1e 0x230446383150b32 0xcec38743158d46 0x237c1b483670f86))) (q (q (w 0x1264299874b09aa 0x45c00f802f10d6 0x230c442813b124a 0x1f344d8899f11a2) (w 0x233a347c6630cd6 0x1a3c351c5a10cba 0x236446388cb1802 0x274c46480af17de)) (q (w 0x47c46b8545062a 0x2be18a88c90ca6 0x197446c89a9119d 0x190c241875d0cb2) (w 0x127c46f84a10796 0x13542a5878b133e 0x12642928461034e 0x21ac33288c7100a)))) (q (q (q (w 0x232c00f8073005e 0x221408f8925022e 0x2bc46688d11186 0x128218ac467028a) (w 0x119e3c5899f0cce 0x128218ac31517fd 0x119c2a6468f8c86 0x15344ea84a088cf)) (q (w 0x224e23086d28e53 0x2fe24e9c6630cd5 0x14642a84b7d8a4a 0x166c46a4b918cd6) (w 0x19dc3ca4bef919e 0x196446c8bf38a52 0x75442581c910d6 0x30062d388c697ff))) (q (q (w 0x264433b8a750fe1 0x230253ac4e9067a 0x194c46b830117fe 0xc5605788cd062a) (w 0x2e425ffc5190cd5 0x19aa605c4651802 0x199424e848f07b6 0x231c08f88cb08fa)) (q (w 0x1e3c4f0899f146a 0x138c2a6878d0f16 0x232c2928c04981b 0x23346068c0f823e) (w 0x304618a88c9015e 0x2fe2600cc0111a9 0x1e344f08a9d08fa 0x303c0ea884b15fa))))))) (q (q (q (w 0x169c3354bf9919a 0x302e3328c0a9827 0x23545fbc6a917ed 0x2fe408f88cb1816) (w 0x234c60888d9181e 0x232405788cd110e 0x117c5c84bf9862a 0x23544638b918b4e)) (q (w 0x234c60789c70d52 0x47c4658665110e 0x2abc6064c0b83be 0x201408f8c0b11b2) (w 0x232405788cd17f2 0x1cc0a24bf9862a 0x212c40280f11817 0x45c435819d034e))) (q (w 0x2fe4606c195124a 0x119a5fcc0af119a 0x2df408f88cb08fa 0x138c606811710d6) (w 0x16fb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14499438098204019703812),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(36,15570378887),(38,113260906135695),(49,1843241),(52,99135754491495030974652441),(66,25942836127355921462632720756362311845709443399697),(77,389300641935207681905832887037490209366020),(78,14020088513050473963580),(79,3189150858733424164177580376735061221398781969),(80,34563822548854970544230584226231156800),(83,131401304367238),(85,1720443782971269151),(87,123706333667368),(95,15975249690491451768851),(119,959366236432547868),(128,1589821251701587988),(129,869294244891959444),(137,118207768723486),(142,1121523865665151129),(153,136902553690209),(165,633896029395843134206034288785),(173,999920078253432979),(177,119859250970779),(182,37783101313563760603562032),(183,4353854990343801053204),(186,2150183033198643116711202311913476),(193,139104864895076),(196,389329884951174371177438968872876080513038),(254,14646949005897947717636),(262,1026919682631073957),(263,125355601207437),(264,1026919682362613892),(265,1026919682631049348),(266,562997787881807901),(275,36574359983910064409149457),(277,131949516365865),(279,77380144839928223009882272),(289,14794766160564486242338),(302,940942028866989159237143601188),(309,2535581006341135180018942040219656),(312,117661570228358),(318,1720439935150202927),(334,77379886400857008009109649),(336,136351522684969),(343,136349642825769),(358,8892384591956164354210),(369,1842004136921817106),(393,633896030576466281221019943071),(394,7969952798932401037352),(396,126035018231857714196619323),(398,130870721258093759498174490),(420,8633927506343123763357),(421,9335106447525364908189),(428,7084401004151520624668),(429,107598235323386771133603881),(432,4259594797033907313970616283948568337359142946),(439,8633945526239057166495),(442,1121515614495211592),(447,58035080732372021398904902),(464,80273342496835),(469,887298196832829572),(470,896305396087570564),(479,11953940561512800755716),(481,125358554316997),(482,116561924366468),(483,125358017388676),(488,1468216364308684806),(489,1468220762757849094),(492,131957436039342),(496,1720442133703827487),(498,4612231011163079073852),(503,15053020595190753755202),(505,923326993851793540),(508,932334193106534532),(511,986377388634980484),(513,129202415255684),(515,126034354072506568654069837),(518,13134550210374026240036),(523,5192920853161189796119410466226348),(524,594278926303732231058777817224),(525,15302434957),(536,1720563079982997519),(539,124825649582289029129879566),(544,1827015),(547,14130737433051805564959),(549,1085485721589112977),(563,3579091739247999860768),(591,188022797295686),(594,1540284404713701407),(597,1135030266232471708),(614,124826092304153396034289690),(651,6198817630840223883304),(652,3088737),(695,222108060508226),(700,1026919676791791668),(708,9445818439364506919072),(709,77379886400854259230048413),(710,1135032458745126981),(740,1603340298196131876),(750,15385147562958699274317),(752,13429734148748914294828),(753,13429788193594314162220),(754,13429788191944442740780),(760,1135039063399366860),(761,1080994217999302828),(762,1135024764445753439),(767,1648379043718479918),(771,136897519493157),(780,9445746396616224669777),(783,9445746381770938777757),(802,1720439935150309427),(805,77380144839928221734797469),(806,15385134061506068627506),(822,3481957),(823,8633945525140149616802),(838,1711436585126035516),(839,1540298700445433943),(845,210014103650366),(846,14056905430107817787460),(847,37782141889192951520952351),(849,7859069646665167740968),(862,14351864145614343290884),(863,1540284404713824326),(864,14352044302795457003554),(865,14647012050793696116740),(866,105563384627264),(867,15089733908562725355524),(868,13134568226422340083780),(869,229256563753020),(870,99136086640987943144570948),(871,1720506462113841270),(872,3547445),(873,3579091736498750930976),(876,136901278072884),(877,3547409),(878,14499618255385133416482),(881,3350805),(885,1433759),(886,3547417),(888,3350811),(889,98966314582046),(890,3547421),(891,3547423),(893,1393950400152331888523443981982891491371286562),(894,7674638256168252850309),(895,309515538334606165947242061853),(896,77380144839928223479644320),(897,136905372737689),(898,1153027620096704671),(899,1711436583582269469),(900,1058445428503027816),(901,1819486138784964626),(902,14352044320389790793794),(903,14610298719827390726178),(904,14499618272979467206722),(905,12986944728738600427593),(906,15089914065743839068194),(908,3350833),(909,14794766178158820032578),(910,14942340130748496445506),(911,3416373),(912,3121461),(913,1720439935486115902),(915,9297848132070443647061),(916,35666890770370808653692960),(918,3350841),(919,224307083763778),(920,117268165960611931365933084),(922,3350845),(925,80273342496803),(926,37783396443445195127889940),(930,3547457),(931,3252551),(933,1720443782971244575),(934,80273342496875),(937,1053947328648847525),(938,12148039800),(939,180877783908456),(940,756685010740740136),(941,1026900988382969956),(942,14610298737421724516418),(943,80273342496840),(944,729663412976517192),(945,954843394345042004),(946,864771401797632064),(947,12433582936723997425730),(948,14020088513050473963612),(950,131957435981998),(951,7674552683927042113669),(953,77379886400860856299806865),(955,309521885785468468857410125844),(957,4464548962835691454496),(959,227055460081734),(961,1134987379439861884),(964,1080944183911415920),(968,3023201),(969,136349710483542),(970,37783433305411991298629661),(972,963850593599782998),(973,684627416702812184),(975,36574359943368872475262996),(976,4169450589554852831249),(977,309521886228262385869476298788),(980,66497856775238581375541381),(981,3285357),(982,2271899778577775274351287710793772),(985,1783487032539594798),(986,1008886589873487968),(988,1837530228068040750),(989,140754200436952),(991,99515734925349),(992,3481969),(993,563016480854868028),(994,15237560108916392214578),(995,810728206269186100),(996,4612122915425703477301),(997,657604719426961424),(1000,4612077878328575647773),(1001,4501537032072843501599),(1005,105563385004096),(1006,107598382910851808959569961),(1008,209465086230632),(1009,125352446599209),(1014,4612100397426224365599),(1015,1117012568181407864),(1025,15385071003414905503780),(1029,108312768225412),(1047,136349710581880),(1065,15570878633),(1080,4612068869480053448724),(1097,29319919505393919335858193),(1122,911161652015335430037306875921),(1135,8052963399303364416785811996164100),(1147,8855464075059792781364),(1153,1026907584580100126),(1159,125352446664809),(1161,1026937271394050132),(1163,1540297599323136085),(1165,8855464092651978825812),(1167,810733703222796349),(1169,1026919679208005684),(1170,92369245470760),(1172,98966315237428),(1174,15973810345),(1176,77379886400860856299815057),(1216,136905372737752),(1221,16040575151),(1222,99517413433477),(1223,846776247090651269),(1224,1720443785051881534),(1225,1540295950055694421),(1226,6383316631413488566420),(1227,114860497212369227316109380),(1228,37783101282031965672382500),(1229,210013029818430),(1230,3416421),(1231,3383639),(1232,3416445),(1233,3121505),(1234,37783433354953239219109968),(1235,37783433354953239219109920),(1236,37783433323428041827393568),(1237,544759509646406076895413289100),(1238,1531274456680013844),(1239,14130498728526183006240),(1240,3383679),(1241,3137917),(1242,37783433399987586090909756),(1243,4612100397426023039007),(1244,84121498599454),(1245,3121521),(1246,12147720312),(1247,1153027619291521184),(1248,1157562001754161216),(1249,9297884160865784561694),(1250,977365239832772680),(1251,77380587561785990764036241),(1252,210564597858408),(1253,11140980807),(1254,9150310206077084893214),(1255,277332120402534598015944507438),(1256,869283249036984350),(1257,25233924200),(1258,2892119),(1259,36876591425296876916408352),(1260,140750441799840),(1261,36573474423088291454156820),(1262,977365238222061640),(1263,13134550210373355077668),(1264,3416405),(1265,2892117),(1266,12654903335411828523040),(1267,3514721),(1268,1720443785052012638),(1269,3449173),(1270,1720439936224313427),(1271,9445818439365111021737),(1272,29319845709414273399390228),(1273,12581116359116990316576),(1274,70729281728435107755532450),(1275,9445818439364976648352),(1276,15570616391),(1277,136901278269492),(1278,16711122996),(1279,9150274193224595308596),(1280,9445872508951536042172),(1281,139104864895060),(1282,16979525716),(1283,564567155771003225575670390932),(1284,16979230772),(1285,1581231),(1286,126035128867289459990429732),(1287,2150158270771006118241827568320546),(1288,16979525684),(1289,14020088513050473570349),(1290,8053653556),(1291,2150145892881844370974053398265860),(1292,12544200348022021005337),(1293,1116972980930379896),(1294,1053948428361834658),(1295,977365239832690760),(1296,2924885),(1297,8855464059666629992472),(1298,3514709),(1299,9297843613625530097688),(1300,99136086640987943144554504),(1301,7822144650911939199040),(1302,7895931627206777421888),(1303,725165861937872960),(1304,725165861937872926),(1305,127554691555464),(1306,3449209),(1307,29319587432472643843104793),(1308,1720439935150547006),(1309,1032496701269499159556171407428),(1310,1044931881915711623),(1311,187474853675112),(1312,9445818439365110866080),(1313,8633945523490613641361),(1314,7969862734086948462728),(1315,711649014467035166),(1316,869298093987987519),(1317,9445872482559699689625),(1318,188574365302888),(1319,14020088513049399885853),(1320,208915598639164),(1321,208915598770236),(1322,12581242474750769070140),(1323,1720439935351873598),(1324,64079746868077093224218708),(1325,869298093920936096),(1326,111225344864159682825683021),(1327,7969714102104837128325),(1328,3579082729299831734292),(1329,3449175),(1330,3137879),(1331,3449161),(1332,257520848090832965900827885576),(1333,257520848090832965900962103304),(1334,1139531116677685405),(1335,37783285731459404239716384),(1336,12544348966810663952413),(1337,1535780805556273184),(1338,37783285731459402226376733),(1339,1589839396126556220),(1340,37783433305410893599178784),(1341,4353868500592792944672),(1342,1585320401322639391),(1343,1540284404713799750),(1344,1860039978257104966),(1345,208915598770268),(1346,12581147876616525348872),(1347,8560081976655388745861),(1348,136353871233054),(1349,302093037066762025235068084265),(1350,1589837746590695486),(1351,1531277205727518788),(1352,126034501659974905484714052),(1353,3121495),(1354,1535796200598110268),(1355,594280135524861878253524885588),(1356,3514711),(1357,136899399221272),(1358,12544222866021097578525),(1359,37783433305411993916112928),(1360,107598124629397786098835497),(1361,29319919527918514005606420),(1362,4612235505416387600413),(1363,14020088513050473627693),(1364,3514697),(1365,77379886400854259230040221),(1366,12987016787982039646225),(1367,963862685744357416),(1368,117658348167263),(1369,14020088513049064480837),(1370,12544240884268099321929),(1371,810733700538114069),(1372,1585381974309830688),(1373,3121493),(1374,62871263824369476659413128),(1375,6641476438213530296372),(1376,136900472766504),(1377,3547433),(1378,37783433354950489835978772),(1379,8633913990596103823522),(1380,633896030576466288917735555229),(1381,636376444237482486235549663284),(1382,4612231011162609123357),(1383,636376444237428443040021217320),(1384,99136086609449551411879944),(1385,99136086609449551411879961),(1386,136901277941812),(1387,11207770152),(1388,13134635782615975370820),(1389,1080989261941514281),(1390,995364245246640188),(1391,562997787680579615),(1392,1022575349041144902542183407666),(1393,15385147558010427047996),(1394,13023910282177444184112),(1395,99136086627470547662479430),(1396,2924873),(1397,1153058409375604951),(1398,3481929),(1399,79172421296209),(1400,66497856775238581375606917),(1401,4868332964281207526567476190085256),(1402,1535745066797269000),(1403,12544222866021097775172),(1404,981897982156210240),(1405,869298093987987615),(1406,12986944728738130296861),(1407,62870636594536924620849285),(1408,27808430166941764950327304),(1409,7121298999746992791697),(1410,105564323971112),(1411,3579060210201176481821),(1412,117658684211352),(1413,963875884648546357),(1414,285878490587646389006493622046869407788426104005820450),(1415,812120101569144593535388164121),(1416,16712032380),(1417,1153058409375522969),(1418,14093861976346131390495),(1419,53199193175658590463164552),(1420,96718234826099057001496593),(1421,7084252354570109820981),(1422,188022327394335),(1423,633896029395861152452834492561),(1424,12544348967910376710164),(1425,12544348967910376710169),(1426,99136086640974748803276808),(1427,4464643547774654799954),(1428,118210385412126),(1429,98966314860596),(1430,12544348966810663755796),(1431,14130629332913497563162),(1432,309520677302483314083717840944),(1433,136904567210150),(1434,954849988797194324),(1435,117658348617861),(1436,1359935),(1437,136899801284638),(1438,25692699239100777366757384),(1439,1134993975838253151),(1440,13135216812939207835715),(1441,1013428677844263110),(1442,1013430327178879174),(1443,881516070503235676836121051156),(1444,136353871331448),(1445,1711436585461653564),(1446,4612068869479717904409),(1447,869298644079460476),(1448,114857251049340192068108348),(1449,1032479775865302696979031826468),(1450,1950076232515354632),(1451,1711436584052072507),(1452,8633945525139679756445),(1453,3449189),(1454,1711436584052023325),(1455,9335106449725394895010),(1456,12581165904211053658180),(1457,77380144799408473029337248),(1458,1711436585461653596),(1459,1720442135784071215),(1460,186923151433795),(1461,544992735825420373),(1462,307042983687519092713074475052),(1463,855787295844065437),(1464,36574359943368872609619988),(1465,563016480854884414),(1466,4612231011162743357471),(1467,3088741),(1468,228706539716712),(1469,37783433413511580186640476),(1470,65288193054318210818154536),(1471,103366240837765),(1472,103366240018453),(1473,14020088513048594579485),(1474,117110068772916),(1475,869298644079050780),(1476,309521886228293921513503588400),(1477,74959046082809493912723521),(1478,136351589531748),(1479,881470134163100590107704205380),(1480,36574359983904018504687648),(1481,99136086640974748669059080),(1482,99135754491495030840434705),(1483,210014640627806),(1484,107598235323386772811522116),(1485,12147720276),(1486,1080989263015518249),(1487,8855391997672062066729),(1488,115465402830529009944223776),(1489,940942028867007175288410374204),(1490,99135754568056224505602065),(1491,8634103167071704154212),(1492,4612231011163414446111),(1493,1004371444501381182),(1494,851249057170784348),(1495,15973810351),(1496,16175136943),(1497,981902380337037398),(1498,1153027620096835743),(1499,1531274456948449348),(1500,208919893876828),(1501,4612122919274463854624),(1502,4612122918172804513823),(1503,14610298741271156064322),(1504,29319919496380670217003033),(1505,210022760693822),(1506,1080987069898653895),(1507,12987070831177568526368),(1508,9445602263833278390417),(1509,15348127970173423058976),(1510,1032479775865302696979031826500),(1511,9445818439364976574609),(1512,72845455265533976401526924),(1513,2292179711696774801765023678332960),(1514,1711436585126035547),(1515,29319919527918515347783700),(1516,1932097572764876832),(1517,37783101282034714451451940),(1518,107599010100150317097787465),(1519,12752117929),(1520,1697910392141611040),(1521,37783433354953239218593817),(1522,1121528813937426625),(1523,12986944728737324933137),(1524,12986944728738130567197),(1525,4353845980395632582676),(1526,139099496022056),(1527,8855464068462723014696),(1528,42540427909024748703890405990354649232),(1529,563003283292282909),(1530,139099495890984),(1531,9335137997463043195040),(1532,65289115459091285479432232),(1533,117109263073320),(1534,9445746397715736297565),(1535,194071923441768),(1536,1080956277666684968),(1537,13872708232287741607976),(1538,92369244717086),(1539,125905356095528),(1540,136900472373288),(1541,7969714099905478402181),(1542,7969750128699073953825),(1543,756688856548106280),(1545,1693419988264558665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695758,get4 s2695758 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695758 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2df4608c64f11b1 0x2bc4668bf911ae 0x2b025bec3151192 0x30562498bf9876a) (w 0x153460bc4e31821 0xd944cd8c149833 0x1e2c4d8878d13c2 0x2b8a60ac1a91832)) (q (w 0x193c46c84e317f2 0x30643c68c1505da 0xc0446b83151192 0x230405788cd0352) (w 0x233429488c716fa 0x1ca218acc05015e 0x21ac23e86650a4a 0x47c08b8c0d1196))) (q (q (w 0x195446c88d709c6 0x22fc05788cd0cb6 0x1d625bec8c9062a 0x2ffc57e4c0d80e6) (w 0x1a1c31c866a982b 0x1e343c789a1146a 0x22fc3308b7c8c73 0x11c0a24315862a)) (q (w 0x1af43a483be96fb 0x30664f08a9c8d7b 0x10bc2fd867f141d 0x26c424e869b0d32) (w 0x2c3434d4c1b933e 0x1f343eb89b113ce 0x169c5fa86630cd6 0x117c46888c3110a)))) (q (q (q (w 0xdb412b825906be 0x14a4443837111a6 0x235a586c37310d6 0x2c365868bf58c9e) (w 0x196460ec11f0981 0x233458683990d4a 0xc541ab81d5118e 0x196c45f4b0d815e)) (q (w 0x30160ce8c04983f 0x232c55786651722 0x308625e84b311ae 0x231c61086691839) (w 0x2abc2a44c1d919a 0x22fc54e89e10f1a 0x12e4465847d0cb6 0x23242728c1d11ae))) (q (q (w 0xc54586884b1842 0x2bc46688c708be 0x198c2948b90961b 0x28d46014c1d833a) (w 0x14642a44c038f1e 0x19942928c218cd6 0x47c08b88cb10d6 0x169c05788cd08be)) (q (w 0x1d72611c8c711ae 0x127c00f83cb11be 0x23444618885124a 0x267c08b85170cca) (w 0x232c332866b0f9a 0x136427388c90966 0x233418a8c2309c6 0x169c58688d9015e))))) (q (q (q (q (w 0x123a28bc8c711ae 0x1e345fcc9e117f2 0x308e23e84e30a92 0x12f446588c9155e) (w 0x2c3446c85170972 0xc5405788cd08be 0xd7c53a4517918e 0x162c1ce88bf1096)) (q (w 0x20140ef82d7045e 0x234c6118b0d88c2 0x304433386af110e 0x12f446588c9155e) (w 0x1a8c3354c238972 0x6542a8878f146a 0x1e32612cc2311ae 0x212c27485490d96))) (q (q (w 0x309438083270c96 0x196446c888711a6 0x234c32c88d9161a 0x232c33284c1110e) (w 0x145c46a8c2311ae 0x2bc4668315118e 0xd7c53a8bfa8d97 0xc9c6028a9e961b)) (q (w 0x19dc2748b0d072a 0xb5c0ef86a911b2 0x2492586c461100a 0x2dca602c14315fe) (w 0x212a612c35f0d46 0x77c16b8b0d180a 0x2c362268461100a 0x30163548c2511b1)))) (q (q (q (w 0x26c446f87b30d29 0x1e2c1e58369133e 0x19942a886d30ef6 0x2d6414982fa8ef7) (w 0xb5c04583950162 0x21ac3bd81a7100a 0x50c4928117003e 0x221c461888511a6)) (q (w 0x236433b8c2311ae 0x301446a81d50d52 0x308c46b8665161a 0x1a8c601429391aa) (w 0xa4c42584e90a92 0x1b2c35488d9161a 0x130446b88cb0cca 0x231c28b88d51846))) (q (q (w 0x47c05788cd062a 0xa4e05788cd181e 0x17fa28bc99f1325 0x307a1f6c5e107da) (w 0x230432788d70602 0xbbc2c046a38526 0x4cc2c846cb8926 0x1dee2fb81338b1e)) (q (w 0x1b2e4f0899d0d95 0x24960d485250aa1 0x1282586cbe10cd5 0x19842604be1933e) (w 0x235c18088bf023e 0x2bc14988c1062a 0x2bc60788cc9807 0x303e3338990980b)))))) (q (q (q (q (q (w 0x1e343f8854d0706 0x2324271847d17f2 0xc5425c88cb097a 0x230435188d91806) (w 0x2bc46688c70526 0xa644c54293980a 0xe0e1af874a862b 0xc3446b82ff1811)) (q (w 0x262e14988270d47 0x1f4c3c5864317c1 0x18ca3e9c6670aa2 0x28625f0c5d1089a) (w 0xc1c5fd4a19876a 0x18e25fcc293104e 0x2aaa31cc5d30b36 0x23221a2c3451486))) (q (q (w 0x1d625fcc4e317f2 0x2fee17d80c1009e 0x307a546ca8d0a99 0x300e1498827060e) (w 0x21ac3fb81a317b1 0x2f661af83731322 0xe5440282d711a9 0x15240ca81b90c22)) (q (w 0x279c343866b0a9a 0x1fcc3fb89a1146a 0x2fe45ec86770fe2 0x23043318c0311b2) (w 0x184614988271316 0xe5440282d70d69 0x15140ca81b90732 0x300c46c8bf917b2)))) (q (q (q (w 0x262c46088d70cc6 0xfb25ecc293104e 0x19ac30588c70b42 0x1b0451a87b10f4e) (w 0x99418b878f0dba 0x2f644d38a9f0a9a 0x18444c88695050a 0x300c46c867717f2)) (q (w 0x235c33188d1110a 0x2fe40d78a9e87db 0xd3c46c884b0cee 0x22fc1f6832706a2) (w 0xa4c41388d7060e 0x4ca1f6c98b1182 0x30241f646118b62 0x283c21a818497b3))) (q (q (w 0x120423f840f02a2 0x1bdc4618491092e 0x15343c689e10f2e 0x269c13282430dde) (w 0x22144688677153e 0x90e32988c8830b 0x1b7439b836b030a 0x221446889a704ca)) (q (w 0x1e2c4d88991050a 0xcb417689d70a9a 0x19dc54f8bd9067a 0x90a0c2c98b07da) (w 0xbb40c2863d0922 0x27841f68a9f17b2 0x304433b854d0f1a 0x16d446a418587da))))) (q (q (q (q (w 0xf2c21884368903 0x10c64d8899f0bf2 0x10de33a86530985 0xfb43298c171191) (w 0x290c1cf4185830a 0x138c121473783b2 0x2b3c463845f134a 0x236433b86af11aa)) (q (w 0xfb44c588c10d4a 0x5ba121c3ed0ca2 0xd143b943ed8cce 0x6bc4258243068b) (w 0x68c43581b9100a 0x221c1498827030a 0x6164c588c111a6 0x21aa121c6a31181))) (q (q (w 0x61455785290256 0x198c33b8b7a830b 0x166c32d88d90ba6 0x195446b865f119e) (w 0x14cc09688ca8d47 0xd7c1b9886b16e6 0x3f40758bfb0eb2 0x13bc42581dd140e)) (q (w 0x23342cd86a309aa 0x236432f88cf030a 0x235c33088c90cb6 0x286446346a38caa) (w 0x197c46787cf13c2 0x1c040ee884b09de 0x234c35188d50d66 0x233433088c9110e)))) (q (q (q (w 0x23641498827030a 0x168446346a38cb6 0x233c33186a30cd6 0x287432a88d70cbe) (w 0x2e4a351c88711a6 0x34c09c477380ca 0x774402884b00ca 0xa4c413819503ca)) (q (w 0x145a4c5c185119a 0x262c43586e50a66 0x199c0c288cd03a2 0x28763a783e88a2f) (w 0x19dc277833d1369 0x22fc1838bf4936b 0x2a7e14988270d46 0x26441f58a670fe5))) (q (q (w 0x235403284630b3a 0xd4c39b864b100a 0xed44da884b03ba 0x233435886531192) (w 0xd7c18388d7030a 0xdc4469836d04ae 0xa4c41386a3117e 0x235c56088c7110e)) (q (w 0x209c35188bf060e 0x2a7c46c47378526 0x262c5fe47378e6e 0x1fe43f886ed1522) (w 0x23241da86750b32 0x61446686b10ca6 0x1a8c45f830711ae 0x125a4dac293104e))))))) (q (q (q (q (q (q (w 0x1bb44f5898b17fa 0x232406c87eb0fca 0x61446686b10ca6 0x1a8c45f830711ae) (w 0x1bea4c5c293104e 0x26d417586970bf6 0x230c44285d3013a 0xdb412b825911a2)) (q (w 0x19dc443837111a6 0x194c46483b51316 0x236432888cf118e 0x232c25a835f0c9e) (w 0x235c1b9886b0a66 0x209c35188bf060e 0x146c0c288cd0526 0x12d433a84810e6e))) (q (q (w 0x1ac439b85331196 0xc1c46b8185119a 0x1a8c45f837310d6 0x124a37dc293104e) (w 0x174c46383b516c2 0x2354467859911b2 0x260432886750c9e 0x18f433388cb096a)) (q (w 0x232406c86fb0c76 0x61446686b10ca6 0xa4c413830711ae 0x2e8a37dc6a3117e) (w 0x19b43f4858505d6 0x212a39bc771144a 0x1cdc24b84ef1592 0x234c46383b50442)))) (q (q (q (w 0x194c46480d9110e 0x19d437d82fb0b32 0x1ac432888cf0ba6 0xc1c46b8185119a) (w 0xa4c41386a3117e 0x233435886750902 0x22fc18388d7030a 0x120614988270d46)) (q (w 0x22fc18385b511ad 0x262e14988270d46 0x163c43580a70325 0xf2428d85330642) (w 0x128c4c982cd05ae 0x145c4cf8399073a 0xed4249876b0cce 0x194417d88cf009e))) (q (q (w 0x36444388d31316 0x232c23e88c70df6 0x1ac432988c9096a 0xc1c46b8185119a) (w 0xa4c41386a3117e 0x167439b8492809f 0x194446783b50ba6 0x232c23e88c701b2)) (q (w 0x233432988c9096a 0x22fc18388d7030a 0x235414988270d46 0x271a027c481009e) (w 0x13c60840a783ca 0x1a8c45f830711ae 0x2862027c293104e 0x1b24249418589de))))) (q (q (q (q (w 0x209c02782428903 0xed424b404f8526 0x147424187288487 0x2ddc335429389b2) (w 0x24742cd8b410a2f 0xe6419187528a3b 0x1ac42b346a3873e 0x1cde03b8a5e8df7)) (q (w 0x125a443c4e316d1 0x2c1a4c5c0d309ca 0x148c5f449b5874a 0x2a460d38aac938f) (w 0x2a7e35384750ad1 0x1592557c20705ed 0x2a043a74ac1889a 0x2b261ab86929503))) (q (q (w 0x1afa351c6a305ed 0x123c48a876b133e 0xe8c1d383a50972 0xea41d1835a959f) (w 0x2c1e0d4854c86b7 0x12b25b4c0631185 0xe943664b7780a2 0x138c56746cd8746)) (q (w 0x2dee038823a959f 0xe525ecc1b91559 0x6542a64be986de 0x2fe60d1854c97eb) (w 0x159a5fdc5231229 0xe725fec6ab03c6 0x134a148c2370522 0xcdc5534c038a6e)))) (q (q (q (w 0x30162df8926954f 0x302635685bf0ce9 0x304603880770741 0x305e0ea80f302f5) (w 0x19aa51fca3f091d 0x16643354c1f8b42 0x309632e89109847 0x309e180865f11b9)) (q (w 0x26d608f89b51229 0x1ea25fdc11f17f5 0x135449783a106ae 0x123c44380470222) (w 0x7544ed80c5028a 0x23741d189b510a2 0x12743bc89e10cbe 0x199461388f517f6))) (q (q (w 0x47c48a8919074a 0x8e23d4cc25074e 0x26d61048887843a 0x4441d08063015e) (w 0x2da2057c7a90236 0x1ea405781111822 0x16b44da88c2815f 0x26d6328892a8f53)) (q (w 0x293425140af815e 0xe9408f89150cca 0x1944526c92b074e 0x2432057c0af0b32) (w 0x4441d081430f52 0x267c3e6866b0236 0x47c48a83a70946 0x267c3e68c23074a)))))) (q (q (q (q (q (w 0x47c48a83a70946 0x199c05789b5074a 0x15a2057c11f122a 0x2a0436647a9889a) (w 0x24741d383a50b3a 0x2432366c0af121a 0x1f3433589b58b42 0xe94291849d133e)) (q (w 0xdfa540c665074e 0x19d432a892f0d5e 0x194c48883a50c9e 0x2b3c497437f8b6a) (w 0x194c488837f0c9e 0x1b344938a811256 0x24521bfc0af123a 0x230a1bfc37f023e))) (q (q (w 0x24741ad8b41180a 0xf9c486435b8b32 0xe940eb814500aa 0x13bc24a46cd8746) (w 0x12561d183a701ba 0x125442880f10d99 0x289408d81110742 0x16641ad87a51552)) (q (w 0x2464327892f097e 0x195446e80af06fe 0x24321adc6531222 0x1f945ad8b410b3a) (w 0x249c19a8677013a 0x19d408e86ad11ea 0x24bc32a88dd06b6 0x2bc48e84bf0c9e)))) (q (q (q (w 0x24721adc37f1232 0xd6c49580af136a 0x2bc1ad8a4c815f 0xd6e1fa8540815f) (w 0x1d8a0acc1590649 0x1d8a1bfc0e701ee 0xf62072c0e501e2 0xaec4fa43a1851e)) (q (w 0x180c15f862e892b 0x8ea1a5c6930696 0x29ca10cc219057e 0x1b362728a9d033a) (w 0x21462718677134d 0x230e271867713ad 0x24760de81a90ffd 0x249e1ab86a90d25))) (q (q (w 0x26d606680df0d8d 0x1e6a4fac4e315c5 0x20f400880170036 0x2a0627c8c02949b) (w 0x2b3e01980290469 0x2d0601b802b0469 0x293e33b833d149d 0x15425b4c33b0d15)) (q (w 0x214a5fdc461034e 0x104c0444c038b66 0x104e3d885fe8113 0xbea602c47d15bd) (w 0xdc45ef4c11843a 0x30961da88969847 0x229c2c086611136 0x19ac3e7899d0cbe))))) (q (q (q (q (w 0x198c2cc81ef03d6 0x1cea613c655116e 0xed42c04c298436 0x30b60f781eb1857) (w 0x1cea617c30d1045 0x221a618c11b0222 0x309c618820500ee 0x81401582389867)) (q (w 0x11c17a8238986b 0x309c17c8c350e76 0x30ba17acc110182 0x1cee32a88b71866) (w 0xc9417d80c31851 0x8140ff825706da 0x22b40f4866f05ee 0x308c39d888d05ea))) (q (q (w 0x229a17ac73b111a 0x195445b85a30cbe 0x226a39dc2f5110a 0x227c330852516d6) (w 0x1cec08b811f10ce 0x18c451830f1046 0xbd44428655116e 0x1cee4f684a085eb)) (q (w 0x8da4f6c1c90731 0x3dc17b4c2783fe 0x19dc29186949853 0x26b627189ac985f) (w 0xed42d08a3b16f1 0x2fa60e48be89477 0x3d4179833d108d 0x22240f581ed018a)))) (q (q (q (w 0x16842c04c3385ea 0x7ac1d7865d114e 0x30cc24c899d03de 0x1dfc3e64c358e3e) (w 0x16842f0477f8cd6 0x14841e5877f0b4e 0x1b7c370870d0f56 0x12ec45184e901c6)) (q (w 0x1a2c26a8411186a 0xbcc32988b70d12 0x8fc0f580070006 0x1c7c44d88ab1122) (w 0x225c09884831342 0x7bc17a88890c9a 0x110c138400383da 0xb4c5bd80078b22))) (q (q (w 0x169c4598c03043a 0x149444940e38b32 0x1dbc4338801034e 0x111421c8c31022e) (w 0x46c24d83c904e2 0xb4c2db823a847f 0x16842bf85d31166 0x1dc601821d114e)) (q (w 0x8fc0f781eb1862 0x1dc0a284bb1146 0x222418288851862 0x1c7c619899d05ea) (w 0x194c45b423f83aa 0x2234423823f088b 0x226c0018335067a 0xe17a8889112e)))))))) (q (q (q (q (q (q (q (w 0x8fe17a82ff1111 0x22da370c00710a5 0x226c329876f860e 0xc41182f51112) (w 0x1d2c43340038cee 0x211a3bfc35f06e6 0x754451886717e6 0xbd444481e30392)) (q (w 0x38c03b82128f57 0x85c44b823b046e 0x22b40f48b5906a6 0x223418288850b32) (w 0x222418388230602 0x45c43340e385ea 0x228c071884717e6 0x1eac1ce83950d66))) (q (q (w 0xb4c18388230936 0xc044468305110a 0x22343bf82f51112 0x1fc417a88890602) (w 0xc5bc40e38006 0x169c44b40e381c6 0x1f3c071866b1166 0xe44d84450006)) (q (w 0x22242dc83031109 0x8242c340e385ea 0x264c299886683d3 0x19dc3268779022e) (w 0xc23e81ef03da 0x1dfe1e48c02888b 0x19b417986830b05 0x1dac3b886d10f8a)))) (q (q (q (w 0x7ac0f684930eea 0x309417a888903de 0x36423e8651114e 0x111441182f51112) (w 0x1114411876f0006 0x30b2001c2f51112 0x229c44b85a10a2e 0xc9c17944458cae)) (q (w 0xc22288ba8a2f 0x107c13c85f2888b 0x107e22288b684f3 0x1522071c0e31045) (w 0x1a0e22f84458a46 0xc45d864f083d 0x107c32c889a883f 0x13d2001c0031176))) (q (q (w 0x4fc11d441f8812 0x199c001413f843a 0x13d608f88228007 0xc44f823f847e) (w 0x65422689f08f57 0xc9c2e8839f0c6e 0x1b4433682f30b06 0x36412187750ee2)) (q (w 0x208c44b84e3076a 0x12e445d88a71146 0x193c44d8651096a 0xb4c2df86530cea) (w 0x22240f781eb03da 0x1abc001889f05ea 0x208a0f6c7ab111a 0x227c33a84b90606))))) (q (q (q (q (w 0x1eac44686af0006 0xbd444481ed110a 0x47c44f41ed8b6a 0x225a071c0e30006) (w 0x1ac40f7c8a317b6 0x226c0f688b303d6 0x22ec32888a70ca6 0x12d40f745838c9e)) (q (w 0x229c45d85830cea 0x227c0f586510c9e 0x226c0f688b30006 0x2232071c0e30ca6) (w 0xc44f80e3047e 0x7ae03b814481c7 0xbd444480e30edd 0xe001889f09ea))) (q (q (w 0x5fc24c865d0835 0x2be057882c81c7 0x1cba0f6c3a90add 0x3ec1bf41ef8752) (w 0xbd618380ae847f 0x305a10cc5b70431 0x1674462437f869e 0x106e27585dc8753)) (q (w 0x2dc227ac5a5161d 0xaec148456f8cca 0x29e35580a68523 0x9722c1c1af146d) (w 0x1674135425b84b6 0x2860e080a084bb 0x1cea135c5310861 0x6bc5e044318cce)))) (q (q (q (w 0x1cbe29187d28bbb 0x2021a5c5b70695 0x43203fc07f0016 0x13a006c109001a) (w 0x199c61740818616 0x43620484068213 0xfba135c45104d5 0x5fa203c4d709c2)) (q (w 0x1cee349827984f2 0x101a35ec0030d79 0xc55a8493136a 0x1dbe2628566880f) (w 0x2e9a2dec5bd046d 0x1c740f647ab92e2 0x1c410d82388fa7 0x19ac28c85529003))) (q (q (w 0xecc2ea857c8a33 0x2acc24748238c8e 0x20b64d089e109d6 0x512423c0f71815) (w 0x2ef2433c4bb03c6 0x118428c488589d2 0x25cc2d0893e9113 0x290c406488d921e)) (q (w 0x224622f8465127a 0x224e2328461127d 0x5c008801b0f95 0x27544c94897902e) (w 0x138c44fc5491137 0x229e19b868a9147 0x15fc20785d7141d 0x10c2207c0030b02)))))) (q (q (q (q (q (w 0x14b425045818a66 0x14ac2988a0e8a5b 0x11b400845d78006 0x10242a648ab88e6) (w 0xc04d48ad8aa2 0x21600180848137 0x285a004c0030011 0xc36348b38006)) (q (w 0x1b0e00186c28d8f 0x1c5204fc003013d 0xc38747158006 0x1b0600186c08e1f) (w 0x237a36ec0030db9 0xc1b048b78006 0x22ee0018a0e86c3 0x26d2462c0031835))) (q (q (w 0x18fc32240038006 0x2104259895e8c7f 0x12c425e88348c8b 0x10a44e746458c8a) (w 0x171c2a888ad0c1e 0x1cfc1c28281015e 0x6a4392871f13ce 0xd942948a570d36)) (q (w 0x1c7e10e804e8c1f 0x1c964a284b91065 0x1cfe17e85b9009d 0x237e41f84bd129d) (w 0x1a6a487c64f12a5 0xbf402785b90ef6 0x22ea3bdc3650a52 0x7ec2a7861d0822)))) (q (q (q (w 0x16cc4a0897508be 0x16642e385fb0bf2 0x1d0c4f387410f82 0x16dc4c24741870a) (w 0x8d23a0c7410e87 0xad440d8079043a 0x1a6c3a0829f0e86 0x7d4057867f14ae)) (q (w 0xbf4027860f05e6 0xc043bd82ff1082 0x6a4294863f0d32 0x1dc417474186ca) (w 0x1dec4208741110e 0x13c30782f303ea 0x18fc18082ff05fa 0x61a307c3650a52))) (q (q (w 0x5440c3416782ce 0x1e140b3841f019a 0x10a41f7870d0de2 0x5462a68551115a) (w 0xc0442084a10f25 0x14a417f899b14c6 0x1e3c0a8416786ca 0xbfc05781670df2)) (q (w 0x264434d85c70352 0x14a434c867f14ae 0x13a0a8c60f06ca 0x19444bb416785fa) (w 0x19a43228724883f 0x5463bd81508c1f 0x191610e85b30b21 0x257c37cc11f1081))))) (q (q (q (q (w 0x198c33382ff0ef6 0x2ec0c4415182a2 0xae43cd824104fe 0x1fec378871900de) (w 0x20c4227846107de 0x1364344861304be 0x2bc29486770f2a 0x117c41840bb9076)) (q (w 0x22b405d8a9a8313 0x8ec11b802d0aa2 0x153417e86f7043a 0xa7c17f81670e7e) (w 0xd943fc8745070a 0x1fc44d087f713ce 0x2ee29481a902a2 0x1cfc120c21d0475))) (q (q (w 0x1d141c2829f02ce 0x6a41b281510ff2 0x250c230881c84ff 0x154413f80790c9e) (w 0x2ec29487f713ce 0x9fe0d4815102ce 0x8ec05b84490099 0x203c318807903a6)) (q (w 0x17443098461129e 0x138c34488571266 0x113413f86770f2a 0xa7c0b3854d0aa2) (w 0x26843fb89e7070a 0x194c0c085290fe2 0x1fe43a2873f0176 0x2ee0d4836502a2)))) (q (q (q (w 0x2fec40d80790481 0x1fdc4f385291282 0x21040b38385053e 0x1d1417f83010176) (w 0x6a41b281510ff2 0x250422f87428483 0x59c05d82410aa2 0x5443fb89e70602)) (q (w 0x186a05dc1a90a52 0x1cdc417415188be 0x4400b87b48483 0xfba13fc9670036) (w 0xf2c1f142b98d8e 0x187a378c44f0c27 0x7641cd461f96b2 0x8ec01682368e33))) (q (q (w 0x1cfe150804e8e4b 0x16543a0c1f3158d 0x290c04680b08e87 0x9b41cd477b80e6) (w 0x109c30a478584ee 0x1f344d885f90d2a 0x164a3cac7d50f82 0x512456c21f07ae)) (q (w 0xf161e2802f0072 0x2f6a4dac4e3160d 0x14cc25049d583f2 0xdcc43e89f18cce) (w 0x25c2507c76b133e 0x283c24983b50ca2 0x12fc49e8a4d01b2 0x11f420083fd07ee))))))) (q (q (q (q (q (q (w 0x173c3388132941f 0x12d4507895a8ce3 0x2532338c67112ce 0x195447686710ca6) (w 0x283e03189668ce3 0x25ec49e88d313aa 0x16d42dc8983129a 0x19d432786530f56)) (q (w 0x195447686710ca2 0xe3c20083fd07ee 0x285e10e85968ce3 0x234a51bc30511a5) (w 0x168c54dc97b05a6 0xcb445d4ab38b36 0x170c2fd87c30a3e 0x176c2a484331242))) (q (q (w 0x25fa219c4e30bb2 0x101a563c671146e 0x17c21785d51166 0x2b9c0a8861d00b2) (w 0x278455487c107d6 0x170c3e787d70faa 0x1661da84611242 0x187432b84331305)) (q (w 0x279c3e0897102a2 0x274c3eb87d500b2 0xb4c44b897b08c2 0x9fc14f8ac705a2) (w 0x25fc20083f707fa 0x2a6a02cc93d0ce2 0x16402fc5ad0b4e 0x166338897f127a)))) (q (q (q (w 0x10ce40b82d712f5 0x24f2025c04b04e1 0x173c496405f80be 0x174c33182268b87) (w 0xa7c2e185b30f56 0xb4444b867112fe 0x24f41fb840107fa 0x1e7a113c2d312f6)) (q (w 0x143442f80dd0cc6 0x25343d58059076a 0x1a4c32c865709aa 0xff41fb82271306) (w 0x17c1c385cd0802 0x24f41c7867112fe 0x166338897f146e 0x89e02c866111d9))) (q (q (w 0x173c2c880530b1d 0x88c028859680a7 0x1ea41f143878b9e 0x13542718aa912ce) (w 0xed43358a3b0fae 0x197c32d87ab1306 0xfdc49e8271094e 0xf242cc840107fa)) (q (w 0x259c30c83e2894f 0x1f5c26a84e31552 0x196c4c1866b1476 0x100432f87ab076a) (w 0xf2449e83fd07ee 0x164425385968c33 0x283c46944a78b9e 0x129c5b9821d0a52))))) (q (q (q (q (w 0x186425644a78cc6 0x2dcc28d85331766 0xdcc43e8663094e 0x196c3d589831566) (w 0xff41fb83870cbe 0xe3c1c6835f0802 0x164476867112fe 0xf4202cc227129a)) (q (w 0x512113c75d0e8e 0xc144bf43d18182 0x18661b9887c894f 0x23b2338c30f11a5) (w 0x2784247479f860e 0x205e2ed88ba8f53 0x512459c0f910cd 0x1954476492181f2))) (q (q (w 0x283e2dc88d30606 0x9c44b386b115d5 0x283c2c780530266 0x10ca029c3fd0b9e) (w 0x954458889108c2 0xf2424f4433927a 0xc3c60888d29123 0x2934029897f1163)) (q (w 0x16420083fd07ee 0x474099827e80a7 0x174c219861c941f 0x1a94358898304fe) (w 0x10041fe83f7053e 0x193c5a589829537 0x16454d8399064e 0x17e02f866a9537)))) (q (q (q (w 0xbc1e34ab38cca 0x12f407a8499028a 0x138c274894d10be 0x174c33b89a509aa) (w 0xff41fb84010f56 0x10cc2918b11158f 0x234c0ef806304fe 0x16c42dc897b05ba)) (q (w 0x2acc4bf8a0f0b6a 0xfdc12885cf0496 0x2ace029840107fa 0x2b1c294811910f9) (w 0x260c031827f0866 0xb74469864f03be 0x16d42d885b912f6 0x9442e7824b141e))) (q (q (w 0xff42008bb300a6 0x17c4bf443387ee 0x25fc3318ab30866 0x260a02fcab30866) (w 0x170c51b44338cb6 0xfdc2e78a0f12fe 0x260e029840107fa 0xfdc2d88a9b0f55)) (q (w 0x1f3c4d0840107fa 0x166402f87d50f82 0x16d44bd82dd03be 0x28de02982510496) (w 0x129e4c188d3094e 0x47c54dc11b04e1 0x260c25382330b2e 0x8ce02983fd0b9e)))))) (q (q (q (q (q (w 0x14cc0318bfb04fd 0x24f42e082d7112e 0x279c20083fd07ee 0x47c4ad805f0fae) (w 0x234c08b887d0cbe 0x23b417d821d146e 0x16602c80530466 0x1642c783c91639)) (q (w 0x47c08b895b10fa 0x1f344cf80530b9e 0x18c027405380be 0xc9c3838b4e80b3) (w 0x1ab423a862c80bf 0x17342e7813312ce 0x129e040897e8467 0x92c16c82db0466))) (q (q (w 0x8ce029890504a2 0xb6c11985b5094d 0x14c48282510496 0x92e458883c8467) (w 0x944095811f06f6 0x16e44bf805304aa 0x9c2029c2330b86 0x8742cb8053070e)) (q (w 0x14e11983fd0b9e 0x15fa119c5cf142d 0xdea12ac26104ca 0x81411c42d9822e) (w 0x136c34342db80ee 0xfdc507437b8cf2 0xe1e2e7840107fa 0xc0c1fbc5c311a5)))) (q (q (q (w 0xe1c41e865511da 0x23b42e18166870f 0xe1e1c389050caa 0x253432a89d511d9) (w 0x16c44b888d30ca6 0x259c2da897b127a 0x2c441c385b900b2 0x1006274885e870f)) (q (w 0x129e2be8ae907c5 0x2ad22e6c22502cd 0x5b22e7c6871576 0x16dc338462d89aa) (w 0x225e1af8baa8e0f 0xe1c4bf85c30ce1 0x260e2718a3a9163 0xc9c1a784010f85))) (q (q (w 0x22c2200c38712fe 0xe1c4bf897b0e0e 0x136c5db4707907a 0x1b043d348b1876a) (w 0x11a63b384688f4f 0x17562ea810d0c39 0x109e21385f90c35 0xe1c4bf86711079)) (q (w 0x19ec19686888c37 0x170e2cc85c28ce3 0xe1c4bf84330f3d 0x170c30d4433907a) (w 0x1d9e02882708b87 0x25fa119c3fd0466 0x92e1af83870496 0xe1c4bf8b730865))))) (q (q (q (q (w 0x25c2125c24b0b86 0x13842a943fd8cbe 0x25ee204861c8f3f 0x9441a7805f10bd) (w 0x263c092840280bf 0x174c34384ef10be 0x253402f865f12e2 0x19dc3838661025a)) (q (w 0xe7202fc61b0866 0x2741fe425186e6 0x7444d08395064e 0x14cc335887d0f9e) (w 0x23b42e1870700a6 0x241433b8663060e 0xe1c4bf883d061a 0x17a1fec4330496))) (q (q (w 0x23b433587cf1342 0x241433185c3060e 0xe1c4bf883d061a 0x14cc30c83fc80bf) (w 0xc34482805f12b6 0x92c1c3897f107a 0x10045da887c80bf 0x17c4b386b50a52)) (q (w 0xc1c48288ed0b86 0x92c2198681061a 0x14c41e87070c12 0x20b2029c38712fe) (w 0xbc24c405f88fa 0x1aac2868ac88497 0xe1c384897e87fb 0xcf4566440180a6)))) (q (q (q (w 0x10ce23a86328807 0x234a2e1c4d50d05 0x100447683050466 0x8ce24d838712fe) (w 0x1522200c4d91175 0x47c029461988be 0x277a029c23312b6 0x16b449e4233876a)) (q (w 0xfdc029838712fe 0x128a029c0530b32 0x2e642474387844e 0x1e1c27943f78776) (w 0xeec24744f38e36 0x1aac286876e8777 0xc3c027461b83ba 0x1c1e33d86888c67))) (q (q (w 0x21e2384c61512f1 0xfba3b7c1c303ba 0x14ac298867700be 0x3cc1a78a068f0f) (w 0xcae1958706905b 0xede1db83cb0571 0x210a383c65b1215 0x217e414883d8cb6)) (q (w 0x2192416c1d51059 0x88c2c9487d8cb6 0x234e32f88388447 0xae2476c65711d1) (w 0x137606d84dd09da 0x1096212842f0c29 0x2c52482c3b107dd 0x1c1c46d493d8cfe))))))))) (q (q (q (q (q (q (q (q (w 0x19fc18b8698929b 0x259e1e587d292b7 0x25c627584db0eb9 0xeda482c905091d) (w 0x21121dbc3b1079a 0x10444bd497f8396 0x104621384cb09e6 0x128a213c1f305f5)) (q (w 0x11f400183ef085a 0x16c1f3442d815e 0x196c473405b879a 0x148c5b544cb92da) (w 0x277e08d878292f7 0x95a26ec0cb09b9 0x14c1b7425780a6 0x283e0298aaa86df))) (q (q (w 0xd2220bc053082d 0x14c337434980a6 0x28de0298b588cdf 0x52a2c5c0530b15) (w 0x14c117414b80a6 0x1d4e0298752845f 0xc4a380c0530e01 0x14c5af431380a6)) (q (w 0x2ace0298b1e9557 0x24c2008c0530021 0x14c521493180a6 0x5e02980169487) (w 0xa7200dc0530035 0x14c166429d80a6 0x2b1e0298bf6859b 0x1a8a325c0530c95)))) (q (q (q (w 0x14c1a246a380a6 0x29e02980a6868b 0xd2a24ac0530929 0x14c455434b80a6) (w 0x2ba60298be89157 0x1d0a30fc0530c3d 0x14c3bd474380a6 0x14e02987408ef7)) (q (w 0x239a3a0c66f05ed 0xc1403189630cbe 0x7444104aeb92f6 0x8ba583c9d1106e) (w 0x2c464308b0f8d66 0x1a4258ac0110f8d 0x2b823dfca0d0f7e 0x19dc3c38a8305c6))) (q (q (w 0x27844d0848f16ba 0x11f433587cf0f9a 0x2bc1828b6b0cca 0x32c57582250c66) (w 0x38405e87c485c7 0x1e1c54186e30ae6 0x268424783bd0cee 0x19ac3e787cd13c2)) (q (w 0xc145b5866508fa 0x2bac1128633015e 0x216a171c56f05c6 0x20dc47388ff105a) (w 0x1b8e3608730877b 0x138c27780590779 0x18cc18282e309aa 0xb8e5758571044a))))) (q (q (q (q (w 0xb8c291805912c9 0x894040822516d6 0x18c4bd84ca85c7 0x942171c2e3060a) (w 0x52405f43bd85a6 0x1f3c4d087be817f 0x2ad20a4c5d30cd6 0x1624189473193c2)) (q (w 0x21122c4c6b305a6 0x1efe3b7885b03a2 0x283600d80171629 0x16ec10185e90b0d) (w 0x81c148866e8b0f 0xdbc24a8394840f 0x2b861a384948523 0xe7c1cc836d0929))) (q (q (w 0x2aac24a89be95d7 0x21b24dfcaeb068e 0x1a4258ac82101b2 0x3644734691866a) (w 0x3744144b1d906e 0x20e258fcab7103e 0x216a5acc8e901b2 0x5124bfca3112fe)) (q (w 0x174c2c24a3180f2 0x220c093878296bf 0x2de615a841096e3 0x2e660e281dd10dd) (w 0x2e9e0f181d7109d 0xdde1bc837704ad 0x2eae0ee835715d5 0x72570cae104a1)))) (q (q (q (w 0x2ed6008801b002e 0x207c07580fd0f35 0x21cc55a887a976f 0x2fe17080be9783) (w 0x95a2bac5750f89 0xb8c0274be986da 0xc9c2468b8e97ef 0x20fc2e9809d0ed2)) (q (w 0x2c1c32f85891072 0x31441b88251042 0x15cc18c8340960f 0x2a0c3e183bf0bbe) (w 0x26844f08677091e 0x304218cc66b0f9e 0x2e3e42283bf86e6 0x5ec43981530ebd))) (q (q (w 0x13545c7834f131e 0x1b0c01f83cd0632 0x1c343ae87330e92 0x14ac23e83a50e3a) (w 0x324062805f0a62 0x2c1c59187bf01ae 0x2fdc33b899d1342 0x199433587cf13c2)) (q (w 0x11f4251853312f6 0x199433587cd133e 0xd644c787648633 0x213c01f86eb0242) (w 0x2c8c06480d70d8e 0x23d4415886f0f0e 0x27842998bf70632 0xc66332866b0f9e)))))) (q (q (q (q (q (w 0xd3c0aa849515f5 0xed401f82268e67 0x30c399887b148e 0xbdc4c7817b03e2) (w 0x14ac299834f155e 0x19ac3e7805f0a62 0x128c1d186770cca 0x1f344cf8bf7171e)) (q (w 0x11f4249849109aa 0x199433587cf13c2 0x1cce39e85330f7e 0x291c1da803f070d) (w 0x3f432f83bf10f6 0x267c5fb847d01d6 0x17c29883a30f9a 0x19dc332866b0f9e))) (q (q (w 0x1ccc5c785330a56 0x278423e849317ee 0x25ec332866b0f9e 0xfe18c873d0a66) (w 0x1d920aac1550521 0x5ec0a98291824e 0x1bac1ac4387931e 0x14cc43784d5070e)) (q (w 0x3f41484359909e 0x213c5cc835901d6 0x1cf401f88ff10de 0x2fdc23e83190922) (w 0x1f3c4f0853312f6 0x5ea01fc6650cd6 0xf34470429182aa 0x32406b86c70946)))) (q (q (q (w 0x1e1c3e6899f08fa 0x19ac3e7882911ba 0xa4218cc03f0cca 0x23a21acc395058e) (w 0x1f1c2e987250b66 0xc4c359812111de 0xd4c34482bb042e 0x222c33b8327146e)) (q (w 0x3043e34313824e 0xb1c0aa817d0062 0xdcc189839506b2 0xc6424884d5024e) (w 0x21b40e88b23109a 0x222c47388db1052 0x25ec5fb847d007e 0x1f3c4d089e10a66))) (q (q (w 0x25a01fc6650cd6 0x5dc1ca841d05a2 0x5560aa836f0522 0x55443c861b0be9) (w 0x7fc102887d0a36 0x2e1c3df82f703e2 0x554069883c82ab 0x55638380c5090e)) (q (w 0x2dc20bec65b1385 0x81432d88830242 0x308c5a7429185ee 0x15c11342918522) (w 0xed40d581390946 0x1f0424985d50822 0x207437689e1133e 0x1f643e787cd0faa))))) (q (q (q (q (w 0x19ac2b7829f05a2 0x220c4bb898715f6 0x11f432d8b0f125e 0x14c429585330cca) (w 0x22f2189c65f107a 0x3045b843198cb6 0x2d3c24a82171682 0xc6432d83130686)) (q (w 0x554148817d0996 0x14cc01f849b0cd2 0xfc3838bf712f6 0x7445708aea82ab) (w 0x23cc436817d8d56 0x55444588e711b6 0xfc299897b17ee 0x1aac5d5403f96d6))) (q (q (w 0x45c0888a4682ab 0x2c42189c2f7040a 0x216c42e85d31092 0xc9c1a78acd0d12) (w 0x274408d865f0626 0x268433b85230a66 0xc4e332866b0f9e 0xd4e26e86c71209)) (q (w 0x14cc06283130521 0xe1e4b387c486b3 0x3dc00e81271089 0x1cf418980f301ce) (w 0xa42189c3590a66 0x2dc2148c3130a66 0xa4407380f70cb6 0x14cc01f8bf70626)))) (q (q (q (w 0x14cc08b886e8523 0x36c06583528627 0x36e15f82348197 0xa4601f82910625) (w 0xfc189c5330de5 0xb1c1b7403f8522 0xd4e4f6839f0523 0x2daa1acc37117d1)) (q (w 0xddc5ef403f807e 0x132e4c7898d0692 0x32606480d70d8d 0x15cc3e280bd0e15) (w 0x12340ba8b571506 0x9e38e8677004e 0x20943cd84cb103d 0x215400784ca817b))) (q (q (w 0x9c24784ef0ebe 0x14c4295866508fa 0xc3405e4027874a 0x278401384dd8e7a) (w 0x267c2518bf71342 0x1f3c02f847d0f9a 0x19dc332803f0cd6 0x2f2013c1270242)) (q (w 0xf3426e80cb0192 0x14ac5fb89e1004e 0x128c1d287870a62 0x1f3c23e87cd133e) (w 0x484332803f0cd6 0xc3401f4027824e 0x9e29980271042 0xfc013830d1079))))))) (q (q (q (q (q (q (w 0x2f62fd8696804f 0x87417d86cf0b2d 0x26c44cf84a30792 0x2fdc3e6847d0cee) (w 0x21ea064c6650cd6 0x45c43940cb822e 0x175603b875e89bb 0x128a2fac65b0e4d)) (q (w 0x186e3e6899f079a 0x9e06485f5004d 0x11f433b84db070d 0x2daa064c3a50cca) (w 0xc344144027804e 0x17d60138312870f 0x1b1e601876d0c89 0x9c01f85f5070d))) (q (q (w 0x104443f402796d6 0x8e411a85b7053e 0x300c43d840d03ea 0xf2402a8117043a) (w 0x1e1c20484a307d6 0x124c06e8003085a 0x26744cf8aa90f82 0x1f5c3ea861b13c2)) (q (w 0x11f433587cf0f9a 0x14cc29180270cca 0xfe09880af0a56 0x1a9c4158b79107d) (w 0x210c1f5806b0d56 0x13ac20486d50ace 0x2c542168009038a 0x37406f8b1f163a)))) (q (q (q (w 0x1f0424980d9019a 0x186c4f0899f1552 0x1f3c3e687d70faa 0x199423e866b05ea) (w 0x146c01382e505c6 0x135429585330a46 0x121c334849b098a 0x199423e8a3f007e)) (q (w 0x2429984dc8013 0x1ae1808026807f 0x278424980d91061 0x199423e866b0f9e) (w 0x2601f8009004e 0xfe421817d1055 0x261718009009d 0x290217ac6b30c95))) (q (q (w 0x23e2206c3730d66 0x1dfc25144118602 0x14cc23e83b510f6 0x199433587cd133e) (w 0x2408b853310e6 0x13162b987d2885b 0xe8c1db82e10191 0x14ac33284a3076a)) (q (w 0x11f44cf867700be 0xb8618380268193 0xc1c3cd44dd9062 0x1f3406484dc8ae7) (w 0x9c332866b0f9e 0x13762fd86168193 0x326004842d0191 0x2a0c17484c50f89))))) (q (q (q (q (w 0x14ac06487c30ade 0x268400483a30a62 0x1f3c3e6867700be 0x11f401386650cd6) (w 0x9e412803e8013 0x1ac17088371042 0x2421685330a46 0xfe55583988013)) (q (w 0x261718009009d 0x2daa035c1ef0c99 0x55440f40098012 0x8da064c843104a) (w 0x2fc20aac7250426 0xd7c60841ef9556 0x1f344d8869705c3 0x171c2e586650cd6))) (q (q (w 0x2600482e311a2 0x162c171c2bb146d 0x10b60ea83a395d6 0x45c262cb3b1101) (w 0x15be3aa888a8a63 0x172e4b5865511cd 0x17d609381211435 0x238230bc4cb0caa)) (q (w 0x1f9447489eb156a 0xc9c1348a510b7a 0x2540bc817709aa 0xbec1bb8191132a) (w 0x87409381210f8e 0x23c40e2856f08fa 0x15bc30b80958012 0x164a0c8c009018a)))) (q (q (q (w 0x16f62dc8007800e 0x210230dc76d0b21 0x1954326c86301a6 0x14c42628191163e) (w 0x242e580090a66 0x27f447841918a46 0x644375c9bd0dab 0x30144c441918012)) (q (w 0x17d2383c0090cb6 0x132e38388810996 0x2622383c0090ade 0x45c440865b15be) (w 0x2423e87070c9a 0x25426247078caa 0x314004847d15be 0x1c1c47889fd0e0e))) (q (q (w 0x45c41440958012 0x2b7c394886d0376 0x131623e84e30cce 0x264a385c2990ed9) (w 0x27f2393c6671532 0x64404a88e7098a 0x256004870711e2 0x213436a87d10a61)) (q (w 0x243838095163e 0x185c08b864c812b 0x64629986551102 0x86c12b8159025d) (w 0x303c1af82fb042e 0x17d44c98a990fee 0xbdc4c781ff105e 0x2624333849b069e)))))) (q (q (q (q (q (w 0x2aec3b4412f8cb6 0x2c3c4a08985156a 0x262432f897503c6 0x67444041598cb6) (w 0x5644b581170e52 0x4bc431864d09de 0x242432d89890cee 0x64433380c508fa)) (q (w 0x2baa097c56f0caa 0x1ac41b9839d05c6 0x14cc473886d0ede 0x1ac41d141598a46) (w 0x994371419183ba 0xc5c262c28505c7 0x26444f4868b0d0e 0x27ec298c67709c6))) (q (q (w 0x239c39387e90fee 0x199c0b281590322 0x7ac494461791b6 0x21b236ac4bf03c6) (w 0x139408b8729033a 0x2c7c18986d511ce 0x23c446d8617109a 0x15bc23e8667025e)) (q (w 0x2560048095018a 0x4be00488b90995 0x11f44e384e50201 0x218c43889bc8203) (w 0x254097800908fa 0xed4032825c825f 0x4be32a812e84bb 0x304005811b020d)))) (q (q (q (w 0xc4e1c182fa820f 0xe0e24983b51281 0x264c265c77913c2 0x17d444086670a66) (w 0x197c4ba898f08fa 0x244848009069e 0x185e09780950caa 0x95c50d80c30649)) (q (w 0xd6417d82170436 0x2ee417b81ff040a 0x13bc5968a250fd2 0x86e45c865b1312) (w 0x197c4c2876912e9 0x1fa44b589cd0b12 0x2cb40b78a250a46 0x199c4c4867709de))) (q (q (w 0x3dc59b865b0302 0x121c06081071436 0x218c10d88b90936 0x195423e80091212) (w 0x4be04a812f0c2e 0x2b7c43681270b79 0x23c423e849b13fa 0x86e10e8009025e)) (q (w 0x2aa2c4c04b0475 0x1fa42984447888e 0x12443b58a251362 0x56447389fd09c6) (w 0x11f40b281910cce 0x18ba0acc8db1116 0xb4c2df83970d9e 0x174c34588ef064e))))) (q (q (q (q (w 0x26c43f485d11596 0x19dc3b58a25158a 0x27f447484ef165a 0x11f433388db0ca2) (w 0x564426800911e2 0x25409788f10436 0x45450d40958012 0x180c2c8412f821e)) (q (w 0x14940d4872882b3 0x14c623a856c8437 0x287230bc1b91035 0xe52367c26b0796) (w 0x2b643b446d583b2 0x1d6c087887a8e0f 0xbda087c87b022a 0x16f208ac0f30692))) (q (q (w 0x278c55a472780e2 0x1cf64f186828e67 0x1ca226ecb6709b9 0x176440b47498346) (w 0x16f400582128eab 0x99e11c823b04ce 0x1dbe27d850b0035 0x1d223bfcb61091d)) (q (w 0x190420747498a4a 0x9ac3a786f0881f 0x1e1e0ee83a28de3 0x28323bfc3b50efd) (w 0x2102284c4f90a12 0x220408b87bf85fe 0x2423e87d395be 0x1fa43484817812a)))) (q (q (q (w 0x1a4653884ef144a 0x205e00488171311 0x11f408b8adf10fd 0xf8408b8bc0907b) (w 0x11f41778b5f091a 0x2d6c4f587df1362 0x123619a809d0fca 0xb7c18e8005029d)) (q (w 0xa8c1c085d7044e 0x1bbc226861d0556 0x109428d871b0aca 0x25fc23e84a31326) (w 0x2bc19a85450156 0x11f404a86910262 0x124c26a84db076a 0x12fc2468777158a))) (q (q (w 0x267c3f5847d0ba6 0x1f944f587df1362 0xcd404e87e70f82 0x53e33b883d012a) (w 0x25435682ff107d 0x19dc3d188308547 0xb9c2ba84928557 0x1f944f582ab05de)) (q (w 0xbfc33b809d0fbe 0xa8c04a833508fa 0x53e33386ad029e 0x16e410e872704cd) (w 0xa8e04a82e50936 0x25415182ff1085 0x1d6a0a7c817029e 0x75c39b8b7d0222)))))))) (q (q (q (q (q (q (w 0x3745ac885d097e 0x43a151c2e5018a 0x12fc56f81d70e6e 0x43e23e887110ba) (w 0xa8c08782ff1071 0xbfc04a410f812a 0x53c08789768547 0x45c440410f902e)) (q (w 0xaae1e682b8829f 0x43a15cc21d0b79 0x21e2087c8170ca2 0x2a4c4c942ef95be) (w 0x2ac4333831d94a2 0x11f424d82ef09c6 0xc76291831c8703 0x45c1c0448d89c6))) (q (q (w 0xe060878095066a 0xe0408782a3106d 0x25419a848c8703 0x22ea1c0c3810cce) (w 0x62c34d8429050e 0xca427084d70e5e 0xd9437b87f70662 0x2a6405d821b0352)) (q (w 0x45c4c988830f02 0xca6291892f08fa 0x402246c0510759 0xca404a410181ba) (w 0x199c1c0810f12da 0x43c1518842821f 0x22c44ba410f8702 0x1cdc32288bb138a)))) (q (q (q (w 0x218c1b485f70bf2 0x284c3a589e9127a 0x268402f87f714e2 0x264c3bc8a9913c2) (w 0x45c41788810a66 0x19dc09880af08fa 0x1acc0f189850cce 0x2404a896b1212)) (q (w 0x2e9c39b884e8653 0x264c3bc89e114e2 0x1f6c43785330cce 0x45c23e86b1097e) (w 0x1fdc170874a8703 0x199c29989931532 0xca408b838110f2 0x221a194c10f012a))) (q (q (w 0x22ea1c0c2090b66 0x1a5449e83690bf2 0x26843fb8a130e96 0x1de454c84eb09b6) (w 0x364299899302de 0xefc44044a38cee 0x1acc4c286670946 0x2449589091082)) (q (w 0x15d6194810f012a 0x126c0938b050b79 0x199c251886f044a 0x23d441586ad120e) (w 0x175e358810f012a 0x1a4627584db1175 0x15d619485d70ae9 0x244b5849b0571))))) (q (q (q (q (w 0x199c2518879024e 0x175e04a8919106e 0xe4c51b82170e49 0x1abc2eb89688d5b) (w 0x242ba896b11fe 0x2d32194c329021e 0x27044c44575867a 0xca608780090652)) (q (w 0x1a2c4c883271491 0x1de454c89a10fee 0x1ca44c982d3032a 0x199c33b85230d6a) (w 0x138c484854508fa 0xca4004810f1312 0x17863d385e08baf 0x23e41da832d050a))) (q (q (w 0x1a1c5b481091322 0x17c3fb848f0d16 0x1de454c89e11342 0x19dc271847d1326) (w 0x1ae430480950a46 0xca4087890b0a8a 0x20641688afe80bf 0x69c226807710c2)) (q (w 0x21fc3c480dd032a 0x4440b787291146 0x138c23e81170236 0x1abc04a883f0a46) (w 0x148c0c488a2821f 0x18343434189822e 0x26843fb86770212 0x264c45187791532)))) (q (q (q (w 0x138c24d81891562 0x4243068ac48313 0x1524271847d0cee 0x1dac4f089b10f1a) (w 0x62408746b98922 0x43e19485d700be 0x626271847d0d71 0x2fec26a8af11039)) (q (w 0x19cc35689430d06 0x277c441873701e2 0x261c45e8111022e 0x1ab60ea85230d5e) (w 0x28a41f18041080d 0x11f42c689770de2 0x1df4576877913c2 0x1ab443246b988be))) (q (q (w 0x267c4f0878b153a 0x25423e89930ef2 0x148c42185d700be 0x1e9a087c329021e) (w 0x97c13e85e50cfe 0x13840a886150d2a 0x15c430886830bee 0x1ae43e0878b0fee)) (q (w 0x148c3be899f1532 0x148c0b7415188be 0x62212fc0d909c6 0x11942a941898a46) (w 0x5444a1427d8372 0x148c4c3892f1326 0x17c357810f04be 0x17e19480950bae)))))) (q (q (q (q (q (w 0x2a7427281af14e5 0x5461c782fa821f 0x262202fc66700bd 0x210448480091716) (w 0x110c025425f8012 0x2424151825e8653 0x13bc1f6425f8012 0x22e417a886301ba)) (q (w 0x241de88810a66 0x2a9421688628547 0x175e42088b90cee 0x206c54e846113e5) (w 0x6540ea81df10c6 0x175e00485d68bcb 0x1522128c1c904a1 0x252356c49113c6))) (q (q (w 0x244c4805f0bae 0x11c42b645d784be 0xef60e883bc8adb 0x13bc43181dd0545) (w 0xef4440853307da 0x2f82151c0d90012 0x42434385490bee 0x28943f486770a46)) (q (w 0x1dac4d889e10f1a 0x138c23e80d90922 0x25416982a312d6 0x244c4805f0012) (w 0xe8a151c5d704be 0x11f42ba88631172 0x17c0e880950012 0x242eb825f1312)))) (q (q (q (w 0x24ac33384a280bf 0x17c4408989130a 0xa8c04a85d70012 0x17c0c4896a80bf) (w 0x175c06c82a3130a 0x17e0048989012a 0x1d6a12fc5b90ce9 0xe8e1e882a38236)) (q (w 0xef6088811b0ebd 0x87415c804904cd 0x126c133c6510b72 0x17e04a805f05ca) (w 0x8da0fdc1fb1175 0x2ab2251c1f103e6 0xfdc27945759136 0x1a6c320867d0bf2))) (q (q (w 0x26743fb8ab507c2 0x264c3bc8a9913c2 0x45c440853306ca 0x1a0404a847d01ba) (w 0x13ce004892b00be 0x45c44085331325 0x13cc249876b133e 0x199c4a083b508fa)) (q (w 0x1a9c4c286ab1212 0x13ce004805f12d6 0x175e35d81d50481 0x1cbc0e984611035) (w 0x1aa448481a90482 0x1b3443185d71282 0x11f429181171102 0x126c2a284c10012))))) (q (q (w 0x17c04a84f3090e 0x218a279c0091082 0x264c39b87791832 0xe022ebc47d025e) (w 0x24417838180ee 0x13cc4ba80091082 0xa1c1b044f38012 0x1fdc0c5869b0856)) (w 0x10243c08a990dee 0x11f4397821b1326 0xd940d48a7b0a46 0x3618cce))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(3,127557711478918),(4,66527433515093),(6,954862087519273109),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,68008313068975716863311896),(31,77380587377136757579727008),(36,15570378887),(37,117661570228361),(38,113260906135695),(39,1376296),(41,102266125492391),(44,1843368),(45,99135754523020228232028167),(47,9297920179767735935061),(49,1843241),(52,99135754491495030974652441),(53,126045569787493270894034994),(63,92369178460297),(64,11275280449),(66,3166850113202627131669033295454382120826470417),(68,9887945740058838016004),(74,6235476935654773530676),(77,47522051017481406482645614444041871364),(78,14020088513050473963580),(79,389300641935232441916208542080817074249745),(80,4219216619733235869011128433573952),(83,1139534413736198289),(85,1720443782971269151),(87,548888),(93,436884902009806879),(94,14093861976347406483503),(95,130869245478019521155596307),(100,68009198557727251195199512),(101,125354594041886),(109,8892118866382667677832),(113,66498890031614532596768916),(114,7822126636516986896468),(119,959366236432547868),(128,3579060210200840937501),(129,869294244891959444),(131,116558702747783),(132,1720443784515035223),(134,15385052987366054699085),(135,29319919496391666742566937),(137,118207768723486),(138,6678505071188846551193),(142,1121523865665151129),(151,1116980129031028856),(153,136905171468385),(159,1044931881915916441),(164,3671482606295977325805707461435484),(165,77378373736313918143570065),(167,136349710483486),(168,141300197630118),(170,70126110063690805182537894),(172,132506721837222),(173,999920078253432979),(177,119859250970779),(179,11274821685),(182,37783101313563760603562032),(183,4353854990343801053204),(186,2150183033198643116711202311913476),(190,9335065917327406284959),(193,139104864895076),(194,102763306808172203745714201),(196,4612194978517433884692),(200,9187491964737729872029),(244,8707908163811694420101),(245,7969754636150751002757),(246,27112800355),(247,42540427909024748703827352296633925776),(253,17614319690372888063741565640496234533),(254,14646949005897947717636),(259,5192871331931180512407868379775136),(262,1026919682631073957),(263,125355601207437),(264,1026919682362613892),(265,1026919682631049348),(266,562997787881807901),(268,132502896582792),(269,35666890761360860284198943),(273,15570878599),(275,262470492037476336092599304198),(277,131949516365865),(279,9445818439364506828960),(281,107598235323379625314820132),(287,815235655193903188),(288,74961370570743159851262072),(289,12544240884268099248148),(293,8117540287059636330629),(296,1153027619291390105),(298,13134550210374361653293),(299,102266259734690),(301,114861087508177387602190381),(302,309519165702374330993159118865),(303,140754200232105),(307,136903560429737),(309,1860048774350102601),(312,117661570228358),(316,594282856124500891624589729940),(318,12987016787981905371153),(319,1008926177124515936),(328,7121303497298836471967),(329,4612217496515839189024),(334,9445602259984048185489),(336,136351522684969),(337,1026904837478973540),(341,17614096576439607659686152916426702852),(343,136349642825769),(348,136903560339590),(358,1085473625552068770),(364,864796144299262105),(365,8560104494653659881605),(368,1384511),(369,269902967459890680502558244892),(375,67705675632549261820444737),(378,8892344059557907267741),(393,1720466325509955615),(394,1958063),(396,12148039804),(398,37783285731458304392732732),(404,131406002446473),(405,1711436585125814331),(418,9445602249538486378641),(420,851279847053607069),(421,633901773564598940041336864925),(425,633883637721648075729028767897),(428,106115691282594),(429,1008928925903593630),(432,2271892348216976830066210279620639),(439,869299742987010207),(442,1121515614495211592),(443,105014904504479),(445,1711436585126027349),(447,8117436686676624883865),(448,125905424031877),(449,102767844792791526114213908),(451,810731503931105332),(464,131957436039345),(465,68916741432133767631241316),(468,111225787599526599590420497),(469,887298196832829572),(470,896305396087570564),(475,2150158273491421285300415744196626),(477,12544240884268099321933),(478,10268737608),(479,12953395359),(481,125358554316997),(482,7969948315126936633497),(483,125358017388676),(488,972865490711109768),(489,1468220762757849094),(492,131957436039342),(496,1720442133703827487),(498,4612231011163079073852),(502,423388948346871828),(503,15053020595190753755202),(505,923326993851793540),(507,881516070503235683983752314957),(508,932334193106534532),(510,1139540463197888669),(511,986377388634980484),(512,20771337609745775615891122542405337132),(513,4612231011162609066013),(515,3791270980257251462960290220463081835398078470),(518,8892344059558377029791),(519,3969700083040471654319362483739094805230501924),(520,105561237028917),(521,1765472634030112814),(523,633901471333153050184327233708),(524,594278926303732231058777817224),(525,1878069770868924493),(527,138555176222820),(530,13577312604388730724423),(531,1556643),(534,9445602253386978402457),(536,1720563081526624343),(537,77380144857966263972266129),(539,9445854489604888641688),(544,1827015),(546,1585320401323090000),(547,37783285686416809419874335),(549,1085485721589112977),(563,3579091739247999860768),(564,2271892347914856037619194541916176),(576,881516070650823149021578166292),(582,109412279795844),(586,869296994543542434),(591,188022797295686),(593,127555161366691),(594,1540284404713701407),(595,267426484283635819374929559620),(597,1135030266232471708),(610,2251617368972795316747496375877660),(613,103674539157502497995243540),(614,124826092304153396034289690),(622,945897415690972116777819766831),(633,636376139828978503961755164696),(634,99135643833552435346219033),(644,9335065932723052249140),(651,11364045558875070693396),(652,36574359943371621724192800),(654,9298185900393027739715),(662,12618104421206981230623),(664,77380144799410672119316625),(694,77380144799410672119685280),(695,10939727924),(697,5608467797629438206005),(698,292188005004845594649464930321),(700,1026919676791791668),(704,1720563081526566943),(705,3579051200253008257049),(707,1085493417432424617),(708,70125593671962976278880422),(709,9445602257235269124253),(710,1135032458745126981),(734,1121513966302183558),(737,12987503185538090459209),(740,1603340298196131876),(741,123153356161076),(742,4362510377),(743,309521886043794948981476966473),(746,6235688627930359971912),(747,22655684089167904363208473288140524305640040603701),(750,3579091735398031007769),(752,277331515939669825596911108140),(753,13429788193594314162220),(754,2765555129358877155019942786788499660527444021),(760,1135039063399366860),(761,1080994217999302828),(762,136350113235064),(767,1648379043718479918),(771,136897519493157),(775,1121515609998917656),(776,136905171443809),(777,99135754523024077261185092),(779,9150233644883486449689),(780,12987016787982040137801),(781,1080991467273830566),(783,77379554359460933263442077),(790,66797763728692827791163440),(793,11275280409),(796,13023964332520402362460),(799,210013029646387),(802,15973785769),(805,9445818439363231744157),(806,9150287705672744869909),(822,3481957),(823,869298644079460514),(824,1711436585125765173),(833,12987016787981905879113),(838,1711436585126035516),(839,1540298700445433943),(840,2535563671855448907461402672087084),(845,210014103650366),(846,14056905430107817787460),(847,37782141889192951520952351),(849,77378373745324965554774164),(854,29319919527918515348176916),(862,247610980104290664207699984388),(863,1540284404713824326),(864,1751958533056086060),(865,1787965337157812228),(866,105563384627264),(867,131956764688553),(868,13134568226422340083780),(869,1032473428562000832011971362869),(870,29319919496391666742583325),(871,34155991718737759120728072),(872,3547445),(873,3579091736498750930976),(874,7121298999746992775313),(876,136901278072884),(877,3547409),(878,1769972931565568044),(880,1044952772636885126),(881,262462633392378466706752110620),(885,8322482228),(886,3547417),(888,34155991763777603685130308),(889,98966314582046),(890,3547421),(891,3547423),(892,136353871233048),(893,75263934305763913476087968),(894,7674638256168252850309),(895,309515538334606165947242061853),(896,9445818439364976591008),(897,136905372737689),(898,1153027620096704671),(899,7708197100478707265419444872773700),(900,111230030337156604477898832),(901,131957435982015),(902,14352044320389790793794),(903,1783483730447679532),(904,14499618272979467206722),(905,12986944728738600427593),(906,1842030525603495980),(908,77378373754336014173970577),(910,14942340130748496445506),(911,1368104),(912,3121461),(913,1720439935486115902),(914,1044931881915957381),(916,35666890770370808653692960),(918,3350841),(920,15385039471619370270793),(921,13023856230184547663945),(922,3350845),(923,7969754636151019479173),(925,5192923328738667914020240177209492),(926,12581188418360295743561),(927,136351522816152),(928,7121258459652959781012),(929,8781695123063431332009),(930,3547457),(931,3252551),(932,35666890761360860283920409),(933,1720443782971244575),(934,80273342496875),(937,105015844151461),(938,2535581007852476998544656895000622),(939,180877783908456),(940,756685010740740136),(941,1026900988382969956),(942,14610298737421724516418),(943,80273342496840),(944,729663412976517192),(945,954843394345042004),(946,864771401797632064),(947,14362984647),(948,14020088513050473963612),(950,131957435981998),(951,1013431426018943123),(953,99136086640974748669124625),(957,3914965619491405717356738423931013),(959,267426484283635825972804730953),(961,1134987379439861884),(962,9445800424966601416864),(963,9445746381769663594653),(964,1080944183911415920),(968,3023201),(969,136349710483542),(970,113945760035719670531948623),(972,963850593599782998),(973,684627416702812184),(975,12986944723789992796192),(976,4169450589554852831249),(980,1878051627853299780),(981,1026940575633997924),(982,2271899778577775274351287710793772),(985,1783487032539594798),(986,1008886589873487968),(988,1837530228068040750),(989,140754200436952),(991,1116976278525190197),(992,3481969),(993,563016480854868028),(994,15237560108916392214578),(995,810728206269186100),(996,4612122915425703477301),(997,657604719426961424),(1000,4612077878328575647773),(1001,74958013042605225763414069),(1005,105563385004096),(1006,107598382910851808959569961),(1008,209465086230632),(1009,125352446599209),(1014,4612100397426224365599),(1015,1117012568181407864),(1024,1044928033289609351),(1025,15385071003414905503780),(1029,108312768225412),(1041,107598567378292547061915721),(1046,68916889154720540321357977),(1047,136349710581880),(1059,7969808679346279424133),(1064,4612172460519766794272),(1065,15570878633),(1071,83571205636120),(1075,8301994206003069091976),(1080,4612068869480053448724),(1090,4612122900578739413021),(1091,127554691563656),(1092,299617156656100325164117655569),(1094,131956697145449),(1096,188029843783767),(1097,131947905556497),(1099,1004407728653672552),(1103,35666890770370808653717584),(1107,14020088513049064382509),(1109,1013429776952729733),(1110,127557778612359),(1112,12544348975607361216585),(1113,8301994206003068993669),(1115,983027758704023976658424315908),(1117,262470492037476332793191841836),(1121,37783285790007848797380640),(1122,4605264515551255970321735744643434198921101356),(1129,99516003680280),(1135,9187559531922454118424),(1142,139100301328436),(1147,8855464075059792781364),(1153,1026907584580100126),(1159,136903425753172),(1161,1026937271394050132),(1163,1540297599323136085),(1165,8855464092651978825812),(1166,711647912471830561),(1167,810733703222796349),(1168,7969952794534355206277),(1169,1026919679208005684),(1170,12986944724889504325663),(1171,9335137998564367016093),(1172,98966315237428),(1174,15973810345),(1176,9445602263832338890897),(1182,1720439935150284831),(1190,105561438289972),(1197,1720439935150301243),(1208,119688268305299409180672066),(1216,136905372737752),(1217,448172077617814162800781205577),(1221,12544222866020157857817),(1222,99517413433477),(1223,846776247090651269),(1224,1720443785051881534),(1225,1540295950055694421),(1227,114860497212369227316109380),(1228,37783101282031965672382500),(1229,210013029818430),(1230,3416421),(1231,3383639),(1232,3416445),(1233,3121505),(1234,37783433354953239219109968),(1235,37783433354953239219109920),(1236,37783433323428041827393568),(1237,544759509646406076895413289100),(1238,12544348973408069525524),(1239,14130498728526183006240),(1240,3383679),(1241,3137917),(1242,106390084249006641368277023),(1243,4612100397426023039007),(1244,84121498599454),(1245,3121521),(1247,9445872482559229968544),(1250,977365239832772680),(1252,210564597858408),(1253,11140980807),(1254,9150310206077084893214),(1255,277332120402534598015944507438),(1256,869283249036984350),(1257,25233924200),(1258,309519165702428380786294431785),(1259,36876591425296876916408352),(1260,140750441799840),(1261,36573474423088291454156820),(1262,977365238222061640),(1263,1134991228535865468),(1264,3416405),(1265,2892117),(1266,12654903335411828523040),(1267,3514721),(1268,1720443785052012638),(1269,3449173),(1271,9445818439365111021737),(1272,188022327492639),(1274,15385147560759206117436),(1275,9445818439364976648352),(1276,15570616391),(1277,136901278269492),(1278,16711122996),(1279,9150274193224595308596),(1280,9445872508951536042172),(1281,139104864895060),(1282,16979525716),(1283,564567155771003225575670390932),(1284,16979230772),(1285,1581231),(1286,981897982156111924),(1287,9445602257235269116061),(1288,16979525684),(1289,14020088513050473570349),(1290,8053653556),(1291,15973531817),(1292,102762421323924269040902169),(1293,1116972980930379896),(1295,977365239832690760),(1296,2924885),(1297,8855464059666629992472),(1298,3514709),(1299,9297843613625530097688),(1300,99136086640987943144554504),(1301,7822144650911939199040),(1302,7895931627206777421888),(1303,725165861937872960),(1304,7969754636150751002769),(1305,127554691555464),(1306,3449209),(1307,869298643609600157),(1308,1720439935150547006),(1309,448172077617814162800445661257),(1310,1044931881915711623),(1312,9445818439365110866080),(1313,869296994543485073),(1314,7969862734086948462728),(1315,711649014467035166),(1317,9445872482559699689625),(1318,981897982155882520),(1319,1711436584387518493),(1320,208915598639164),(1321,208915598770236),(1322,12581242474750769070140),(1323,1720439935351873598),(1324,64079746868077093224218708),(1325,869298093920936096),(1326,111225344864159682825683021),(1327,7969714102104837128325),(1328,3579082729299831734292),(1329,3449175),(1330,3137879),(1331,3449161),(1332,257520848090832965900827885576),(1333,257520848090832965900962103304),(1334,1139531116677685405),(1335,37783285731459404239716384),(1336,12544348966810663952413),(1338,37783285731459402226376733),(1339,1589839396126556220),(1340,37783433305410893599178784),(1341,4353868500592792944672),(1342,1585320401322639391),(1343,1540284404713799750),(1344,1139534415481462938),(1345,208915598770268),(1346,12581147876616525348872),(1347,8560081976655388745861),(1348,136353871233054),(1349,302093037066762025235068084265),(1350,36876591366748432358686752),(1351,1531277205727518788),(1352,12987016787982039638033),(1354,1535796200598110268),(1355,594280135524861878253524885588),(1356,3514711),(1357,117661570228377),(1358,12544222866021097578525),(1359,76473450434700800018350225),(1360,107598124629397786098835497),(1361,29319919527918514005606420),(1362,4612235505416387600413),(1363,14020088513050473668653),(1364,3514697),(1365,1139516821281816738),(1368,117658348167263),(1369,77378373754332164943773841),(1370,12544240884268099321929),(1371,810733700538114069),(1372,1585381974309830688),(1373,3121493),(1374,62871263824369476659413128),(1375,6641476438213530296372),(1376,8302034753247350358097),(1377,3547433),(1379,1139543209829220512),(1380,9445872506202152771741),(1382,4612231011162609123357),(1383,792726454290980997),(1384,99136086609449551411879944),(1385,99136086609449551411879961),(1386,136901277941812),(1387,11207770152),(1389,1080989261941514281),(1390,995364245246640188),(1391,562997787680579615),(1392,633901771793499811744717209759),(1393,15385147558010427047996),(1394,13023910282177444184112),(1395,99136086627470547662479430),(1396,58337607564905675761115289),(1397,9445602263832808669344),(1398,3481929),(1399,79172421296209),(1401,4868332964281207526567476190085256),(1402,1535745066797269000),(1403,12544222866021097775172),(1404,981897982156210240),(1405,869298093987987615),(1406,12986944728738130296861),(1408,27808430166941764950327304),(1409,7121298999746992791697),(1410,105564323971112),(1412,117658684211352),(1413,963875884648546357),(1414,36574359943371621858508832),(1415,8892344059559182352544),(1417,1153058409375522969),(1419,53199193175658590463164552),(1420,96718234826099057001496593),(1421,7084252354570109820981),(1423,810733705034899477),(1424,12544348967910376710164),(1425,12544348967910376710169),(1426,99136086640974748803276808),(1427,4464643547774654799954),(1428,118210385412126),(1429,98966314860596),(1430,12544348966810663755796),(1431,14130629332913497563162),(1432,309520677302483314083717840944),(1433,136904567210150),(1434,954849988797194324),(1436,1359935),(1438,25692699239100777366757384),(1439,1134993975838253151),(1440,792726454291046533),(1441,1013428677844263110),(1442,1013430327178879174),(1443,881516070503235676836121051156),(1444,136353871331448),(1445,1711436585461653564),(1448,114857251049340192068108348),(1449,1032479775865302696979031826468),(1450,1950076232515354632),(1451,1711436584052072507),(1453,3449189),(1454,1711436584052023325),(1455,107599010140684363212816420),(1457,77380144799408473029337248),(1458,1711436585461653596),(1460,14020088513049064284205),(1462,307042983687519092713074475052),(1463,855787295844065437),(1465,563016480854884414),(1466,4612231011162743357471),(1467,122060287959175),(1469,8560081976655523029127),(1470,972865490711117959),(1471,103366240837765),(1472,103366240018453),(1473,14020088513048594579485),(1474,117110068772916),(1476,309521886228293921513503588400),(1478,136351589531748),(1480,36574359983904018504687648),(1481,99136086640974748669059080),(1482,99135754491495030840434705),(1483,210014640627806),(1485,12147720276),(1486,1080989263015518249),(1487,8855391997672062066729),(1488,115465402830529009944223776),(1489,940942028867007175288410374204),(1490,99135754568056224505602065),(1492,4612231011163414446111),(1494,851249057170784348),(1495,15973810351),(1496,16175136943),(1497,981902380337037398),(1498,981897982155915292),(1499,6678405983748827086872),(1501,4612122919274463854624),(1502,4612122918172804513823),(1503,14610298741271156064322),(1505,210022760693822),(1506,1080987069898653895),(1507,12987070831177568526368),(1508,9445602263833278390417),(1509,15348127970173423058976),(1510,1032479775865302696979031826500),(1511,9445818439364976574609),(1512,72845455265533976401526924),(1513,2292179711696774801765023678332960),(1514,1711436585126035547),(1515,29319919527918515347783700),(1516,12987016787982039588881),(1517,37783101282034714451451940),(1518,107599010100150317097787465),(1519,12752117929),(1521,37783433354953239218593817),(1522,1121528813937426625),(1523,12986944728737324933137),(1525,4353845980395632582676),(1526,139099496022056),(1527,8855464068462723014696),(1529,563003283292282909),(1530,1585355586030780508),(1532,12986944728738600050713),(1533,12986944728737324982289),(1534,76472860125378542650794137),(1535,194071923441768),(1536,1080956277666684968),(1537,15369552041),(1538,562997787881906207),(1539,125905356095528),(1540,1121528813467664553),(1542,50780529785106249844572200),(1543,1720443783441211454),(1544,1556649),(1545,1693419988264558665),(1546,299617156656100326264434589725),(1550,4464621025926817505309),(1551,1693419988264460361),(1552,36574359943371621858508880),(1555,8560104498502420471974),(1556,846776246755074181),(1557,107598235323386772274618404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695758 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2424355852312d5 0x2402f82ff0813 0x242233ec09509e6 0x25ac35586b985fe) (w 0x254279800900be 0x264c23e84ca8d77 0x36433e84cb8cce 0x1bbe00484f3012a)) (q (w 0x206c44082d115f5 0x1c6e0ca81b90346 0x8c22f845502e9 0x124c38d81390aa2) (w 0x267c37689e10f16 0x138426b87810ef2 0x199c1f689851326 0xbfc48486a906ae))) (q (q (w 0x43c43180d91256 0x1aec377802388fa 0x17c04a84f30cfa 0x14cc0a7410f8012) (w 0x1b2a0bac0091082 0x1fdc3bc847d0e46 0x11561da89931532 0x110439286230b29)) (q (w 0x22e42db834b105e 0x22041b284548883 0x2543338941022e 0x240ba88410012) (w 0xd5c169873a88ab 0x3744318a4b0a1a 0x27841c181e3018a 0x242433389930ef2)))) (q (q (q (w 0x17c04a847d08aa 0x5d42b88841021e 0xd821c1c00912d6 0x130412043318662) (w 0x218c2a2849b090e 0xd8600480950202 0x1194198c3310175 0x6fc2a8881b1102)) (q (w 0x218c495819503a6 0x264c4cf878b0202 0x241b081018cce 0x2a4444041bf812a) (w 0xb4c1a9881b130a 0x754525835705a2 0x27843c58a9d10c6 0x199c4c98779133e))) (q (q (w 0x6fc48488b908fa 0x2104087805f012a 0x5d61c181750012 0x25020dfc2ed0175) (w 0xd8643184e50bca 0xe0e0e48ae106a5 0x17c00481750305 0x1156193817e82eb)) (q (w 0x135e04a82ff02e9 0x4e4279c0651281 0x199c4c987810dda 0x29c40d809501b2) (w 0x5d408789bf032a 0x22e40be88810a66 0x2402f84d71212 0x17403286bc8c47))))) (q (q (q (q (w 0x278409c849300ae 0x1e043bc86ed017e 0x199c1f6899309da 0x25aa02bc0d908fa) (w 0xe5a02ec0090c46 0xb4c2f580bf86b2 0x15d6333857489db 0x13544c284ed0d25)) (q (w 0x206c333816f0aea 0x26fc0ca835703b2 0xfb22bac5231172 0x148c2ba886309ca) (w 0x242402e857581b2 0x24087817509ae 0x20da02ec05f012a 0xf341f1410f85fe))) (q (q (w 0x135e3b6861082eb 0x17e02e864f00bd 0x27845768175080d 0xed423e87790efa) (w 0x18543c8855082eb 0xe7c1488398880f 0x1ccc2a4429183a2 0x19f62308b948c47)) (q (w 0x1aee23e873d0921 0x1f7235ec06715a1 0x18c47346cb9442 0x37427286ba8ddf) (w 0x1c6e181804e8d77 0x24c41ce83471485 0xfa393c373039a 0x2ce431f403f884e)))) (q (q (q (w 0x1cbe112871a8c7f 0x2312382c1c90e09 0x1e2c26a89e10776 0x29ec2a886930f1a) (w 0x69c232825904da 0x261440d835f06b2 0x292c56389310732 0x148c45c847d03aa)) (q (w 0x9b638288810cce 0x9b444086cd10c5 0x9b6291847d0e0a 0x218c06e84e502dd) (w 0x148c333826d06ae 0x193c0048841015e 0x9b632d88f082df 0x5be327800902de))) (q (q (w 0x17940ea84e510c5 0x5bc031896a8777 0x193c004805d11ae 0x1796327894082df) (w 0x5bc0c1473d8012 0x103a0b7c64f0012 0x1a6c34c85fb0bf2 0x7541b0440f927a)) (q (w 0x1bc40ba84a086c3 0x117c333847d076a 0x261420480af0306 0x1cf4004896b0d52) (w 0x2844327816f0d56 0x26fc46b416f8012 0x27842328bca82eb 0x16944ba41838a4a)))))) (q (q (q (q (q (w 0xeec4df88d70cae 0xeee45c847d0a46 0x21040f188b9158d 0x16ac0ba46f18c9e) (w 0x25ac0f186f1130a 0x193c45c88410776 0x235c120886282eb 0x13041b085ab0d76)) (q (w 0x1aac204898512d6 0x126c24381750d52 0x5d6327884108fa 0x9064ba859d1309) (w 0x28440b781750bc9 0x23342d1896282eb 0xeee182804e86c3 0x5d235dcb9d17dd))) (q (q (w 0x4fc1cf46f18776 0x84a3bbc2d30e7b 0x8dc392862f0bce 0xd1c55580530c06) (w 0xb4c251877706aa 0xc54322477785ca 0x1ddc446877d8d8e 0x16640ba88310de2)) (q (w 0x125411d46f182de 0x195c44647779466 0x25a42cd89628f03 0x23a42d188be8f23) (w 0x5bc32b865b0f47 0x20c23d3c6f102ea 0x5bc2cc89f7027e 0x23da09fc7a705a6)))) (q (q (q (w 0x5d409f865b0cae 0x238209fc16f0de2 0x4fe378813f06a2 0xb4c32b873d1071) (w 0x16845f687810b32 0x2dec13846f18b5a 0x1d0c2f384391072 0x2aac30186350c5e)) (q (w 0xd5402982d30946 0x4443c445e7868e 0x22d424a872516f6 0x126c02985e7107e) (w 0x2fb4378834706aa 0x4fc2d685a70b42 0x14e0ba816f0b32 0x14c0ba86a90f01))) (q (q (w 0x1e342a4405382de 0x5be49d8052827f 0x5bc2d0865712dd 0x193c029897d0012) (w 0x5c4043808480a7 0x21e1478bae810b 0x22020b7c61b0b25 0xd6417d417586e6)) (q (w 0xa8609882a0851f 0x1ea1a3c64f00a6 0x8ec023c725008e 0x5c3af45e7814e) (w 0x238230dc01b0022 0xb4c25146f1860e 0x1cf61b984268947 0x5523c0c3071115))))) (q (q (q (q (w 0x1bc40294155842e 0x25aa378c65b0bca 0xb4c2ba821d0bce 0x22e4098859d130a) (w 0x179e4be805d0b32 0x218c40d853300ad 0x1e1c0538195139a 0x179c2ba896b137e)) (q (w 0x22e4478834711ae 0x1bc4029864f1256 0xd1e32b892280af 0x14c02b8009060e) (w 0x1742ce802280af 0x26144b582a111ae 0x193c4be88f10812 0x1aac35486f100a6))) (q (q (w 0x18142c4402380ae 0x1b1c322821d010e 0x166446a805390a6 0x242d685a7111a) (w 0x126c02b86a90046 0x2402011c65b0de2 0x8c47c40578cae 0xa842d080568543)) (q (w 0x193c01189090012 0x15e2d088f88047 0x23c446b82fd0045 0x3d407242a18c9e) (w 0x10262ce882281cb 0x14b22bac66313d1 0x77417a452d8906 0x16262948a9085eb)))) (q (q (q (w 0x89a2f3c00f0ef5 0xe941db4227874a 0xd4e0e48352876f 0x13b2378c5c50ea9) (w 0x199459344ed8d52 0x1b3e22886ce8eab 0x179a04fc199013d 0x166c0a445e783be)) (q (w 0x124e1da84928293 0x23c442082ff0045 0x132a3bdc1170c9e 0x193c3bd88810a66) (w 0x300c22187668997 0x1e9e24d877b8c8a 0x193c26589750542 0x16745c644cb8cb6))) (q (q (w 0xa8632d82a0902f 0x208e42a80dd11c1 0x40608085d71101 0x25f433385230662) (w 0x126c260896b1256 0x132c06c8841090e 0x182432782a10046 0x402136c64f04da)) (q (w 0x25f43338523037e 0x121c24d84c112d6 0x132c47880d91082 0x205c32782a10046) (w 0x1742f2826d130a 0x406327897d0542 0x1104392862b0ad1 0x22e41a5821d105e))))))) (q (q (q (q (q (q (w 0x1664353850d03ae 0x374431897d00ba 0x36442082a10202 0x9c2080c64f0996) (w 0x300c32286c70c0a 0x26142ce89750236 0x36442081011282 0x132c150897d00ba)) (q (w 0x196c32788f10936 0x6fe3f188c68203 0x9b643585a310f5 0x1f8c0df85a1119d) (w 0x9c61158c00837f 0xa8608080810045 0xcc64cf89f914fd 0xc0408089230011))) (q (q (w 0xa82011c1010046 0x18da011c0230f4e 0x196c01141019572 0xa862d088308047) (w 0x12c3a1434b9072 0x12e12786030432 0x86645a859b1151 0xe1a127c2990d8d)) (q (w 0x169c47043878602 0x6cc40f444191de 0x1c9c1cc87fb06ae 0x132e0ca882506e6) (w 0x207c3fd83571261 0x132c410819d034e 0x2812265c825032a 0xdc24c45d78046)))) (q (q (q (w 0x63c45580b28bcb 0x144429418f82ae 0x84a15cc5b90572 0x84e11b872504e6) (w 0x1b82145c28b04ad 0xc0447d4603843a 0x17dc44885948c0b 0x148c19886430d2a)) (q (w 0x214a198c9b1133e 0x8044434595875a 0x49c090859506ee 0x93e12786448d4f) (w 0x63e04581c5031d 0x22dc24184090eb9 0x1cf458441c58942 0x1b1e1b982fa8813))) (q (q (w 0x175c01183071411 0x127c4e584308dc3 0x20ca39ec99f1362 0x1b8601186e10cb2) (w 0x2a7a076c0ed0f8d 0xc1c35c474383b6 0xfa41d982aa8d73 0x10bc3d942ab87d6)) (q (w 0x199c24f8431116e 0x1284142899a8f67 0x1ece33387b30862 0x2b6c49f859f1271) (w 0x267c4d887b28fc7 0x13f42878a0c8f67 0xd401780b289fb 0x14ac24184a08a1f))))) (q (q (q (q (w 0x128638a87b88907 0x206a295c1c9158d 0x59c41544f389e6 0xc3c41b47b98e36) (w 0x20f618688da902f 0x21f6415886b860e 0x11ea448c0c10209 0x78c563489b814e)) (q (w 0x22a61618aaa9147 0x95a455c1df158d 0x1e142f942c5858a 0xe941d3849c8f0b) (w 0x1841dc8a28874b 0x1a5414285fe80c3 0x12761b4869a874f 0x712462c2971555))) (q (q (w 0x171c38441c58796 0x15c48047098b8a 0x1ddc1b682fa80af 0x7160e2849e8eef) (w 0x233e35086a91211 0x103a360c6c10e2d 0xed45e6440f9472 0x2c5c11a47178b3a)) (q (w 0x22c1028115057a 0x45603c81d3001e 0x24ec4bc845f0e11 0x1c26300858e857b) (w 0x214237dc1dd0df5 0x6f42a848d18ba6 0x2ac4d98b50837b 0x12a43b348f58d02)))) (q (q (q (w 0x18062c885930c02 0x30c190817302bd 0x6345404321831a 0x159c501802312be) (w 0x23ea3b3c64f09f2 0x19644198905861a 0xc3441a492f8046 0x6342b3496791fa)) (q (w 0x2a044b3418d89f2 0x72c3b3892f031a 0x63627c856703a2 0x23923b3c25302bd) (w 0x196c472492f860e 0x47c4b7c8fd0602 0x25e601184f917fa 0x16445d881f304ad))) (q (q (w 0x1a4c2f586290c42 0x159c540815d02e6 0x259a0b9c4f90ac6 0x79c0b986218046) (w 0x11d44bc818d0ace 0x162314c4f90ac6 0x2a04190869309da 0x18a40118825106a)) (q (w 0x259e4bc84f90ace 0x1a4c1b6862b072d 0x2a04061832102be 0x159c0ee818d0ac6) (w 0x259c497862b89f2 0x18a601186290cb6 0x1a4c12486570be5 0x2a04061832102be)))))) (q (q (q (q (q (w 0x11ec0f281db0c42 0xfd41fd89790c52 0x63427c85670ac6 0x11d431581e68c43) (w 0x1a4c12486570be6 0xfd4061832102be 0x63427c85630ace 0x5cc23d418d9502)) (q (w 0xfd41fd818d03b6 0x5ce27c85630ace 0x8c0b9864f12bd 0x1c0c4af41738c42) (w 0x5cc0f0847b023e 0xfd41fd80230c42 0x5ce27c85630ace 0xc040c6c65b11c5))) (q (q (w 0x2ff432c88fb03cf 0x632310c17309f2 0x63632c8833060e 0x20ca310c1730c42) (w 0x18845024629860e 0xc1c471417382e6 0x18ae05480b08c43 0x226a497c92f1069)) (q (w 0x226e1fa83fb1146 0x151451588fb0ad2 0x63425d84f9113a 0x63425d81e702e6) (w 0x226c4b7418d82e6 0x12dc0e588a10ad2 0x634011817309f2 0x15e424088e88397)))) (q (q (q (w 0x120632d878083cf 0x8c32d812b125d 0x1620c6c1cb031a 0x30c0af41cb8e4a) (w 0x13b432b85f30492 0x1d9a190c3210d26 0x4b41ff47678032 0x195c1e1820d007a)) (q (w 0xfd40af82490132 0xd54349403d8ece 0x30c01e40998bd6 0x29c32d800d00fe) (w 0x5cc25784b71502 0x3635589bf0a6e 0xb342f583590735 0xdc4005862a807b))) (q (q (w 0x23c521810b0056 0x11ec13c87850be6 0xff40ae8657007a 0x4ac006815b06ae) (w 0x2a0432d83f507f6 0x15a40b984af096e 0x3629b84f90d56 0x1cec0bf8743012d)) (q (w 0x63432b876706ae 0x6400788b90216 0x196c1fa800d048e 0x12dc25a8a8109f2) (w 0x1aac29b8173095e 0x1d9c1908058801b 0x2a0400681d103ba 0x3627c83f50d56))))) (q (q (q (q (w 0xf6471802311c9 0x1fe41a830712bd 0x1fc011862912a1 0x196c3278659007a) (w 0x56e0f1800d0217 0x5761c48bdf1555 0x1d8a0b9c5d712bd 0x1620c6c6590046)) (q (w 0x1aac450820d937e 0x832006c15b001a 0x340118659113a 0x2272006c6ab02b6) (w 0x25420adc8a10046 0x20cc32d864f0c42 0xc9424a42478cb2 0x2b3c13d4279872e))) (q (q (w 0xc8625683ad0402 0x25041aac3b51725 0xc1c4ba881b130a 0x27844ce8aed03ce) (w 0x15409c86e70dd2 0x9cc10982350b32 0x29c32785d109da 0x1e1c55b89bf032a)) (q (w 0xc82109c6570d56 0x84c34985550ab6 0x9e41ac838d05f2 0x1e1c0928161137e) (w 0x4b4006817d0d56 0x1aac4df865b02ba 0xc1c45c417d848e 0x1a040be83191116)))) (q (q (q (w 0xe44192417d8c9e 0x20e2109c38d092a 0x1542f7883106aa 0x2b3c11a859904f6) (w 0x20fc3ab82010e4a 0x2b3c2cc827b09da 0x80433188250e4a 0x21041cb8359043a)) (q (w 0x84c05387fb0c9e 0x1e6c35589bf02c2 0x91c0928825025a 0x3240b2837d004e) (w 0x574006868102fa 0x5f441286ab137e 0x255a006c0590216 0x9e465895f0b46))) (q (q (w 0x26fc05389d903dd 0x340f186ab1146 0x32608f815a814f 0x29e32c800d014e) (w 0x29c28280c90419 0x3600681e30d56 0x29e09681250755 0x166410e82db0779)) (q (w 0x42e1d684ac8193 0x138c0adc6610ec5 0x5f600488fc82bb 0x1620f7c45d14b9) (w 0x1abc117420d8b72 0x91e5f9890e8427 0x251a139c3330175 0x1c845a8431980b2)))))))) (q (q (q (q (q (q (q (w 0xc86340833d05e6 0x1f943248b5b0afd 0x174c19e809d0642 0x23ea190c9490cee) (w 0x243a139c94704e6 0x253c46481f90642 0x238c2cc85b50b72 0x39442b80c50caa)) (q (w 0xd5632889490236 0x25240fc859f0641 0x260435782728643 0x254c3288321129e) (w 0x19d4443864f1192 0x1d8c42b803706aa 0x4f409d887501ca 0x31408b811b0222))) (q (q (w 0x203a01bc65511c6 0x215c3c5814b0b12 0xdb41b882470e7a 0x1954471889d05f2) (w 0x251c29185b5129e 0x21d4098860f097e 0x2a5c4a9413b822e 0xbec110803f146e)) (q (w 0x251c0a0813b0732 0x16d444e84b9097e 0x28dc0bf403f8b62 0x5144ec87630052) (w 0x26940ea84d50222 0x2274291845f152e 0x16c44a485d31266 0x254c33b85b5129e)))) (q (q (q (w 0x251401b811b0c9e 0x16e418c803f023e 0x2b942c4402991f6 0x514039880f173e) (w 0x21d43b18a9703aa 0x47c08b811b0222 0x253c22f89490ba6 0x13a40b6403f9266)) (q (w 0x254c01f89468277 0xa433986a50d62 0x16d42cc803711f6 0x59c2d885b91192) (w 0xa632a88e30b72 0x7bc545832d0801 0x167c5a886871426 0x1fd446489a10f82))) (q (q (w 0x42421188530fe2 0xc541ec876d0ba6 0x194409989490bee 0x199c32789530cee) (w 0x47c08b89451562 0x1954471894b1222 0x251201bc6090052 0x21d419a88f5023e)) (q (w 0x45c4a9865111f6 0xdc4a3864f023a 0xde014865511c6 0x2ec01fc11710e9) (w 0xa45f288fb066a 0x193c4a9865511c6 0xdc4a78703128e 0x4f6357864a8053))))) (q (q (q (q (w 0x23ec05dc3350175 0x21d45f98857027a 0x251c01481170282 0x253c32789530e06) (w 0x1954471889d006e 0xde0ea813c8053 0x22ea09ec2010469 0x99c38d414197ba)) (q (w 0x20cc24d865511c6 0x744206414b8052 0x91e24d82b883df 0x1652139c4b51811) (w 0x87411c880100ee 0x19644a343158222 0x196401e43198046 0xc860f98596807b))) (q (q (w 0x9340f984d71665 0x93416c842686ab 0x1a129c82504a6 0x1d6a003c1f3002a) (w 0xcf400e42d9876a 0xe361f284908713 0x15d21c8c65b1115 0xc34129439b9392)) (q (w 0x3c50d83bd86fa 0x21a21e1c0150032 0x1e6429483fd8256 0x5400c800f0a46) (w 0x103618487588803 0x3c00c85910b72 0xdf412981f3002a 0x15443c589b11786)))) (q (q (q (w 0x94c0dd845f0802 0xef61de88b906fa 0xef61de836507f9 0x641de85bd0819) (w 0x94c0f98015001e 0x20921dec3c306fa 0x2e440d183c3823e 0x2dcc45e818d0f32)) (q (w 0x14a41af85a70cc6 0x223c2138373148e 0x3c00c8015077a 0xf24569875887fb) (w 0x17dc2c883210b72 0x1e3c4d88a670d36 0x1e6c0d185510f16 0xd7c22f81f3023e))) (q (q (w 0x109c1b98a470a52 0xff445c83bd111e 0xc8600c8015001e 0x103c3f98a630389) (w 0x212441687c703f2 0x1a0c2a884d5033a 0x1d3c3c5879d00c2 0x1cf43ac85990eb6)) (q (w 0x199c15c800706aa 0x22e419088a10812 0xdcc523852907fa 0x64304842706be) (w 0x22540f98015001e 0xef4447845f115e 0x138c38b813e80c3 0xade36082b6827f)))))) (q (q (q (q (q (w 0x265a09fc45f027d 0x1f1a190c3b10bb2 0xc343b24355860e 0xff626c8bd4877b) (w 0x2262200c2e50721 0x141c24c406180c2 0x7cc304816e8813 0x184452820d049a)) (q (w 0x9362408a1a841b 0x27ac3af83e51569 0x8642e9868d0fca 0x2274277865f0eb6) (w 0x100445e801d0c12 0x64007820d1436 0x159a1f2c327002a 0xf92213c53709ee))) (q (q (w 0x197c10c43e58cc2 0x864004815a8433 0x125c16c875e82b7 0x2274062865f09de) (w 0x1f3c4f0866105ee 0x22f400e81f10cd6 0xf9430484010432 0x3c1068a1b0cc6)) (q (w 0x286a10cc0150032 0x2b0457342d9861a 0x165c1e484a90ebe 0x1a5c26a851b0bee) (w 0x26c4554876916e6 0x1f5c33b835f1342 0x274c17d87cf0f9a 0xc34447866303ba)))) (q (q (q (w 0x22940f9865f0eb6 0x286c44e821900c2 0x5400c800f041a 0x18424088bc80c3) (w 0x64007820d1436 0x169c44c4061802a 0x64007820d1436 0x3cc08143e5802a)) (q (w 0x40e0f8882504a6 0x40c1f2866100c1 0x56c45040618432 0x83450d860900c2) (w 0x18600a8019001e 0x45c1af8b75148d 0x7cc183882505f6 0x64007818d117a))) (q (q (w 0x1843e383e5002a 0x64007820d1436 0xf0c3cc4103802a 0x5400c800f0206) (w 0x286c03087c7060e 0x5400c800f041a 0x40e25a84ac80c3 0x291a0adc11f1499)) (q (w 0x16e42ca420d8256 0x163a10cc40d00c2 0xeb434d85f70b72 0x17dc50b43c380c2) (w 0xf9603083ad0d36 0xb62190c4eb0641 0xfe41f9815b0432 0x9fa10cc06107fe))))) (q (q (q (q (w 0x42c4dc84b70a52 0x126c1f983f907fe 0x163c14a83d885b3 0xc3c50d42958b26) (w 0x8743ac811f0f36 0x195438d87c68803 0x47c3cd821d0802 0x1d6a200c35f05f6)) (q (w 0x17dc3ac861109ea 0x26c4533869b0786 0x117c2a8878b0f1e 0x42c258875f0ec6) (w 0x291c2a085290346 0xffc08f812b0f36 0x1514200806107f2 0x10360518a368787))) (q (q (w 0x743af89e10309 0x1d641f281910fe2 0x47c3ad879b00c6 0x1e0c28d86510ec6) (w 0x9fc00681030ca6 0x86457c83ad0786 0x1841f983ff07f2 0x1d4c1cf41038802)) (q (w 0x197c3d541858732 0xa743e541918b36 0x574294827d148e 0x2be4304827f0d6a) (w 0x1e6c3eb89e70432 0x146c331866b05b2 0xfe41f9819116e6 0x1e0c0818a1b07fe)))) (q (q (q (w 0x1620aec0610802 0x17dc2cb815d043a 0x19ac3e689b10d2e 0xeb43c186770322) (w 0x1841f983ff07f2 0x40c50d86630802 0x68c5c8415d8cb6 0xc1c0ad41918a52)) (q (w 0x40c50d815d0f8e 0x1841f983f907fe 0x28a409b85528207 0x138c38b87510f1a) (w 0x4de1da859d08be 0x1d820adc3051435 0x16e414a415d80c2 0x16141788ba28433))) (q (q (w 0x27844ce89a10926 0x17c3ac427d876a 0x40c5d9874d05fa 0x1841ff83f307f2) (w 0x1d6202fc15d0b3a 0xd142a142198432 0x1ac425f84d50df6 0x26645da87cb149a)) (q (w 0x1bfc3d0830304fe 0x2be41da89d503f2 0x19443ad85d300be 0x2ecc23e80230f06) (w 0xffc1f983f90206 0x57432a87c700c2 0xfe41d686090432 0x194c3b1405f80c2))))))) (q (q (q (q (q (q (w 0x137445d405f80be 0x137c197833f0433 0x8742e0429589e2 0xd5216cc5970b1e) (w 0x243b1879b0cc2 0xfe40818bb30b4e 0x286c03083ff07e6 0xb62197c15d00be)) (q (w 0x1d6c2e986150bee 0xeb4304845f0cba 0x1f042d380090ec6 0x6343c18c130faa) (w 0xfe40818bb30cca 0x286c03083ff07e6 0x2721a2c15d00be 0x3d43ad801d067a))) (q (q (w 0x1f3c4d084990cba 0x19940c687831826 0x9fc25d86610f8e 0x243b1832f068a) (w 0x17c50d815d0b4e 0xfcc1fc81031766 0xcbe03083ab07fe 0x135428383890d15)) (q (w 0x9fc33087c7065e 0x169c0048763068a 0x1e0c60987cf1342 0x40c5d98665031a) (w 0x1841ff83f307f2 0x17e0ae805f1436 0x17a0aec4bb0811 0x2ecc0c687830cee)))) (q (q (q (w 0xffc1fc83f30206 0x16ac4c2405f80c2 0x190c320877e8207 0x1e5414a809c831b) (w 0x26842e986771506 0x1f043e689b10f9e 0x634343427f8faa 0x39c07b8798852b)) (q (w 0x44408d8798865f 0xbdc08d832e868b 0x85c06d895c865f 0x21644d08349013a) (w 0x28ec33584ef0f9e 0x258433b89350b42 0x197c03b865b12ae 0x19844a286631142))) (q (q (w 0x36e1a2832f064e 0x239406d82050689 0x20418688350602 0xcbe2778a3a81b7) (w 0x123a1aac5a30cd5 0x8ce4f0899d0466 0x2c201dc03b0bc9 0x7641c4c0b9087e)) (q (w 0xb061608a368757 0xf0e290844f0da5 0x144427f83ab0021 0x10061ea8b4287cb) (w 0x5da204c5030ad9 0x2222061c0c10186 0x8da22ec1b309d2 0x3d40ae44a985a6))))) (q (q (q (q (w 0x135e2918bba82bb 0x133c21d84151419 0x137e05586f28877 0x13b6239846d1419) (w 0x1f7c4d884df1655 0x13d633b85d30d12 0x13d448f81d70e6d 0x23a425f8063117e)) (q (w 0x27f408e88db0ca2 0x47438188ee823b 0xa6e14d80a8823b 0x22fa27ac18d0b9d) (w 0x24a408e80630b72 0x13e60f08530823b 0x21b2298c29904ad 0x48c08545418256))) (q (q (w 0x286447645438252 0x2c082455589ca 0x156e0ec8bce820b 0x28322b4c52910d9) (w 0x1622b6c46b08e2 0x9dc298459784e6 0x14c618f86370c6a 0x99a2d8c6b104bd)) (q (w 0x99e02c85b1096a 0x1a5c4f5863d091d 0x2b8c34587f10fca 0xe7c1ce832706be) (w 0x1e3408045b18cee 0x123c2e789e10ba2 0x160a080c3b50cee 0x21b441481cd157e)))) (q (q (q (w 0x275c47285290972 0x654080863d08fa 0x238c1da85f70b62 0x194432988e90266) (w 0x16fc33a82d30cee 0x239c4fd84e90d5e 0x18f4461458384ce 0x17dc2d881950202)) (q (w 0x238c1da84e30266 0x14a4328865311d2 0x160c4268a0f10da 0x222c35785bf05a6) (w 0x4064fd826711ce 0x23942c1c11910d9 0x4dc04a85291052 0x23a4471859d027e))) (q (q (w 0x27ec47586510ca6 0x4de1688a86812b 0x16c64fd813f0db1 0x239c080809511dd) (w 0x2e2204ac8f104ce 0x138c5ed818d0452 0x4062e9845f0b56 0x15340c6c63d0e65)) (q (w 0x2132114c4e31186 0x8a40ca819d0c96 0x130a114c88b0a52 0x8a443681170256) (w 0x40447785b50cea 0x194432988e911c6 0x22fc13388e713f6 0x16d409942298bee)))))) (q (q (q (q (q (w 0x1844474810111de 0x239c4fd865311c6 0x8a611488bf04ce 0x1abc47785b115a9) (w 0x8a613388e70452 0x2394261c5290a81 0x99c47382290a46 0x2f5a04ac8f1012a)) (q (w 0x2382114c4e308fa 0x29dc2a44095812a 0x1eea2d8c4e304cf 0xa9c30e45bd8d5e) (w 0x191c34e42a78b56 0x167455a87690b83 0x175e47485790ba6 0xb062c582c11261))) (q (q (w 0xffa2f2c9af1321 0xb4c10e81250e4a 0x248a2f5c88b10d6 0x112414d45ef8cba) (w 0x17ce23a84408537 0x12ec472800911c5 0x12cc2564611896e 0x188608f803c8967)) (q (w 0xf2315c5990b1d 0x2d543ec46358256 0x19ac0cc864380ca 0x2c7c40388290cc6) (w 0x11b431088e3109a 0x18ac47085050a1a 0x3082282c43d0872 0x18ac26a844d0a52)))) (q (q (q (w 0x10f428288e70872 0x18d443645058cc6 0xed447645058a0a 0xf2422688e107c6) (w 0x278455a88ec8a1b 0x154c28c878d0c7a 0x11dc45588db036a 0x113444588e108f2)) (q (w 0x2834280884d09aa 0x239c27e88e3082a 0x18ae1a385050a12 0x12b43b88aed0a19) (w 0x13f4471843b0aaa 0x2834280884d11ce 0xd1c284841511c2 0x13f401e8669098e))) (q (q (w 0x1414284862b1052 0x16642f588f6868f 0x4dc23c4501825a 0x4b41ff85010412) (w 0xfec2cc888b024a 0x1cfc1a384150a2a 0x4de414886b0cd2 0x4dc47285231325)) (q (w 0x11342a9878b133e 0x4de47188e709aa 0xdcc1ca840d0325 0x19a4445873f05a2) (w 0x6ec46d81a310da 0x65441481b9100e 0x105428a84d1026e 0x239c1a3843b0956))))) (q (q (q (q (w 0x148c44f41378cc6 0x13542268b2b0327 0x238c09b866311ce 0x21b408b8386826f) (w 0x15b427d884d0fa2 0x23cc47085a711de 0x238c4728137068e 0xc7c2c3835c881b)) (q (w 0xb4c1cf83c5073a 0x2c021aec8db117e 0x20a458f81ab00ca 0x15b427d884d06ba) (w 0x248c2d685a711de 0xd1c20a84d511c2 0x201c2af85570aba 0x239423e81370be6))) (q (q (w 0x20a21e2c40d11c6 0x15b42f5840d823e 0x169c45f88ef115a 0x4dc1e288e10b5a) (w 0x111209bc5ef0b32 0xf1633587d713ce 0x20a402c83bf10d5 0xefc34188e6877f)) (q (w 0x199433587d713ce 0x4dc26a812b11ca 0x2e121dfc8e111de 0xfec2a985150c72) (w 0x113447384770346 0x23cc477841509aa 0xefc4368829068e 0x31c15588e8888b)))) (q (q (q (w 0x4e42968645019e 0x2134376899f1552 0x1f643e687d700b2 0x1994471866b0a0e) (w 0x67c25688e50012 0x10e4236880700ca 0x23ac46e8423087a 0x20a409b843b089a)) (q (w 0x155c1df886d11c2 0x2eb41cf40c7888a 0xc3c45f886b05a2 0x15742af80c708f6) (w 0x105426a8829088a 0x31e1a388f3026e 0x13dc47180091655 0x31c09b8415141a))) (q (q (w 0xa941568140819f 0x187432086790cf6 0x26844ce85d30ed2 0x5063ea87c10f9e) (w 0x23740a0864511d1 0x10f4211844d11d6 0x1644e9846d100e 0x23bc09b84d5019e)) (q (w 0x33e470834711e6 0x19940a0c4b311c9 0x239c2e188e0854b 0xa9433587d713ce) (w 0x2f1423b83fb0a2a 0x10ec0638415019e 0x5041a388ef026e 0x11dc5e283fb0a2a))))))))) (q (q (q (q (q (q (q (q (w 0xd1c20a843b019e 0xd7441440c7818e 0xf8c03280670af2 0xf243eb8aa907d2) (w 0x1f0c256866b123e 0x238c00488e50cc6 0x238440384f709f6 0x155c2af84750ada)) (q (w 0x10ec26a844d0aba 0x4dc1a388f3082a 0x16bc0f440cf818e 0x17441d78579117e) (w 0x2a0c1f180690a86 0x68c4d08aa910da 0x19ac28c87cf0fae 0xf2408f88290cc6))) (q (q (w 0x1a6470888b095a 0x279c2a485290b05 0x131c331866b0fae 0x31c47388e300d2) (w 0x135421d88f3026e 0x33c1a38669089a 0x21340d7840c80d3 0x6e4414414189fe)) (q (w 0x10e422584b3100e 0x14a44368141141a 0x14643eb89e70a92 0x135422686630cd6) (w 0x31c09b84150876 0x1a603480cf11ce 0x1a447286650789 0x239c09b84d5089a)))) (q (q (q (w 0x97c02c4069819e 0x155c2ae806911e2 0x87430040c791ce 0x1b743788412819f) (w 0xa1c5ab8687114e 0x26c40c5869b086a 0x1e343c586f71342 0x14a41b2854f0f2e)) (q (w 0x23ac46e85410cee 0x27ec26484d5089a 0x236c06381bb11e2 0x247a09bc069012a) (w 0x264c4718a5109fe 0x267c291866709aa 0x153c3c6878b1342 0x6ec09b88e50a46))) (q (q (w 0x236c06384d5089a 0x1a447889fb012a 0x20a426f89fa826f 0x154c595878b1362) (w 0x199c0c941419052 0x13fc471811911ca 0x6d40d4884d10da 0x113409b88290282)) (q (w 0x236c47880c709aa 0x145209bc069012a 0x1a0420a81370ca6 0x23c44fd80c70a8a) (w 0x21ac478406980d2 0x4de52a838c818f 0x50629e853f1419 0x15420c9c1230f8d))))) (q (q (q (q (w 0xd6a0dcc5290346 0xb5c38c41e987e2 0xa1e1d88af684bf 0x19fc46d83630e29) (w 0x213434d8695124e 0xf8c26a84e5085e 0x149c22787af0a92 0x23ac46e8b6d0bc6)) (q (w 0x23c447086630c12 0xa962e8868113f6 0x138408684c30a91 0x30ac2be8263054a) (w 0x1f344d8899d007a 0x2a3c3eb89e71552 0x198c33587cf13c2 0x27ec47888e10b42))) (q (q (w 0xe9c34c410d8d02 0xf4c1f1854704c7 0x1d1c3d880e1000a 0x1c343ae87110dbe) (w 0x1a5421783e2800b 0xf9a070c527089e 0x1d1c000802107a6 0x1394070875d000a)) (q (w 0x191c1438ab50926 0x15e4547810d0c82 0xf424d88eb11ba 0x26c43e789e10c12) (w 0x19ac3eb8aa90f9a 0x238447485a10cc6 0x634089fb11e2 0x28d455a863d0cd5)))) (q (q (q (w 0x15343c6878f13c2 0x1041e940058b42 0x151c010c3e307d6 0x1d1c3d885ff0d2a) (w 0x106070875d0e22 0x386293844f0a91 0x26c434384c50ae9 0x1f3c3e683171342)) (q (w 0x19dc3358b730f86 0xb844c8410d8cc6 0xa1e331878b1362 0x23ca152c35f16e5) (w 0x139427488e30cb2 0x8d4100828e8557 0x222c09287c700ea 0xe5415288f2855b))) (q (q (w 0x21340ec8a37158e 0x1cfc15682170556 0xb5c33481311116 0x138c23e8748854b) (w 0xab60288c028557 0xb8616b86b30865 0x2e2125c0f90495 0x3b21a3c1df05ae)) (q (w 0x68c58640ed81fe 0x2834436840111ce 0x146c33185ef0282 0x47c41484cf09aa) (w 0x2c321adc65311e2 0x239c1aec84d035e 0x20a41ad85030a22 0x23c433185ef023e)))))) (q (q (q (q (q (w 0xd6e26a851b0ca6 0xd7626a851106b9 0x2834053c3c1014d 0x126444585370a72) (w 0x4a40c9436386b6 0x4a624c81e90782 0x177c34482610b09 0x26a45d084d91176)) (q (w 0x21b40d183670a9a 0x27a414281290282 0x26744d089b113ce 0x2dcc3e787cd0fae) (w 0x19dc1b188e70cd6 0x19741d788f311d2 0x146c1ad84990cb2 0x47c41488eb11ba))) (q (q (w 0x194c47886630bde 0x23845c880408253 0x279c1b4854d09b2 0x2dcc4d489b11552) (w 0x23a43e687d70cee 0x19741d7866b11e6 0x23ac46e84990cb2 0x23c433185ef0936)) (q (w 0x20a40d185290ca6 0x17bc3354041823e 0x70448f88da8283 0x1534294886d039a) (w 0xb5c4354193832a 0xbc01a81930172 0xebc5d283c7100e 0x19dc3b488ef0f86)))) (q (q (q (w 0x734435403591d2 0x14a443680a50a1e 0x13f442681af0a9a 0x201c01a88f30a26) (w 0x19744708ba5078e 0x26842f784d500d2 0x1f5c4f38aa90f9e 0x47c41488e70282)) (q (w 0xebc32988f10cc6 0xd40208540806b 0x6bc086403591ce 0x1a62948bf88083) (w 0x126426a80a58a82 0x5043eb89e7006a 0x198c08f882911ce 0x283201ac65311e2))) (q (q (w 0x43601a84f70802 0x201c2b281e510d5 0xf9c1f18065089a 0x238433587d71552) (w 0x126425683af0792 0x47c4148035021a 0x194c47886630bde 0x29c24c40358252)) (q (w 0xd72053c0351116 0x29c28188e70986 0x17bc08f8829006a 0xd632988f10cc6) (w 0x19ac3eb89e70149 0x135428188e70cc6 0x23c42f7811f1052 0x6ec02040a58ca6))))) (q (q (q (q (w 0x19ac3eb89e70a9a 0xcdc1b540418cc6 0x27a4142895b1176 0x1c7439c86770d32) (w 0x4360f28abc814f 0x3b2094c6b30811 0x9fc3354193825a 0x21ac09481c191de)) (q (w 0x17bc41488eb11ba 0x1964479884d11d2 0x47c331865d0326 0x4a632988f1006a) (w 0x17bc47588dd0381 0x1964479884d11d2 0x23c4331865d0326 0x1a220e6c0350ca6))) (q (q (w 0xd6413c83270fc2 0x17440e686b30bda 0xe42f7888b0842 0x19dc05288910062) (w 0x58439f865911e6 0x47c414886b03a2 0x198c1fa81930252 0xd4060865311e2)) (q (w 0x237423881c08073 0x23cc01c866311d6 0x23a40c9884d0cb2 0x194c47885ef0cba) (w 0x13a40204039806a 0x30632c88f3014b 0x130c09680ed109a 0x20a4475803911ce)))) (q (q (q (w 0x194c47885ef023e 0x130c0604039806a 0x20a432988f10bde 0x2132060c8eb023e) (w 0x30601a80c10326 0x2832009c0130209 0x201a082c5370a72 0x2384086866b0c86)) (q (w 0x12b4018802b0872 0x1cfc43581250216 0x17bc414888b032e 0x59400980c511e2) (w 0x198c5068541023e 0x41401a865311e2 0x4e01c80c111ce 0x4e2018c6b310d5))) (q (q (w 0x11d440381ab00ca 0x42c01885628217 0x1f6413f86ed11de 0x238432c88f30cd6) (w 0x4c27b865d11d2 0x47c41488eb11ba 0x194c47886630bde 0x239c0828035018a)) (q (w 0x3b2009c0390182 0x414009884d16ee 0xd401c80c111ce 0x198c2f78bfe8027) (w 0xc600984b111e2 0x1a422f82a511dd 0xc4294886b0372 0x23c42f788e1025a))))))) (q (q (q (q (q (q (w 0x239c08f88290962 0xd64368013095e 0x14a4403803117cd 0x20a4095886d006a) (w 0x12bc47388e1023e 0x26845d140138026 0xa641ec4031933a 0x23a42e981e6806b)) (q (w 0x124a01cc99d13c2 0x27841da85d30d92 0x4443b140c1933a 0x9a414540ed8236) (w 0x1994335410b863e 0x4a60a58944821b 0x1e2201ac0350b21 0xf5c111414b80be))) (q (q (w 0x18603088b48327 0x6ae42080811055 0x6e607580fd0295 0x70640981a510f1) (w 0x9c446b81031281 0x73630888f08207 0x238c478800911c9 0x2544011895e83cf)) (q (w 0x20a4591884c83d3 0xb8a111c8f311c6 0x198c0c84271862e 0x21ac00688f28323) (w 0x303c14289e884f3 0x18625180608517 0x179a152c11f0689 0x16bc38442e38492)))) (q (q (q (w 0x73608e81cc866f 0x14c21a2c59b0cd5 0x1714138435b8216 0xd762e384a084e3) (w 0xf0a0aac24502a9 0xed411943638796 0xdae1d288b68467 0xcc2025c2450095)) (q (w 0x166c13f43318cce 0x2160cc808484ff 0x29a0ccc3a50389 0x172420740a7972e) (w 0x2cc14680a8838b 0x32447040b38172 0x248c16d82a28193 0x1664601821d0222))) (q (q (w 0x234a146c0c90b42 0xc341c388310b42 0x814028875a8547 0x166449183150222) (w 0xa343bd80c90b42 0xdf412983010546 0x164004849b061a 0x13bc54a8b2280a3)) (q (w 0x125461340c98cee 0x874608836d06b2 0x299448b428d80c2 0x166414642a38e96) (w 0xe360048059070f 0x15a151c5330545 0x144004865f071a 0x13bc19e8a94871b))))) (q (q (q (q (w 0x210c40f867714e2 0x160443643a5860e 0xc9c4cf89b10522 0x213411180c90ed6) (w 0x1e1c1d2882911e6 0xe3423e8023090e 0x164004859900c2 0x324359877c8193)) (q (w 0x32602c86450bee 0xc1c1d282f51445 0x8c03080c91246 0x2402c859908fa) (w 0x1441c6887d071a 0xc5410487da8193 0x242cc8057111e 0x14602880c900b2))) (q (q (w 0x12c12b826f0629 0xe7c1ad831f08d6 0x223435982d3073a 0x1642cc806103c6) (w 0x166415686028097 0x324028804b00b2 0x27a2025c0090936 0x169c4c340518bf2)) (q (w 0x169c43f40c99286 0x440a5422390e6 0x54e0ab81530523 0xab64a185ad11b1) (w 0x301a18fc65f11c1 0x252218fc31f0b5a 0x115c3cf435b8046 0x23ec02588fc871b)))) (q (q (q (w 0x10a41ae43a59212 0x15d42a482850c1a 0x11d45e843a796e6 0xc5e18b835c875f) (w 0xd21dfc73507dd 0x100410e8c111812 0xd615c85b9096a 0x23621e1c47d0925)) (q (w 0x7845184035806a 0xd60318034878b 0xf1e4f0899d168d 0x2f921e5c11f12c1) (w 0x12c4c443d3819e 0xe1c47943d7806a 0xc3c183804f070f 0x2624004830d1216))) (q (q (w 0x2624064800887b3 0xb6c24688528193 0x874088830111e6 0x210c0048599117a) (w 0x2624040898907b2 0xb6e36683868103 0x219416d82511105 0xab445e82d3085a)) (q (w 0x11f406480811216 0x148c1ec88430012 0x2061eb896d1312 0x3264c482ad0011) (w 0x4443c1821d0e49 0xb4c00485990236 0x20435b80c90d6a 0xf5c4c483d91086)))))) (q (q (q (q (q (w 0x250c2d2841e8103 0x2a72064c8d90102 0x220c40e84e50306 0x7540e481df10ca) (w 0xf5c4b6847d032a 0x9464fe80808307 0x2bca156c8d90606 0x26ac1c983fb07ea)) (q (w 0x250c34184d502fe 0x2074039808b0582 0x1e2c432858901e2 0x264c441899f0d9a) (w 0x22f408b811113be 0x261c291866708fa 0x9440c183d712da 0x242c4c382ad1086))) (q (q (w 0x77c28b893081e3 0x2a8406e881d0c92 0x19b44fe86070cfa 0x1dd43b886d115da) (w 0x163443284e5156a 0x11f445e80371286 0x32446c83d712da 0x3c432889770d5e)) (q (w 0x210a064c90b0102 0x27f446c80c90606 0xbf412840c98102 0x20412388d90192) (w 0x1afc1ee854a8103 0x1dac4f0899f0f1a 0x279435f40c98a46 0x32424783db07be)))) (q (q (q (w 0xf2a064c52308fa 0x3c633089530102 0x60e26d84eb08d1 0xc3c128c65512bd) (w 0x1dda156c72f11ca 0x125409e42db843a 0x238a09ec36d06b2 0xd5445f43878026)) (q (w 0x177c12a8a528727 0xa2a12ac9a1133a 0x40447043cb8a46 0x164473865311c6) (w 0xb621ebc22513f6 0x17dc11683e90792 0x2aa43e086150c3a 0x19941c987d70faa))) (q (q (w 0x404471801311ca 0x18242b888e108be 0x89402c88e70b3e 0x8b62e983d711e2) (w 0x8b41c9c62111e5 0x8b611283d70e7e 0x12621c3c4e3070d 0xb3c16243c18782)) (q (w 0xb3e1238058858b 0xf5e167859711c9 0x19dc2eb8abb16c9 0x31401c43d991d2) (w 0x22c57381790ea2 0x2d140ab85430792 0x73c2b2844d09da 0x23a42ce888b0a76))))) (q (q (q (q (w 0x14d4348415791c2 0x2a9c19580bd1322 0x1d3c31d89a11362 0xf2457384a70ea2) (w 0x23ac22684ed168a 0x174c2bc867711ba 0x55c43683650b3a 0xf6426a84ef109a)) (q (w 0x1944474825d100e 0x238c08e882911c2 0x12d41eb88ef0026 0x236c4fd82cf11ca) (w 0x11520e7c669012a 0x268401c809d018a 0xe647088e90b3a 0x1a6c2fb85b91259))) (q (q (w 0x41404880390fe2 0xd940e785650a36 0x21340ab81db10da 0x201c1ec84d509de) (w 0x23a4116825d117e 0x25446d88e10ca2 0x12d408e88290cd2 0x27ec33b83d711de)) (q (w 0xb3c472801311c6 0x6a42948a8c8073 0x239c1c389fa820b 0xd94082411d8072) (w 0x1e3431e87a882af 0x4ac436806902ae 0x236c01c88e70cee 0x27ec08e8669012a)))) (q (q (q (w 0x2b5420686510af2 0x73e11688ee823b 0x194c328857911c5 0x123c4f18bc683b7) (w 0x238c271847d0a46 0x236c0dd89fb0ca6 0xe44738669012a 0x76e0ed811d11ca)) (q (w 0x9763f98a631325 0x236c32984df11c6 0x76c4148669012a 0xe447385230cce) (w 0xe64fd811d11ca 0x25601c8c110e7d 0x89a08ec13106be 0x1294215804307ba))) (q (q (w 0xdcc04a40438316 0x1544021809590da 0x1fdc37b8a6313ce 0x1a645b987f90fe6) (w 0x198c26c84e7023a 0xc3446d85230cee 0x23c409886e111e6 0x1cfa021c8eb0072)) (q (w 0x23cc021854d050e 0xe447881310dc2 0x68c04a40438a46 0x4c418688db0086) (w 0x502021c03911e2 0x25601c88f10cc6 0x21b2063c039018d 0x26c406381ef0626)))))))) (q (q (q (q (q (q (w 0x23cc10e80950f9a 0x12c47181310dc2 0x164477803911e2 0x1d2c436409591ce) (w 0x5441ca835f06e6 0xc9c42681dd0f0e 0x1df4474809d04fe 0x198c46e88eb1116)) (q (w 0x182401c88f10cee 0x1f344d887cf1342 0x304c473883d043a 0x4c437088f30cc6) (w 0xe44788043012a 0x238402188e700b2 0x25c413081fc8087 0x2745af80d70f2a))) (q (q (w 0x19dc06085d316ca 0x26844ce88dd11d6 0x23c4331866b0f9e 0x239c13c83b50072) (w 0x25601c88f10322 0x254474824f05f5 0x2384477821d044a 0x239400988e30882)) (q (w 0x150401c88f10086 0x1f1a009c04311ca 0xb4c0928725025a 0x4c43585b7043a) (w 0xe4478804311ca 0x4e01c81310e7e 0x64748001039d 0x1ec408b856904c5)))) (q (q (q (w 0x238445880e10e22 0x8b441488dd11d6 0x1f3c4f0841b0cee 0x1f5c4f387cd1362) (w 0x138c33188e906aa 0x1bbc471800111e6 0x601c88f10026 0x418f811f03cd)) (q (w 0x23c411280131052 0xf3c1ae40018072 0x1c3c361849f0212 0xda4242899f1362) (w 0x2dcc3aa87cd06ce 0x23a43d1822d06aa 0x89433188dd11d6 0x10e01c88f10a46))) (q (q (w 0x7dc3e786471005 0x10c1aa87550bbe 0x21b432e88e90f46 0x198c4948117003e) (w 0x1bbc4728523044a 0x408f803d11e6 0xe447880131052 0xbec1af8c0e8003)) (q (w 0x1f344d88b2b0a46 0x4c41486630cd6 0x23c400088bf043a 0x4c41483930072) (w 0x256009840c8087 0x26744d0825b0135 0x1fe43f885e50dee 0x2ac1b2884d123e))))) (q (q (q (q (w 0x201c46d819503ae 0xf1443381450a66 0x197407c886d11d2 0x24a408b801f00ee) (w 0x239401e81e711e6 0x10c47381cd012a 0x23c433188dd11d6 0x20a400088bf0072)) (q (w 0x824491403d8026 0xc5401c88f11252 0x4c414803d0b32 0x600088bf1116) (w 0x2dd2009c44f0aa1 0x102c343403986ca 0xa9a01ec4e70a92 0x2ac453740438bb6))) (q (q (w 0x13a40ca835f0cc6 0x196c078837d145a 0xd4c12881d510b2 0x25645089ef13ee) (w 0x724516888510ed 0x2164193837d032a 0x196c0788095069e 0xb4c10384168137)) (q (w 0x19844a240c7869a 0x31c2dd8957065e 0x26c1ce8299126a 0x216432a895f0cc6) (w 0x228404a834f0cde 0x256169865b01e2 0x257c33189831269 0x3c433089450d5e)))) (q (q (q (w 0x25435989550cb6 0x25432f8956812b 0x26e5208058812b 0x2063c66f0001) (w 0xd4400040d78cbe 0x13dc2358bb281c3 0x47620485670ad6 0x254a0a0c4af084d)) (q (w 0x19641ad415189ca 0x5ac01280888317 0x140c1e0402584ca 0x21dc5f988588113) (w 0xdd432a882282d7 0x20c8c899006e 0x28943f48655149e 0xdc42a81910922))) (q (q (w 0x138c49f847d1132 0x271450f80230102 0x24da0c8c3750cd2 0x45c4398bf300c6) (w 0x193c42a8943142a 0x231c44c8669006e 0x64435786750b7e 0x22641094191927e)) (q (w 0x2044a941cd927e 0x73400041cf92c2 0x21545f98872839b 0x2264357864b0256) (w 0x16fc21b864f1286 0x64438d85450d5e 0x644418893f039a 0x79e06c83ec83b7)))))) (q (q (q (w 0x1c6a0fbcc090e35 0x24dc0fb84b50572 0x73449f81db1062 0x14cc0f341cd8322) (w 0x7441398873126a 0x21ca0e8c6531266 0x24dc21b812b177a 0x194c49984ef03a2)) (q (w 0x1abc2df8195067a 0x744327894283a3 0xd7c2948aa283a3 0x19440aa8a37072e) (w 0xb9449980d909c6 0x24dc35782d31132 0x194c2df864f1286 0x21540ee81c310e6))) (w 0x64438d819503a2 0x155839a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1474612),(1,15089819494550180372486),(2,299612018463099035160114962464),(3,15571009699),(4,66527433515093),(6,16980385985),(8,119860593524869),(9,12986944728737727979552),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,812187197062818173496804843588),(17,16979255381),(18,1207024627612819469),(19,9150611998933997396054),(20,136903425990740),(24,126035128867289459990233148),(26,138555177050236),(27,9187564022331297996953),(28,4612231011162743382047),(29,990910679572848773),(30,114860939934234693262360653),(31,116558500888606),(32,2535600813986337444475783791149081),(33,111225787599515054718165033),(35,70124191552762044587573385),(36,15570378887),(37,123703179010133),(38,113260906135695),(39,1376296),(40,14093875487146288857167),(41,1080991469287424169),(43,1026926276277772352),(44,1843368),(45,99135754523020228232028167),(46,9150346227178059522133),(47,80273342496881),(48,127556302217379),(49,1843241),(52,1585320401322631193),(53,126045569787493270894034994),(63,1117010365533306933),(64,138546787311701),(66,386578382959305066761281567924922548912145),(67,15570706607),(68,8302007727800557142149),(74,72845676707539200691609686),(76,9445872508950931841197),(77,9445818456957498409120),(78,14020088513050473963580),(79,47522051017484428944849675546907615249),(80,4219216619733235869011128433573952),(82,2535600813986337444475781106606105),(83,63473172392112451738835725021121847326),(85,1720443782971269151),(87,548888),(89,515045321926098099812703469702),(93,563003284097769503),(94,14093861976347406483503),(95,9445602263833278513314),(96,1032479775865302696978226421780),(97,846764701413171340),(99,869298643609600052),(100,31737881847613315667796000),(101,125354594041886),(103,132506722181289),(107,1876020),(109,117655865049153),(112,139101174472756),(113,66498890031614532596768916),(114,707149264137011284),(118,116558501281876),(119,959366236432547868),(120,138550613057660),(128,37783101282034714451451945),(129,136355549347945),(130,36876591366747331035119647),(131,116558702747783),(132,1720443784515035223),(133,105016045478050),(134,206716307046487),(135,1008889885857685557),(137,118207768723486),(138,6678482549341814923397),(142,5192893613644031862409797376933974),(148,136903560691796),(151,1116980129031028856),(153,136905171468385),(155,37783396443447943907213332),(157,309519165960714329613159235613),(158,58337718213841622091759749),(159,37783101282034715055530057),(160,9445746396066402181280),(164,448179029088864419654016999516),(165,131951194325124),(167,136349710483486),(168,9298113844446847803421),(169,72543150154257864512987270),(170,75264524470910499695271961),(171,4501537032073648807967),(172,132506721837222),(173,9150242659781671559209),(174,1013427027301343385),(177,119859250970779),(179,11274821685),(181,64683361223140220921888821),(182,37783101313563760603562032),(183,131956966015142),(185,139104865665144),(186,1116998823278739486),(190,7896071221203576725568),(193,20771459326487225480858085001590751248),(194,9445602263833949544608),(196,4612194978517433884692),(197,139103522553943),(198,13023937299926112444489),(199,68007944125088694094856325),(200,1121502420355907656),(201,15571017863),(204,59157582688701210552422921164468854788),(213,1116998271979683864),(220,1080963426908545158),(222,12986944728737795022865),(223,125355600846953),(224,8264852992934283845665),(226,520010609694610540043954201195728045637663),(229,1044958820420599941),(231,138552828133500),(244,1139547059529613432),(245,7969754636150751002757),(246,27112800355),(247,1085491218207809695),(253,17614319690372888063741565640496234533),(262,968354193227153438),(263,125355601207437),(264,1026919682362613892),(266,562997787881807901),(268,285879952133892016286159076835422305820011334675677228),(269,35666890761360860284198943),(273,1080950780108546078),(276,37782510954693660795731988),(277,131949516365865),(279,9445818439364506828960),(281,126034354072506568654004260),(287,815235655193903188),(288,9150666049822886010953),(289,12544240884268099248148),(291,16711491671),(293,8117540287059971874949),(294,76473708409852867841654809),(295,131956764827817),(297,12886237208),(298,15385147564608570802221),(299,102266259734690),(302,1724943534777884757),(303,77380144655278989489971345),(305,115465919339363074818424910),(307,37783433305411993916276796),(309,1860048774350102601),(310,8412471989218493407262),(312,32945590051500394952376348),(318,8458074322377402419127344983253045),(319,7646777942160861078805805292601373),(325,14093875487145013731375),(326,127556302315689),(327,106114416165026),(328,8855419053362740609158),(329,4612217496515839189024),(330,940872212773717115899065573449),(333,131402243891334),(334,9445602259984048185489),(336,684613670861053976),(337,4612231001816760303647),(338,10268737622),(341,37783285731455555479003161),(342,117653515870233),(343,136349642825769),(347,262462633281657466569179332624),(348,16711860393),(350,1657456611449176161),(352,9445602249538553487505),(354,1085469776657268881),(358,1085473625552068770),(364,1117024664956993734),(365,127556302217352),(368,8892402629996791210129),(369,7121222419309793493125),(375,67705675632549261820444737),(378,1085491218207752349),(395,33854018477709390057422892),(396,139103254085719),(398,37783285731458304392732732),(399,1031416681765609524),(400,114860497212371975625351241),(404,131406002446473),(407,448172077617814162799975800861),(408,1860114200593702999),(411,132506520772806),(418,1693419988264558693),(419,72845455346594921403482248),(420,851279847053607069),(421,1026904286045216792),(428,106115691282594),(430,4132570614954423861292),(432,8412724196295184293984),(433,436896997912944672),(437,119998505701174801838186500),(439,869299742987010207),(443,105014904504479),(445,1711436585126027349),(447,8117436686676624883865),(448,125905424031877),(449,77380587377125211902304409),(452,7637744768020833730696),(454,12986944723789791436832),(456,16979877940),(461,4612231018860868599902),(464,131957436039345),(465,68916741432133767631241316),(466,9150598488138068787264),(467,520009945222609323363475976853149834493996),(468,111225787599526599590420497),(469,62569032400989367489888392),(470,896305396087570564),(471,72846082454832482526281868),(475,262470492369558262365773406226),(477,11275280437),(478,7084207323526202335257),(479,11695713173775615361090),(481,12544240881519320178708),(482,8302007703607811670161),(483,126034354072502719557697556),(485,14093875487145215057967),(488,972865490711109768),(489,1121528813937238185),(496,1720442133703827487),(498,4482939943200919493154118489407621),(503,15053020595190753755202),(505,923326993851793540),(507,881516070503235683983752314957),(508,932334193106534532),(510,1711436585126076507),(511,986377388634980484),(512,123709555400911),(513,4612231011162609066013),(515,279807698323500492044639010848),(516,77380144799408472895103136),(520,105561237028917),(524,594278926303732231058777817224),(525,1878069770868924493),(530,13577312604388730724423),(536,1720563081526624343),(539,9445854489604888641688),(547,37783285686416809419874335),(558,309521584181288440345229762577),(563,3579091739247999860768),(576,139099160649753),(577,188024407941207),(586,869296994543542434),(590,1720435537103675423),(591,188022797295686),(596,8892375584755768672420),(613,77380587377115861690359832),(614,124826092304153396034289690),(619,4612122918174616682528),(622,945897415690972116777819766831),(633,1116971880478351369),(634,309517654655852345189689081929),(636,77380144799410672119259281),(652,36574359943371621724192800),(654,9298185900393027739715),(661,9335137974920974426265),(685,9445818439364976550033),(695,10939727924),(697,5608467797629438206005),(704,1720563081526566943),(708,1585329197751197713),(709,9445602257235269124253),(714,8560050447608498405508),(715,136905372737751),(728,37783433305411993446514748),(734,136905372664001),(736,14056905430107817664580),(741,123153356161076),(742,4362510377),(743,309521886043794948981476966473),(746,6235688627930359971912),(750,3579091735398031007769),(752,277331515939669825596911108140),(760,1135039063399366860),(762,136350113235064),(768,132506722181286),(770,954868682239672373),(775,1121515609998917656),(777,99135754523024077261185092),(779,9150233644883486449689),(780,12987016787982040137801),(781,119860593524808),(783,77379554359460933263442077),(785,250093207855174734044971270217),(788,954846692007116853),(790,66797763728692827791163440),(793,11275280409),(796,13023964332520402362460),(799,210017861746739),(805,9445818439363231744157),(806,9150287705672744869909),(824,1711436585125765173),(833,12987016787981905879113),(838,1711436585126035516),(839,1540298700445433943),(845,210014103650366),(847,37782141889192951520952351),(849,77378373745324965554774164),(851,8560149530649665200264),(854,29319919527918515348176916),(860,136352327180313),(861,1080989266169765993),(862,99136086609449551411879953),(865,1787965337157812228),(866,105563384627264),(867,12953370783),(869,103064911087296949554421801),(870,29319919496391666742583325),(871,4169432582853663203336),(872,3547445),(874,7121298999746992775313),(877,3547409),(880,16979787863),(881,262462633392378466706752110620),(885,8322482228),(890,3547421),(891,3547423),(892,136353871233048),(894,7674638256168252850309),(895,309515538334606165947242061853),(896,9445818439364976591008),(898,1153027620096696473),(899,7708197100478707265419444872773700),(901,131957435982015),(905,12986944728738600427593),(909,11274723353),(910,14942340130748496445506),(911,1368104),(913,1720439935486115902),(914,1044931881915957381),(915,9445872482558760181905),(916,35666890770370808653692960),(918,3350841),(919,3557105689),(920,15385039471619370270793),(923,7969754636151019479173),(926,227060291977303),(928,7121258459652959781012),(930,3547457),(931,3252551),(933,1720443782971244575),(941,1026900988382969956),(942,14610298737421724516418),(943,80273342496840),(944,729663412976517192),(945,954843394345042004),(946,864771401797632064),(948,14020088513050473963612),(951,1013431426018943123),(953,99136086640974748669124625),(957,15369683113),(958,16108003497),(961,1134987379439861884),(963,9445746381769663594653),(968,8855464099249048592480),(969,136349710483542),(970,113945760035719670531948623),(973,684627416702812184),(979,15369314391),(982,2271899778577775274351287710793772),(985,124825723369269171856097284),(986,1008886589873487968),(988,105564391800885),(991,1116976278525190197),(992,3481969),(993,563016480854868028),(994,15237560108916392214578),(996,4612122915425703477301),(997,657604719426961424),(1001,74958013042605225763414069),(1005,105563385004096),(1006,107598382910851808959569961),(1009,131956697014313),(1014,4612100397426224365599),(1015,1117012568181407864),(1029,108312768225412),(1035,1008889887535661097),(1046,68916889154720540321357977),(1047,136349710581880),(1059,7969808679346279424133),(1064,4612172460519766794272),(1065,15570878633),(1071,83571205636120),(1077,105565196853273),(1080,4612068869480053448724),(1091,127554691563656),(1094,131956697145449),(1097,131947905556497),(1099,1004407728653672552),(1108,9335137974922786513058),(1112,12544348975607361216585),(1113,8301994206003068993669),(1117,262470492037476332793191841836),(1121,37783285790007848797380640),(1122,9334921801041160978575),(1127,1157564208629350464),(1128,37783101282034715055530016),(1135,9187559531922454118424),(1153,1026907584580100126),(1154,954868682239672345),(1161,1026937271394050132),(1163,1540297599323136085),(1165,8855464092651978825812),(1166,711647912471830561),(1168,7969952794534355206277),(1170,12986944724889504325663),(1171,9335137998564367016093),(1176,9445602263832338890897),(1182,1720439935150284831),(1190,105561438289972),(1197,1720439935150301243),(1208,119688268305299409180672066),(1216,136905372737752),(1217,448172077617814162800781205577),(1221,12544222866020157857817),(1222,99517413433477),(1223,846776247090651269),(1224,1720443785051881534),(1225,1540295950055694421),(1229,210013029818430),(1230,3416421),(1231,3383639),(1232,3416445),(1233,3121505),(1235,37783433354953239219109920),(1236,37783433323428041827393568),(1238,12544348973408069525524),(1240,3383679),(1241,3137917),(1242,106390084249006641368277023),(1243,4612100397426023039007),(1245,3121521),(1255,277332120402534598015944507438),(1256,869283249036984350),(1257,25233924200),(1258,309519165702428380786294431785),(1259,36876591425296876916408352),(1261,36573474423088291454156820),(1262,977365238222061640),(1264,3416405),(1267,3514721),(1268,1720443785052012638),(1269,3449173),(1272,188022327492639),(1274,15385147560759206117436),(1279,9150274193224595308596),(1280,9445872508951536042172),(1282,16979525716),(1283,564567155771003225575670390932),(1285,1581231),(1287,9445602257235269116061),(1289,14020088513050473570349),(1292,102762421323924269040902169),(1293,1116972980930379896),(1297,8855464059666629992472),(1298,3514709),(1299,9297843613625530097688),(1302,7895931627206777421888),(1303,725165861937872960),(1306,3449209),(1307,869298643609600157),(1309,448172077617814162800445661257),(1310,1044931881915711623),(1314,7969862734086948462728),(1315,711649014467035166),(1317,9445872482559699689625),(1318,981897982155882520),(1319,1711436584387518493),(1323,1720439935351873598),(1324,64079746868077093224218708),(1325,869298093920936096),(1327,7969714102104837128325),(1328,3579082729299831734292),(1330,3137879),(1331,3449161),(1332,257520848090832965900827885576),(1333,257520848090832965900962103304),(1334,1139531116677685405),(1335,37783285731459404239716384),(1338,37783285731459402226376733),(1340,37783433305410893599178784),(1342,1585320401322639391),(1345,208915598770268),(1346,12581147876616525348872),(1348,136353871233054),(1349,302093037066762025235068084265),(1350,36876591366748432358686752),(1351,1531277205727518788),(1356,3514711),(1357,117661570228377),(1361,29319919527918514005606420),(1362,4612235505416387600413),(1364,3514697),(1365,1139516821281816738),(1368,117658348167263),(1369,77378373754332164943773841),(1370,12544240884268099321929),(1377,3547433),(1379,1139543209829220512),(1380,9445872506202152771741),(1382,4612231011162609123357),(1383,792726454290980997),(1387,11207770152),(1390,995364245246640188),(1391,562997787680579615),(1396,58337607564905675761115289),(1397,9445602263832808669344),(1399,79172421296209),(1402,1535745066797269000),(1405,869298093987987615),(1406,12986944728738130296861),(1409,7121298999746992791697),(1410,105564323971112),(1413,963875884648546357),(1415,8892344059559182352544),(1417,1153058409375522969),(1420,96718234826099057001496593),(1421,7084252354570109820981),(1424,12544348967910376710164),(1426,99136086640974748803276808),(1428,118210385412126),(1430,12544348966810663755796),(1431,14130629332913497563162),(1432,309520677302483314083717840944),(1434,954849988797194324),(1438,25692699239100777366757384),(1439,1134993975838253151),(1440,792726454291046533),(1444,136353871331448),(1445,1711436585461653564),(1449,1032479775865302696979031826468),(1453,3449189),(1454,1711436584052023325),(1455,107599010140684363212816420),(1457,77380144799408473029337248),(1458,1711436585461653596),(1460,14020088513049064284205),(1463,855787295844065437),(1465,563016480854884414),(1469,8560081976655523029127),(1470,972865490711117959),(1471,103366240837765),(1472,103366240018453),(1473,14020088513048594579485),(1480,36574359983904018504687648),(1483,210014640627806),(1485,12147720276),(1492,4612231011163414446111),(1494,851249057170784348),(1495,15973810351),(1496,16175136943),(1499,6678405983748827086872),(1502,4612122918172804513823),(1503,14610298741271156064322),(1507,12987070831177568526368),(1508,9445602263833278390417),(1513,2292179711696774801765023678332960),(1516,12987016787982039588881),(1521,37783433354953239218593817),(1525,4353845980395632582676),(1529,563003283292282909),(1530,1585355586030780508),(1533,12986944728737324982289),(1538,562997787881906207),(1542,50780529785106249844572200),(1543,1720443783441211454),(1544,1556649),(1545,1693419988264558665),(1546,299617156656100326264434589725),(1550,4464621025926817505309),(1551,1693419988264460361),(1556,846776246755074181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695758 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119a0e6c5230451 0x746271847d0a46 0x5560c881551061 0x5540edc6550001) (w 0x1964011894e82ab 0x166414686ba83cf 0x7f6183800083ef 0x81e09681250295)) (q (w 0x207a109c1110295 0x12c42b4227867a 0x874023422d90b2 0x7bc02c404785b6) (w 0x7f60fe883083df 0x16416985b7008d 0xd62023c1e303ca 0x8741ce84a904de))) (q (q (w 0x94616985b715d6 0x1acc023822f03f9 0x20320fec899127e 0x13c437b84f9013e) (w 0x26444db87f909aa 0xdcc12c88730a66 0x24ec486835f06b2 0x2774332800d1286)) (q (w 0xbd442a8545090e 0x1acc44c8701064e 0x24d402381fd0136 0x186a04dc93f0d66) (w 0x12bc5b184090282 0x24fc359809b008e 0x24d408f81fc808f 0x26e02389330096)))) (q (q (q (w 0x5060df83bb063d 0x26c4294895b074d 0x9943eb89e70f9a 0x19ac3e789a11506) (w 0x24d20fec4e30cc6 0x504117c009023e 0x4442ea82da8283 0x8bc2cc81410236)) (q (w 0xb6c08d85d48283 0x24fc1dd81110b6e 0x96e3308000845f 0x5060a08933045e) (w 0x96a117c6711175 0x2a342718933060e 0x14a40d1835f0cee 0x986331837310e6))) (q (q (w 0xc1c132c65b0001 0x231a130c2611286 0x20c41308c11061e 0x50604d89370282) (w 0x73a130c3691175 0x3c442142738cc2 0x82e1058c2884f3 0xa1e27184e910ad)) (q (w 0x255a14cc31912a9 0x11f44ab418b8316 0x138c22f813f0d5a 0xed42ce86ca854f) (w 0x258c46683c30ba6 0x2167c93712aa 0xbfc000431382ce 0xc660148832862b))))) (q (q (q (q (w 0x25b218fc71b0001 0x8c4aa4035806a 0x214c38585908657 0xd4610e85b905f6) (w 0x9a6134826f046d 0x9be2e9859d09e9 0x9ba1a9ca8b1175 0xd4402c435589c6)) (q (w 0xc7e32a831e86b7 0x7444a7437586a2 0x264a1c3c9690ca6 0x149427182330ef2) (w 0x1cc0a543938cce 0x237c07281450222 0x69c43088190726 0x21fc1c38195033a))) (q (q (w 0x25a449f81170b4a 0x25cc32a800103f2 0x46c0f3898711aa 0xd441ad8375107e) (w 0x47c41f40e58ca2 0x3944ae872f03cf 0xd4446a86550002 0xdd611987f081cb)) (q (w 0x17021c3c351009d 0x20c414a8355076a 0xa5641c85d309c6 0xa541aac6530631) (w 0x1ee214ac8390b3e 0x207a1c9c11f06a2 0x135427285d11592 0x1e344ce82330fba)))) (q (q (q (w 0x1a9426585290aa2 0x117c2cf81f90726 0x20c43298319076a 0x3941c382951086) (w 0x994328811f1072 0x194408f82951086 0x208214ac38701ca 0x47c14a83878256)) (q (w 0x76a14ac351063e 0xd4438d431f8e5e 0x148c33389928727 0x8c0e78b530ef2) (w 0x7e449a8355090e 0x8c32c8318874f 0xf0e17e88f88783 0xe9e3f183a71271))) (q (q (w 0x17a1e7c39306a9 0x5145be811100e6 0xf660b3890087af 0x27540e780231615) (w 0xe9c1e7848707b2 0xd4407282950726 0x194c0e743cf8ca2 0xd521ecc3c1052a)) (q (w 0xe4c1d383d90202 0x40632880e5052a 0x27541ecc64f12c1 0x92c159862c87b7) (w 0xf5c0a285d31022 0x183c32780f912c2 0x117c15283db0632 0x174c09d424b906a)))))) (q (q (q (q (q (w 0x204442c82b307b2 0x20d412581df03aa 0xe9c22f87e30202 0x39432882950726) (w 0x7441aa4101879e 0x4ec0d380ca8277 0x1ac3c640cb9072 0xf3417486830006)) (q (w 0x1f2415384e30b62 0x199c291845f08fa 0x17a035c67712ae 0x3e407483a300da) (w 0x1ac18c84bd07ae 0x2bc065881503be 0xf044bb89571072 0xe9c1e7810112ae))) (q (q (w 0xa5407286510726 0x1b638d831880d7 0x76c1a8806b009d 0xfbc228861280d7) (w 0x123c458800309d6 0x2554167847d00b6 0x1e945548a25023e 0x259448c83b516be)) (q (w 0x258c46681f90b3e 0xe32a8001126e 0x4001871b106d 0x193c4b640038caa) (w 0x194c4a340038006 0x19441a880e50006 0x2552001c06b06b6 0xdc25c885b154a)))) (q (q (q (w 0x19dc4a3872f106e 0x16f432780350ca6 0x229400185cd11fe 0x1ae08f810e80b7) (w 0xa408b847d05dd 0x1ac4aa810f0ca6 0x23fa035c64f006a 0x16c466806b07a6)) (q (w 0x16e0ed80030b6a 0x260425a82b900b1 0x188a02dc05b0006 0x19d2035c47d0a46) (w 0x32e00185b5019e 0x16d402d8545086d 0xf0c46340cf8006 0x7e41ba810881cb))) (q (q (w 0x230448088fd0b4a 0x39627180e502ce 0x11f442e87310fe1 0x19dc2718aa50212) (w 0x55408b803702d6 0x1944067802901ca 0x32c32a80010c12 0x16d402d81330bee)) (q (w 0x193c32981cf0006 0xde00185b5000e 0x207c3c68bf50c95 0x7e42948bf30466) (w 0x209c41c88210b4a 0x554095871b09c6 0x7cc03687b90c12 0x194433a84b90c02))))) (q (q (q (q (w 0x16d432a800100b6 0xdc00186530196 0x1cbc589884280db 0x193c01b806d11b2) (w 0xc2da86550002 0xa141ae40378196 0x189c39283ac80db 0x16d409988530326)) (q (w 0x49401b805b0006 0xc7c4608b050572 0xc01b86af111e 0x33e217835c8197) (w 0x42414583170d15 0x28944d887e9181e 0x173c55a85df0ed6 0x199c035847d089e))) (q (q (w 0x1ae27186770a46 0x194c01488f90d8a 0x240448580cb1056 0x1a8402d86090ca2) (w 0xa600180370d5e 0x21dc082818d1369 0xbec08b835f1562 0xc4a065c4e30cee)) (q (w 0xa4065821d0caa 0x255c49a811f00b6 0x232a065c651023e 0x39641a82b9055a) (w 0x405d82ff070d 0x394014805b0caa 0x194c09440cb8196 0x406095887481cb)))) (q (q (q (w 0x76c05d80e50ca6 0x16e065802900b6 0x47c42186550629 0xdc350805b12c2) (w 0x59c12380290006 0x2962001c1db0052 0x202014c85701fa 0x1c1a01bc023135a)) (q (w 0x16e2e9899d1342 0x2ee26c867904cd 0x8ba065c3a90ff5 0x122c13e40e59426) (w 0x16742e9805b0182 0x416195894680b7 0xc62e983b50061 0x1dbc27d80170521))) (q (q (w 0x1704137410f8a16 0xf8a094c5d316ca 0x1ef43a88451084a 0x5e4045847a8267) (w 0x23f209dc00b02a6 0x2e020a9c8fb0046 0xc40608b5f064e 0x3062ce83b5133a)) (q (w 0x4a61da859d0251 0x2f220aac8931031 0x138c247416785a2 0x2c84040416b88fa) (w 0xb1437e41798046 0x7e61a78000831b 0x7f627181fd0f85 0x8be1ce88a90731))))))) (q (q (q (q (q (q (w 0x1f605b86fd00f9 0x2009c5210025 0x1aa404c40f381e6 0x7fe0ff80008133) (w 0x2123c98d0001 0xd34000424b8686 0x3ee07d800084fb 0x2148c2f70001)) (q (w 0x3f40004295931e 0x3ae075800081fb 0x2073c0e70001 0x81400040f781ee) (w 0x8461728210840b 0x2153ca450001 0x2dfc00042ad8692 0xb1655980008573))) (q (q (w 0x2167cb9b0001 0xa7400040ef81de 0xba65038000853b 0x2177c6a30001) (w 0xdfc000423f847e 0xc4e423800085ef 0x218aca3b0001 0x20b400043179306)) (q (w 0x5260a480008633 0x218fcbb70001 0x2c3c000432b8e82 0xb96172886a8687) (w 0x208ac1150001 0x6e4000428d851a 0x3c607880008373 0x2197c32f0001)))) (q (q (q (w 0x254000427984f2 0x9ce1398000812b 0x20fbc1f70001 0xa4000420b8416) (w 0x606080008053 0x7ea060c00312a1 0x27842cd81c507ee 0x19044cd87cf133a)) (q (w 0x1a6c2fd85f90d32 0x24d20e2c7cd1362 0x198c06b8957062a 0x77411684ef00fe) (w 0x73c4a2866903c6 0x449a41fb801a 0x255c0fb866b0f9e 0xd0c331895d01ae))) (q (q (w 0x340e789451142 0x1374072431583f6 0x19dc2e9879506f6 0x1f344d887cf1342) (w 0x4da1a4c7d50f82 0x8b419384ef01ba 0x257435982f50e02 0x19ac3e7841b0692)) (q (w 0x251448a88a112b2 0x198c0fd800d039e 0x16842cd809a81bb 0xa9403f40dd81ba) (w 0x1641c083150cd2 0x3744ab866900fe 0x106c1a440dd862a 0x14e2d9805283f7))))) (q (q (q (q (w 0x47218ac4ef026d 0x78c25d839d112e 0x19a402c807f05a6 0x344b086b301ba) (w 0x1dec4ab407f92ba 0x1fc2d685a11196 0x37412d80dd008e 0x3e40f5805880ff)) (q (w 0xdf451680dd0976 0x257a07cc2a512aa 0x3e607c811d8006 0xae20f5c6630735) (w 0xddc353859504d2 0x8746088121024e 0x206011808084d3 0xb9600182e51211))) (q (q (w 0xc1c06b434984b6 0xb94000894c869b 0x19ac3e7834d1202 0x241c1a488fb0b4e) (w 0x23e400189090cc6 0xd2619e8b8285cb 0x2572116c22d10c5 0x1e46064095812a)) (q (w 0xd360a28b7d0222 0x1ab41ef83dd13b5 0x204271800908fa 0x1f2c39b8804869f) (w 0xd340888729034e 0xd3629281d516fa 0xd46425877b10b9 0x138c004819d0191)))) (q (q (q (w 0x1dec41340c98102 0x19941a8834d1072 0x314064849b0982 0xaac29284e3069e) (w 0x12c332808108fa 0x242d085ad090e 0x23343bd89628193 0x16b4025849b0192)) (q (w 0x25d2064c0090b42 0x20424d877b00d6 0x14c4ba434d8c12 0x126c1a68985027e) (w 0x1b5c012434d8102 0x2f4c05686c30176 0x69c15983cd076e 0x51440d80550d7a))) (q (q (w 0x218c42081d507ae 0x36406f80cd02d6 0x1b6c4f08a670d9a 0x1e343c780c501ae) (w 0x25d42a486ad0f2e 0x2614081813f08be 0x138c495897d08fa 0x126c2a284c10102)) (q (w 0x14941a688d7090e 0x189437e882e804b 0x206c026893105ae 0xcdc2c9858f146e) (w 0x218c0ca81a71082 0x2fcc0e882ab0792 0x35c5d886670f92 0x22e404081810b5e)))))) (q (q (q (q (q (w 0x204304806a815b 0x9601280ad12ea 0xbd4029c05300b1 0x944b588b90936) (w 0x218c10a808080d7 0x218a035c0d700d6 0x9bc26a84ef0632 0xd0c4c2859d00ba)) (q (w 0x22e44be808108fa 0x235a056c97503c6 0x1acc43186ff04a2 0x2040f188b905ea) (w 0x17402c40cd88fa 0x2b406689850b3a 0x25ac4be806b12ea 0x2cf4431406b804a))) (q (q (w 0xb6c4c2805505ea 0x235c02e85990b3a 0x25f423e83b50e5e 0x2104012896b1172) (w 0x1e9c4ba40ad80d6 0xc0c46b40ad815a 0x1ae0358841015a 0x174056c5990519)) (q (w 0x25ac035805912fa 0xd0a012c0c9004a 0x67453e405d83c6 0x1f623a807c80d7) (w 0x8ba012c0250f25 0x3744aa40c98d52 0x23f2066c48709c6 0x36c08e40df81f2)))) (q (q (q (w 0x4fe18088fc8207 0x2c0a0b5c6330355 0x148c218418186e6 0x6f20d5c9b1133e) (w 0x14a449e41bd88c2 0x14bc29a83ee83a3 0x8be29b87ee842b 0xa4203fc07f12bd)) (q (w 0xf1440d4251840a 0xa3615882b5009e 0x20c2158c3390629 0x2082159c31f065e) (w 0x166427182690436 0x12c004847d106e 0x86e33288250102 0x86c134c25b1065))) (q (q (w 0x20ac180866902d6 0x4dc2cc888685b7 0x314421833909de 0x20cc148881f04ca) (w 0x96c10282950572 0x36c09681250f36 0xc04334816b05b6 0x16dc11b41379056)) (q (w 0x207c1568217057e 0x8144128bad09de 0x4b43cd81370602 0x36c092866902d6) (w 0x86c1a5885f1056 0x20ac180866902d6 0x35c415830104d2 0x5aa09bc82b0602))))) (q (q (q (q (w 0x86e09b86690efa 0x288c13282b11085 0x20ac180831f0436 0x86e0628833026e) (w 0x32a134c0d71445 0xc411a87bd00ea 0x210c41883270216 0x81c10282650522)) (q (w 0x20fc4128c11043a 0x4b410d80d71072 0x5ac419800901b6 0xc0409b82690cd2) (w 0x20ac180825b1056 0x2d2c4d980aa8063 0x5ae00188408197 0x74452b81c504c9))) (q (q (w 0x7161a287cd1362 0x20fc33186591066 0x2bc35286a91082 0x20dc294835f1076) (w 0x20e41b98821001a 0x71441f421b8cae 0x20e4294883b015e 0x71600688370cc6)) (q (w 0x50426a84cb0009 0x14a40e286090132 0x20e4419800d106e 0x195c10d865902d6) (w 0x2084412835906be 0x100452641c586e6 0xbc044849909ee 0xdb424a813d1682)))) (q (q (q (w 0x1e6c02c84af104a 0xbe092812d05f2 0x16412d8787044d 0x28d460f8047013a) (w 0x1d2c3f887f31342 0x20941af802f106a 0x20e433b83731042 0xbe0e288430cc6)) (q (w 0x20dc294834b16e5 0xd7c1b98821005e 0xc42081c51086 0x210460f8830805f) (w 0x28d400186671072 0x11e421874b0fe6 0x2b3c04485f104f5 0x87410382011682))) (q (q (w 0x20dc3598059095e 0x210c41c85a11752 0x20d400188411062 0xbc1c5838f008e) (w 0x2084412835906be 0xbe32e81c506e6 0x28dc13d808f0ff5 0x2a3440f8203034e)) (q (w 0x21043318a750776 0x209432882cd0bd2 0x20cc27185290cee 0x11c12783ba808f) (w 0x714421802f01ae 0x20941ac83731042 0x5ac1af837106da 0xbd41a4881e808f)))))))) (q (q (q (q (q (q (q (w 0x209434b87f11342 0xeea09ec6630cee 0x4f42fb862f0b76 0x210c35982cd0bd2) (w 0x20941ac81c501ae 0xbc419835f06da 0x1a2a09ec047106e 0xcb401087c50912)) (q (w 0x18340f6874705be 0x39438e875d1176 0x2aa419080bd0d2e 0x14bc4f089a11362) (w 0x1f3c3e687d70a6a 0x20fc2d38c1316e6 0x2bc331804b027a 0x9641b988211076))) (q (q (w 0x15c442188330cee 0x35c02388371062 0x20941ac81c5005e 0xcba023c16b06be) (w 0x209417a881f0692 0x168433587cf1342 0x2f641986090136 0x2bc33581fb0f9d)) (q (w 0xcaa072c6631076 0x20940ff812d0566 0x288c07280590cc6 0x12c41a80bd107e) (w 0x19dc00188410cc6 0x7f202cc8391066 0x20dc00188410542 0x20cc023883900b2)))) (q (q (q (w 0x20840e28843005e 0x20941b8837306b2 0xa1c0a88864805f 0x11940d98552808f) (w 0x257c602895080b3 0x204205ec4b70976 0x2cbc34c40e5834e 0x166c04a8026827b)) (q (w 0x35c4ab811d0cd2 0x26845b28140804f 0x19ac3e78317019a 0x35c4ab811d004e) (w 0x9c12d8944804f 0x2582013c11d0cc6 0x9e07c802704ca 0x9a04ac23d009d))) (q (q (w 0x35c3ad4027823e 0x2b3400e40f98b42 0x54607c832703f2 0x71635982c3073d) (w 0x82a0f6c5ad0281 0x2bbc0aa41fb84fa 0x806272806a82ab 0x7f2101c26501e1)) (q (w 0x1d8c3af8a4701f2 0x24cc27288548417 0x87600189408437 0x1ca2113c3131035) (w 0x199c23e84e3032a 0x634097423d8a46 0x1ad406380a30496 0x3840e488b9058a))))) (q (q (q (q (w 0x92e32e8950831b 0x6cc274832709ad 0x26240fc802710c6 0x1134133424f81c2) (w 0x13a4127881b031a 0x2624431836f0cee 0xc9c07081f904fa 0x9c29185451172)) (q (w 0x2ba40fd812e831b 0x1ad2097c8b905ae 0x22e414e812f02e6 0x634013849b0a8a) (w 0x253c0238148825f 0x220c6c9471292 0x636332818d03ee 0x93e4a3852510e9))) (q (q (w 0x25d4291819d11a1 0x2614440886312a2 0x76c12d80d712d6 0x63212cc203004e) (w 0x964013825b01ae 0x25a0c6c2030d02 0xcc107841d02ce 0xbbc12482f702ee)) (q (w 0x75414880d7030a 0xcc0ed86b48067 0x84a04bc265031a 0xba20b3c2510236) (w 0xcc0f1855901ae 0x30c06b820e8067 0xa9c5be802d0296 0x78c14881670066)))) (q (q (q (w 0xb41094033812e 0x78c1488b7d028a 0xfec0b040c3812e 0x95c16e83250166) (w 0xe641ca8a5b0ac2 0x52c0fd8359051e 0x78c08d81430222 0x7c406180d7041e)) (q (w 0x59c01980970522 0x96c2604033822e 0x2ce013849b012f 0x30e3da820b1435) (w 0x2cc12d8b7d0222 0xb408b826501e2 0x25c0a240b38522 0x9c24d81db0166))) (q (q (w 0x25ac11e8950812f 0x1f3412787b28167 0x9440df866b0012 0x50408880c3003e) (w 0x3c406b80b30236 0x4c4057826504b6 0x25c0e480330c12 0x1740ed80270cce)) (q (w 0xce14881f10066 0x2204bc25b1139 0x282c06340b38b52 0x58601988a50187) (w 0x59e019856f0185 0x3c419380ad0f85 0x30a056c03301c2 0x30e0198097812e)))))) (q (q (q (q (q (w 0x30c00480b303d9 0xa1c0b380ad009e 0x3c40fc802702c2 0x2b612d803301c2) (w 0x2b40b3804b012d 0x2202019c0270066 0x6cc0ce881b025e 0x218c4ff80f1039a)) (q (w 0x126c0a0896b03d2 0x3ec07980c5004e 0xd1204bc1910066 0x1e3402c40ad84fe) (w 0x2041438a6080b3 0x1c41698a3c8187 0x38406b888c81c3 0x3dc2d680f9009e))) (q (q (w 0x3862cc803301ce 0xb444f080591029 0x258c5bd84e5165a 0x31406b821f10ba) (w 0x12c23e803301e6 0x9c059804f0102 0x3dc0a5893f0b36 0x3842cc803301ce)) (q (w 0x1c6038804e80b3 0x38402c8609012d 0x90202cc0270096 0x17204bc94101ae) (w 0x17602c80971172 0x30c29183dd0a91 0x27843c6805d12d6 0x218c277894102f2)))) (q (q (q (w 0x3ec07980c500b2 0x16601380810066 0x164004811b1435 0xcc07380f7004e) (w 0x9c08d823e804f 0x2a2013c0030066 0xb2c17180b9087e 0xce03981df048a)) (q (w 0x291a02cc239009d 0x8b202ec845022a 0x96c08a885b03b6 0x21d40258880812f) (w 0x89c50d40a990ee 0x202c0ae80ec8167 0x30e088811b003a 0x39c00e819b148d))) (q (q (w 0x12c43b40e181ee 0x66c05440e790ea 0x12ec25f84b7045a 0x6c403987fe8153) (w 0x1ff207cc845148e 0x66c0d2801d00e6 0x2df40a2811101f2 0x41c07040f9832a)) (q (w 0x2a605480f901f6 0x204440d804b101d 0x2a608b80a881c3 0x65444081a50165) (w 0xa9402580c28167 0x3840d280e68187 0x2cc061807304b6 0x46c088814303b6))))) (q (q (q (q (w 0xdf40988253023e 0x2ce08b80a902ca 0x12c43a89130071 0x45c13280f101b6) (w 0x51425d80d7023e 0x2a407981950166 0xe405e88808073 0x45c0598145097e)) (q (w 0x2a413280f301e2 0x11f44a34039832a 0x99401a84bd15be 0xd601c81a912d6) (w 0x45c01a80031101 0x291a01ac11f023a 0x702054c7b50352 0x2dcc07840b3923a))) (q (q (w 0xa64299836506c2 0x66c0d48955012e 0xc4c01a80d7023e 0x46c08880a90166) (w 0x25e0ca8039022e 0x9b4004825b10e9 0x21e443b81b500ba 0x2cc1898035012e)) (q (w 0x46c08880a901ae 0xe40ca811f022e 0xae40c78176806b 0xc3401840398116) (w 0x25e01a837d00bb 0x6ec054c1db1081 0x2ce01a80970b96 0x11b4239810f0275)))) (q (q (q (w 0x3f404586fd075e 0x1f40a540bd8146 0x49c10b8289017a 0xde417d80a30242) (w 0xe607e803880fb 0xab401c80030be9 0xe400188b88073 0x684420403980fa)) (q (w 0x2cc01c80031102 0xe601a8097032a 0x1f604b80350151 0x1f40db80031035) (w 0x210201cc0970072 0x25c0018863035a 0x22e201ac0350072 0x16dc03040398c9e))) (q (q (w 0x56c027407d84a6 0x94c2408782812f 0x18201cc7830072 0x25a030c24d0b7e) (w 0x4c4013800300fa 0x1cbc1c8407d8296 0x25c030804e812f 0xe40a5807d0f36)) (q (w 0x19643c140398f06 0x1f601c876080c3 0x25e2d086570eb5 0x291c52582010039) (w 0x1d94354838305a6 0x274c3eb89e70602 0x25c03087630296 0xc1c526878300fa))))))) (q (q (q (q (q (q (w 0xe41fc83f307fe 0xc043b240618776 0x1e0c03087b5001a 0x18432787ee80c3) (w 0xfe41f9878307fe 0x3bc01440398072 0x1863328c1e8053 0xb0203ecbc70101)) (q (w 0x8a4040409783b2 0x2ce333828a8153 0xf2a05ec2ab0101 0x13a403540c38cce) (w 0x39e2e285e081c3 0xb62005c00b0065 0xa8c04040338006 0x3c62e389ce81df))) (q (q (w 0xf92079c5c50f59 0xc1c05240f98116 0x3ee2718182814b 0x13a083c2c7009d) (w 0x7fc027410f8592 0x4be15d804e822b 0x13a09dc2d1009d 0x16cc027414585a6)) (q (w 0x5762db804e82b7 0x13a0b0c2d5009d 0x1dc027407980f2 0x1d603a804e80ef) (w 0x13a037c06f009d 0x85c0274167840a 0x5e6104804e82ef 0x13a0c1c237009d)))) (q (q (q (w 0x8ec0274185846a 0x6361128210809f 0xe63c1803904c9 0x164a0c7c145009d) (w 0x9c3b241918e3e 0x1d920d0c3050616 0x17e02f830d0282 0x7c40f9815d0305)) (q (w 0x6960988253028a 0x8cc4fa82f10485 0x6a61da84e313c2 0xeb40a5815d0321) (w 0x6860a581a1034a 0x6840d2c0031435 0x6b60d285730343 0x96a0d8c1450739))) (q (q (w 0x2bd424b41b3835a 0x7403280d309de 0xe40f281dd0f96 0x1d8c1da830d0eca) (w 0x35c3ad805f0366 0x6b40d0879b034a 0x34c0a8839e81a7 0x1acc0a281b30ec6)) (q (w 0x17c187830d0eca 0x6843cd814b0072 0x156a069c1a5035a 0x67c00e87cb03f2) (w 0x6843cd814b032e 0x1acc069820d035a 0x6843cd83bd0296 0x6cc3b1401d834a))))) (q (q (q (q (w 0x1d6c331831681a7 0x1e6c01c805f01ae 0x1ed40d281ad0342 0xeb200ec0d3003a) (w 0x57400e8191000e 0x6843cd830f0296 0xc1c1394007834a 0x76092801c8073)) (q (w 0x1c7c027405f805a 0x1924173857f0b32 0x14e411740d38ba6 0x206c2798b2482a3) (w 0x11405a419f9282 0x1dc45940458172 0xf4408d80068343 0x2ebc194804e834b))) (q (q (w 0x8ac043c593010e 0x1cf20d9c2210b32 0x6de3e681b58e3e 0x6fe2d3810d821a) (w 0xc1c41088310a66 0x6fa0e0c669055e 0x5ba0dfc533060a 0x1a0d9c5990366)) (q (w 0x6cc08641c980e2 0x182429981bf15ae 0x6920d9c3050936 0x12ec08881bf8392) (w 0x2ac443c89d10342 0x21bc0048875021a 0xc0418281b30446 0x6ce0e0849b0c12)))) (q (q (q (w 0x37a0e0c1790305 0x1c7c0c740df8602 0x258c2cc85a30f22 0x69649081a48393) (w 0x3de07b81670521 0x162087c10f0305 0x4342cc81c902f2 0x45c3da88790a66)) (q (w 0xc4b5811b0222 0x96c4a3410d8e3e 0xd7c43c80ef0237 0xc4b582fb022e) (w 0x43447f40ef8e3e 0xc4b580ef0602 0x1dc088800681df 0x46a077c0ef00e2))) (q (q (w 0x35c4b185a30012 0xc14001896b01de 0x3be001896b01de 0x13e38f815d009d) (w 0x164a005c08d0015 0x25aa046c71f02b6 0x42c0c1410d8006 0x514525410b85f6)) (q (w 0x31c0bb828e8237 0x7d40c240c784fa 0x5740bb815882f3 0x72600688fa82b3) (w 0x6c00b8011000d 0x4440d081be8023 0x6b200bc4bb03c6 0x23ea00dc07100ee)))))) (q (q (q (q (q (w 0xa4148407182fa 0xde17680368053 0x210a0bec13b0da9 0x20aa0d0c81f0806) (w 0xed402d41ad85ca 0x20fc2d3883080b7 0x24040138838837f 0xc3c0138832839b)) (q (w 0x1d40a541db860a 0x54003406f80de 0x1062007c019001e 0xcd458d401583b2) (w 0x2a0c5b480f28033 0x210c536881e81e7 0x14a427184e51042 0x198c22f8b910a32))) (q (q (w 0x52e08f8833107e 0x841da86571071 0x210c5df874703b3 0x146455484e309c2) (w 0x274c33187d71722 0x117c08f88331076 0x79c21180af0936 0x20c20a5c14b0022)) (q (w 0xc1c0a581e7823e 0x47c0ec88428297 0x1464293849b09c6 0x1d1c3eb8aa908be) (w 0x1f543e082bd177e 0x198c5c880af0cd6 0x20ca0ecc14b080a 0x7660ec81e9823e)))) (q (q (q (w 0x14a443f8119107d 0x4ec180890683db 0x1e404881d30172 0x7b42a8844d02aa) (w 0x20fc4e987d713ce 0x766183814b03b2 0x7b6294811910e5 0x74c05c813b0821)) (q (w 0x11340aa80790122 0x1f5c4f381ed0aa2 0xc1c33188310cd6 0x207a048c14b03b2) (w 0x14640e9c4e5023e 0x7660f4866308be 0x24c0518aab15d1 0x4ec05c80b70127))) (q (q (w 0xc0403c81c7120e 0x261c226815510fe 0x1394201851900d6 0x7644a7883f10c2) (w 0x198c33587d713ce 0xc1c00780910296 0x106404980b880d7 0x71c18088f90276)) (q (w 0x11340aa887300f2 0x305428c89430a52 0x86c33188310806 0x1ac499830710aa) (w 0x15140a583f10122 0x464437406b801e 0x1aa408d40918a52 0x24c0958b3e8127))))) (q (q (q (q (w 0x146427183010122 0x48c05040918cc6 0x21bc404807902c2 0x44c04583468143) (w 0x44a051c1190ffe 0xc0405080a300ee 0x14a40488461089a 0x2460358529070e)) (q (w 0xd7c1da87230af9 0x280412f85d11072 0x210c3548357124e 0xc0408f882b0ff6) (w 0x118422784d501f6 0x2445cb85510a9a 0x2674057806b0c12 0x279c3e689b10f9e))) (q (q (w 0x7a4331866b0fae 0x24c2084091860e 0x21ca049c4e31286 0x1532050c5290256) (w 0x279c41880a10126 0xc1c331866b0fae 0x24603580911266 0x213c40f852b1089)) (q (w 0x154c180804709ca 0x274c3eb89e70a52 0x5840274093801e 0x19dc0d480f28143) (w 0x149c4e987cf1342 0x1aa439340a38a3e 0x210c410882b0ff6 0x151c18080a3023e)))) (q (q (q (w 0x2bc304809308c2 0x274c3eb89e7071a 0x3c03580910a52 0x324462839e8127) (w 0x28e0ef86a9016e 0x213c432807902c2 0x113c07d881f0ffa 0x1534180844d08c2)) (q (w 0x24c5cb855115fa 0x1f343eb89b113ce 0x1824057866313a6 0xc1c007809100d6) (w 0x1814007852a8127 0x293c4a9852910ea 0x198c33587cf1342 0x28c47d40b790ae))) (q (q (w 0x203c03c81610602 0x2dc2a8844d08c2 0x293c4a987d713ce 0x198c33587cf1342) (w 0x24c314800f10ae 0x23e2048c09100d6 0x182404883010282 0x69c1c3406b80d6)) (q (w 0x20ac017817d0ff6 0x138c42183570123 0x1f0c42140939056 0x24c048832706ae) (w 0x1ac180811f1056 0x24618381e9060e 0x14a4095811f1041 0x20ac563883e8127))))))))) (q (q (q (q (q (q (q (q (w 0x152422f811f0342 0x279c0ca830103a6 0x244331866b0fae 0x79c007809300d6) (w 0x6bc09588448127 0x24403580930346 0x215c0d781e88127 0x1ae03580910126)) (q (w 0x1c7c027805f0305 0x2460df812d028a 0x242049c11f1055 0xc042cc8093023e) (w 0xe52035c30700d6 0x14445d409183aa 0x2612028c52903a2 0xc3df40938006))) (q (q (w 0x138c48540a3823e 0x29a205bc8fb11fe 0x20ca032c3b500ca 0x14a454440c9944e) (w 0xf1c38f817881e7 0x206c3c680550276 0xed4032855114d2 0x25d44c2824108be)) (q (w 0x22040d180d91282 0x210432b80f30256 0x1964b5865912a2 0xabc05180031212) (w 0x51405f40d98006 0xabc007809906ae 0x218c26a80d9119e 0x25ac32c895109ca)))) (q (q (q (w 0x26605180031212 0x101c1e485f70065 0x2504279824114d6 0x119432e89750ba6) (w 0x220440d85290346 0x28c484812b012e 0x13a443184e312a2 0x1ad44c4800f130a)) (q (w 0xc4b588410132 0x13c01681828133 0x2d240a2815d0e3e 0x26415780a31212) (w 0x282c51b40998006 0x12bc5a480ff01c6 0x70205fc00f03ba 0x16441ea80070742))) (q (q (w 0x1c7c0c88193024a 0x2e4226802081b3 0x92a010c08b00ea 0x344c4886309de) (w 0x2e604c80a31212 0x134c01580890fdd 0xdb4083815f030a 0x1c7c20082fb06b2)) (q (w 0x13545a481250076 0x13bc4a8812b095e 0x2424006898910c6 0x38e00780990146) (w 0xd6401581070309 0x1c0fa82fb0112 0x18fc09282f3025a 0x38c28d81510e3e))))) (q (q (q (q (w 0x1fac3ef86d11362 0x12bc05c8975013a 0x13bc068833d12a2 0x26244c2867710c6) (w 0x2640518909001a 0x362044c00f1082 0x845a440b982b6 0x25c440d87470276)) (q (w 0x16c3a881330ee6 0x25f424d8241076a 0x2fc4a881dd1256 0x26244ba85d309aa) (w 0x26140518909001a 0x210404480b91282 0xbd2010c2af0132 0x242404c80e3001e))) (q (q (w 0xa3a02dc0210146 0x18dc2f6800f0e3e 0x24240a286b302ba 0x16c0a884710146) (w 0x8615780990042 0x3c2c5810706b1 0x86001802080b7 0x82044ca051311)) (q (w 0x3c1474021823e 0x25d42e989a68133 0x261405c86770a52 0x4ac44081a30042) (w 0x25ac42080651312 0x60c096805e80cb 0x5140ae871f009e 0x42032c06500bf)))) (q (q (q (w 0x1ae2008c51109fe 0x196157884100ca 0x18542fd85f90109 0x494037408588c6) (w 0xbcc026817880df 0x1bc06980b10712 0x21440d81e50276 0x2d6c4a0892b12fa)) (q (w 0x20c3f387c10fca 0x4ac440819702e2 0x1bd442080d10da2 0x26142e9868d0fd6) (w 0x1940068989067a 0x2e44ba82410042 0x25d2026c8631282 0x141c05f406f8172))) (q (q (w 0x1ba026c04d00ca 0x344c480210252 0x25444a0898500ca 0x861578909009a) (w 0xdba026c00f04ad 0x3c507406f801e 0x21600782ac8107 0x162a051c00f146d)) (q (w 0x3c49840b1801e 0x34600782cc817f 0xd62069c00f0c3d 0x3c1bb40d9801e) (w 0x3ce007834281c7 0x31a04bc00f012d 0x3c08540c7801e 0x57438f81ca801f)))))) (q (q (q (q (q (w 0x242401081451692 0xa6c170402180ca 0x9d413b8045016a 0x2fc1ce837301b2) (w 0x116359847503ca 0x210417f82af0041 0x1bc1cc4021823e 0x19604181c3020e)) (q (w 0x125a010c0030041 0x1e2c5ec406f950a 0x218c04b81b51036 0x1b844c486b509d2) (w 0x257c4c285450a46 0x5ba05fc8410042 0x21e0ad871f010e 0xf240cf40fb8042))) (q (q (w 0xd7c2fb817d0066 0x2a643fb8c0f13d2 0x218c5af83b90332 0x274193833d05d6) (w 0x6d43ef874f0f3a 0x25f436388810a66 0x2104010895f0cce 0x25d44a082410cee)) (q (w 0x1c7c0068989130a 0x2fc4b580fb0067 0x1b844af409d9212 0x139c1a940bf8042) (w 0x3ee33b852309b2 0x210417f82af0139 0x2fe05f8988813b 0x25ac010805312e9)))) (q (q (q (w 0x15c4031803280a7 0x1a0c4b5890900a6 0x19dc34587e913ce 0x25044c2809d017e) (w 0x21a019c02112be 0x3fe4ba8053855e 0x1f0410c410b8042 0x1f7c3f389b104d6)) (q (w 0x42c2ce85d30ed2 0x257c333897d1256 0x250433b8985013a 0xcc19d832d0042) (w 0x84029410b817e 0x1dcc3ee82b680a7 0x9041d9816d09ba 0x2d6c3e0805312ea))) (q (q (w 0x1f943f389b114ce 0x176422c86870fbe 0x257c333897d0216 0x250433b8985013a) (w 0xcec19688410042 0x120a019c0bf0066 0x844af87df133e 0x14c5b280fe80a7)) (q (w 0x2fc4c2809d0cce 0xbfc010895f0066 0x2d6c0cc40339082 0x14e3ef87e5133e) (w 0x27638f815b0b21 0x49c0c1802d000d 0x51438f815d009e 0x24240198121055e))))) (q (q (q (q (w 0x3fe50580a2817f 0x1edc1b58a6504c5 0x4e438e875d01aa 0x1f7c372878b007a) (w 0x19dc19883630526 0x1c7c027866700aa 0x25f4495814502ba 0x68c48480330c12)) (q (w 0x2fc44085251082 0x257c37089891282 0x1ea02ac2af0042 0x1140c1802d0092) (w 0x5140ae871f009e 0x242402a896b0066 0xb642082ff055e 0x222019c1b50f15))) (q (q (w 0x1564af80498102 0x14c5a540898042 0x25f400f865d12ea 0x268c30c401f8cce) (w 0x28a029c4e9149e 0x1960418065025e 0x16c44a8801f105d 0x257c01685230cee)) (q (w 0x26144a0845f0042 0x1a3c345401f8112 0x1e343c589a1133e 0x1ad403240838c32) (w 0x10bc38980f080cb 0x279c24f84830166 0x1fa44cf89b10356 0x24ac2748a4f0fbe)))) (q (q (q (w 0x257c29186671282 0x45c01640a38042 0x13e0a2804e817f 0x26c40d580b301e1) (w 0x29e41b1878b09ce 0x11840d38bfb0176 0x13a06ac6770a4a 0x220406a881b00f2)) (q (w 0x257c4958941017e 0x7c304802d0042 0x10a00fc0891212 0x142021ca131376) (w 0x16242fd878b1362 0x220414f881b1662 0x75408b80b1012e 0x2ec021886309ce))) (q (q (w 0x148c33b80530106 0x25f449586670d6a 0x844af8681005a 0x25042d5845f0a8a) (w 0x7c0448909130a 0x138c333831c803f 0x3e407f817e8087 0x3d416b882f0116)) (q (w 0x218c4a8881b03aa 0x24ac051804301aa 0x22044a08609005a 0x10e010895f017e) (w 0x35440d8073105d 0x257c4a0802d1256 0x182405f88810042 0x2424044801f0086))))))) (q (q (q (q (q (q (w 0x10e0108172803f 0x52027c68501f5 0x1340b1829707f6 0x4ec0be808f0646) (w 0x16c1cc401580f2 0x5a443181730d6a 0x1e2c3418551032a 0xc9c4c2845f036a)) (q (w 0x257c29185451282 0x206c005882e809b 0x22043fb89e717f6 0xd7c1b980d9181e) (w 0x12419e88630122 0x2424016804d028a 0x148c4a0801f064e 0x2a32005c02112be))) (q (q (w 0x69c1af86cf009e 0x206c440839900ce 0x218c04b870503aa 0xcf4196833b0d6a) (w 0x16ac04486810cee 0xb44be892b130a 0x250400f83271212 0x257c29186670a8a)) (q (w 0xe52026c00b0042 0x13e16b808f01b2 0x148c1b182610279 0x2204027881b034e) (w 0x5ec0bf8147022e 0x1364273895101ea 0x25f449584d509c6 0x1460ea86771282)))) (q (q (q (w 0x148c1b1806d0279 0x13c40d81a713ae 0x3d40bd817f028e 0x45c440802512a2) (w 0x19dc30485231282 0xcf4431805103aa 0x134024832d0676 0x242400f83270cce)) (q (w 0x14e010895f005a 0x69c4eb806d14dd 0x63202dc6770a46 0x174413d86310b5e) (w 0x303c3f889a10d0e 0xd7c06c80730892 0x11bc1ca83ab016a 0x16c40d82d7009e))) (q (q (w 0x944a880110846 0x14402981171102 0xcb419d886303aa 0x18240248677067a) (w 0x199c291800b009a 0x7c1938909005a 0x2e010895f1282 0x6d43c58925029d)) (q (w 0x25044af845f0a46 0x2c016898505fa 0x28440d40118042 0x1e2c41781bd00ee) (w 0x148c005802d036a 0x44010895f1282 0x2622005c00b05fa 0xad402180118d3e))))) (q (q (q (q (w 0x257c0d281e11036 0xccc01084bb130a 0x45c44088630336 0xb44a880171212) (w 0x4200fc00b12d6 0x6c074828d0cb2 0x218c199819b003e 0x12ec4c2802112be)) (q (w 0x45c44080171212 0xb4005896b12a2 0x6e088801a8023 0x12ec00881d7034a) (w 0xb4005896b12a2 0xb4012814e8023 0x23200fc0111282 0x32c22389750792))) (q (q (w 0x11f433380bf1102 0x844af8081066a 0x2614008801f1212 0x6c401281748023) (w 0x78c00b86b312a2 0x44005896b005a 0xaa437b809e8023 0x1fb434f87f909e2)) (q (w 0x26241b280ab0a66 0x206c43183330086 0x6940ca81e103ae 0x844af897d1256) (w 0x12ec4a080111212 0x2c4b581171102 0x7e016801b005a 0x11f400887d31211)))) (q (q (q (w 0x250400f89510102 0x25ac031802112be 0x412005c0030016 0x21a008c0230392) (w 0xc1c005401f8172 0x9601782fa8043 0xc04010871f1056 0x8600583050016)) (q (w 0xbea016c65910c9 0x1c7c36340438e3e 0x136180800a8093 0x1272012c71f0049) (w 0x2344a4404f8a52 0x255403f88fc80a3 0x16e04d88f880a7 0x255a033c0dd11f9))) (q (q (w 0x2a036c9350b42 0x82039c02101be 0x297a039c073023e 0x1e601082a500ee) (w 0x28bc01d801915b9 0x1dc0d2805900ae 0x1c7c00b87db1216 0x3bc25d800b0cb2)) (q (w 0x241a00cc15d0042 0x840778019002e 0x1c7c00d818e802f 0x253c1d2801982ba) (w 0x126c334804d002e 0x1cc01080ef0096 0x45c0d940178016 0x1cc00b80210016)))))) (q (q (q (q (q (w 0x8200dc65d002f 0x14404e84431536 0x126c00b801b0ae2 0x1cc01080ef0096) (w 0x197402b40178016 0x1f34335804d0016 0x148c0058663036a 0x64010401b802e)) (q (w 0x223433540198036 0x640da801f0f9a 0x5c291800b0cc6 0x5740a1818e8033) (w 0x39200dc71f0042 0x257435a8b91012e 0x21640ea80790036 0x45c43b8ab117e6))) (q (q (w 0x5c2a28669126a 0x64362800b0cc6 0x47c3408021009a 0x1dc152401b8042) (w 0x64362815d031e 0x7e38f8021009a 0x20440bf801502f5 0x69c07a851306ae)) (q (w 0x30745c8802d032a 0x21dc558801f12ba 0x151449a8961022e 0x1b140058663002e) (w 0x6c010804d0032 0x54a00ac021023e 0xdc34540198602 0x6d43ef876b0037)))) (q (q (q (w 0x148c18088fb016e 0x19dc00580170a8a 0x2c09f8015039e 0x6600580150032) (w 0x5740c7807701d9 0x1c7c08b81b3129e 0x8400c80150016 0x27844d0801a803f)) (q (w 0x1de448b401b89c6 0x540e786770036 0x2c00f80170a46 0x1e200dc01f0046) (w 0x1b200fc02103aa 0x67460a81cf0cae 0x130400f885917e6 0x251408b88771562))) (q (q (w 0x8433180190036 0x5400b85450cd2 0x5c00a806b0016 0x2e00583050016) (w 0x2c06b401584b6 0x30c26c80f0802f 0x42401e854d0026 0x26c43e789a10a46)) (q (w 0x19dc3eb89e70f9a 0x20d401388fc8027 0x7e401440198016 0x6e005828709d2) (w 0xa4200fc00b048d 0x2c1a040218016 0xa600583108047 0x1baa016c00b04c9))))) (q (q (q (q (w 0x2c04240378016 0x13600582b88077 0xc5a028c00b059d 0x2c4a640578016) (w 0x1b6005814880d7 0x1b8a039c00b01e5 0x2c13840798016 0x106005804080ff)) (q (w 0x9e2041c00b065d 0x2c0fb40858016 0x22600580ea810f 0x2045c00b0371) (w 0x2c07e40018016 0x9e0058026811b 0xd2047c00b02cd 0x2c08a40358016))) (q (q (w 0x27600580f68123 0x73204fc00b018d 0x234003400b8016 0xdf401888408143) (w 0x28e1b28a888063 0x2c6326887110c5 0x254205ac11f00b9 0x257a05cc0b5002a)) (q (w 0x2e605c80bb81b6 0x23ea05fc015128d 0x2e605c80c3802a 0x21205dc0bb11f9) (w 0x198c01688f900ae 0x1fa063c0171202 0x230c4288a6f050a 0x242c0d18529177a)))) (q (q (q (w 0x4ac016886f016e 0x1fe47f848702ca 0x10e2ee835f0085 0x213c02185291651) (w 0x23fc063830f00fe 0x10e05c8663016a 0x18f44f08ab51281 0x26d42718a6f0f1a)) (q (w 0x22044c483650a52 0x25d401a812b005a 0x10c484896b002e 0x612021c0bb0172) (w 0x8203fc1070122 0x20ca05ac007011e 0x2e601380b7802a 0x7205ac08b0169))) (q (q (w 0x50200ec12d011e 0x10431c80bb8b42 0x4b400e801b00d2 0x5c4a589490a52) (w 0x2e402880150202 0x2da00dc0bf0086 0x6c0218027061e 0x9601380248037)) (q (w 0x50401086090115 0x10607f812d003a 0x1a443d8b651105 0x1f3c3eb89a113ce) (w 0x21c335408b802e 0x11c0a086090116 0x9424386630082 0x2240504041802e)))))))) (q (q (q (q (q (q (w 0x4b400e80210113 0x15c44140a181fe 0x39a05bc01710f6 0x2e441b483b1067e) (w 0x2d7433b86870d16 0x27844d085dd1316 0x143c6885d12ee 0x2dc0d1852900d2)) (q (w 0x198c02080a1008e 0xb400b8025090e 0x16021801b0256 0x216c04180ad0281) (w 0xb4010896d0112 0x2594096809f003a 0x10c00289631232 0x1600b801b0cc6))) (q (q (w 0x7f4012c02d0109 0x2c2d1812b1042 0x5c013837d061e 0x9c00d8005102e) (w 0xc9c0c040058086 0x2943e188111562 0x5040a285a108ba 0x25644ab866312ba)) (q (w 0x13a41be8019061e 0x245433180ad002e 0x6e00b895912ae 0x18241a280650115) (w 0x15c00d814110b2 0x255c33181cf019a 0x6400a8945061e 0x14021895506fa)))) (q (q (q (w 0x2612002c02d002e 0x254442885d300be 0x2a2400a81a30a52 0x26244ba80271082) (w 0xefa00cc01712d6 0x1e4011804f0bfa 0xd9c18d81868037 0x8c2011c5290346)) (q (w 0xa0c2bb857b026a 0x13c5478aa30502 0x8c03c801b06d2 0x2b0c37b89e11362) (w 0x177c3cb878d0f16 0x138c4288bc7177a 0xdf40b2801512a2 0x14a44d4897d1256))) (q (q (w 0x25d401388410346 0x250200dc0170cee 0x544a880239432 0x13a4070878d13c2) (w 0x64544801b10c6 0x257c4b589751312 0x10c01380051082 0x16001802d002e)) (q (w 0x4e3338013183d 0x6d401a878b00f9 0x6600b85231292 0x6d43c5807d1265) (w 0x6429180350026 0x23e2009c0af002a 0x24040da87cd00c2 0x4e00b85230026))))) (q (q (q (q (w 0x20bc047807700b1 0x2614420871f02ba 0x4e00280250026 0x241424d86590071) (w 0x4c24d80550102 0x244087401b800a 0x21bc38f82fb01c6 0x23ec03880bd0b32)) (q (w 0x126c1868907002a 0x9600280130cce 0x544a88033178d 0x6c01289090376) (w 0xc00285230026 0x6e04080508027 0x55c0a74025800a 0xc2c4a8884109c6))) (q (q (w 0xb633b80050cce 0x240448485a300e1 0xc240164033802e 0x126c01280150066) (w 0x4e0018013000a 0x2c41980bb0011 0x5c013837d1082 0xb60d780a8804b)) (q (w 0x2f417d83731205 0x5c4a4871f0012 0xcc0db8c1e8067 0x50418785230cce) (w 0x218c326802c8067 0x2bec5b780d0805b 0xdcc01680ff0386 0x26144a880bd1102)))) (q (q (q (w 0x199c00a80250066 0x4c01380050a46 0x62c4bb40138006 0xc2c0da4025802e) (w 0x23ec4a883450f9a 0x126c0408025002a 0x4c00285230cce 0x95432389f0804b)) (q (w 0x256c01e88bb014e 0xa142e38b4b07fa 0x26844cf89b113ce 0x1f5c3ca8b7303d6) (w 0xd142cd87cf0f9a 0x1a0429186670a3a 0xb600b85d30cee 0x6600b80191201))) (q (q (w 0x148c33381b70689 0x254401a88508067 0x174c01980399212 0x214200cc5230032) (w 0xd400488c30c16 0x199c4ba89011292 0x62019c0170a46 0xe42cd80710616)) (q (w 0x9400a80330ba6 0x4c00285230936 0x76c0da40198006 0x148c33383450f9a) (w 0x30400b80811292 0x6400980050102 0x1b40b54025802a 0x20cc0648189018a)))))) (q (q (q (q (w 0x9c1be86670016 0x22005c0170d02 0x5c4ba8949010e 0x214404b86168067) (w 0xb45f1895110c6 0x148c35a80330ba6 0x2c33b86810c12 0x4c00c8015004a)) (q (w 0x23fa005c003000a 0x242d0814100ba 0x544a380ef12c6 0x43400b800b000a) (w 0x166c00440138016 0x544a38013021a 0x5c002800b12c6 0x262cb8974800b))) (q (q (w 0x5c4ab811f1071 0xc3402f89008017 0x255c4b9800500c6 0x255c00480170016) (w 0x2600b8973000a 0x2e02580151291 0x2600b8009000a 0x5c004800312e9)) (q (w 0x9c00189088013 0x3fc0e280d28027 0x660a286b303ba 0xea012c08910c1) (w 0x23c046802102b2 0x6408f805d1692 0x82016c00500c6 0x494003808f001e)))) (q (w 0x4b4044815d160a 0x140318019005a 0xb609b8840800f 0x2102019c37d023e) (w 0x138026 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15385147569556373020745),(1,249),(2,224),(3,136355616841885),(4,917604),(5,1026944418219589719),(6,16980385985),(7,1044939028540194856),(8,9335016388171966111808),(9,136347495432216),(10,213),(11,229),(12,1085491218207711272),(13,1015895),(14,14429757480),(15,11611119749),(16,12617810068),(17,841874184542548185776132431897),(18,1080945833178693660),(19,1581209),(20,171531867521064),(22,1117025211625177112),(23,106115691118616),(24,136349642924056),(25,1117025213167968280),(26,532513),(27,1015928),(29,12685000861),(31,116558500888606),(34,1085491218207867025),(36,12953313320),(37,123703179010133),(38,12617588869),(40,1015892),(41,9150548892459289198656),(45,1013376444128624704),(46,105563317805121),(47,132505581133864),(48,1693419987123494985),(49,1843241),(51,8301998720045908934720),(53,12885917760),(55,257519336601517054287587475464),(57,132506252222624),(58,79723788017704),(63,869289846979493928),(64,8322211925),(65,37783396506503286492831773),(68,10537312390),(71,11074052136),(73,16107110512),(74,1044931881580167208),(76,12953419942),(77,1013416027151532104),(78,103364361756712),(79,12953559080),(81,1117010913141465151),(85,1720443782971269151),(88,614065413200886801225306751041),(89,1720443783441211439),(90,8855283918431992201256),(96,14228062292),(97,12885590080),(101,37783101282029215551029279),(103,4132570611106133164076),(109,117655865049153),(113,12819202207),(118,116558501281876),(129,14362001473),(142,14362280022),(155,1085473073514094616),(162,132504104607784),(187,11745419304),(194,792724804889280552),(214,131954281480256),(218,227055460081704),(231,138552828133500),(243,14428995608),(247,132506252222623),(259,16107888772),(266,15053020597939398524959),(270,983112),(278,9150598488138068492316),(298,15385147564608570802221),(302,1724943534777884757),(311,37783101282031965672456265),(466,9150598488138068787264),(496,1720442133703827487),(591,188022797295686),(614,124826092304153396034289690),(633,1116971880478351369),(704,1720563081526566943),(715,136905372737751),(762,136350113235064),(806,9150287705672744869909),(892,136353871233048),(910,14942340130748496445506),(911,1368104),(918,3350841),(930,3547457),(933,1720443782971244575),(1161,1026937271394050132),(1165,8855464092651978825812),(1182,1720439935150284831),(1231,3383639),(1240,3383679),(1269,3449173),(1272,188022327492639),(1391,562997787680579615),(1420,96718234826099057001496593),(1434,954849988797194324),(1444,136353871331448),(1445,1711436585461653564),(1525,4353845980395632582676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695758 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1acc0a2809f072d 0x4c08f8137005e 0x4e00280630066 0x30c035808300b5) (w 0x243318005109e 0x14031805f061a 0x1f944f58022805f 0x254419c84ef0d16)) (q (w 0x19dc4318909002a 0x11fc2664023806e 0x1dac10a871d029a 0x1bc24b845b08a6) (w 0x13cc1da864d09de 0x304395872d1036 0x5401481e5043a 0x19dc011837d00e6))) (q (q (w 0x24ac4408863006e 0x4c098802f12fa 0x140318009000e 0x36c02940078256) (w 0x1514003801392be 0x79a003c003000a 0xc3402d40298b42 0x1400485a10052)) (q (w 0x1c7c0074029800e 0x2d24044808f0042 0x16640028063025a 0x254026807a801f) (w 0x51400e809f008a 0x14031812d0046 0x1be400781310b32 0x165c00380090052)))) (q (q (q (w 0xc0094007800a 0x1e0028545000e 0x3e003811f12b9 0x27c04180250041) (w 0x740968987129e 0x241c49f800d002a 0x198c007883f061a 0x257400280630012)) (q (w 0x1e0038093000e 0x2204299825d0155 0x210401389090cce 0x33a006c0070102) (w 0x160424f893d0166 0x3e00386670a66 0x27c4007864704a9 0x8404785f4801f))) (q (q (w 0xbea009c1270112 0x4e009803b02ee 0x7e071801f0be9 0x3c00440138026) (w 0x6c003400f800e 0x26c41f0803e8047 0x12c489866b0f9a 0x19dc00280070cce)) (q (w 0x45c0064025802e 0xb4011802512a2 0x2202006c01506fa 0x11f40588adf0026) (w 0x4c418689510102 0x18c0038015001a 0x3a006c003000a 0x26c44cf87cf0b42))))) (q (q (q (q (w 0x2400380610f9a 0x14025809b10ea 0x13bc5f54009800e 0x244a888810c9a) (w 0x9c00c81ef045a 0x5400883a5039e 0x1c333849b0a8a 0xc006800500c6)) (q (w 0x12c00a894e8013 0x240038005130a 0x47c01840078006 0xda004c0030206) (w 0x218a006c009061a 0x3e1938339016a 0xa7c40d80750309 0x1fac3a283851632))) (q (q (w 0x2d24047800f1696 0xd4096871f024a 0x1c30480a312ea 0x5c186800500c6) (w 0xc34006811d0006 0xac10340098012 0x8438f809900fe 0x6b2006c01d013e)) (q (w 0x240038609023e 0x140318609001a 0x54033400d800e 0x4740028009001a) (w 0x12c0284009801a 0x2cd2006c009000a 0x22007c1b50092 0x2e00b80050016)))) (q (q (q (w 0x21d404e83270195 0x2c00a811701da 0x12c003837d00ba 0x14031800d0012) (w 0x19ac00787cc8017 0x2c00a83a51236 0x14334804b00c6 0x199c24d80070c12)) (q (w 0x22005c0170012 0x7c440400d8036 0x1c7c17d835f0e96 0x427787f1045a) (w 0x254423e894104de 0x2424d8005002a 0x1c006800b12ea 0xc0028063002e))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h63 h64 h75 h91 h100 h115 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695758 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3898,(R u1 Z3 1),(R u1 Z3 1)⟩,Z921,(R u101 Z1901 101),(R u115 Z2838 115)⟩,⟨⟨(R Z193 u100 100),Z3978,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1133 21),(R u57 Z2074 57),Z3158⟩,⟨⟨Z504,Z4071,Z504,Z504⟩,(R u28 Z1407 28),Z2365,Z3509⟩,⟨⟨Z724,Z4158,Z724,Z724⟩,(R u28 Z1611 28),(R Z2565 u58 58),Z3724⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3919,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u115 (R u91 Z980 91) 115),Z1957,Z2888⟩,⟨⟨Z331,Z3998,Z331,Z331⟩,Z1189,(R (R Z2193 u11 11) u44 44),Z3301⟩,⟨⟨(R u91 (R u75 Z550 75) 91),Z4092,(R u91 (R u75 Z550 75) 91),(R u91 (R u75 Z550 75) 91)⟩,(R u85 Z1481 85),Z2387,Z3566⟩,⟨Z783,Z1659,Z2661,Z3778⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3937,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1050 21),(R u101 Z1995 101),(R u57 Z2923 57)⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4019,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1216,(R Z2270 u100 100),Z3319⟩,⟨⟨(R u75 Z598 75),(R Z4111 u100 100),(R u75 Z598 75),(R u75 Z598 75)⟩,Z1521,(R Z2432 u127 127),Z3617⟩,⟨Z805,Z1756,(R Z2699 u100 100),Z3829⟩⟩,⟨⟨⟨Z157,Z3957,Z157,Z157⟩,(R u21 Z1081 21),Z2029,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z480,(R Z4038 u100 100),Z480,Z480⟩,(R u57 Z1245 57),Z2340,Z3417⟩,⟨⟨(R Z666 u69 69),Z4131,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u63 Z1557 63),Z2478,Z3668⟩,⟨Z821,Z1831,Z2776,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3903,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,(R u37 Z1907 37),Z2859⟩,⟨⟨(R Z272 u5 5),Z3983,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1156 85),Z2122,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z508,Z4076,Z508,Z508⟩,(R u28 Z1411 28),Z2369,Z3515⟩,⟨⟨Z748,Z4165,Z748,Z748⟩,Z1635,(R u115 Z2627 115),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3923,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u28 Z1000 28),(R u37 Z1961 37),Z2897⟩,⟨⟨(R Z352 u69 69),Z4002,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1196,(R u75 Z2205 75),Z3305⟩,⟨⟨(R u75 Z556 75),Z4096,(R u75 Z556 75),(R u75 Z556 75)⟩,Z1501,(R u63 Z2392 63),Z3582⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),Z2665,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨Z463,Z4023,Z463,Z463⟩,Z1221,Z2276,Z3328⟩,⟨⟨Z619,Z4116,Z619,Z619⟩,Z1532,(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨Z809,Z1765,(R u37 (R u21 Z2719 21) 37),Z3840⟩⟩,⟨⟨⟨Z161,Z3962,Z161,Z161⟩,(R u85 Z1104 85),Z2035,Z3052⟩,⟨⟨Z489,Z4042,Z489,Z489⟩,Z1294,Z2345,Z3436⟩,⟨⟨Z687,Z4137,Z687,Z687⟩,(R u63 Z1573 63),Z2485,Z3694⟩,⟨Z830,(R Z1843 u44 44),Z2792,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3908,(R u65 Z23 65),(R u65 Z23 65)⟩,Z933,(R u37 Z1913 37),Z2871⟩,⟨⟨Z288,Z3989,Z288,Z288⟩,(R u85 Z1166 85),(R (R Z2140 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4081,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,(R u28 (R Z1416 u27 27) 28),Z2373,Z3522⟩,⟨(R u75 Z762 75),Z1646,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3928 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1012,(R u37 Z1971 37),Z2908⟩,⟨⟨Z400,Z4008,Z400,Z400⟩,Z1200,Z2252,Z3309⟩,⟨⟨Z565,Z4100,Z565,Z565⟩,Z1511,(R u63 Z2399 63),Z3598⟩,⟨Z791,Z1723,(R u115 Z2675 115),Z3820⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3947,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u85 Z1068 85),Z2017,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z471,Z4028,Z471,Z471⟩,Z1225,(R u101 Z2311 101),Z3339⟩,⟨⟨(R Z643 u5 5),Z4121,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1539,(R (R Z2460 u44 44) u64 64),Z3653⟩,⟨Z813,(R Z1788 u51 51),Z2753,Z3860⟩⟩,⟨⟨⟨Z175,Z3968,Z175,Z175⟩,(R u85 Z1108 85),Z2051,(R u122 Z3092 122)⟩,⟨⟨Z496,Z4047,Z496,Z496⟩,Z1305,Z2349,Z3449⟩,⟨⟨Z697,Z4143,Z697,Z697⟩,(R u91 Z1584 91),Z2541,Z3712⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),Z2800,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3914,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u115 Z969 115),(R u101 Z1935 101),Z2882⟩,⟨⟨(R Z297 u69 69),(R Z3994 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1170 85),(R Z2165 u105 105),(R (R u63 Z3234 63) u64 64)⟩,⟨⟨(R u75 Z545 75),Z4085,(R u75 Z545 75),(R u75 Z545 75)⟩,(R u21 Z1452 21),Z2381,Z3551⟩,⟨Z779,(R Z1655 u92 92),Z2647,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3932,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1039 u92 92),(R u101 Z1985 101),(R u57 Z2919 57)⟩,⟨⟨Z405,Z4012,Z405,Z405⟩,Z1205,Z2259,(R Z3314 u127 127)⟩,⟨⟨(R (R Z587 u11 11) u44 44),(R Z4106 u100 100),(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,Z1516,Z2413,Z3611⟩,⟨Z795,Z1728,(R u115 Z2682 115),Z3825⟩⟩,⟨⟨⟨Z148,Z3951,Z148,Z148⟩,Z1076,Z2023,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z475,Z4032,Z475,Z475⟩,Z1229,Z2332,Z3392⟩,⟨⟨Z650,Z4127,Z650,Z650⟩,Z1543,Z2473,Z3661⟩,⟨Z817,(R Z1813 u100 100),Z2767,Z3864⟩⟩,⟨⟨⟨Z184,Z3972,Z184,Z184⟩,(R u85 Z1112 85),(R Z2059 u100 100),(R u57 Z3111 57)⟩,⟨⟨Z500,(R Z4067 u100 100),Z500,Z500⟩,(R u91 (R u75 Z1384 75) 91),Z2358,Z3463⟩,⟨⟨Z719,Z4154,Z719,Z719⟩,(R u91 Z1596 91),Z2554,Z3718⟩,⟨Z898,(R u101 Z1894 101),(R u63 Z2814 63),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3899,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,(R u101 (R Z1904 u69 69) 101),(R u115 Z2839 115)⟩,⟨⟨Z247,Z3979,Z247,Z247⟩,(R u21 Z1142 21),(R u57 Z2076 57),Z3167⟩,⟨⟨Z505,Z4073,Z505,Z505⟩,(R u28 Z1408 28),Z2366,Z3510⟩,⟨⟨Z732,Z4159,Z732,Z732⟩,(R u28 Z1612 28),(R Z2566 u58 58),Z3733⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3920,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u115 (R u91 Z982 91) 115),Z1958,Z2889⟩,⟨⟨Z334,Z3999,Z334,Z334⟩,Z1191,(R (R Z2194 u11 11) u44 44),Z3302⟩,⟨⟨(R u75 Z551 75),Z4093,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u85 Z1487 85),(R u63 Z2388 63),Z3568⟩,⟨Z784,(R u37 (R u1 Z1666 1) 37),Z2662,Z3780⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3938,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R u57 Z2924 57)⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4020,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1217,(R Z2271 u100 100),Z3321⟩,⟨⟨(R u75 Z600 75),(R Z4112 u100 100),(R u75 Z600 75),(R u75 Z600 75)⟩,Z1527,(R Z2434 u127 127),Z3618⟩,⟨Z806,(R Z1759 u100 100),Z2700,Z3830⟩⟩,⟨⟨⟨Z158,Z3958,Z158,Z158⟩,(R u21 Z1083 21),Z2030,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z481,Z4039,Z481,Z481⟩,(R Z1256 u27 27),Z2341,Z3420⟩,⟨⟨(R Z670 u69 69),Z4133,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u63 Z1562 63),Z2482,Z3670⟩,⟨Z822,(R Z1839 u44 44),Z2777,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3905,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R u37 Z1908 37),Z2860⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,(R u85 Z1157 85),Z2124,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z509,Z4077,Z509,Z509⟩,(R u28 Z1412 28),Z2370,Z3517⟩,⟨(R Z749 u11 11),Z1636,(R u115 Z2630 115),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3925,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u28 Z1003 28),(R u37 Z1962 37),Z2901⟩,⟨⟨Z376,Z4005,Z376,Z376⟩,Z1197,(R u75 Z2214 75),Z3306⟩,⟨⟨(R u91 (R u75 Z557 75) 91),Z4097,(R u91 (R u75 Z557 75) 91),(R u91 (R u75 Z557 75) 91)⟩,Z1504,(R u63 Z2394 63),Z3586⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),Z2666,Z3814⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3943,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),Z2009,(R u57 Z2928 57)⟩,⟨⟨Z466,Z4024,Z466,Z466⟩,Z1222,(R u37 Z2278 37),Z3331⟩,⟨⟨Z621,Z4118,Z621,Z621⟩,Z1536,(R Z2457 u44 44),Z3635⟩,⟨Z810,Z1770,(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩,⟨⟨⟨Z162,Z3963,Z162,Z162⟩,(R u85 Z1105 85),Z2045,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z491,Z4044,Z491,Z491⟩,(R u28 Z1299 28),Z2346,Z3437⟩,⟨⟨Z688,Z4138,Z688,Z688⟩,(R Z1574 u27 27),Z2486,Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1844 u44 44),Z2794,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3909,(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u37 Z1915 37),Z2875⟩,⟨⟨Z289,Z3990,Z289,Z289⟩,(R u85 Z1167 85),(R (R Z2141 u44 44) u58 58),(R Z3208 u125 125)⟩,⟨⟨(R u75 Z542 75),Z4082,(R u75 Z542 75),(R u75 Z542 75)⟩,(R u28 (R Z1417 u27 27) 28),Z2374,Z3524⟩,⟨Z774,Z1647,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3929,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1022,(R u37 Z1972 37),Z2909⟩,⟨⟨Z401,Z4009,Z401,Z401⟩,Z1201,Z2253,Z3310⟩,⟨⟨(R u28 Z577 28),(R Z4103 u100 100),(R u28 Z577 28),(R u28 Z577 28)⟩,Z1512,(R u63 Z2401 63),Z3603⟩,⟨Z792,Z1724,(R u115 Z2677 115),Z3821⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3948,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1069 85),Z2018,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z472,Z4029,Z472,Z472⟩,Z1226,(R (R Z2325 u105 105) u125 125),Z3341⟩,⟨⟨Z645,Z4122,Z645,Z645⟩,Z1540,(R (R Z2461 u44 44) u64 64),Z3654⟩,⟨Z814,(R Z1791 u51 51),Z2764,Z3861⟩⟩,⟨⟨⟨Z178,(R Z3969 u100 100),Z178,Z178⟩,(R u85 Z1109 85),Z2052,Z3095⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,(R Z1313 u58 58),Z2353,Z3454⟩,⟨⟨Z700,Z4144,Z700,Z700⟩,(R u91 Z1585 91),Z2547,Z3713⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),Z2802,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3915,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z970 91),(R u101 Z1938 101),(R Z2884 u64 64)⟩,⟨⟨Z305,Z3995,Z305,Z305⟩,(R u85 Z1171 85),Z2170,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨(R u91 (R u75 Z546 75) 91),Z4086,(R u91 (R u75 Z546 75) 91),(R u91 (R u75 Z546 75) 91)⟩,(R u21 Z1455 21),Z2382,Z3560⟩,⟨Z780,Z1656,Z2658,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3934,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1040 u92 92),(R u101 Z1986 101),(R u57 Z2920 57)⟩,⟨⟨Z406,Z4013,Z406,Z406⟩,Z1213,Z2262,(R Z3315 u127 127)⟩,⟨⟨(R u75 Z593 75),(R Z4108 u100 100),(R u75 Z593 75),(R u75 Z593 75)⟩,Z1518,Z2415,Z3613⟩,⟨Z796,Z1729,Z2686,Z3826⟩⟩,⟨⟨⟨Z151,Z3952,Z151,Z151⟩,(R u21 Z1077 21),Z2024,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,Z1230,Z2335,Z3399⟩,⟨⟨Z651,Z4128,Z651,Z651⟩,Z1546,Z2474,Z3663⟩,⟨Z818,Z1821,Z2768,Z3866⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3973,(R Z189 u100 100),(R Z189 u100 100)⟩,Z1128,(R Z2060 u100 100),(R u57 Z3112 57)⟩,⟨⟨Z501,Z4068,Z501,Z501⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2359,Z3467⟩,⟨⟨Z720,Z4155,Z720,Z720⟩,(R Z1603 u127 127),Z2560,Z3719⟩,⟨Z901,(R u101 Z1895 101),(R u63 Z2815 63),Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3900,(R u1 Z9 1),(R u1 Z9 1)⟩,Z923,Z1905,(R u115 Z2851 115)⟩,⟨⟨Z261,Z3981,Z261,Z261⟩,(R u21 Z1144 21),(R u57 Z2080 57),Z3178⟩,⟨⟨Z506,Z4074,Z506,Z506⟩,(R u28 Z1409 28),Z2367,Z3512⟩,⟨⟨(R Z746 u11 11),Z4162,(R Z746 u11 11),(R Z746 u11 11)⟩,(R Z1630 u64 64),(R Z2567 u58 58),Z3742⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3921,(R u1 Z40 1),(R u1 Z40 1)⟩,Z989,(R u37 Z1959 37),Z2893⟩,⟨⟨Z335,Z4000,Z335,Z335⟩,Z1192,(R (R Z2195 u11 11) u44 44),Z3303⟩,⟨⟨(R u91 (R u75 Z554 75) 91),Z4094,(R u91 (R u75 Z554 75) 91),(R u91 (R u75 Z554 75) 91)⟩,(R (R Z1496 u89 89) u125 125),Z2389,Z3569⟩,⟨Z785,(R u37 (R u1 Z1672 1) 37),Z2663,Z3782⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3940,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),(R u101 Z1997 101),(R u57 Z2925 57)⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,Z1218,(R Z2273 u100 100),Z3322⟩,⟨⟨(R Z617 u92 92),Z4114,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1529,Z2435,Z3619⟩,⟨Z807,(R Z1760 u100 100),(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩,⟨⟨⟨Z159,Z3959,Z159,Z159⟩,(R u21 Z1085 21),Z2031,(R u57 Z3002 57)⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,Z1288,Z2342,Z3432⟩,⟨⟨Z671,Z4135,Z671,Z671⟩,(R u63 Z1563 63),Z2483,Z3680⟩,⟨Z823,Z1841,Z2778,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3906 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,Z931,(R u37 Z1910 37),Z2862⟩,⟨⟨Z285,Z3987,Z285,Z285⟩,(R u85 Z1158 85),Z2135,(R Z3182 u64 64)⟩,⟨⟨Z511,(R Z4079 u100 100),Z511,Z511⟩,(R u28 Z1413 28),Z2371,Z3519⟩,⟨(R u75 Z751 75),Z1640,(R u115 Z2639 115),Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u28 Z1006 28),(R u37 Z1969 37),Z2906⟩,⟨⟨Z379,Z4006,Z379,Z379⟩,Z1198,(R (R Z2217 u105 105) u123 123),Z3307⟩,⟨⟨(R u91 (R u75 Z558 75) 91),Z4098,(R u91 (R u75 Z558 75) 91),(R u91 (R u75 Z558 75) 91)⟩,Z1507,Z2395,Z3587⟩,⟨Z789,(R u101 (R u65 Z1698 65) 101),Z2667,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3944,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1065 85),Z2011,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z469,Z4025,Z469,Z469⟩,Z1223,Z2299,Z3333⟩,⟨⟨Z622,Z4119,Z622,Z622⟩,Z1537,(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨Z811,Z1774,(R u101 (R u85 Z2736 85) 101),Z3858⟩⟩,⟨⟨⟨Z172,Z3964,Z172,Z172⟩,(R u85 Z1106 85),Z2046,(R u122 Z3089 122)⟩,⟨⟨Z492,Z4045,Z492,Z492⟩,(R u28 Z1300 28),Z2347,Z3439⟩,⟨⟨Z694,Z4139,Z694,Z694⟩,(R u91 Z1580 91),Z2487,Z3708⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1873 37),Z2795,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3910,(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R u101 Z1933 101),(R Z2880 u64 64)⟩,⟨⟨Z290,Z3991,Z290,Z290⟩,(R u85 Z1168 85),(R Z2142 u58 58),(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u75 Z543 75),Z4083,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u28 (R Z1419 u27 27) 28),Z2376,Z3525⟩,⟨Z777,(R Z1653 u92 92),(R (R u115 Z2645 115) u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1036 u92 92),(R u37 Z1974 37),Z2910⟩,⟨⟨Z403,Z4010,Z403,Z403⟩,Z1202,Z2255,(R Z3311 u127 127)⟩,⟨⟨(R u28 Z579 28),(R Z4104 u100 100),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1513,(R u63 Z2402 63),Z3604⟩,⟨Z793,Z1726,(R u115 Z2678 115),Z3823⟩⟩,⟨⟨⟨Z141,(R Z3949 u100 100),Z141,Z141⟩,(R u85 Z1073 85),Z2019,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z473,Z4030,Z473,Z473⟩,Z1227,Z2329,Z3352⟩,⟨⟨Z647,Z4124,Z647,Z647⟩,Z1541,Z2465,Z3656⟩,⟨Z815,(R u115 Z1808 115),Z2765,Z3862⟩⟩,⟨⟨⟨Z179,Z3970,Z179,Z179⟩,(R u85 Z1110 85),Z2057,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z498,Z4065,Z498,Z498⟩,(R u122 Z1334 122),Z2354,Z3458⟩,⟨⟨Z716,Z4145,Z716,Z716⟩,Z1587,Z2551,Z3715⟩,⟨Z883,(R u101 Z1891 101),Z2804,Z3884⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3916,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u115 (R u91 Z971 91) 115),(R u101 Z1940 101),(R Z2885 u64 64)⟩,⟨⟨Z308,Z3996,Z308,Z308⟩,Z1180,(R Z2191 u44 44),(R (R u63 Z3236 63) u64 64)⟩,⟨⟨(R u75 Z547 75),Z4087,(R u75 Z547 75),(R u75 Z547 75)⟩,Z1470,Z2383,Z3561⟩,⟨Z781,(R Z1657 u92 92),Z2659,Z3775⟩⟩,⟨⟨⟨Z87,Z3935,Z87,Z87⟩,(R Z1041 u92 92),(R u101 Z1987 101),(R u57 Z2921 57)⟩,⟨⟨(R u1 Z414 1),Z4014,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1214,Z2265,Z3317⟩,⟨⟨(R u75 Z595 75),(R Z4109 u100 100),(R u75 Z595 75),(R u75 Z595 75)⟩,Z1519,Z2421,Z3614⟩,⟨Z797,Z1732,Z2688,Z3827⟩⟩,⟨⟨⟨Z152,Z3953,Z152,Z152⟩,(R u21 Z1078 21),Z2025,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1231,Z2336,Z3410⟩,⟨⟨Z654,Z4129,Z654,Z654⟩,Z1551,Z2475,Z3665⟩,⟨Z819,Z1824,Z2770,Z3868⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3976,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1131 21),(R u57 Z2067 57),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z502,Z4069,Z502,Z502⟩,(R u28 Z1405 28),Z2361,Z3491⟩,⟨⟨Z721,Z4156,Z721,Z721⟩,Z1606,(R Z2562 u58 58),Z3721⟩,⟨Z904,(R u101 Z1896 101),(R u63 Z2826 63),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3901,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,(R u37 Z1906 37),(R Z2856 u127 127)⟩,⟨⟨Z262,Z3982,Z262,Z262⟩,(R u21 Z1145 21),Z2117,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z507,Z4075,Z507,Z507⟩,(R u28 Z1410 28),Z2368,Z3514⟩,⟨⟨(R Z747 u11 11),Z4163,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1634,(R Z2590 u113 113),Z3746⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3922,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u28 Z991 28),(R u37 Z1960 37),Z2894⟩,⟨⟨(R Z349 u69 69),Z4001,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1195,Z2201,Z3304⟩,⟨⟨(R u91 (R u75 Z555 75) 91),Z4095,(R u91 (R u75 Z555 75) 91),(R u91 (R u75 Z555 75) 91)⟩,Z1500,(R u63 Z2390 63),Z3570⟩,⟨Z786,(R u37 (R u1 Z1677 1) 37),Z2664,Z3810⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3941,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1061 85),(R u101 Z1998 101),(R u57 Z2926 57)⟩,⟨⟨Z460,(R Z4022 u100 100),Z460,Z460⟩,Z1219,(R Z2275 u100 100),Z3327⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,Z1530,Z2437,Z3620⟩,⟨Z808,(R Z1761 u100 100),(R u37 (R u21 Z2716 21) 37),Z3835⟩⟩,⟨⟨⟨Z160,Z3961,Z160,Z160⟩,(R u85 Z1103 85),Z2034,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z488,Z4041,Z488,Z488⟩,(R u28 Z1290 28),Z2343,Z3433⟩,⟨⟨Z678,Z4136,Z678,Z678⟩,(R u63 Z1569 63),Z2484,Z3689⟩,⟨Z824,(R Z1842 u44 44),Z2790,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3907,(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,(R u37 Z1911 37),Z2869⟩,⟨⟨Z287,Z3988,Z287,Z287⟩,(R u85 Z1159 85),(R (R Z2138 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨(R u75 Z539 75),(R Z4080 u100 100),(R u75 Z539 75),(R u75 Z539 75)⟩,(R u28 Z1414 28),Z2372,Z3521⟩,⟨(R u75 Z761 75),Z1641,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u28 Z1007 28),(R u37 Z1970 37),Z2907⟩,⟨⟨Z398,Z4007,Z398,Z398⟩,Z1199,Z2250,Z3308⟩,⟨⟨(R u75 Z560 75),Z4099,(R u75 Z560 75),(R u75 Z560 75)⟩,Z1510,(R u63 Z2398 63),Z3596⟩,⟨Z790,Z1712,(R u115 Z2674 115),Z3817⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3946,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u85 Z1066 85),Z2016,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z470,Z4026,Z470,Z470⟩,Z1224,(R u101 Z2304 101),Z3335⟩,⟨⟨(R Z640 u5 5),Z4120,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1538,(R Z2459 u64 64),Z3652⟩,⟨Z812,Z1783,(R u101 (R u85 Z2742 85) 101),Z3859⟩⟩,⟨⟨⟨Z173,Z3966,Z173,Z173⟩,(R u85 Z1107 85),Z2047,(R u122 Z3090 122)⟩,⟨⟨Z495,Z4046,Z495,Z495⟩,(R u28 Z1302 28),Z2348,Z3446⟩,⟨⟨Z695,Z4142,Z695,Z695⟩,Z1582,(R Z2511 u51 51),Z3710⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),Z2797,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3913,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z967 91),(R u101 Z1934 101),(R Z2881 u64 64)⟩,⟨⟨(R Z296 u69 69),(R Z3993 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1169 85),(R (R Z2143 u44 44) u58 58),(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4084,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,(R u21 Z1449 21),Z2378,Z3545⟩,⟨Z778,(R Z1654 u92 92),(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1037 u92 92),Z1983,Z2911⟩,⟨⟨Z404,Z4011,Z404,Z404⟩,Z1203,Z2256,(R Z3313 u127 127)⟩,⟨⟨(R u28 Z582 28),(R Z4105 u100 100),(R u28 Z582 28),(R u28 Z582 28)⟩,Z1515,Z2409,Z3608⟩,⟨Z794,Z1727,(R u115 Z2680 115),Z3824⟩⟩,⟨⟨⟨Z146,Z3950,Z146,Z146⟩,(R u85 (R Z1075 u69 69) 85),Z2022,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z474,Z4031,Z474,Z474⟩,Z1228,Z2330,Z3375⟩,⟨⟨Z648,Z4125,Z648,Z648⟩,Z1542,Z2472,Z3658⟩,⟨Z816,(R u115 Z1811 115),Z2766,Z3863⟩⟩,⟨⟨⟨Z181,Z3971,Z181,Z181⟩,(R u85 Z1111 85),(R Z2058 u100 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z499,Z4066,Z499,Z499⟩,(R (R Z1335 u89 89) u92 92),Z2356,Z3460⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,(R u91 Z1591 91),Z2553,Z3716⟩,⟨Z896,(R u101 Z1892 101),Z2806,Z3885⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,(R u115 Z972 115),(R u101 Z1941 101),Z2886⟩,⟨⟨Z309,Z3997,Z309,Z309⟩,Z1182,(R (R Z2192 u11 11) u44 44),(R u63 Z3237 63)⟩,⟨⟨(R u91 (R u75 Z548 75) 91),Z4088,(R u91 (R u75 Z548 75) 91),(R u91 (R u75 Z548 75) 91)⟩,(R u85 Z1475 85),(R u63 Z2385 63),Z3564⟩,⟨Z782,(R Z1658 u92 92),Z2660,Z3776⟩⟩,⟨⟨⟨Z88,Z3936,Z88,Z88⟩,(R u21 Z1045 21),(R u101 Z1988 101),(R u57 Z2922 57)⟩,⟨⟨(R Z429 u11 11),Z4017,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1215,Z2268,Z3318⟩,⟨⟨(R u75 Z596 75),(R Z4110 u100 100),(R u75 Z596 75),(R u75 Z596 75)⟩,Z1520,Z2426,Z3615⟩,⟨Z804,Z1735,Z2691,Z3828⟩⟩,⟨⟨⟨Z154,Z3956,Z154,Z154⟩,(R u21 Z1080 21),Z2028,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z479,Z4037,Z479,Z479⟩,(R u57 Z1242 57),Z2339,Z3412⟩,⟨⟨(R Z665 u69 69),Z4130,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1553,Z2476,Z3666⟩,⟨Z820,Z1830,Z2771,Z3873⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3977,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1132 21),(R u57 Z2070 57),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z503,Z4070,Z503,Z503⟩,(R u28 Z1406 28),Z2362,Z3508⟩,⟨⟨Z723,Z4157,Z723,Z723⟩,Z1609,(R Z2563 u58 58),Z3722⟩,⟨Z920,(R u101 Z1898 101),(R Z2829 u51 51),Z3897⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

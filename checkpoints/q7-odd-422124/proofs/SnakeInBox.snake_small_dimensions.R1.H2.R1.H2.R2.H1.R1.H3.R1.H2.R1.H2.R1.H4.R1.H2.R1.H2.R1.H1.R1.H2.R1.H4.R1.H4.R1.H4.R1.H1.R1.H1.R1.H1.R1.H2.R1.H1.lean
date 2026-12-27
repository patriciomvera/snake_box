import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2053331 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 96718788228421268288241712) (lf 9445746397715736690848)) (node (node (lf 7379454313395251101828) (lf 138548935098396) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1532079) (lf 114912455614661) (lf 1007733)) (node (node (lf 47830836371475) (lf 12214501430) (lf 47830836371475) (lf 47830836371475)) (lf 101716973625493) (lf 1008921229322191048) (lf 2072701)) (node (node (lf 981886983952629915) (lf 15772418144) (lf 981886983952629915) (lf 981886983952629915)) (lf 16845889723) (lf 53332555767837) (lf 3490073))) (node (node (node (lf 4630814725) (lf 3375485) (lf 4630814725) (lf 4630814725)) (lf 99517413531813) (lf 9445602264933595545760) (lf 1099008066820014244)) (node (node (lf 927837191354310790) (lf 11274616867) (lf 927837191354310790) (lf 927837191354310790)) (lf 4228243495) (lf 12175328519692063703106) (lf 2056439)) (node (node (lf 118209782145171) (lf 126456722931776) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091735) (lf 12544308434414017740820) (lf 9445872513900345000124)) (node (lf 8117414155484147122316) (lf 106115557187765) (lf 1135030266232520860) (lf 3391797))) (node (node (node (lf 1543626759) (lf 138548129792016) (lf 1543626759) (lf 1543626759)) (lf 56628540137479) (lf 55531042021381) (lf 925797)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 14832771277) (lf 8389566565)) (node (node (lf 88520954929301) (lf 876611) (lf 88520954929301) (lf 88520954929301)) (lf 4362543159) (lf 9076798002144061571270) (lf 8658067553)) (node (lf 8191210140627843072142) (lf 7084401006900703232156) (lf 15101321431) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 15771828248) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318121824421) (lf 127008023060679) (lf 68726792429645)) (node (node (lf 99516071190661) (lf 12080144436) (lf 99516071190661) (lf 99516071190661)) (lf 12282405043) (lf 16040714439) (lf 16577781975)) (node (node (lf 7969822186296669536392) (lf 14362001492) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107875993) (lf 8255152219) (lf 3227907)) (node (lf 53328528777233) (lf 12953575607) (lf 12986944728738600452128) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 106115691421873) (lf 1053968771944571074)) (node (node (lf 95118293082253) (lf 100066161770526) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 114912455614601) (lf 974931)) (node (node (lf 47832446984199) (lf 126456051843126) (lf 47832446984199) (lf 47832446984199)) (lf 9002857885867424759972) (lf 5839167571) (lf 114852675792889672658419804)) (node (node (lf 85837127663781805736280084) (lf 15301697636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1548349) (lf 51132995575837) (lf 3522845))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 1597507) (lf 131407143526599)) (node (node (lf 7674638256168252850312) (lf 548899) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 1925325) (lf 2056419)) (node (node (lf 118209782145159) (lf 13422362691) (lf 118209782145159) (lf 118209782145159)) (lf 135801968320663) (lf 12618104422856248672326) (lf 17248936127)) (node (lf 34636696870935) (lf 139100906021045) (lf 53332690034775) (lf 3359031))) (node (node (node (lf 11208302727) (lf 92369177608216) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 125907840311429) (lf 925737)) (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 106114751766697) (lf 13758931085) (lf 7852433461)) (node (node (lf 88520954929289) (lf 1597552) (lf 88520954929289) (lf 88520954929289)) (lf 4362543157) (lf 9076798002144061472918) (lf 8657969249)) (node (lf 35736342749213) (lf 1564735) (lf 15101321375) (lf 3293509))) (node (node (node (lf 110512261111943) (lf 92369446043676) (lf 110512261111943) (lf 110512261111943)) (lf 6789194545579406164104) (lf 118211393151111) (lf 1067481769849749676)) (node (node (lf 810731505810817156) (lf 117659824472116) (lf 810731505810817156) (lf 810731505810817156)) (lf 12282388627) (lf 16040714383) (lf 1056825)) (node (node (lf 10404369013426501156891) (lf 1925204) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288604825) (lf 16846135515) (lf 3350935)) (node (lf 88521357631641) (lf 105015911309471) (lf 123710025212065) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 8264866511433774596240) (lf 106115691323553) (lf 6778560549)) (node (node (lf 918828892453707908) (lf 10603888670) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686285) (lf 972891882211819716) (lf 811091)) (node (node (lf 87421443301511) (lf 138550679928886) (lf 87421443301511) (lf 87421443301511)) (lf 9002857885867424645268) (lf 5839151123) (lf 114852565098911132447113276)) (node (node (lf 121506840682651) (lf 15435915366) (lf 121506840682651) (lf 121506840682651)) (lf 35738221977645) (lf 123709890977949) (lf 3309861))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 125905692565637) (lf 811075) (lf 1108012517094375590)) (node (node (lf 82814444134824463330082835) (lf 14362001443) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226767) (lf 1794243) (lf 1859763)) (node (node (lf 7896026205551489900678) (lf 14362001475) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9076626847213796245654) (lf 12618104422856248573974) (lf 1153058960071049438)) (node (lf 88521357615255) (lf 139101174472885) (lf 53332689936415) (lf 3211577))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 47834058006599) (lf 1007723)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 864788446912544936) (lf 8707854109071898083468) (lf 2023543)) (node (node (lf 101715631349909) (lf 117661166649416) (lf 101715631349909) (lf 101715631349909)) (lf 4362543129) (lf 119311441666201) (lf 17249050849)) (node (lf 53328528793625) (lf 35738356146207) (lf 14967038159) (lf 3342663))) (node (node (node (lf 92919001325701) (lf 10469531676) (lf 92919001325701) (lf 92919001325701)) (lf 828759099802173576) (lf 8486430125394151096454) (lf 16040911023)) (node (node (lf 17044108140563) (lf 12080472116) (lf 17044108140563) (lf 17044108140563)) (lf 33538930286613) (lf 53331750395921) (lf 8389615675)) (node (node (lf 102814874558611) (lf 125358687682646) (lf 102814874558611) (lf 102814874558611)) (lf 4228341787) (lf 14698569883) (lf 3547567)) (node (lf 106113677910169) (lf 12819292335) (lf 141302345474265) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 417827) (lf 141300197728433) (lf 1099008066820260004)) (node (node (lf 96216999387271) (lf 126454441230366) (lf 96216999387271) (lf 96216999387271)) (lf 15906218149) (lf 972891882211819656) (lf 2056437)) (node (node (lf 118207768879239) (lf 12885590080) (lf 118207768879239) (lf 118207768879239)) (lf 93696104730989123407855638) (lf 981902380672499858) (lf 141304224653501)) (node (node (lf 121506572181645) (lf 917611) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311901) (lf 139103322218653) (lf 3260715))) (node (node (node (lf 1105927) (lf 117657408552976) (lf 1105927) (lf 1105927)) (lf 1026919682631049348) (lf 1859779) (lf 925799)) (node (node (lf 14161191059) (lf 1925155) (lf 14161191059) (lf 14161191059)) (lf 1450033) (lf 5436448837) (lf 1024117)) (node (node (lf 10330320810210796666888) (lf 15301640259) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737953558581) (lf 135804250415303) (lf 1153056760510791870)) (node (lf 7010483411371519295630) (lf 103915996946589) (lf 123710025195735) (lf 3375425))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 1035927981531652230) (lf 98531217785703672605851654) (lf 2056427)) (node (node (lf 99516071190675) (lf 11275206696) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 14966989007) (lf 7986667575)) (node (node (lf 101715631349897) (lf 13422649416) (lf 101715631349897) (lf 101715631349897)) (lf 101717107974313) (lf 119311374549144) (lf 141304157438144)) (node (lf 18143888220177) (lf 106115691405471) (lf 1843297) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 125354795368476) (lf 110511187435657) (lf 110511187435657)) (lf 10994736881380318609442) (lf 4899528773) (lf 7584194641)) (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (lf 93091568007182266614972436) (lf 114912858284177) (lf 16980598971)) (node (node (lf 120407194820755) (lf 14362214486) (lf 120407194820755) (lf 120407194820755)) (lf 12685107355) (lf 53332555817045) (lf 3490067)) (node (lf 123708011454623) (lf 1581121) (lf 9445746397716005191888) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (lf 123705863938193) (lf 96718788228421268288241696) (lf 9445746396616225063072)) (node (node (lf 15944059559941) (lf 10603487262) (lf 15944059559941) (lf 15944059559941)) (lf 1925295) (lf 119310502125765) (lf 958547)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 103915996881045) (lf 941365585509941392) (lf 70926889607261)) (node (node (lf 981886983818403986) (lf 15033303136) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 68725987057741) (lf 3522841))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (lf 95119098552453) (lf 9445602264933595480224) (lf 1892455)) (node (node (lf 114910844690577) (lf 12080021539) (lf 114910844690577) (lf 114910844690577)) (lf 11879702695) (lf 1695949) (lf 2023651)) (node (node (lf 100615985488007) (lf 15772155968) (lf 100615985488007) (lf 100615985488007)) (lf 105015642841239) (lf 102762974726246480931749908) (lf 9445872513899808129212)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 1135028616763637916) (lf 3424565))) (node (node (node (lf 4764917767) (lf 85772107743256) (lf 4764917767) (lf 4764917767)) (lf 88859811084653856798556166) (lf 97926681079912863791333380) (lf 827465)) (node (node (lf 14161240211) (lf 105564391079976) (lf 14161240211) (lf 14161240211)) (lf 62126769446929) (lf 15906513101) (lf 8389566549)) (node (node (lf 84122774184073) (lf 1925187) (lf 84122774184073) (lf 84122774184073)) (lf 3825655849) (lf 8191327264458147414166) (lf 8658067521)) (node (lf 8191210140077751713934) (lf 9298023808194401697964) (lf 123710025162911) (lf 3178821))) (node (node (node (lf 84122371432583) (lf 10201464856) (lf 84122371432583) (lf 84122371432583)) (lf 101716705222823) (lf 118210990497927) (lf 139104127590605)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 12550840499) (lf 13893165199) (lf 16577781943)) (node (node (lf 7969822190145161576584) (lf 15033172052) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288703145) (lf 6376087635) (lf 3252619)) (node (lf 53330676293661) (lf 106115691307167) (lf 12987084341976450695200) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 123708011454617) (lf 106115691421857) (lf 1876069)) (node (node (lf 112711552966797) (lf 10603749406) (lf 112711552966797) (lf 112711552966797)) (lf 4094009381) (lf 119311039013061) (lf 974899)) (node (node (lf 87421443301523) (lf 12214689846) (lf 87421443301523) (lf 87421443301523)) (lf 9002857885867424759956) (lf 6107603027) (lf 114852675792889672658419772)) (node (node (lf 85837127663781805736230924) (lf 15772450916) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026805) (lf 68725718556701) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (lf 125905424130181) (lf 565315) (lf 131407143297191)) (node (node (lf 7674638256168252833928) (lf 1597475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 1695939) (lf 2056403)) (node (node (lf 6715326495144419672198) (lf 13423370312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7010591510958326464662) (lf 12617996332616565440534) (lf 17248805055)) (node (lf 52231030431767) (lf 139100906021021) (lf 53332690034719) (lf 3408183))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 918844288368394372) (lf 598057)) (node (node (lf 29139004497941) (lf 11274977320) (lf 29139004497941) (lf 29139004497941)) (lf 97318390276241) (lf 15906611405) (lf 16980549861)) (node (node (lf 119307280507017) (lf 16912449603) (lf 119307280507017) (lf 119307280507017)) (lf 3825639465) (lf 9076798001593970114710) (lf 8657969217)) (node (lf 53328528793629) (lf 35738356244535) (lf 14967070935) (lf 3342661))) (node (node (node (lf 84122371432581) (lf 98966515908636) (lf 84122371432581) (lf 84122371432581)) (lf 828759099802173604) (lf 127007486173319) (lf 1135037413930401964)) (node (node (lf 810733704834072708) (lf 123157382692916) (lf 810733704834072708) (lf 810733704834072708)) (lf 12550824083) (lf 1712209) (lf 70376663973944)) (node (node (lf 87421711769747) (lf 917588) (lf 87421711769747) (lf 87421711769747)) (lf 833265998702641304) (lf 14832853147) (lf 3416479)) (node (lf 106113677910173) (lf 12819325111) (lf 123710025113761) (lf 3408215)))) (node (node (node (node (lf 106662426886276) (lf 3506547) (lf 106662426886276) (lf 106662426886276)) (lf 8265006124671624773776) (lf 141300197744817) (lf 130307497681093)) (node (node (lf 25840603766799) (lf 117658348077086) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 7969930299079227113608) (lf 679987)) (node (node (lf 100615985504407) (lf 12885450816) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 14698602707) (lf 114852675792886373586534460)) (node (node (lf 121506572230805) (lf 15772467302) (lf 121506572230805) (lf 121506572230805)) (lf 35738221977629) (lf 139103053766813) (lf 3326245))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 125906229436549) (lf 1614019) (lf 1108016365720617126)) (node (node (lf 10134659219) (lf 15033172003) (lf 10134659219) (lf 10134659219)) (lf 16040583343) (lf 1925339) (lf 1728691)) (node (node (lf 7896026205551422750854) (lf 14362894422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9076653869361651826838) (lf 119311441748167) (lf 1153058960071049406)) (node (lf 105014166282395) (lf 106115557073053) (lf 52232909938719) (lf 3277117))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (lf 127005875298439) (lf 47833655336967) (lf 1941739)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 797232803100295312) (lf 6376005711) (lf 974951)) (node (node (lf 119307817394325) (lf 123158724870216) (lf 119307817394325) (lf 119307817394325)) (lf 3825541145) (lf 123709622395033) (lf 17249050817)) (node (lf 35736342749201) (lf 11732417495893935505438) (lf 122609976598687) (lf 3162443))) (node (node (node (lf 110511187370117) (lf 109961632350236) (lf 110511187370117) (lf 110511187370117)) (lf 828759099802157192) (lf 8486466154191170060422) (lf 131407143362735)) (node (node (lf 30238247673875) (lf 15772057652) (lf 30238247673875) (lf 30238247673875)) (lf 93089501971846011145191444) (lf 53331750363153) (lf 13946297033705294348346)) (node (node (lf 120407060603027) (lf 126458199326806) (lf 120407060603027) (lf 120407060603027)) (lf 8254906427) (lf 16846119067) (lf 3383707)) (node (lf 123705863954585) (lf 12819292319) (lf 141302345474257) (lf 3178845)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 811043) (lf 141300197728417) (lf 1062975421309026468)) (node (node (lf 96217938927759) (lf 15771877406) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 972891882211803272) (lf 2007267)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 93696104703966975552176150) (lf 12544308438262509879364) (lf 139104127525053)) (node (node (lf 6936696433977169445004) (lf 1925232) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 33538661785629) (lf 139103053652125) (lf 3309867))) (node (node (node (lf 1543577607) (lf 125353990062096) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 1613893) (lf 7584145449)) (node (node (lf 10403111059) (lf 917539) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 6241755205) (lf 958565)) (node (node (lf 10330428900450345598996) (lf 15302418532) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772813337) (lf 122609976631495) (lf 1126035162746568894)) (node (lf 8191075032088930599054) (lf 139100905971885) (lf 15101321435) (lf 3408193))) (node (node (node (lf 22541666164743) (lf 123155503644696) (lf 22541666164743) (lf 22541666164743)) (lf 1384489) (lf 118211393167559) (lf 1941613)) (node (node (lf 99516339626131) (lf 138549740404776) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 16040730831) (lf 2023655)) (node (node (lf 6789122479188201341064) (lf 15772221512) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107974297) (lf 123159866572952) (lf 3162371)) (node (lf 35736342732825) (lf 12953575611) (lf 70925010329693) (lf 3293515))) (node (node (node (lf 110512261177481) (lf 126454307012636) (lf 110512261177481) (lf 110512261177481)) (lf 1433773) (lf 40136939708425) (lf 7584194609)) (node (node (lf 30238247673863) (lf 12214362166) (lf 30238247673863) (lf 30238247673863)) (lf 93091568025196665124454420) (lf 123709085556937) (lf 2056411)) (node (node (lf 120409073901723) (lf 138552827412566) (lf 120409073901723) (lf 120409073901723)) (lf 16845873339) (lf 68725718605909) (lf 3375385)) (node (lf 88521223381137) (lf 70922862583869) (lf 8302034753247350751392) (lf 3375457))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454621) (lf 96718788228421268019740704) (lf 106993846205060452603936802)) (node (node (lf 86321394720901) (lf 92369580261406) (lf 86321394720901) (lf 86321394720901)) (lf 1925307) (lf 110514274869385) (lf 958515)) (node (node (lf 47830836371463) (lf 123157516910646) (lf 47830836371463) (lf 47830836371463)) (lf 134702322458773) (lf 1008921229322190992) (lf 70926889607229)) (node (node (lf 981886983952621714) (lf 138553498501216) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845856923) (lf 68725987057693) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 9445602264933327044768) (lf 6912794663)) (node (node (lf 6493974569610265067656) (lf 12214255651) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 1679555) (lf 2023635)) (node (node (lf 118208171532423) (lf 12885819456) (lf 118208171532423) (lf 118208171532423)) (lf 100617327796375) (lf 12544308438262509764628) (lf 9335178535360133824700)) (node (lf 1302559) (lf 139101174472891) (lf 1135030266232406172) (lf 3506485))) (node (node (node (lf 4765048839) (lf 86871619387416) (lf 4765048839) (lf 4765048839)) (lf 100617059377319) (lf 125907840344261) (lf 827433)) (node (node (lf 7748434236364146507923) (lf 11274838056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 14832738501) (lf 8389566517)) (node (node (lf 101715094462613) (lf 1925315) (lf 101715094462613) (lf 101715094462613)) (lf 3825655833) (lf 9076798002144061571222) (lf 70926889525313)) (node (lf 1318945) (lf 9298023808194401632412) (lf 15101321423) (lf 3227973))) (node (node (node (lf 92919001325703) (lf 138548666662936) (lf 92919001325703) (lf 92919001325703)) (lf 101716705222821) (lf 127007083520135) (lf 139104127590573)) (node (node (lf 702645114753925252) (lf 109963242962996) (lf 702645114753925252) (lf 702645114753925252)) (lf 12148170899) (lf 16040845519) (lf 16577650871)) (node (node (lf 7969822190145161560200) (lf 15301640276) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288703129) (lf 14967087323) (lf 3293443)) (node (lf 53328528744465) (lf 12953575599) (lf 12987084341976450596896) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 123708011454609) (lf 141300197744829) (lf 7315693637)) (node (node (lf 774704907479523460) (lf 13087522846) (lf 774704907479523460) (lf 774704907479523460)) (lf 11879686309) (lf 119310502109321) (lf 1007699)) (node (node (lf 100615582834835) (lf 15772074038) (lf 100615582834835) (lf 100615582834835)) (lf 9002839869819446395028) (lf 5704933395) (lf 114852675792889672658288700)) (node (node (lf 88521223397525) (lf 15301738596) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311931) (lf 105181121531399715726917660) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 99517413499013) (lf 581699) (lf 1108016365720846534)) (node (node (lf 1204243) (lf 13422362659) (lf 1204243) (lf 1204243)) (lf 11745419407) (lf 1794255) (lf 2056371)) (node (node (lf 7895918115861830975622) (lf 688195) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9076653869361651925158) (lf 12618104422856248672278) (lf 16846282943)) (node (lf 86441664369572614550798358) (lf 106115557138605) (lf 53332690001999) (lf 3506487))) (node (node (node (lf 10134610055) (lf 100065759117336) (lf 10134610055) (lf 10134610055)) (lf 127005875314855) (lf 1026932878448541828) (lf 893035)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 106114751766673) (lf 14832738445) (lf 16980549813)) (node (node (lf 119309428007063) (lf 16913031292) (lf 119309428007063) (lf 119309428007063)) (lf 3825639449) (lf 123709622509769) (lf 8657838145)) (node (lf 18144022437905) (lf 35738356211759) (lf 122610245099679) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 100066027552796) (lf 92918464454789) (lf 92918464454789)) (lf 792726454291169416) (lf 127008023044231) (lf 1957999)) (node (node (lf 810733705035423876) (lf 125356405981236) (lf 810733705035423876) (lf 810733705035423876)) (lf 837769598330101906) (lf 62128917192783) (lf 2056315)) (node (node (lf 102815008792731) (lf 16912449620) (lf 102815008792731) (lf 102815008792731)) (lf 4228358203) (lf 14967070931) (lf 3449251)) (node (lf 123705863954589) (lf 12819325087) (lf 141302345490593) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 303139) (lf 106115557171361) (lf 130307497681061)) (node (node (lf 43432789811215) (lf 123155906297886) (lf 43432789811215) (lf 43432789811215)) (lf 12684992677) (lf 936859236700815496) (lf 111830139851395718072385586)) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (lf 93694038668630720082395158) (lf 14430134419) (lf 139105067180221)) (node (node (lf 121508719730843) (lf 15435956326) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311925) (lf 139103322218701) (lf 3309863))) (node (node (node (lf 13221798021) (lf 100065222246416) (lf 13221798021) (lf 13221798021)) (lf 810742502202318980) (lf 1630403) (lf 9076870067985174806694)) (node (node (lf 10403094675) (lf 15301640227) (lf 10403094675) (lf 10403094675)) (lf 16040452239) (lf 1053962173398220994) (lf 9224480056518695862450)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 9076653868811560468630) (lf 122610110881991) (lf 1153058960070918334)) (node (lf 105014166282391) (lf 139101174472877) (lf 52232641437727) (lf 3277119))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (lf 819750800968704134) (lf 56630687948871) (lf 1958123)) (node (node (lf 46732801187861) (lf 11275165736) (lf 46732801187861) (lf 46732801187861)) (lf 864788446912544912) (lf 6375989319) (lf 974935)) (node (node (lf 119307280490633) (lf 125357748158536) (lf 119307280490633) (lf 119307280490633)) (lf 94298575369917379513745432) (lf 123159866687688) (lf 17248821441)) (node (lf 53328528793617) (lf 11732412989545260630046) (lf 14967038111) (lf 3195211))) (node (node (node (lf 110512261111941) (lf 10469670940) (lf 110512261111941) (lf 110512261111941)) (lf 368675) (lf 8486466157489704943750) (lf 16040714415)) (node (node (lf 17044108140551) (lf 12080513076) (lf 17044108140551) (lf 17044108140551)) (lf 93091568025198314593337380) (lf 62128917192721) (lf 2072827)) (node (node (lf 120409073885339) (lf 14362173526) (lf 120409073885339) (lf 120409073885339)) (lf 12819341499) (lf 9224371956933029675162) (lf 3178761)) (node (lf 106113677910161) (lf 12819226783) (lf 123709890896033) (lf 3277149)))) (node (node (node (node (lf 4630618117) (lf 3277179) (lf 4630618117) (lf 4630618117)) (lf 1351717) (lf 7121298999747529801888) (lf 1099004218327990436)) (node (node (lf 113811198828687) (lf 10604118046) (lf 113811198828687) (lf 113811198828687)) (lf 15906349229) (lf 647245) (lf 2007251)) (node (node (lf 100615985488019) (lf 123158187999296) (lf 100615985488019) (lf 100615985488019)) (lf 93696104730989123407757334) (lf 12544200348022960848916) (lf 9445872513900345131228)) (node (node (lf 8117288054694580748428) (lf 16913358972) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 1135030266232520908) (lf 3326251))) (node (node (node (lf 2617319431) (lf 126453501706256) (lf 2617319431) (lf 2617319431)) (lf 30239724216359) (lf 55531042054213) (lf 843849)) (node (node (lf 12013723795) (lf 16912449571) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 7315497029) (lf 958549)) (node (node (lf 10330428896601853558792) (lf 15435874371) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3825655861) (lf 118211661586583) (lf 2105473)) (node (lf 8191210140627843104918) (lf 139100905971869) (lf 123710025195679) (lf 3473729))) (node (node (node (lf 22541666164741) (lf 125354526933016) (lf 22541666164741) (lf 22541666164741)) (lf 2751782921) (lf 127007486189767) (lf 68727060930661)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 3557187603) (lf 14027448463) (lf 2023639)) (node (node (lf 7969714099905612644488) (lf 13422690376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 1794139) (lf 3187075)) (node (lf 53328528777241) (lf 106115691372719) (lf 70925010329633) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 15771861020) (lf 110512261243017) (lf 110512261243017)) (lf 1532077) (lf 4899528713) (lf 7583965233)) (node (node (lf 47830433718279) (lf 13087719478) (lf 47830433718279) (lf 47830433718279)) (lf 93091568025198314593222676) (lf 114912724066449) (lf 2056379)) (node (node (lf 837756402579759250) (lf 125359358771296) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325107) (lf 53332555767885) (lf 3408153)) (node (lf 106113677893785) (lf 70922862567457) (lf 9445746397716005191840) (lf 3408225))))) (node (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 106113677861009) (lf 96718788228420168508112928) (lf 15504023779)) (node (node (lf 95117487743109) (lf 98966650126366) (lf 95117487743109) (lf 95117487743109)) (lf 128655344124076) (lf 119311039013063) (lf 1007735)) (node (node (lf 47832447049751) (lf 125356540198966) (lf 47832447049751) (lf 47832447049751)) (lf 6936804533563976614036) (lf 1728595) (lf 70926889361469)) (node (node (lf 85837127537679366701088780) (lf 126459138850916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3490077))) (node (node (node (lf 11074084997) (lf 3441021) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 9445602263833815416992) (lf 108203214782563297027211302)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 1794253) (lf 2023603)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 105015642742935) (lf 1761367) (lf 9445872510601273245884)) (node (lf 52231030448159) (lf 103916399665309) (lf 1826911) (lf 3522869))) (node (node (node (lf 10134560903) (lf 10200834072) (lf 10134560903) (lf 10134560903)) (lf 96218610196615) (lf 125907571875973) (lf 925769)) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (lf 106114751783057) (lf 15906480325) (lf 7852564565)) (node (node (lf 119307280507029) (lf 917571) (lf 119307280507029) (lf 119307280507029)) (lf 35737953542169) (lf 9076770979996205891734) (lf 70926889394241)) (node (lf 18144022470681) (lf 9298010295745849426076) (lf 123710025097375) (lf 3260741))) (node (node (node (lf 110511187370119) (lf 10469269532) (lf 110511187370119) (lf 110511187370119)) (lf 97318121808009) (lf 127008023109831) (lf 130307497500845)) (node (node (lf 810733705035423890) (lf 12080283700) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550856883) (lf 14966972559) (lf 974905)) (node (node (lf 1269787) (lf 15435874388) (lf 1269787) (lf 1269787)) (lf 101716973658265) (lf 14832853203) (lf 3326211)) (node (lf 53330676293657) (lf 12953575583) (lf 12987084341976316379168) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 7084274890716363292816) (lf 106115691389105) (lf 7315693605)) (node (node (lf 918828891648401540) (lf 109961766567966) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685025453) (lf 119311039013001) (lf 1007667)) (node (node (lf 118207768879251) (lf 12214730806) (lf 118207768879251) (lf 118207768879251)) (lf 9002857884217955877012) (lf 6107619411) (lf 114852675792889672121417788)) (node (node (lf 103914654638235) (lf 138553766936676) (lf 103914654638235) (lf 103914654638235)) (lf 33539064504349) (lf 139103322218715) (lf 3260709))) (node (node (node (lf 13221601413) (lf 9663963152) (lf 13221601413) (lf 13221601413)) (lf 125906229502117) (lf 680003) (lf 1108016365720846502)) (node (node (lf 1543675923) (lf 688163) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 1925327) (lf 1859795)) (node (node (lf 7896026205551489900690) (lf 1597524) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 9076653869361651925142) (lf 12618104419007622332438) (lf 16040845503)) (node (lf 86441664369572614550798350) (lf 106115557138589) (lf 53332690001951) (lf 3522871))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 127004935774343) (lf 1630279) (lf 876643)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 106114751733905) (lf 15906480269) (lf 16443547829)) (node (node (lf 88520954912905) (lf 13422461000) (lf 88520954912905) (lf 88520954912905)) (lf 4362543145) (lf 123709622509721) (lf 70926084087873)) (node (lf 35736342749209) (lf 35738356211743) (lf 14967070879) (lf 3293511))) (node (node (node (lf 110510650499205) (lf 105563585773596) (lf 110510650499205) (lf 110510650499205)) (lf 828755251310133384) (lf 7896134315035445444742) (lf 16040911055)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 62128917192781) (lf 8389615707)) (node (node (lf 120407194837147) (lf 123159664394326) (lf 120407194837147) (lf 120407194837147)) (lf 8254890043) (lf 14967070875) (lf 3514795)) (node (lf 88521357598865) (lf 105015642808479) (lf 123709890961617) (lf 3490135)))) (node (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (lf 319523) (lf 106115557105825) (lf 1099008066820260036)) (node (node (lf 87420906365063) (lf 125354929586206) (lf 87420906365063) (lf 87420906365063)) (lf 11611185293) (lf 972888033719779464) (lf 2023669)) (node (node (lf 100615582834823) (lf 109964048269376) (lf 100615582834823) (lf 100615582834823)) (lf 93696104730989123407855654) (lf 14698569875) (lf 141304224653533)) (node (node (lf 121506840682645) (lf 138553901154406) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311917) (lf 123709890863261) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 9664364560) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1026915284316102788) (lf 1728707) (lf 843877)) (node (node (lf 12013707411) (lf 15435874339) (lf 12013707411) (lf 12013707411)) (lf 8781505959783715618958) (lf 1679437) (lf 2007157)) (node (node (lf 31337759301653) (lf 15033983072) (lf 31337759301653) (lf 31337759301653)) (lf 1515577) (lf 122610110881943) (lf 1153058959534047422)) (node (lf 122606218076311) (lf 139101174472861) (lf 12913153249393756454942) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 10201235480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1035923583082487942) (lf 47834057990151) (lf 1925347)) (node (node (lf 86321931657363) (lf 15771959336) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 14027448519) (lf 974903)) (node (node (lf 119309428007061) (lf 126457259802696) (lf 119309428007061) (lf 119309428007061)) (lf 106115288719541) (lf 123159866687640) (lf 141304224555201)) (node (lf 53330676293663) (lf 106115691405495) (lf 8265145767599913156766) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 117658213859356) (lf 92919001391241) (lf 92919001391241)) (lf 483363) (lf 1646665) (lf 1076488969238724782)) (node (node (lf 30238650343447) (lf 138550545711156) (lf 30238650343447) (lf 30238650343447)) (lf 93091568025198314593337364) (lf 123709085573321) (lf 16980599003)) (node (node (lf 102815008776339) (lf 15772336214) (lf 102815008776339) (lf 102815008776339)) (lf 12685107379) (lf 1810525) (lf 3326217)) (node (lf 123705863954577) (lf 7084410014100092207262) (lf 141302345375905) (lf 3211615)))) (node (node (node (node (lf 4630683653) (lf 3342715) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 9445602264933595545776) (lf 9003074083391570215076)) (node (node (lf 927837190414786694) (lf 138549069316126) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218125) (lf 745539) (lf 2007219)) (node (node (lf 118208171532435) (lf 125357211287616) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091751) (lf 12544308438262509879316) (lf 9445872513900345131196)) (node (node (lf 8117414157133615939732) (lf 16912449648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714830349899919622172) (lf 1008927827197264028) (lf 3375413))) (node (node (node (lf 4764803079) (lf 9664593936) (lf 4764803079) (lf 4764803079)) (lf 30239321546759) (lf 55531042086981) (lf 843817)) (node (node (lf 14161207443) (lf 98967321215016) (lf 14161207443) (lf 14161207443)) (lf 62126769446957) (lf 14027432133) (lf 958517)) (node (node (lf 10330428900450345582600) (lf 15436636262) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953558553) (lf 122609976533143) (lf 8658067569)) (node (lf 8191210140627843104910) (lf 139100905906333) (lf 123710025162959) (lf 3522881))) (node (node (node (lf 22541666230281) (lf 126454038577176) (lf 22541666230281) (lf 22541666230281)) (lf 2751766537) (lf 113812943986823) (lf 68727060930605)) (node (node (lf 99516339658901) (lf 105565196386356) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 14966972615) (lf 2023607)) (node (node (lf 7969822190145161576596) (lf 138551887888456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 6376104027) (lf 3195139)) (node (lf 35736342732817) (lf 106115691372703) (lf 12987084341976450695248) (lf 3375445))) (node (node (node (lf 7379382255801213173892) (lf 10469900316) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1925293) (lf 4899512329) (lf 111225898279995991998988336)) (node (node (lf 47832447000599) (lf 109963377180726) (lf 47832447000599) (lf 47832447000599)) (lf 103916265447589) (lf 123709085524113) (lf 16846119099)) (node (node (lf 981871590655615122) (lf 126458870415456) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 68725987057749) (lf 3424537)) (node (lf 123705863938201) (lf 96716463925156082222497824) (lf 9445746397716005126304) (lf 3440993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100a379c6510de5 0x23020e4c1c9079e 0x243a4d0c34f0682 0xcca4d1c9090c72) (w 0x1ffa195c32b0d4e 0xc42199c77f102e 0xcba183c3070d3e 0x89c183477f85c2)) (q (w 0x142429649a581c6 0xa5414b819a934f 0x1c24346851a9353 0xf6c1f282869357) (w 0x26b63aa860287b7 0x14ae29886890a55 0x1c8a298c6cf0899 0xbda391c7270d32))) (q (q (w 0xb64364872781a2 0xebc1b2830a935f 0x1b742e885409363 0x26d641687e89367) (w 0x1dec3d4c82d0f51 0x34416c813b0632 0x26e64128822936f 0x13140d049bb8ffa)) (q (w 0x1a6c31049bd8992 0xad404f461b8c36 0x26fe358862e8c43 0x3fc09d49c18d4e) (w 0x1a9435587309387 0x63405a817c938b 0x27264da877a938f 0x272e34586930a59)))) (q (q (q (w 0x27362e285bb0969 0x41c4e7c2d90631 0x274e284851e93a3 0x4a4eac6dd0a89) (w 0x4a4ebc0d901c2 0x14ba4ecc10b0222 0x142436c89db820e 0x150c352854893bb)) (q (w 0x15262df845b0a87 0x1c724efc0cb05ed 0x7cc0b149e18d42 0xd9c1b288c293c7) (w 0xf641f1828693cb 0xf8e0f8816287b3 0x279e37a87530e41 0x27a63f4882d0fbd))) (q (q (w 0x22524f5c8250f75 0x6e24f6c20b03e2 0x1bd439049ef87ce 0xec436689e693e3) (w 0x27d641687fa93e7 0x14a44fbc9e90a41 0x1a524fcc5090d7a 0x17f23b9c773101e)) (q (w 0x7e42e4880f8eaa 0x1bd41dd872093f7 0x154c4a749fd8ea2 0x205c3d149ff92c6) (w 0x280e23180569403 0xc5c502c7a90f3d 0x28261f9832a940f 0x282e36f83f3065d))))) (q (q (q (q (w 0x1ff4506c8250fc1 0x230c1b088f8941f 0xd7c1b488c09423 0xd744274a119422) (w 0x2846508884d1092 0xbe24fac9f50fd1 0x27d42944a13867a 0x1b841268630942b)) (q (w 0x248447c8a1788c2 0x286648d88c3122e 0x212250dc4610c61 0x217c42c8855142e) (w 0x27ac3d04a1d909a 0x28862308546943f 0x27ba511c8170fc5 0x283c2f049ef83e2))) (q (q (w 0x213a2f0c6bd0a4a 0x28964f2884906c6 0xa1a513c6f50e3d 0x28a611082291316) (w 0x27e2515c4630a85 0x1d444f849f98daa 0x28b635e852293e3 0xa1a517c6a70615)) (q (w 0x25a41ed4a318592 0x6ee0f481ba9467 0xbca509c2d91425 0x1e1a179c2fd0d0a) (w 0xda445f42fd8ede 0x1f6a342c9e511be 0x9e4250879b0ff2 0x1f6e12583308f0f)))) (q (q (q (w 0xc1a4f2c2e50615 0x1aec3754a358442 0x1b341d88720946f 0x147434185249473) (w 0x7c41f384248a3b 0x9e43b4879c9477 0xcf45038a128f3b 0x28f634e8546940f)) (q (w 0x281e16c86d7140d 0xcaa51fc6df065d 0x1baa520c3df0496 0x291636b8a43867a) (w 0x107a523c3e70381 0x29261d8822107b6 0x292e1de86cd0e41 0x2912526c6f9050d))) (q (q (w 0x12fc24c4a458d7e 0xa341434a4f892e 0x294e41287a094a3 0x29563f288010f49) (w 0x283c2f34a5785f2 0x218c320885c94b3 0x2976174801294b7 0x297e12686e30c65)) (q (w 0x298635f83490dd5 0xcaa531c3bd0615 0xfac1434a65848a 0x149652c852494cf) (w 0x237a534c8010fc9 0x2462535c8eb0416 0x1baa536c9630416 0x16e45154a6f8d7a)))))) (q (q (q (q (q (w 0x29ce149828694e3 0xcc2403c82d100d 0x15d253ac6a50d66 0x1b545374a778dee) (w 0x29ee36f833094f3 0x9e253ec6930a41 0x93c138479b8f36 0x2a062cc8a4a94ff)) (q (w 0x1b8c2328a5d0661 0x5cc2ba4a5d849a 0x88413941738a2e 0x17245234a838592) (w 0x37c0b24a4783f2 0x22340094a8583fa 0x223608a8119021e 0x223449989d91125))) (q (q (w 0x27663728330911b 0x298e17086cd14c5 0x2a1e0fe83b7084d 0xbdc500ca01104d) (w 0x16141ce870d1513 0x1c32545c6c50196 0x27ac4114a8d9402 0x2a3e06e816493d7)) (q (w 0xbda37fc6ff0d69 0x75c4224a918d26 0x1fb640b87ec9527 0x1d8240bc6f50e61) (w 0xa643354a95902a 0x9ca54bc6170c3a 0x2a6633582930532 0x2a6e1d483bb050d)))) (q (q (q (w 0x2a543eb4a9d8616 0x1c3254ac4a1000a 0x20543eb4a9f9376 0x2a8e03682729543) (w 0x2a960b785930ae9 0x1862553c6630c2d 0x1be435a4aa98cc6 0xb6418b4aab85d6)) (q (w 0xefc1434aad8672 0x1da43b343ab8756 0x1da617386b48ecf 0x1eb43f7c8010fdd) (w 0x279606d89e4955f 0x1ad2558c2e7050d 0x35428f4ab38dee 0x179a55ac6c90b02))) (q (q (w 0xf5c21049bb9376 0x285650a85e2956f 0x14a255cca0f0bc5 0x19744874abb8db2) (w 0x142455d465d920e 0xbdc50f84029577 0x2a7e54f85e2943f 0xcec4e8c6d913a1)) (q (w 0xa8c1318254957b 0x2afe37e828684c7 0x1e0a560caaf0635 0x33443547838ee2) (w 0x288e51188269587 0x196c21d87090a3a 0x2b1636186190c3a 0x2b1e386868d0a3d))))) (q (q (q (q (w 0x1db43b788270fca 0x123b7c7a30f4a 0x1dba3b0c7630ec2 0x1f8c28f47638d86) (w 0xbdc41386930eda 0x1db636187630e1a 0x1dbe15582a3083d 0xcba3d1c3950ed9)) (q (w 0xc223f1c2511562 0xe0435a47e585c2 0x2b2617088f28703 0x1e8e06883470f45) (w 0xa1a3d7c7710f5d 0xb6417c4acb8492 0x1e9a566c0d10676 0xb3c20e47718ee2))) (q (q (w 0x2b3e3b182f68f4f 0x1e8c1a383950d1e 0x2b3a1a3c0d10d86 0x1e5c13c47a38d86) (w 0x2b46511851e8f2f 0x1b0c34386890e12 0x232412688fe95a7 0x2b5e0e2813e95ab)) (q (w 0xa1a3ebc7d70941 0xe9c1434ad98742 0x27ac38943a78772 0x27ae346870c8773) (w 0x1dac3f088230a36 0x202e406880a9047 0x2aaa406c6670c31 0x20943be4adb8a2a)))) (q (q (q (w 0xa5418547a18f42 0x1b2406882f895bb 0x2b0e0688ac295bf 0x1862176c0c105d9) (w 0x28343be4ae18cca 0x1d743ad800495c7 0x1d760b581bc8eb7 0x1dae3b587e10a3d)) (q (w 0x14ba3f0c5810a3d 0x1b6407f89c31392 0x16042f14ae58a12 0x2b06560852e95cf) (w 0x2ba636c80ff05b2 0x2afa575c3e10e65 0x2b8c09d4abf8cb2 0x2b8c28f4aed8a3e))) (q (q (w 0x85410c8ade95df 0x2bce2e7873a95e3 0x107257ac43b0a35 0xf3c18e4af783ea) (w 0x1bd43994af98db2 0xc74345831495f7 0x21b218ec3c9062b 0xb8454e4afd8b02)) (q (w 0x1a4c2974a9d84aa 0x2c061f9873a95ff 0x14ae29589f50bc9 0x2c0e47c824d1185) (w 0x56a582c06b014d 0x5bc0cf4b0781de 0x2b0636c8ac09613 0x14242c08a591569))))))) (q (q (q (q (q (q (w 0xe7406a8ace94b3 0xf3c5564acf8d8a 0x2c363b182fa9617 0x2a7a011c0230345) (w 0x2c3e362839d0396 0xe161c283830d69 0xf0a582c0851609 0xfac39d43c386f2)) (q (w 0x2c4614086fd04aa 0x59204fc2ad013d 0xeb456c4b1380fa 0x2c5614a83c495b3) (w 0xbda58bc0bf0a31 0x2a243854b19940a 0xe640ed84069513 0x2b3e2c58ace9637))) (q (q (w 0x2c7617585150d69 0x1ad258fc2ad0141 0x12cc32b8945162e 0xb1c56c4b178cb2) (w 0xf6a590c4250842 0xec438f84210cca 0xa341844b238dea 0x2c96149871f0d5a)) (q (w 0x18c2593c58b0a3d 0x1c0964b298c0e 0x19c41434b2b8012 0xaa414782d2965b) (w 0x1502597c4250842 0x151a598c5130b72 0x2cce37281210a2a 0x2cd6213828d060d)))) (q (q (q (w 0x1b941f085c10e69 0x269c4f4851e966f 0xec44ce8ad89673 0xe8c1d982869677) (w 0x2cfe2d38734967b 0x4e25a0c5c90e69 0x2b44386413995de 0xb8c11b830895a3)) (q (w 0x8142134aef84fa 0x14c02a83309687 0x2d1e303862e968b 0x58a5a4c2ab04ad) (w 0x2d145a44b4b8092 0x46c2a38331065e 0x5840ff80ea9693 0x34003804902c6))) (q (q (w 0xcc419782ab04ae 0x2d3e4f4852e969b 0x3840b280270619 0x109c1ee8b3c96a3) (w 0x13ec3014b53884a 0x288c3884b558b2a 0x2d662e1860096af 0x2d6e2dc85910bf9)) (q (w 0xcbc151811704ad 0x1cc5474b5d865a 0x58c012815e951f 0xc2c1ba8b1496bf) (w 0xa8c2124b15861a 0xeb456c83d916c3 0x109c16683d896c7 0x26c15b4b658842))))) (q (q (q (q (w 0x2b645b183d9058e 0x109a15bcb65075a 0xf941ed8ad9059a 0x1342106c20d1642) (w 0x1c4428d865b0876 0x1fa441688210fbe 0x215c2c585090a5a 0x17a45958859011a)) (q (w 0x17ac4e685c90b82 0x109436986ed0b4e 0xa8c42f87330e72 0xcb40778251055e) (w 0x1b7c3aa820d0efe 0x219442183dd0d72 0xec41d783ad15b2 0x218442983370712))) (q (q (w 0x212c1a1884d05c2 0x1d543b7420d8696 0x1b7c19645e9866e 0xb8419b83dd0bd2) (w 0xd2c4258343109a 0x1dbe0b683868bd3 0x1fa636f83e10659 0xd0c42682e1066e)) (q (w 0x2132410c34b1096 0xc1a416c34307c2 0x15024e6c025004e 0x18ac39d4b2b8b82) (w 0x2cde3aa8b3696c7 0x212c367864510b9 0x2cc3bf4b678696 0x2da612b80130dc6)))) (q (q (q (w 0x1445b5c6df0efd 0x1f94185803116d2 0x17a4410882d16ce 0x212c42682e1041a) (w 0x214c427834b0686 0x8361a9833704b6 0x82c19b87550841 0xd0c5b5890c8bd3)) (q (w 0x1d5421282a315b2 0x1092410c20b066e 0x20b656c82a30eaa 0x208402889d7128a) (w 0x20862f4820b066e 0x275e325863f12ad 0x2d9e35c86bd12d9 0x1dfc2a986e313ad))) (q (q (w 0x1cca4ebc20b02be 0xa8c56c8abf0caa 0x82c1948755084a 0x20b2194c9d7075a) (w 0xcdc1a18329121a 0xca62f488210416 0xc9c2f4c05104a9 0x192c47f48218556)) (q (w 0x95402481630aa6 0x96c41082ab0416 0xcdc194834307c2 0xca417087e88653) (w 0xd0c4864329866e 0x275e3ab8a80905b 0x18c2528c2a514a1 0xb8c5284b698096)))))) (q (q (q (q (q (w 0xc46213830b0622 0x18725b6c649121d 0x288c3844b6f8052 0x1ac41844b718a36) (w 0x1b6c3184b738d36 0x1a6c358830c96eb 0x2de6154873296ef 0x180a5bdc3db084a)) (q (w 0x2ddc30e4b7d8986 0x1d9e3b3800496ff 0x181c5c0c6db0c5d 0x2e162e085429707) (w 0xcb25c3c34316d9 0x2e1a5b0c3dd16c2 0x1a5c57543298652 0x19144c64b878d32))) (q (q (w 0x41c44e4b898c92 0xfc45334b8b921e 0x1b3c119830c94cf 0x2e3e157832c971b) (w 0x1b7c37a83f10e66 0x1dfc15583309723 0x1b8c3bf4b9385c2 0x2e5e2328498972b)) (q (w 0xc325ccc6491249 0x17044ea4add95ba 0xca41a78b9893ab 0x2400381328653) (w 0x1efe3e087be9737 0x1dfa5cec2a30655 0x2daa5cfc6df14ce 0xca41064b6b87c2)))) (q (q (q (w 0x4c4006812e841b 0x4c61a7820c825f 0x83635c8509164d 0x23d2194c6df15f5) (w 0x4c41a58ba18c92 0x2e8e2d385fc8263 0x2e961da83a5050d 0x2e9e36480d5164d)) (q (w 0x2ea613d8281078d 0x2eae5d282a915f5 0x18b25d6c6ad0e65 0x2e742124baf8c0e) (w 0x142459c4b9d87ba 0x1e2e3e0878a9673 0x212a5d8c11302bd 0x21ea5d9c34b06a6))) (q (q (w 0x1f125dac9970732 0x1f1622184a11542 0x2a863a1874b133d 0x2ede325864912b9) (w 0x2ee617081131415 0x2eee44f81071221 0x2afc14383ed0e69 0x1ab4329871e977b)) (q (w 0xec4210830b0622 0x1cdc35087388623 0x21fc593899e8e6f 0xb414b82368e73) (w 0x18862748620977f 0x27a58fc04f163d 0x10d423a4bc1809e 0x19de32a867688eb))))) (q (q (q (q (w 0x1822238c43508e1 0x10d423746098872 0x146621b851888df 0x14c2226c4330899) (w 0x10cc22545318866 0x15262a685488897 0x19a2239c43508e5 0x194c33546698ca6)) (q (w 0xbb61c182ec8cd7 0x2ee25b5c35716d5 0x37c4d84bb986b6 0x90e10b82429363) (w 0x1162221c42b0885 0x193c3024459885a 0x87e10a821e8c0b 0x284a4d7c33b135d))) (q (q (w 0x1b344fe4a138d7e 0x48e0918a4093fb 0x29fa520c3651509 0xd8c5414a7f80d2) (w 0x2a163648acc9507 0x2b82554c6cb1551 0x7ec5824acd8d96 0x281e35f8a0695c3)) (q (w 0x2c9a57cc10715f1 0xeec5924b058d86 0x2ba619d8ae8964b 0x2a623f1c6e30fc5) (w 0x7d45b24a998ca6 0x26de19d89b6964f 0x2c3a52ec43514b9 0x1b3454e4b0f8b0a)))) (q (q (q (w 0x2d9620c8baa953b 0x2c8a15bc1f5056d 0x1d940024b238d96 0x163af80048ecb) (w 0x9e2058c7790161 0x1f4c25042798f32 0x1de63ea84a08ebf 0x12823ccc7d90941)) (q (w 0x201430244a18fba 0x1f4e40886948c0b 0x1bca34ac8130d29 0x207c37947d5903a) (w 0x1f4e41287d28de7 0x2c23c0c8010f01 0x1f043c440b19002 0x1d7e40c875e8f13))) (q (q (w 0x1de2002c81b0009 0x20543c647799036 0x1f0640a87cc8f1b 0x1f1a3c7c8090f1d) (w 0x202413c47c79012 0x1e66404879884f3 0x1f3a3e4c7f90f91 0x1fe43b247cd8ff2)) (q (w 0x1e4e3db87928ecb 0x1dda3c2c7b70f09 0x251400947778f6e 0x12ae25580128f6f) (w 0x4a21bc4370025 0x22ac00944338866 0x10a621480128f9f 0x4a21ac4350025)))))))) (q (q (q (q (q (q (q (w 0x129400944398872 0x12c62588012894b 0x4a3ecc8c70025 0x24ac00947dd9276) (w 0x200649780128ff3 0x4a402c9150025 0x25240094809929a 0x204e49980129023)) (q (w 0x4a40ac8fd0025 0x214c0094819927e 0x207649b80129037 0x12d2009c8e30025) (w 0x2c25a40118022 0x3e00784b48017 0x1812091c35d0245 0x1b3459244b58436))) (q (q (w 0x1f8e3f1832a8c0b 0x292240fc40916c9 0x1d4c591482586c6 0x22ae3728b4890a7) (w 0xc3456e8027046d 0x45c0868432918f 0xf3c083831891c7 0x2456371863091fb)) (q (w 0x1ebc18c492b849a 0x19a414e8720925f 0xb5615282d49267 0x29fc137828d0471) (w 0xb941864937849e 0x299c51f493b8452 0x1af435d8964927f 0xd041a488dc928b)))) (q (q (q (w 0x243c16c88fc9293 0x10d424b494d91ea 0x2926086811711c6 0x1b3417082270619) (w 0x23d432088ec9647 0x241c320890e964b 0x2b543718330920f 0x18dc3fc895705d2)) (q (w 0x255256ac3130c86 0x267a5a4c6410c8e 0x269a5b2c98f0c82 0x19044b54bab8daa) (w 0x19044ca4bc392ca 0x92c21b4bc58c6e 0x24cc38e4a7594ea 0x1aec35f88ec9267))) (q (q (w 0x239432188ec978f 0xb6458c89d09793 0x1f6258cc3cf0672 0x1baa5e5c117021a) (w 0x4340094bcd8e86 0x9343174bcf822e 0x2f4e1f2842497a3 0x109240fcba5103e)) (q (w 0x207c2104bd587ba 0x2f5e0188308903f 0xa941438aef05c6 0xc4421384210c0a) (w 0xc1c5df81a295df 0x14342858a9497b3 0x4fc571851c952b 0x132c14c866897b7))))) (q (q (q (q (w 0x1c7c390830917bb 0xbda5efc6a10d4e 0x29f65298a0d14fa 0x1c8c39082931499) (w 0x1db434787a2949b 0x1e8e37a87348edb 0x2bbe1d886cd15dd 0x2f8616682c7050d)) (q (w 0x2a925f1c6ab0a8d 0x173637b85cd0a26 0x2a9607982df0631 0xd5c09383df065d) (w 0x1e8a5f2c6e505c2 0x1e8a5f3c6dd0baa 0xf9c4444be98dba 0x3c409d4beb87c2))) (q (q (w 0xd5c3f24bed8192 0x2fc6265866897df 0x147c34986890631 0x1df43bd8a0d0f52) (w 0x1c825f9c0f70276 0xf9c5f44bf58df2 0x2425fbc7530baa 0x1c825fcc4c9059a)) (q (w 0x444024bfb8996 0x2aa5fec00b001e 0x8fc18d4bff810a 0x300e3a987a29803) (w 0x179a602c357065d 0x3dc18c4c0789de 0x302e0928a2a9813 0x1072606c57f0bcd)))) (q (q (q (w 0x9e43da4c0f87c2 0x1cea1e9c36d07a6 0x19443844c1187c2 0x1bc6378870c9827) (w 0x3056217842b0a35 0xc2a60bc753144d 0x1e8a60cc2e106ae 0x19346094c1b87e6)) (q (w 0xe361c686f08c9b 0x1bc636683b11831 0x289a609c3e1083d 0x1f9260ec6cd0762) (w 0x307e1ab86cd0762 0x267c610c7531249 0x3096230862c9847 0x10ca602c2e11809))) (q (q (w 0x3c3ee4c27806a 0x1cd2614c00b0022 0x1b946024c2b8eb2 0x2ff64918bfc985b) (w 0x30be3a68741124d 0xc6a1e8c3d10809 0x15942cf4c3181ee 0x30d62658a269867)) (q (w 0x152a61bc0110869 0x204a61cc73b1042 0x25dc008800b001e 0xf563da83d49877) (w 0x151a3dac6a90e75 0x30f637284630252 0x1c22285c50b0a35 0x28344dc851b0c1a)))))) (q (q (q (q (q (w 0x31065068520987f 0xadc59082b315b1 0x179a15bc1f5164e 0x196439844f189e2) (w 0x1ab41864b278caa 0x65e0cb80e49887 0x31162a586af0c61 0x30da623c57f1221)) (q (w 0x204261bc45b08c6 0x31264cd8011001e 0xe5c32f83b9080d 0xee62308542872f) (w 0x197e527844d092d 0x18c431682af04a9 0x126452785049897 0x182632b8608989b))) (q (q (w 0x313e24c80290921 0x147a226c44d0921 0xc2a628c5e3141e 0xacc33b4bd797ae) (w 0x31565f4881718a7 0x315e23181290a85 0x232a62cc515086d 0xaec1e84c5b8afe)) (q (w 0xf4660a892c8577 0x1b04330843f1355 0xcb221fc9b9141a 0xcb2330c24507e2) (w 0x196c38949ab848a 0x15fc2c2887498bb 0x317e2e585408b0b 0x1bac3438689187d)))) (q (q (q (w 0x1ff2630c7bb187f 0x1b4c3754c3f987e 0x319635e8b3898c7 0x1ffc38986790bbd) (w 0xe5438547ff904e 0x209e05f85188e17 0x16962d284a70b41 0x2332633c5af1109)) (q (w 0x2b9a634c5af0dba 0x13dc3004c6b83c6 0x282637c5c718db 0x13627382b1009a) (w 0xac26681990121 0x13405380a90522 0x1804301816502c6 0xae2a984ff00f2))) (q (q (w 0x22fc19e83e11181 0x13619b88d715de 0x364048c0670fb1 0x2f2c0ccc15f02c6) (w 0x22fc17086cd16a2 0xa4619b83491342 0x109c152860505a5 0x1aa430c46058762)) (q (w 0x109c332828d0e3e 0xf741eb8ba5050e 0x181445f833d1182 0x1d5c026802b0d96) (w 0xcdc46b82911186 0x35c048402b8aa6 0x2a3c5e5815f02c6 0x23041f088c2809b))))) (q (q (q (q (w 0x592048c33d0692 0x664302c07301c2 0x197c29886188333 0xa4c1468b73092e) (w 0x18041d684fb084e 0x2ce42d3875507b6 0x162c08c8053119a 0x3640a188690fb2)) (q (w 0x235c06388cb01be 0x230436b80ef0d72 0x22fc30281991796 0xeb459a45318aa6) (w 0x14c4577c75507b6 0x6645e589a11186 0x236c04888bf0c0a 0x154c19b88d70056))) (q (q (w 0x234c5c188d08057 0xa8c46c86390c82 0x10842128ad90552 0xcf446188bf0eaa) (w 0x1cc5e588c11342 0xcdc46b815f02ca 0x2b62048c02b0aa6 0x1cdc21084250552)) (q (w 0x233463285a70eaa 0x162c08c86d71186 0x21a43ec88c11342 0x37c06c8bcb01de) (w 0x22fc46586050332 0xac2a9833711ae 0x125a298c091018e 0x1ccc5ae80330c56)))) (q (q (q (w 0x1b7c3f481431796 0xdec1bb88d7127e 0x10945d4828f050e 0x13438088d70842) (w 0xd2446088c30eaa 0xcdc29882ef067a 0x246048802b0aa6 0x22fc19e83291181)) (q (w 0x10945d283b10552 0xa4446187570842 0x235c015809111b6 0x27a015c553066e) (w 0x6e419581bd09ce 0xd2405a88c307be 0x19c03c88bf0fb2 0x2d7c0af81630332))) (q (q (w 0x1f62048c3370226 0x18140cc810b0222 0x244460833d117e 0xae2a983370056) (w 0x246468864111b1 0x1d445c8409f8d9e 0x27c18588d71536 0x124a0a1c14105c2)) (q (w 0x17dc2f68b110c56 0x313a0ccc28104ae 0x1ccc39a862b0bd6 0x1b7c19682570332) (w 0x2c541e2828106f6 0x2b7418580350286 0x2f2c08b8149061a 0x154c0ff820b0282))))))) (q (q (q (q (q (q (w 0x23620a1c09f05c2 0x94c46981498c72 0x36407087d90333 0x1b7c49f833115ba) (w 0x50c04f82e111ae 0x230c4d08349117e 0xae19b802b0416 0x207a0a1c0490fb1)) (q (w 0x1dfa148c3e10dbe 0xb8458a8b8d1796 0x1a34388437b8d9e 0x232432388d889cf) (w 0x2302015c02b0a63 0xba40a145ed867a 0x2d7c197832b0287 0x196c30d481f8236))) (q (q (w 0x2c560248b689623 0x2f2c198804902c1 0x178c4fa852c966b 0x14ae279852a93eb) (w 0x15125aec5471199 0x16bc4668b698236 0x13cc4644b838b4e 0x2e9c3468b0e98e3)) (q (w 0x7f40f88869110a 0xe743468a9e961f 0x1ff450686c9174e 0x58a54fc57f0bc6) (w 0x207e372811b103e 0x1b5429484790a35 0x232440f88cd0a12 0x2c3c54f8869009a)))) (q (q (q (w 0x1ff43fd8a0d136a 0x2c3e2bf86c90bc6 0x147c44280c71761 0x207c46685090b5e) (w 0x31a42838b829763 0x7c44348885174e 0x15fc3648bb103fa 0x319e63388cc9763)) (q (w 0x179c639c4f511b1 0x2ec450687fd18eb 0x233c19b857f161e 0xa425d8c8cb0056) (w 0x31e646b8c778ea6 0x7c44428c691805 0x95a63cc5a718f2 0x18ae02a82af0c56))) (q (q (w 0x18ac63dc75315f5 0x1b9408d85470656 0x2ad42838509119a 0x21a457387fd141a) (w 0x31f64678c7903fa 0x13463fc6471191 0x236427a8a5910d2 0x236c63e881f119a)) (q (w 0xac46783371762 0x16046324a599196 0x58c43480c701de 0x232403c804d02ca) (w 0x1b5463c88d90c8e 0x136103881f119a 0x28240b18b5f0285 0x16bc44281131416))))) (q (q (q (q (w 0x233402688db161e 0x29644188207103e 0x232c01588cf066e 0x3740358164809b) (w 0x72c0ea88691062 0x7145e58113110a 0x95c04d81b88287 0x78437188851062)) (q (w 0x2dc434832f0396 0x1243ec80d7016a 0x58c0af8b5f0656 0x236240fc1c50286) (w 0x207c0268a598e92 0xf8419b802b119e 0x1341a488c2809b 0xecc5bd8b3c809b))) (q (q (w 0x2c3e0338436903f 0x8da026c04d0bd9 0x2ec4d889a90d9e 0x273418387d905ca) (w 0x29041d7815f008e 0x27d22f6c0df03fa 0x221428486d50b5e 0x46c0898143119a)) (q (w 0x1104285414381de 0x2543cd87870eca 0x6b41c680410126 0x28344dc843f035e) (w 0x200c3fe81670f16 0x178c05680c50512 0xc1c5c187d9046e 0xe9c4428831139a)))) (q (q (q (w 0x7a40fd83c90092 0xcc45c98161038a 0x26840a1815f065e 0x1b3446d857f0e82) (w 0x235c34b869d0d3e 0x233c46a88c51142 0x17b446180df0056 0x1b1c19b804d117e)) (q (w 0x1514466404191a2 0x2682049c5a70b5e 0x37c0b088c705c2 0x13445f85ed1186) (w 0x1064658041066e 0x298c0a1857f11b5 0x233c02089a10e9a 0x230c06f88cb0056))) (q (q (w 0xcdc02688bf0bda 0xb845c68bca8083 0x17b446180df1342 0x10419b804d117e) (w 0xb8456e8b9e812b 0x37c46b80951342 0x1b3c19b85ed1186 0x10602688bf0082)) (q (w 0x31a404985151199 0x1ac3ec40958b5e 0x57c0b2810b0222 0x4440b141ad83de) (w 0x1f620d7c06303de 0x6bc0d680e101b2 0x84c0358160835f 0x150a0f7cb5f01c2)))))) (q (q (q (q (q (w 0x2544668437168a 0x24e2d385af0126 0x147c283850916b9 0xe3659a8b45018e) (w 0x1e41bd8ad511a1 0x57c0b08a9d0426 0x28341c687d901b2 0x2e4c0498ae70ffa)) (q (w 0x1af40f188d70662 0x50c0f7888505c2 0xfe446788690b02 0xcdc4d08bb90dbe) (w 0xac465804d117e 0xac467874d0082 0x50e15482d28127 0xf6c103841f0e6e))) (q (q (w 0x305c46b866510a6 0x2443a986cd0762 0x27cc265859f0aca 0x7be36683b1182e) (w 0x78444281af1061 0x4640b141af8396 0x8343ec88cd00c6 0xdee06380e101b2)) (q (w 0xe3646685af1755 0x1ac44287d9021e 0x5940d680ef008e 0x2834103837b02be) (w 0x6b63fd89b50ffa 0x43c1bdc38d1109 0x2eaa1c6c0ef0216 0x1b3c185443f820e)))) (q (q (q (w 0x60431b83a111a2 0x151423085cb11a6 0x1b7428a8547018a 0x221404a843f119a) (w 0x57c460808103e2 0xb941c68b6b02c2 0xe2462e450b8fb2 0x8cc35883070c32)) (q (w 0x2442f6c6cf171a 0x232c35e88690b02 0x233c52c81ef11b6 0x13445f80931186) (w 0x26e40158041066e 0x4641bd46c78ffa 0x2c521bdc0ef0222 0x18f446986db0c0e))) (q (q (w 0x58403388c90122 0x26d4363850b06f6 0x7bc46d81ad0ff6 0x10443480931186) (w 0x233c02688bf1196 0x234a0d6c3370056 0x118c23688c90c7a 0x141c1bd86dd0a8e)) (q (w 0x83458287d9119a 0x6b406380e101b2 0x1ff43fd8a0d136a 0x7bc46d88cb10d2) (w 0x10404988c3119e 0xcdc015804d117e 0x233451588c8835b 0x221441885af09e6))))) (q (q (q (q (w 0x169c0b183e3040e 0x142e638883089e7 0x13ce279806300ce 0x7c444246c786f6) (w 0x25606c809502be 0x58410380730a15 0x2543ec80e116be 0x81c6398830812b)) (q (w 0x6bc0d685810bce 0x22fc52c804110d2 0x232c04988c3009a 0x1e1e19b802b119e) (w 0x594302806b0a15 0xe343ec80e10f0e 0x179c57386c7012a 0x21a40d78581035a))) (q (q (w 0x230c52c88cb0082 0x233c02688bf0126 0x17b21c6c3370056 0x43c633450b81c2) (w 0x46463345ed8216 0x142c2f687d90222 0x236c35e85810122 0x232c0d68ae703de)) (q (w 0x29640208869035e 0x13445f80931186 0x26e419b802b119e 0x2520f7c38d0fd6) (w 0x2b9c2f381ef09e6 0x230c52c8581035a 0x10443481af0126 0x233c19b804d117e)))) (q (q (q (w 0x592020c8cb0056 0x2682026c15f008e 0x19aa049c8c31772 0x2ddc01b861f099e) (w 0x2443678233088e 0xec41d68073066e 0x22145dc89a11186 0x154446788cd0b5e)) (q (w 0x24204ac02b0082 0xcdc04a83070466 0x1b3c1198b7e812b 0x283428d843b0122) (w 0x1af436a852d0fd6 0x56c07780950a12 0x154446688cb066e 0x221204ac0730082))) (q (q (w 0xfe40f88355087e 0x154446688cb026a 0x2e3404841ad8082 0x6b446189a105c2) (w 0x147c05780050f62 0x1fec0218a0d136a 0x27d42f18a150ffa 0x142435e88c51142)) (q (w 0x154446686d51196 0x233c0208a5905de 0x71400a83370056 0x7c40494043812a) (w 0x25402185af110a 0x1544466802b119e 0x7f45ec40438082 0x268418388c30466))))))))) (q (q (q (q (q (q (q (q (w 0x236c4348a63077a 0x10c2bb857f0b02 0x232c01588cf066e 0x26844f988c28087) (w 0x160446d886914c6 0x233c46585770afe 0x1252049c3370056 0x146c2ef843b09d6)) (q (w 0x26d42d78a0d0ff6 0x14c1bd88850fd6 0x1af4033815b0222 0x1ffc46c40958a12) (w 0x142435e852d0fda 0x236c1c48a590daa 0x1f0c22140af8762 0x34c25e81ad8eb6))) (q (q (w 0x26e4411851f0e26 0x7842f187fd141a 0x4240ad80791062 0x231445080af01de) (w 0x296428486bd08ee 0x2be1d888db0712 0x13d4069c9bb0e25 0x78426888d90cb6)) (q (w 0x5e4418808d0022 0x12342478079013a 0x22140ad81c1037a 0x169c2d785ed07b6) (w 0x21a446d85a5015e 0x2b741c483b115b2 0x182c367830b1362 0xb9405686bd11ae)))) (q (q (q (w 0x233452c80950fb2 0x24446788cb0aa2 0x10404980431182 0x2daa046c3370056) (w 0x2543ec808d021a 0x29642a888cd1196 0xcdc01588cf0082 0x12046c0930086)) (q (w 0x1ec428d851f003e 0x4143fe8355141a 0x27d42f181070202 0x7140f888850b5e) (w 0x231445083f9011a 0x232c28486bd026a 0xbbc2a888cd0daa 0xac467804114b2))) (q (q (w 0x2ee444240058126 0x2b72046c8cd0b5e 0xb8446b8b9f013e 0x1446189a11796) (w 0x178a002c3370086 0x29644d081e3011a 0x160428f8a0d0ffa 0xac46780df10d2)) (q (w 0x154446685090d7a 0x10400280c71196 0x2a45fc80a68087 0x20c44428495012e) (w 0x113c0f081cb09d6 0x21a429485e30bbe 0x20c40f08c74811b 0x22141f381c1012e))))) (q (q (q (q (w 0x230c04685a70b5e 0x28344da87fd0086 0x1f642c0851f0fbe 0x38406f80d910d2) (w 0x31c0a9814702aa 0xac4678a59000a 0x1b5446585090d7a 0x160208551119a)) (q (w 0x122c30f864111a1 0x303c055829d052a 0xb34043807311b2 0x1cec14387d90c42) (w 0xb9c174804f055a 0x704356869f0d62 0x7c40898a0b1412 0x16bc5f586df110a))) (q (q (w 0x233446788d70b4e 0x95a021c8c10aa2 0x6e419782ad0dc6 0x72c44283df0656) (w 0x35c05a80b710d2 0x66419540938fb2 0x66402b409787be 0x2f8404480aa813b)) (q (w 0x26419583d7050e 0x754418809d009e 0x24c0468097110a 0x113c27584950066) (w 0x1ff429485e30bbe 0x147c3ef8a0d136a 0x235c063814702aa 0x1b5446585090d7a)))) (q (q (q (w 0xcba044c551119a 0x24e371808d87c2 0x24fa04bc3b710d1 0xba446b825704f6) (w 0xba404987e90fb2 0x22404a8bcb0fb2 0x24e4658551119a 0x125416384e30141)) (q (w 0x10ec27580a70156 0x20c428d85df010a 0x75450687fb10d2 0x22143f589b501aa) (w 0x44c2968c6513ea 0x24c039815b01de 0x142435e8089012a 0x154446686d51196))) (q (q (w 0x283455a4089917e 0x7f42f188690ffa 0x233c0218089038a 0x232c2a888cd0a12) (w 0x1082021c8c1117e 0xf841db81fd0ea6 0x15fc2c088db10d2 0x230c4608a590086)) (q (w 0x1445f8349067a 0xac46783371196 0x1f62002cc7f0082 0x1446c404185d2) (w 0x10e62d88da800b 0x2260eb85af0bc9 0x2e3a049c6070c31 0x36c3ec40958566)))))) (q (q (q (q (q (w 0x27627286768133 0x9443388bad0fd1 0x2cc02887d8814f 0x107a054c32f065a) (w 0xd4446140ad8526 0x1cd404a8abe815f 0x2122080ca670e6e 0x1072057c005015e)) (q (w 0x22fa0a9c1f517c2 0x14424834d013e 0x94431c88d2813f 0x1fa446c88d715b2) (w 0x230417080af066e 0x21241a688bf068a 0x2a460c4199800a 0x66404f82e117ae))) (q (q (w 0x22fc46083e10dbe 0xcdc057834d068a 0x95a04fc0051092 0x38c04c40af8546) (w 0x157c2b1851e8133 0x85c10c83168333 0x6e607f852e835f 0x1b540f1c3450dd5)) (q (w 0x24e4320894683df 0xab63208938852b 0x1af4163c34d0dd5 0x10841bf8a50862f) (w 0x1b0c60a4355884e 0xb94613437b8afe 0x6e21c6c3070616 0xef636c842f085a)))) (q (q (q (w 0x2ad4245ca5505ed 0x251a247c6bf01aa 0xad40e044bd8e92 0x123c49644d18e6e) (w 0x10bc1c483b710e2 0x15ac4f3833d05b2 0x8cc33444f39296 0xc1c17282990852)) (q (w 0x38421445638616 0x1c942b180d90bc7 0x13cc47083650762 0x252c2b58573094e) (w 0x158e25e86ea89e7 0x17b647085e5867a 0x252c27986b70d9a 0x1ae437544f38dae))) (q (q (w 0xcf4310c7410c3f 0xa523c3c6d70d8f 0x1b1c470478b8d9e 0x1e2e36b878b0d8f) (w 0x13ca3d8c3691189 0x2d449d47878f0e 0x14414850b0852 0x15fc3108a690686)) (q (w 0x1d0435c86d706f6 0x16bc0e589f48a17 0x24b23f6c1070f87 0x13cc3c582950a16) (w 0x13ce3c388e106ca 0x10a405a80bb02bd 0x1baa285c3650c0a 0x191c4a347878dae))))) (q (q (q (q (w 0x154c3ffc9290f17 0x15ac2b785fd1047 0x13cc49a87550416 0x1cfc4a344f391f6) (w 0x231e525894b1063 0x1bac066873d10e2 0x10ac21787df0a42 0x268635e856b0ae6)) (q (w 0x1cf42b58573118d 0x222c0e38bf2918f 0x1b7439a83c907ce 0x1cf435e83450b16) (w 0x28e44a549bb819a 0x1cf446388711376 0x24c42b5856f0ae6 0xd144d089b5077a))) (q (q (w 0x1b5c35e86eb0dae 0x26ba463c92d068a 0x1f7c3b887730e0a 0x24b406885210fce) (w 0x1b5c218842b085e 0x231c47086bf05b2 0x268647d84f310a2 0xe2439086cb0529)) (q (w 0x14843f38771135e 0x1afc215842f01a2 0x1cf44d0894b125a 0x231c470856b0ae6) (w 0x15ce47d84f310a2 0x15cc18bc3171259 0x23ec36b88c711c2 0x1882279c4f310a2)))) (q (q (q (w 0x29bc49645738dae 0x190c49c48c78dae 0x26ee35e892c9343 0x1e1a504c7510e39) (w 0x251c3a58a2b8682 0x190c4944a9d9376 0x244c54e88fa95ab 0x28aa279c4f3153b)) (q (w 0x2d763a18b358d72 0x276e217842d13b5 0x18b25bdc6211269 0x2e0e36d866f08ba) (w 0x2e3e46286451271 0x2eb61b38229060d 0x1baa5d8c649128d 0x1b846124bcb8682))) (q (q (w 0x2fe63a5894697b3 0x1c460cc64b1189 0x3176365871c98b7 0x3052633c2610c5d) (w 0x1af436b89db13d2 0x44005842893b7 0x3056223849293d3 0x55c30084dd0381)) (q (w 0x2c21085c7028a 0xe744a585950eae 0x238416c833d05ee 0x3841bc837f0ee2) (w 0x5fc0c188710fce 0x2d40c98a2d0852 0x10ac2178943018e 0x55e10586bd0aee))))))) (q (q (q (q (q (q (w 0xda40c9cbb11189 0x252c3ab84210b8f 0x1f9c3b882f7073a 0xb6419e80d5145a) (w 0x1af42bb842b085e 0x17c40b24a2d8416 0x23841b28421139a 0x60c1bc837f145a)) (q (w 0xd52516c20b10e2 0x27341838a410be2 0x6560ca820b06ca 0x238419e88310dd5) (w 0x28b42cc894b032a 0x1af436b89430852 0x276c445419582ae 0x1524637893106ab))) (q (q (w 0x1bac39e864b1252 0x57c3d886bd0dae 0x250c00888230416 0x1ec605d892d0aee) (w 0xe74516c0d505ed 0x16542cb894b10e2 0x1af43f387710f62 0x146c19e82d9125a)) (q (w 0x1af42bb842b085e 0x1b3c49d47b1925a 0x190c04089391483 0x24c44ed888b056e) (w 0x154c2a785f11252 0x23841b2815b02be 0x65400480bb0f62 0x15dc4a1820b02ae)))) (q (q (q (w 0x1d4c1884081925a 0x7c40b585a10d9a 0x24b42bb89db1116 0xc2a0abc365016a) (w 0x16840c086cd074a 0x154428581fd03e2 0x1e2c49481571262 0x30405a808106ca)) (q (w 0x24b435e85e482af 0x24f20cac9350dae 0x55c2f642b78c7e 0x1af404089350dae) (w 0xebc0c14157925a 0x89c5c7431186f2 0xd9418883070466 0x10a40ca88e101c2))) (q (q (w 0x5fa040c08102ae 0x312a0abc1fd03e2 0x24e437084610c0e 0x18fc3228929127a) (w 0x2020cac8c50c96 0x20654e88fb09e6 0x57a285c3b70e45 0x55a2d0c36903e2)) (q (w 0x17960b081650176 0x17922f6c07d02c1 0x5922f2c36900fa 0x55e214815700e6) (w 0x24a22f8c58107a1 0x2ec214815718b6 0x18d20abc15f02ca 0x1b8451046358cde))))) (q (q (q (q (w 0x288625e89348f63 0x4540bf4b8f8a9e 0x2d421480dd16be 0x6541b48b8f02ae) (w 0x23ec36b84f30dd6 0x1b5c2b14b8f953a 0x82c49a88fb0ac7 0x55a5c7ca9d171e)) (q (w 0x27e20abc20b0b8e 0x17f40ab85a7018e 0x10ac216820b1046 0x171e34b89e682af) (w 0x1bac39e81571441 0x13cc5c78931125a 0x20454e88fb0dae 0x55e05a85e28103))) (q (q (w 0x2eb4367893b0621 0x56c03e8ad48bc7 0xc440c080bb03e2 0x178c49c8379075e) (w 0x222c2bf89da8303 0x154c0f88931126a 0x1f42f2815b0aa2 0x89c21480bb15aa)) (q (w 0x24e44968181060e 0x10a20c0c1570bc6 0xc2c18382e5044e 0x6044a586cd0762) (w 0x1419e88e102ae 0x23ec04083370686 0x164dd8a9d09e6 0x2061148363060d)))) (q (q (q (w 0x24d447d83450ac5 0xb8c172818313ae 0x21444dd830f0d5a 0xec436684f3000a) (w 0x60632288c482af 0x6022b1c429044e 0x304185818186c6 0xec436689390ac6)) (q (w 0x158c04081928ac7 0x7ba0abc3b102ae 0x6542b1c9311062 0x1442889bb0452) (w 0xa540ab894b11f6 0xc440c083068bc7 0x18dc49c41819272 0x1ec42a68b7a8bcb))) (q (q (w 0x252c36b85e5127a 0xd144d089290ac6 0x30c05d85e59296 0x6520c0c9bb0302) (w 0x178c0c083110102 0x214447d84f302ae 0xd8c0ca4831800a 0x1b3c41880c1061a)) (q (w 0x13cc0ab85e30302 0x158c002885111f6 0x21444dd81571296 0x1792060c8fb000a) (w 0x1a7436686cf0362 0x1cf41b18bd70842 0x6e43758931032a 0x1f7c1c1837f136a)))))) (q (q (q (q (q (w 0x38c290818302fe 0x2d42148311125a 0x10b44dd80c1018e 0x1b5c279842b085e) (w 0x23ec0028851068a 0x55e627844c8183 0x1b2c37a83b50e3d 0x1cd41ed81818cca)) (q (w 0x252c37a86dd0b82 0x12f449a89470e7e 0xc4639e82951286 0xe0e35f870307a1) (w 0x24d2226c9af1259 0x12f439088710b32 0x1e7422683890736 0xe0c4a586f30d96))) (q (q (w 0xc6437683730542 0x1ebc3b88a0d0fa6 0x6e407f87f10fd6 0x1cf4188893115d2) (w 0x2504454842f085a 0xd1436b849f0862 0x23ec16c800510a2 0xa5406088e10d7e)) (q (w 0x1b5c06088e1062e 0x30647d800510a2 0x1d0c188c3450f0d 0x1bd454043178d72) (w 0x11361a288c68707 0x23ea279c92f0fe1 0x145fc8851089a 0xc42002c0c11226)))) (q (q (q (w 0x137c2a340c18d7a 0xa94539444d8a8a 0x137e4a18421084e 0xb6407b833b0631) (w 0x178e1e484248ac7 0x17962a080530a89 0x75e1e781d70809 0x10bc36480d10a41)) (q (w 0x314c39a44058856 0x15dc1e846f38e62 0x1b1419c82f68f3b 0xda4138483185b2) (w 0x27e449648a980ca 0x24be4f988e0918f 0x10bc06689f70779 0x1af43c349418856))) (q (q (w 0x181c1278b749343 0x231449c89d788ca 0x19243208929127a 0x251c4edc6470c72) (w 0x10144964005800a 0x283437a8a8111c2 0x10b421781b90fd6 0x19a24fbc7510dae)) (q (w 0x2df43914a738d96 0x1d5c10585fc953b 0x1f4e16c87d295ab 0x302a574c6b90f0d) (w 0x31c4634b7b8b86 0x2df616c82f6918f 0x58c0ae836501d5 0x17ee27d85fa971f))))) (q (q (q (q (w 0x2eb627d84450925 0x2fe610283af033d 0x244c3a189f71295 0x101406388e117f2) (w 0x21c4506879d0a42 0x1af44a087eb03de 0x1534498892d0372 0x14215842f085a)) (q (w 0x10163ff88fb0dae 0x1016202882310a1 0x17f23cec64b1251 0x145406247ff8b82) (w 0x208e08780d905ca 0x27de2a48a71001d 0x10924f4c00f13d1 0x27a2155c26b0556))) (q (q (w 0x2eb44fb49e99286 0x27de033811908c6 0x186c538c29f0cd5 0x302e27b849a975b) (w 0x2eb4354858f0ae9 0x38411980370c3a 0x208c28985b90852 0x302c4f486cf000a)) (q (w 0x208e202894713b6 0xb9428b86db0d69 0x2a5c11986f70852 0x208c23a86070c3a) (w 0x1b3c4a189e9092e 0x10144a389db1816 0x208c27d849a9047 0x19244624823880a)))) (q (q (q (w 0x302e1868367175b 0xb9460582291759 0x208c223842901b2 0x208e4a389db0d9e) (w 0x251c411807d1759 0x252c2cc8bf89047 0x1d2c39f88711226 0x1447d81ef1282)) (q (w 0x244a4a0c6bd128e 0x6543a5893b06c6 0x251c36b800d0dd6 0x1af447d83450d9e) (w 0x18720cac9411262 0x111c49e89418c0e 0x276c21486390466 0x251c0ca89db8d9e))) (q (q (w 0x27520cac82310a2 0x276c49880b30172 0x14843ef89b50372 0x10b435e8195018e) (w 0x101436b842b085e 0x23ec4118851128e 0x16e453b4195925a 0x251c0ca82ac880b)) (q (w 0x6543238928832b 0x1e3c3ea4195928e 0xc3208649043e 0x1c144a38003893e) (w 0xbdc375836f0516 0x1f7c3b887731426 0x10bc06385210fce 0xb6436b84310856)))))))) (q (q (q (q (q (q (q (w 0x24b447086bf067a 0x10bc245852086df 0x16fc4f4449f8856 0x1d2c53047058b72) (w 0x23ec0ca88e10dae 0x1cfc375478f928e 0xedc4edc94b1047 0xcf436b8005033e)) (q (w 0x6541b788e10d7e 0x1e3c489894711f6 0x142cc89da800b 0x1afc47d833d0dae) (w 0x164a3819511c2 0x1dc43b980031425 0x1f7c1ce838f0736 0x354290849f0fce))) (q (q (w 0x1b5c218842b085e 0xe35f833d05b2 0xc43882050009 0x24b44a3878f1226) (w 0xe0ca88e111f6 0x162dd86fb0ae9 0x1c920cac07d0931 0xa74335436f8dea)) (q (w 0xe6e1468acc871f 0x1baa24fc5150f61 0x1d240f1478f8e9a 0x1b5c0018935128e) (w 0x186a4edc9bb11f6 0x1c42144bad843a 0x11c42a04c0b80ca 0x28860018a2098a7)))) (q (q (q (w 0x108449881f106a9 0x159454183db17d2 0x132c494859f00fa 0x250c3a98c170f16) (w 0x231419b89db10a2 0x244c1d886cd0686 0x1bac19e88e10682 0x24b435e85771442)) (q (w 0xd5647d86d70006 0x24e449e82290125 0x251c38b86410c72 0x8a414a40938d9a) (w 0xd0c46283370612 0xd0448983b10d9a 0x2884375833d11c2 0x23ec36b892d0d7a))) (q (q (w 0x1c7c0fe84de8f17 0x1e2c35682e306aa 0x214436683b10126 0xd0c462833713b6) (w 0xcf447083411226 0x24b435e8a210dd6 0xa52049c8fb0dae 0xebc06f83558102)) (q (w 0x244c47080930b4a 0xd0c1a0833d118a 0x24b435e8a210dd6 0x214447d86d70006) (w 0x93c137409393b6 0x18e4114893d09bf 0x302c2148947055a 0x21441b380d901c2))))) (q (q (q (q (w 0xd561aa878b93b6 0x1b3c139893b1815 0x1e2c14a83670452 0x250c1aa8ad9058a) (w 0x18821aac9db10a2 0x24d41aa89130682 0x252c47d86d70006 0x23141a1862086ab)) (q (w 0x1b5c001893506aa 0x1b5c363894b11f6 0xc49a894b11f6 0x28342f8892c86ab) (w 0x26ec3c388fa8be3 0xcf449789128d8f 0x24c47d86c70682 0xc49a84bd06aa))) (q (q (w 0x24e31c893c8007 0xd5628985cb0a89 0x1184049c093128d 0x1ec415b46c7892e) (w 0x19c46284290a2a 0xc08d86c700fa 0x1b1e2898544856f 0x1b9427d89e90e0a)) (q (w 0x18fc46247058006 0x125c230893d06c2 0x1b1a3c5c00300e6 0x130c2f089e90b4e) (w 0x21c4496861b0b02 0x71406380dd0062 0x24d43c5816302c2 0x125c27584d70e0a)))) (q (q (q (w 0x10ac15b80730936 0xade00186e50236 0xcc419582e714a1 0x9341b0826f04e2) (w 0x18f4325893d118a 0x2cda2f0c0031286 0x46c2f047058dea 0xadc49480030dca)) (q (w 0x187401384288bc3 0x1a7c35882e90092 0x1e2e001832f0656 0xcc247dc3611831) (w 0x23141268c0b05d2 0xc31e864b127a 0x24a42f0811b125f 0x23ec00186e5056e))) (q (q (w 0xade00182b71252 0xc2f0c3610325 0x24e636a8a6091f7 0x276e3a682b71262) (w 0xc2d78bb91115 0x8a4463830c93d3 0x27a4375834f118a 0x276c47082e10d9e)) (q (w 0xc215842d0e9a 0xadc49886d511f6 0x14a42f887ea918f 0x1b3c4d889e910e2) (w 0xc217842d05c2 0x17c649a82b71262 0x3bc1f1c78b07c5 0x26d42d7852f1116)))))) (q (q (q (q (q (w 0x1f7c4fc86df07c2 0x10bc2168ab501aa 0x1b5447d80030856 0xf8a3c5c2b71262) (w 0x222c5f586df0226 0x24c400183130b5e 0x8a1f1c8fb056e 0x15dc4a58429076e)) (q (w 0x146c1bd8047021a 0x27e4063815f02ca 0x10ac3c5887103fa 0x17c447088fb0006) (w 0xf8c29487eb141a 0x10b436a88c71226 0x10bc15b8931126a 0x9340494023925a))) (q (q (w 0xac1f1c22b04de 0x43421486eb0262 0x17c636a8003022e 0xc245cf829d0c35) (w 0x238417086cf0452 0x1bac53081310056 0x82c48980031286 0x1b5447d85f102c6)) (q (w 0x17c601182b71262 0x18f449786e31279 0x4c4015807d1252 0x1b5447d80030dd6) (w 0x17c401182b71262 0x2314039879c8057 0x11c0868c0b0852 0xae00185f10056)))) (q (q (q (w 0x8ac15bc24d04dd 0x192c31e88c5127a 0x82c14845f18006 0x1d2c39f89131296) (w 0x251c39e80031286 0x19c0b1478b91f6 0xaa445c1170f3b 0x8e4dd80230f16)) (q (w 0x17c449a85531251 0x26ec0a586eb097a 0xc08b810d0852 0xf8c462402b829a) (w 0x21c453188e10696 0xf441bd85811296 0x24a42a98935125a 0x28340a581470be2))) (q (q (w 0x24c4217852f0fd6 0x26ec077842d0236 0xc08b810d0852 0x1b54011802b029a) (w 0x8e001811b1262 0xc4a18a670fc5 0xcc434f861c8057 0x1afc375414d844a)) (q (w 0x9340a6802a86f7 0xc371802306c2 0xcd2011c1930c0e 0x8c049402b8dca) (w 0x1baa011c947055a 0xf84195414d8daa 0xab612683308327 0xf46014803302c1))))) (q (q (q (q (w 0x289a1f1c51513a9 0xacc14340ad815a 0x894198832b05ce 0x10a60018943049a) (w 0x10a41748c0b04dd 0x2314126862f0662 0x1b8c01188e31762 0x24a2214c6070006)) (q (w 0x10a401484470be2 0x1b3c18640238046 0x364186442985c2 0x24a25ec6cf0452) (w 0x1f40b140238046 0x8e01182948127 0x8a14ac5c10e61 0x2c02011c0030bc2))) (q (q (w 0xd4437545e18dbe 0x1b7c1f983348be3 0xd6411484288f17 0x231e0b8838690e3) (w 0x2002470c07504dd 0x25a4007800b0022 0x1a5c1ba832c91c7 0xa3c1d38ad9078a)) (q (w 0xc361708307061a 0x150c2a2846d18b1 0xb8c18443c58dc2 0xb1451848fb8452) (w 0x24a6371832c9227 0x160455a81cb1571 0x24be36d862c925b 0x18ca3b4c6e30ed1)))) (q (q (q (w 0x181c49546338db6 0x24d60f38a929263 0x2c00780111035 0x144c202494390c2) (w 0x1d445a044058b1e 0x3a4a5c6ab0d4a 0x26524d8c4f709f6 0xca24ddc63d0c8e)) (q (w 0xdd4143432994ce 0x1c8438e829d13b7 0x2886068896a93d3 0x28c64cd800b1891) (w 0x2a4e36e851318bd 0x2ae635e86d50be1 0x1b411182cb04d9 0x2ca62308b289603))) (q (q (w 0x2edc5c4863f132a 0x46c2a785429763 0xad427486769773 0x2d863568b60856b) (w 0x1d542108b3d103e 0x207e36f835f07c2 0x194038893b0f9d 0x228443888b49817)) (q (w 0x2ce260cc63f0c6e 0x2e32624c0c70aee 0x45c08687cf01c2 0xf744d54c5985c2) (w 0x1f6e09487da9357 0x1f3a5dcc5c11771 0xcc40708c5b8496 0xb8462c8871097a))))))) (q (q (q (q (q (w 0xd640708b2298b3 0x45c08687ce98bf 0x31c631b88b698d3 0x31a41138071056e) (w 0xd6436f8c59116a 0xcc41268c7098e7 0x316445a82e118e6 0x1f3a62cc3590dbe)) (q (w 0xe02638c0d901c2 0x88411482870c12 0x100a182c8b9060a 0x76c1cc874318c2) (w 0xe062c586bd06a2 0x22f41c08b6b114d 0xf2436786cd116a 0xd445e6438190ce))) (q (q (w 0xeec56c88bd114e 0xfac14383810612 0x36c45786bd060a 0x316442388b90172) (w 0x22dc369877f1726 0xd641708331049a 0xa3c1c08bd6860b 0x22bc13983eb050e)) (q (w 0x1f3c11380e3004a 0x2e4c3bf824b060a 0xd6417088b90662 0x9ba182cc59108e) (w 0x299a1c0c227004a 0x1f3c023826f0442 0xd6445c83270702 0x18e445d43278166)))) (q (q (q (w 0xc9c196824d116e 0xc161ac82e1060a 0xc12193c2a504d5 0x306445b43058dbe) (w 0xfcc1968381849a 0xc141ac82e10dbe 0x2a6c5e688bc9833 0x21c445a86bb1172)) (q (w 0x211c36a8351060a 0x2ec09646bb98b2 0xcb41c38bcd8496 0x8845cf8a67050e) (w 0x1aec18583070d32 0xc141ac82e11172 0x316460c86df0a4e 0xd6417086df0cc2))) (q (q (w 0x1f3c113826a8cc3 0x2e4c1968121054a 0x1b941ac87db048a 0xc3413546bb85c2) (w 0x4843e782271646 0x1f6c18288b90662 0x1aec17086e506b2 0xc1433088b10702)) (q (w 0xcb405d8c5a861b 0xa1c1eb83870efe 0x1a5c34c82270442 0x22e456c830b060e) (w 0x229c182835905c2 0x9143f44305861a 0xd6418688a7060a 0x9445a3430585c2))))) (q (q (q (q (w 0xe0635e88ae861b 0x22ea330c63f116d 0x1f6e45086bb8c92 0xe043754305860a) (w 0x2c8e55f86b48703 0x4fa5a3c73f1175 0x31c41c64c1980be 0x190445d438d9536)) (q (w 0x924127838c98b3 0x1f4303826f0c3a 0x191c31c88ad116e 0x316445a82291176) (w 0xe363ed86cd1172 0xe361c683670fb5 0x22b462dc6471175 0x31ce3a588ba98c3))) (q (q (w 0xd1436b86bd0dd6 0xc14452838d108e 0x9241354c75915e 0x8a447d82871226) (w 0x18e445088b706c6 0x22e433288bb0c92 0x1f6a63cc3b10d9a 0x1c7c35486190452)) (q (w 0xec43a886cd18f2 0x22d263acc75114e 0x31d663a8c7998b2 0x108263ec22f1599) (w 0xf245f34c7f83e2 0x2f9e61881af1106 0xc1445286d70701 0x86410b8be68703)))) (q (q (q (w 0x32063a488ba97cf 0xe02641c6db15f5 0x31d445988bb0e92 0xd141c688468703) (w 0xe0618288a50702 0xe3635a86290a95 0x9aa314c6071849 0xaa44e04c258442)) (q (w 0x3216263844a98eb 0x321e39d86ab0a95 0x2ba2644c57f13a5 0xe0445e8c8b8e86) (w 0x323618288a50682 0x302a647c6db0e69 0x13940074c0b98e2 0x324636d8c4a98e3))) (q (q (w 0xc14649c7871149 0xe0445e873f0d72 0x131c54c4c959176 0x22d264bc6190c3a) (w 0x8a464b4c998c82 0x1f463c86cf0c0e 0x211c4508c5b115a 0x325419b83450686)) (w 0x32561c08305114a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1013430877135978650),(5,1053962173398220933),(7,1053962173398220935),(8,1053962173398220947),(9,810728206269186100),(17,1253443),(21,7932955736241568268438),(32,6752314567678965612584),(33,1134999471584419880),(38,7969822190145161560199),(64,8449478083853298245780),(68,106390194929467234999345183),(70,9076667380160534036630),(72,15302197288),(73,65289410679062857581273238),(74,9076874545743393079471),(75,9334921799940239065116),(76,6678478045741919027240),(78,131407076384942),(79,11274756136),(83,633899657575286061690445553839),(84,4989943235330579381132507864924200),(86,633901773675085733208218075309),(87,1035925232349929606),(88,129660319644891343849947155),(96,70374448881689),(105,2596457949340068861777887034310688),(128,633899657686097127223294574764),(145,869295344739147911),(151,963870386419859607),(152,15099961385),(156,2352987320683521356116354364768264),(161,1076457629264707728),(164,11275132968),(166,70376529518648),(169,579414276066963901516975693969),(171,8412688189493968707782),(185,9224371956933029240979),(192,1153060608197271725),(201,869295895434543254),(202,7969930299079226892441),(203,8154186043692512592004),(204,12544308439912179998740),(214,2028429149014349121198275170451460),(215,11437512784544570728483),(220,103367511400510442147602457),(221,67101249760377172994998414),(228,792320313167218020418930860061),(235,792320314347832159134479155231),(241,576525631274541081),(247,576524529816756249),(262,12544348967910376710164),(271,10773348923201055662084),(289,10847144907794660253702),(305,833265998501306502),(316,14794766160564486242338),(328,77380587561785992240619680),(330,9445859000902037020887),(341,633883637574105655484173549728),(342,74357461130824696754151574),(346,16040902799),(347,8523224525001905701000),(349,792320313167200001071075549201),(355,576525631274524697),(362,864796143695265936),(374,100067639189659),(377,11363464596172608667668),(382,3514653),(386,12282404899),(387,846777897163456660),(390,9076870067985376010415),(392,70376529256473),(394,11437260579666835849238),(395,68723839262745),(398,11437841544018766643222),(403,7047484994707095077028),(404,9445872507302603841708),(405,855785096552431766),(409,2892057),(419,38690238328064460303278105),(426,1108005919353659542),(439,1139544861982818492),(445,70376663482421),(448,16980025379),(449,1153060607928737949),(450,9076897086833086128283),(454,41543364945228100351551489284221845654),(455,138554371571901),(459,21270183520995355088369917749562286112),(461,1139536614974169261),(467,1053946228801650845),(469,1139539361270186141),(476,8523395679932774949014),(478,1540278905813262361),(481,9298023808193998979227),(482,8523395679932774531204),(488,7969880750134456926341),(489,262462633466178950501803245598),(490,14757679017633627095070),(492,1053948428495978655),(493,128655814025388),(497,1013428677843796115),(514,1139534415481462938),(532,8449437548707872800916),(537,108311694327940),(538,109411205955716),(539,116008275722372),(540,124804368744580),(543,12617996332616766644255),(545,11953940561512800755716),(549,112163609419908),(550,9076770979996205965462),(556,12027736546106405347334),(567,963883583378350214),(568,1035941177416278150),(569,1035945575462789254),(570,1035945575865442438),(581,103065206037019005284663316),(583,240186060320566859056284057629),(591,8523368657784314970259),(592,15053020595190753755202),(594,112709740839044),(597,113809252466820),(600,120406322233476),(602,1837524729771876418),(606,69217792390006045798506643),(616,77379443665485141428658326),(623,8523224517304988532871),(627,114852565071885135562563644),(632,106390194929469983576817681),(633,103669742742809814099181590),(645,9445872506202152771741),(652,119861130453138),(654,1531274456545656852),(658,2596435660676373731903298160820244),(661,2596388618048002001252447514968081),(664,13423149096),(673,999917878962077846),(676,1013428127551529110),(689,93696104730988573517668377),(697,68725986754615),(706,85770296369245),(720,65289115463598185789964436),(722,138553499295900),(739,1139546510176297148),(742,1139531116677685405),(752,1126030763625996447),(753,9445602261634255159359),(754,9076798002144061571207),(756,819750800968704151),(758,65289410679062857111486612),(760,576525631274623001),(765,68010268698602297154412704),(770,65289410679069454651039877),(772,15436906723),(781,129757741613220),(783,70377133752376),(784,68727396376632),(788,9076870067985376272585),(789,131404995559591),(793,130857387475110),(794,9076838540037729075366),(806,14020102025498824892508),(814,1026920778988101686),(815,8412688185645274824836),(816,15435374627),(820,130307430383788),(821,138554371571884),(827,131407076245678),(834,833250047998459944),(842,129359564235807841105625138),(861,335907),(867,9076798003793396162710),(888,1139516820879220884),(889,9445859000901500125390),(895,74357940935341590908985522),(898,1139534415212847287),(901,940873120095352198417774813237),(913,1153060608667254972),(915,762606126184779812882075762713),(923,140753462083774),(924,841875394796600938701922123796),(941,14351864145614343290884),(942,67102393472023290916814995),(943,14352044320389790793794),(944,14647012050793696116740),(945,93394242494713510052200468),(946,14942159955973048942596),(947,15089733908562725355524),(948,75566866777478066511241399),(949,15385107025613780828180),(950,316950432383504056055876722708),(951,75564874335441879278280861),(952,3547445),(953,124826092412252981700476978),(955,3350793),(956,14499618272979467206722),(959,9076653869361651949718),(960,3514649),(961,3547417),(962,3350811),(963,70376529264695),(964,3547421),(965,824256599485046934),(966,3252517),(967,531488534214221880),(969,3350821),(971,14610298719827390726178),(972,14794766178158820032578),(973,14905446625006743552034),(974,65289410679057909309161607),(976,2531609),(977,1153060609338359998),(979,58337681405931763667304593),(980,3383607),(983,3547447),(984,8523368657784919367830),(986,1108016365452378302),(987,129202415255684),(991,3547457),(992,3252551),(993,2596440612436530882432694040633366),(994,2150183033198643116711202311913476),(995,3285317),(996,3318085),(998,3318087),(999,80273342496803),(1001,1032478869355459468289500438581),(1002,1801508028924248122),(1003,14610298737421724516418),(1004,756685010740740136),(1005,1376291),(1006,1026900988382969956),(1008,102762974748764479068282900),(1009,70730683699002957085638806),(1010,9002857885867559002276),(1012,869295895434641574),(1014,2596440612436530882432695651262493),(1015,3514711),(1020,900800198816596040),(1023,9445746396616225120416),(1024,80273342496852),(1026,864771401797632064),(1027,3383655),(1028,1134987379439861884),(1029,3481969),(1030,9003042556543501705380),(1031,8302034753247350628512),(1032,80273342496880),(1033,963850593599782998),(1034,819735405523927094),(1035,1153060609338491102),(1036,1035908187637710950),(1037,684627416702812184),(1038,1008886589873487968),(1039,70730462351584320153690265),(1040,105014636109975),(1041,563014832392904760),(1042,633901773306150846785419288741),(1043,119861130453143),(1046,129204830543913),(1048,93091900089111838659616788),(1065,76473192198282221259759776),(1080,1031424932129874068),(1093,65289410679070554162667655),(1094,689133764974657566),(1108,7121235938906178003079),(1109,4665489063924366747346849066451097),(1123,75564874335441879278264467),(1136,7416419872882549883013),(1137,119860593524820),(1149,73752924452057685264081065),(1150,767558490878640635589368889375),(1155,15302311990),(1161,1053948428160475305),(1162,1040455772025577638),(1172,8523251547150365376678),(1173,1040455772025577641),(1174,316941969976553742040918384669),(1175,130857387704518),(1176,1040457421293019305),(1177,77380587633871626778149068),(1178,711652310518341665),(1179,4685801179856761649532260978843780),(1180,70374583181365),(1181,73752924434039987212812435),(1183,8633904989444767056022),(1184,1099005318040944804),(1185,981897982155882520),(1186,1867893),(1188,100067638255673),(1189,1139534414944387231),(1190,6287997641712333528554410879680543),(1232,70374448889911),(1233,15436529718),(1234,6936804533563372576901),(1235,12618104422856248696854),(1236,6383316631413488566420),(1237,74356059178275094828277929),(1238,8302025743848535761056),(1239,11363577188362450542617),(1240,8634089656273023344775),(1241,972895731106570438),(1242,3383639),(1243,292179541232660548004851425302),(1244,3416445),(1245,1884233),(1246,7564052382712138514580),(1247,1108016365720461478),(1248,130857387319462),(1249,84628017358724685541613588),(1250,140753462083795),(1251,837758051981418645),(1252,2810137),(1253,1540282755446104086),(1254,846777897163235461),(1255,93696104730989123407880214),(1256,93694961032856553415680031),(1257,12544308438262644121620),(1258,1013428677844287638),(1259,1040457421494231175),(1260,7932928714643804045462),(1261,1053947328850149548),(1262,12617964806318856790047),(1263,762606125262424593148619759641),(1264,9445872512251077689564),(1265,68010047175512486482985096),(1266,9002857885867424587923),(1267,1139544860908855484),(1268,633901773896676369865131942062),(1269,114852675792886372512718908),(1270,869283249036984350),(1271,7121159369465303056526),(1272,1139544861244620988),(1273,139102986444981),(1274,2596440612436604691929739217338390),(1275,579425157690738635072842440839),(1276,3468379745758919294996),(1277,1013430876934512799),(1278,1139534415548293293),(1279,977365238222061640),(1280,3121461),(1281,64987179143083960426365063),(1282,2548021),(1283,2287643992259098345492),(1284,9335178535360133865692),(1285,828762948696793238),(1286,3416405),(1287,2892117),(1288,833201119059836952),(1289,1387138925356941332),(1290,2596440612436604691929739217649696),(1291,8523413693780588945577),(1292,559606929959856526646206447656),(1293,9076838540038265970854),(1294,559594840701660380353788182552),(1295,21270000853023623231395072899421569044),(1296,61576208130069),(1297,3121493),(1298,833265441161150488),(1299,1153060609204256956),(1300,6863004042621361627236),(1301,70376529338423),(1302,762606126184779812882075762717),(1303,9113790554088039424148),(1304,119860593524848),(1305,106115691282516),(1306,6936804533563641110676),(1307,70376663851064),(1308,9445872513898734166197),(1309,9445602261634255151257),(1310,9076901584935490994326),(1311,855785096552530070),(1312,8449437547607555735699),(1313,576525631274541109),(1314,8590385205),(1315,1013416029701980302),(1316,65289410674550461256761476),(1317,9445872513898734067869),(1318,633901773675270397285614624942),(1319,972890232944377992),(1320,1053947328648847525),(1321,3416373),(1322,2793781),(1323,103065206019002957306298388),(1324,92367634571304),(1325,15302066200),(1326,571989054014914226403918659716),(1327,1071983718196240553),(1328,70376663556149),(1329,9334881264245931221140),(1330,7010591510958125162646),(1331,128655679742124),(1332,3514709),(1333,6641553030194527731764),(1334,725163659089313856),(1335,70376663719992),(1336,138554371571853),(1337,1139545411805610156),(1338,63777626210742464689619076),(1339,9335052421375286984858),(1340,70374583345208),(1341,828762948696850582),(1342,1032477054749028743806328414228),(1343,8523301086745796616327),(1344,9445872513899069612189),(1345,869294245496037512),(1346,11363577185613537116185),(1347,77380587377133459179020441),(1348,21270183535851542844432484381137190932),(1349,2596457951153051578161181973782553),(1350,93394242494730004807254076),(1351,65289410679057909577621637),(1352,93091568128783305247465492),(1353,120411020517574),(1354,2150145892881844370974053398265860),(1355,76171329700797830322028740),(1356,9298226478423836270728),(1357,1139539361270243502),(1358,633901772974231069891986161824),(1359,316950432568012042933312421917),(1360,16912490561),(1361,6789194545579271790725),(1362,93696104730989123407650835),(1363,9335151505515361181892),(1364,1139536614974398628),(1365,76473634987712128386293907),(1366,93696104744503220824875046),(1367,2810167),(1368,1053942930132549804),(1369,76473634987712128990462130),(1370,12544222866021097578525),(1371,77378373745328265700499616),(1372,576508586764017689),(1373,12617996332616766767159),(1374,93694961032856003525468185),(1375,16845750444),(1376,215426352397754669868924583958),(1377,810733700538114069),(1378,40546099102837638794618783209112641556),(1379,7708157487304587255841587886260244),(1380,129204898652212),(1381,8634116660276118233255),(1382,1139536614974136484),(1383,38690238296523319187750941),(1384,2596457951153752716583163855863828),(1385,38690238449674296438202388),(1386,76472860125378542650794137),(1387,10330901791605359017992),(1388,1053948428361834670),(1389,76473634987712128721838227),(1390,9002839869819446468756),(1391,93090424309049696622772249),(1392,7674552683927042113669),(1393,2793753),(1394,215427259092119380839597547540),(1395,106390194929471083625316381),(1396,70377133244471),(1397,9445859000902036758711),(1398,2352987320683521464206593913700372),(1399,579423947584214792691799818388),(1400,11363577186163292921881),(1401,9224480053219691053215),(1402,12544673243026936209490),(1403,58337681405931764137058449),(1404,93694961046367352297668639),(1405,1153060609338491070),(1406,6715317457704702353462),(1407,12618104419006816870422),(1408,779215655408902277),(1409,8523260544995784310824),(1410,12544348966810663755796),(1411,6789122479188067024919),(1412,66499000599473590939918484),(1413,93696104744499372399837215),(1414,21270183520989007969540004267191205908),(1415,7785431306752970793092),(1416,125907236061293),(1417,65289410679062857581273236),(1418,1108012517093875847),(1419,9076897091781156814999),(1420,287228385649131817761157406740),(1421,792320315380849827261744128025),(1422,75566940623001156840808595),(1423,113260906135695),(1424,633896029395861154103377002641),(1425,74357940935336640959070380),(1426,15302295604),(1427,140753999061214),(1428,9076838541687533412518),(1429,9076811512942943682758),(1430,1076488969305669804),(1431,633897540553135672388972970128),(1432,9076811514592278274246),(1433,972895730301067411),(1434,70377133318199),(1435,1126023616330735799),(1436,292188911588520833979833827348),(1437,869298644079460476),(1438,1053948428361777309),(1439,1153058960070656095),(1440,9445859000901164318879),(1441,77379554359467531004412061),(1442,9076694401758298259591),(1443,8658067491),(1444,15302459505),(1445,65288783413198209519108231),(1446,334876068919159270915243749182451410477206),(1447,12581210930860203229206),(1448,604180027954741832651149353093),(1449,633896029395834131955521421469),(1450,77380587521266241387438240),(1451,103065538357668497993728060),(1452,77379554463065167451390111),(1453,77379554476576516559077533),(1454,8389140535),(1455,7969822190145161576581),(1456,633901169285962898889598427296),(1457,75566940564452161588019367),(1458,16913301628),(1459,2064501),(1460,74357129233564152391721113),(1461,106115154485398),(1462,12214255657),(1463,9003042556540749947013),(1464,2596457951153752788644606385995844),(1465,1022420481855627428),(1466,127008761233574),(1467,1022418282630906004),(1468,9445859000898815402159),(1469,8302007728899800424583),(1470,93091568025198314727579668),(1471,73752924488084832814137492),(1472,130857387704486),(1473,127008761307337),(1474,1013428677844189334),(1475,1153056210754740407),(1476,1867817),(1477,819742001116930071),(1478,8449437547608159715461),(1479,4381478367606713826228097866858628),(1480,9445872477612367298735),(1481,9076626847213997645974),(1482,8523251547150365401238),(1483,8523368653936024158343),(1484,12885426217),(1485,963870386419851397),(1486,77378373727311667563593878),(1487,8633904989444968382614),(1488,12080021545),(1489,9445746396616224669791),(1490,1139539361538744494),(1491,12544348966810663952413),(1492,1135011022027219100),(1493,1540282755446382614),(1494,129757741613093),(1495,1108016365720871110),(1496,1108003716974116905),(1497,98966247514153),(1498,9298194926832661831741),(1499,1638441),(1500,1013428126947401881),(1501,9297978755151536250903),(1502,77380329307384902554321055),(1503,125355601207437),(1504,113260906021007),(1505,1867860),(1506,1884261),(1507,15302295669),(1508,125357748813876),(1509,576525631274623031),(1510,529893651406141811864989008023),(1511,6752319063033396625460),(1512,9076870067985174683817),(1513,9445602261634255282336),(1514,77378373727311667630825632),(1515,9002857885867424759941),(1516,1071983720075550921),(1517,227806659411186194648897060872),(1518,130307430523045),(1519,633901773785995902122192208053),(1520,1053948428160475281),(1521,9261373529272213880982),(1522,968380035039142047),(1523,6288180878904622668156932704198681),(1524,1153060607727689918),(1525,106115690315806),(1526,84627943571735746252578835),(1527,9002880406064719110308),(1528,130307430523052),(1529,19275672131033363205785930835484155924),(1530,9445872510600199241915),(1531,139102650900639),(1532,68010194790009567702106260),(1533,77380587633871627382005948),(1534,981897982156210240),(1535,62870636594536924620849285),(1536,767558489734897463723628347399),(1537,1139545960554700990),(1538,9076667383459068944534),(1539,106390195001530327400816672),(1540,767558489956262898957153460249),(1541,4949474975446266472429116867002403),(1542,106390195055573522459525152),(1543,7121289990349184696480),(1544,9224480053219892404407),(1545,9445602263833815474352),(1546,69218973103236599478550661),(1547,1139544861982597308),(1548,84626873593025476285333521),(1549,9445872511699845046431),(1550,1153060608667033781),(1551,1139516820879220900),(1552,141304223629376),(1553,141295566585920),(1554,6789217067426303516838),(1555,108312969494662),(1556,8634103167071704154212),(1557,76171551115767161317490878),(1558,7932969250889076744342),(1559,138551351058529),(1560,767558489734897463723427094553),(1561,1008928926910218396),(1562,9445872510600266490044),(1563,70730204196258027646017668),(1564,5071211539351523602910608021061799),(1565,981902380337037398),(1566,7969961829224622252167),(1567,874024357973914633728047095864),(1568,15385107021765288689684),(1569,9261364504478491115668),(1570,74357461301979076122427542),(1571,9297978721614351212598),(1572,547214534204872797077285543958),(1573,74357461319984127709347974),(1574,67707815819711113755492488),(1575,972891882211819653),(1576,2596435660676447550407540109213716),(1577,4990042282019735149658621567631494),(1578,77380587615849531284578510),(1579,8191327264457543311495),(1580,827427),(1581,598051),(1582,9445872513899808202972),(1583,9334876759545986883717),(1584,1638435),(1585,70376529649720),(1586,35666780080896418227863572),(1587,74357719596934550607175845),(1588,824242854582845475),(1589,106390194929471083625586717),(1590,77379554490087314904653984),(1591,77379554463060768935116959),(1592,8818597632156148269191),(1593,8657575971),(1594,1040429932092973222),(1595,9335106449725059424416),(1596,1867811),(1597,1139545961628442814),(1598,1139536614974202029),(1599,77378373754336014710857881),(1600,8657838115),(1601,1153060608801562814),(1602,130305551278212),(1603,74357719556396108056346774),(1604,102763306875732796166021140),(1605,68723839270967),(1606,12147236899),(1607,1153058959064285374),(1608,8523413684433464918150),(1609,819725508710694947),(1610,15503630371),(1612,15301746723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2053331,get4 s2053331 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2053331 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8c36783a111f5 0x326e0ec813e992f 0x302a64ec639116d 0x229c1b186cf00ca) (w 0x2dbc3e74c0b991a 0x124367893b16ee 0x325c489826b04e6 0x323445383631172)) (q (w 0x196c273493b8452 0x28344dc861b160a 0x4fc5ed877d0876 0x22b403d882f03b2) (w 0x219c1c4858b0c7a 0xb9445780db0612 0x24ec06380250f9e 0x1246058847068a))) (q (q (w 0x244c139826b00b2 0x22e41b18229192e 0x22f435c8305114a 0x22dc64688a70702) (w 0x1982012c6cf192a 0x9601288a1192a 0x22dc01286371169 0x13842374025992a)) (q (w 0x1940ad43058c5e 0xba43e74381822e 0xe040ad833100e2 0x14aa273c6e3049a) (w 0x220c41781d50b5e 0x3bc634811315c2 0x11bc27184d709ce 0x11dc293844f08e6)))) (q (q (q (w 0x1cf421343818702 0x1986182892a8a57 0x20be12784650c61 0x1c449dc22304e5) (w 0x91448987cf050e 0xcac17482e70496 0x2b861f088b9147e 0x2dbe36288231175)) (q (w 0x2f6e01288a3067a 0x2dbe0128b6f1145 0x109439a86fd1225 0x169c2d788b30eaa) (w 0x3bc08989a71106 0x22bc45c87eb15c2 0x1b7c19b834b1142 0x2dbc1a488a707c2))) (q (q (w 0x2f6c45280251146 0x31a4115861a9817 0x10ec3068ae1116a 0x146c17887130cb6) (w 0x207c459857f0a3e 0x28344dc8ba710ce 0x142436288b91816 0xd244538b47115e)) (q (w 0x94451834b1142 0x2dbc19b8bdb114a 0x219c2d78a9e97b7 0x7c40fe88b31106) (w 0x2d1c5ed81c50416 0x228c5b78349114e 0x2c325a3c8af004a 0x8641ce80d50b16))))) (q (q (q (q (w 0x9445186c5042a 0x147c38186ea961b 0x1e7c3d2877314d2 0x211c068834d15e2) (w 0x1b144578509168e 0x94451821b0432 0x110c3e387d48e07 0x9dc00088bb0c8e)) (q (w 0x12ec2b087d598b2 0x3445a3c51f0a42 0x86c10c87730e06 0x142401288a30d92) (w 0x2bd62bb8af496df 0x2f6e45283c9035d 0x229c45283fb1559 0x228c10b836906c2))) (q (q (w 0x7f42104c0b804a 0x1cf41e483fb114e 0x2adc4894c8d8712 0x22e454381fd156f) (w 0x327e55b8426992b 0x219c2c088b30416 0xe241788c950a3e 0x9445186c91172)) (q (w 0x22e414842f1866e 0xcf445283370e7a 0x944518349114e 0x22cc55a88668523) (w 0x229c148820b03fa 0x328601288a30692 0xedc64a8bdb0841 0x3545a34bdb86d2)))) (q (q (q (w 0x22cc1058bdb10ce 0x9445186c91902 0x2d1e45e8ca10e7a 0x2d1c5edcc73114d) (w 0x1ea438186bb1142 0x1b2410d82190ee6 0x211c28480251146 0x3544334b4796de)) (q (w 0x1b242bb85990a3e 0x1f52651c0251146 0x14842b085890e06 0x8643b980d50a3e) (w 0x9445186c90436 0xedc64a421b8a12 0xd2445088a5114e 0x228c19b834b067a))) (q (q (w 0xa7c3344561804a 0x15843754589899e 0x2c4e2a98b128fab 0x86c43387510fa9) (w 0x228c3648703117a 0x2d1c5b78847004a 0x22dc49888b48437 0xe0631e86430702)) (q (w 0x57c0ad807d0aa9 0x301e2be8c068fab 0x32960128a611145 0x229c37587530ac1) (w 0x22cc55a8867194a 0x2dbc4238b470436 0x1b242848703117a 0x1eca10dc0251146)))))) (q (q (q (q (q (w 0x19041cf84430f8e 0x22cc45d8ab50c8e 0xbec25d82f10eae 0x410c851f0a42) (w 0x22f413b8275042a 0xd2c45088a70d92 0xd34423833d114a 0x31a2000c0251146)) (q (w 0x1f427382b70456 0x190445688b7116a 0x22cc45d83810c72 0x219c2b081fd0eae) (w 0x211c00080c701aa 0xd3445388a1114a 0x298419b834b067a 0x142438188bd0dd6))) (q (q (w 0x601288a30d92 0x228c1a68ca1108d 0xdfc4894275804a 0x22841b48a870842) (w 0x22cc651819f0d76 0x1cf445c81fd1902 0x219c63980c7114e 0xbd442380d50712)) (q (w 0x413a8af105f2 0x85410c821b0f3e 0x1b242848703117a 0x2f6a000c0251146) (w 0x32340d788a5192a 0x219c35d88a11816 0xbd442380d50712 0x85410c8af105f2)))) (q (q (q (w 0x1cf401288a30d92 0x82c64088b2835f 0xd3414888a7108e 0x9445181af0692) (w 0x220c2d78ae6835f 0x71410581f11166 0x22e42b08867193e 0x22941a588a1066e)) (q (w 0x228c1a68847067a 0x35417d421b804a 0x158410d88670712 0xd3445388470ea6) (w 0x1ff40d786eb14c2 0x1f9c50687af0ee2 0x22f410a82190002 0x9445186c90e06))) (q (q (w 0x6be1b48c7e8003 0xc3210dc4d90c05 0xb9c3b742758dc6 0x600088ae84ef) (w 0x147a148c2930cd1 0x1b5400042f194aa 0xdfe2bf876c8003 0xe061b4807102c9)) (q (w 0x2b821cfc6cb18f1 0x181c50b44e78236 0x427388b08ac3 0xd2c4508349114e) (w 0x139e19e88a5066e 0x125a35dc561116d 0x127a381c44700e6 0x144c638449f821e))))) (q (q (q (q (w 0x2c543d88543149e 0x1c0c24f87cf0232 0x1b8430384610c5a 0x1ece00088b11172) (w 0x22b2441cc99193a 0x22ec4418ae18c8e 0x220c2a88c609107 0x112a441c0011162)) (q (w 0xd341bd4b47806a 0x211c01288a316df 0x2bc44574bdb9106 0x302e01288a3069a) (w 0x31e41d586710619 0x22dc36888b90e42 0x34428f85770da6 0x22bc01288a30d7e))) (q (q (w 0x302c3d28a690d12 0x211c36b88a50dea 0xc365ed839f1106 0x1d2c4598b37114d) (w 0x22ec00088b10e92 0xc3618686f5073f 0x1b5c5f38a051815 0x4458830d114a)) (q (w 0x228c4418847069a 0x16456b430d804a 0x76c1cf8402940b 0x229459b88a70726) (w 0x17043d183c9140e 0xbe452987bb042e 0xd3418688670196 0x86435f8883108e)))) (q (q (q (w 0x1b7410a80251146 0x85e37a80011162 0x1bac3448ab5115d 0x85c45988bb0e92) (w 0x32c17c87a514d2 0x211c1a6830d10ce 0x1afc10a82191106 0x1ec210ac0251146)) (q (w 0x165454e42178aa2 0x85610a88bc8433 0x2e745a98b3d156d 0x22bc586886703fa) (w 0x229445388470236 0xcf41a4834d1142 0x228c45c83370696 0x1cfc00088b1004a))) (q (q (w 0x324a186c2151176 0x1afc00088b10236 0x1eca1cfc0251146 0x22b445b88b50aa2) (w 0x1bac32386d30c82 0x228c35f80011162 0x85445d873f004a 0x29a428f4867861a)) (q (w 0x2bc437587a50d12 0x15fc433884701a2 0x1cfc01288a30d7e 0x22bc18682151176) (w 0x46c1058162861b 0x228445288a700fa 0xcdc1a5833d0692 0x445880251146))))))) (q (q (q (q (q (q (w 0x127c05b8b4c90cf 0x2d7c0af87cf00fa 0x1b941af888b02c6 0x82c00088b1004a) (w 0x22b43d988b68f9f 0x326437586470da6 0x9445186bf0692 0x1ece10a88bb0e7e)) (q (w 0xe7c3e78a451149 0x1cfc01288a310ce 0x1ecc45382151176 0x22ec570830d1166) (w 0x22b435d88a4873f 0x191c45086d70da6 0xd343248c990dd6 0x4458839f108e))) (q (q (w 0x1cfc01288a30d7e 0x2b8210ac2151176 0xc3445982150a9a 0x85600088b11176) (w 0x316445a85610fb5 0x1bac45286d3116e 0x22c462d88ad148a 0x9445186bf0002)) (q (w 0x211a000c2150e7a 0x228c000834d09ce 0x8c4284001804a 0x9621884b48047) (w 0x8a10ac4cf14e1 0x15345bd430d877a 0x6063a98180873f 0x23ea1dec551093d)))) (q (q (q (w 0xd9c25e44318d9e 0x12d636c88fc893f 0x6e215dc1d30575 0x15444fb41b98db2) (w 0x133e3248bb0897b 0x2092273c6d50f1d 0x1c49b46bb8ea6 0x1ece3648a7c8f1f)) (q (w 0x31523e7c69717bd 0x1b5463247db8dba 0xaae16282aa904b 0x207a053c6e3014d) (w 0x1b7461c481f83fa 0x1b063608c3e908f 0x4021cbc2bf072d 0x1b841c641018dbe))) (q (q (w 0x214636d8c2a871b 0x39e073800901d9 0x127a076c34f013d 0x1a43c7449f85ca) (w 0x29e1f880a68f1f 0x197a1cbc745072d 0x1baa433c4970066 0x29d42a34883928a)) (q (w 0x307a445cb330dca 0x340cb48a18442 0x16240d14197800e 0x2cfc4d345898e46) (w 0xc8e35680ef0646 0x205a0d6c0010359 0x295417948a38ea2 0x1c7c2bb83890a3e))))) (q (q (q (q (w 0x1b7c60d48a58e3a 0x4ec4e489a6914f 0x1c345118b04915b 0x22be361868f0d26) (w 0x22c61a280ff0279 0x22ce37a8753191d 0x1ad245ac98b1851 0x9ba45bc6f50dbe)) (q (w 0x16da45cc0650496 0x152a2dbc7790fee 0xc6a3bcc6dd0a26 0x1f523fbc10305be) (w 0x3640af48bb86ce 0xabc13448bd821e 0x2634321895c91f7 0x1b5c48148fd9692))) (q (q (w 0x19c439d49378daa 0x1d043a4899e928b 0x27de32a8b2c9393 0x2d0210dc21b0bf9) (w 0x9343f44a2387ce 0xa6c4ed4a5586ba 0x6ec0ce819f0562 0x1542a141bb837a)) (q (w 0x12c2a1429b80a2 0x118459842b1808e 0x1f4422c49db8dc2 0x4c4049809e8fa3) (w 0x1c9a538c553066e 0x1d4445342db85b6 0x24cc332871c8e4f 0x1d6e000875a94eb)))) (q (q (q (w 0x1d9a53ec0011529 0x43b047678002 0x1d9600087648ec3 0x1e5a3cdc0010f35) (w 0x413c47978002 0x600083d284f3 0x234a1e9c5650bad 0x92c1384a958da6)) (q (w 0xd844884a9d80ca 0x181c5e84ab790ca 0x2b8603e827295af 0x1d6e030875b0ee9) (w 0x15e62d4857918a1 0x1dd636c80ff1159 0x3c40e4af1819a 0x20764c080110016))) (q (q (w 0x250a586cb3d1685 0x31ec3d1866f0aca 0x27cc26587530db6 0x2cb61d886cd182e) (w 0x218c596863910bd 0xf6c0c08a5a965b 0x1512596cb2d10c2 0x2cc628a86e50242)) (q (w 0x2cfe138802704d5 0x68a5a1cbb3013d 0x18ca5a4c29f053a 0xd6c5c94b4d9596) (w 0xa6c1588a0296f7 0xd7c1974a038232 0x2e4e35986a50236 0x1ac5f080870149)))))) (q (q (q (q (q (w 0xa741498422973b 0x8c6118861a9763 0x22b25d9c3650c09 0x1f925edc1cf01f2) (w 0x11b43184bdf86b2 0x1f5a5f3c6e1049e 0x2ac22d4c5ad0b52 0x2ac6195893f048a)) (q (w 0x302e070835b1719 0x28b636483931459 0x306e3a5873f124d 0x112c014803302c9) (w 0xab637182ac9853 0x1b6419d80ff0631 0xf844864c2b85b2 0xf243f387af1856))) (q (q (w 0x30fe320899a9873 0x1e405d808f0335 0x1340b2815f0f6e 0x354430887d151e) (w 0x12a413f80c701a2 0x2a3e324899a80f3 0x31661678c5591ae 0x125c381824f0865)) (q (w 0x2cc297844f0c66 0x2c4c03e816301de 0x1f7c61c89b510c2 0x195432b8bd912ee) (w 0x98434b862e8e07 0x148421d861b0c2e 0x142462c82d30e06 0x1e45ec89770daa)))) (q (q (q (w 0x194c141865504fe 0x1024208840f0cae 0x1e661f898b0d7e 0x194c32c86cb0e3d) (w 0x30e6323899a8e07 0x2d1c30c4c5992b6 0x1e462c4b478c2e 0x194c2548b4680f3)) (q (w 0x1b6c5934b478cae 0x2b5e3718ad698b7 0xd2c19e88d7121a 0x1b544ce87410dd6) (w 0x2f644c589770e06 0x104c32b8655187e 0x207462c86bf0812 0x12cc25784a900f2))) (q (q (w 0x120c30d407992d2 0x1954317862d04c2 0x18ca381c6570ca6 0x186430b82610906) (w 0x194c32a87030d2e 0x30e44ad8c550cae 0x262a241cc3f1316 0x120c03c47038c36)) (q (w 0x120e3718bd080f3 0x2f4632b865518cd 0x195431780550c59 0x169c5934c618cae) (w 0x1ad405c87b6964f 0x195c32c8bd70616 0x1b3c61f88b498cb 0x12a4259807911e6))))) (q (q (q (q (w 0x10246308c65095e 0x319603c88f3081e 0x1f063eb87c108b1 0x31823ebc6db18c9) (w 0x262a630c7d70d4e 0x195461f8bd9168e 0x2d1e3eb869f0cae 0x1eb43f78b271755)) (q (w 0x1b5c1a280ff0632 0x2f4412a862e964f 0x2c9c43080e1060e 0x31843db8b4712ee) (w 0xb5c17282e1121a 0x23cc4b487d70d4e 0x195c141865500f2 0x1024209840f0792))) (q (q (w 0x1964366871e80f3 0x2cc0b2440f8ca6 0x45c3db441382c6 0x18e44cd47d7821a) (w 0x1e603c8993164f 0x267447983b10e3d 0x194c32c86b90d7e 0x3186068813c968f)) (q (w 0x25dc632ca7912d1 0x31a63c1813c98cf 0x267459d8753081d 0x1adc5a34c718506) (w 0x2b265648928968f 0x1f42639c6db0e65 0xd3456447d18ece 0x19646394ac9866e)))) (q (q (q (w 0x2c9c4c980790caa 0x24341268ac898f3 0x2b261a9834511ae 0x2b2463c873d18c9) (w 0x12a425784b31286 0x256c5ec897700f2 0x264c32a86571872 0x1a4c0dc4ac9964e)) (q (w 0x2f646334c798636 0x25a2633c6550cae 0x32063758c7f8d7a 0x195432c873d18e5) (w 0x3236593899300f2 0x1b8c479833d1219 0xa141418bd11452 0x1b3c19e88f297a3))) (q (q (w 0x2f4415b8619121a 0x262c32b865300fa 0x2c5c6024bd1866e 0x1b8c47986cf05c2) (w 0x2f4446b882d0696 0x256c4b486bd0dd6 0x1e461f898b1872 0x32345648b271326)) (q (w 0x256a03cc5270daa 0x30fc4c58c390c52 0x12cc61d86e10caa 0x2c9c4c984a9095e) (w 0x2f644ad407980f2 0xa0c59d840e8967 0x1b6c63d440f933a 0x2b2606e815a905b)))))))) (q (q (q (q (q (q (q (w 0x27a58bc1030a59 0x1445a54b3b8262 0xa0c13f82d09697 0x35c21a427f80f2) (w 0xb460fd815d01ba 0x2f461fb85c91301 0x1862602ca2b1219 0xa14141898b1452)) (q (w 0x120a514c6570ca6 0x28a2241c6570caa 0x1bac51b88f30d6e 0x1b5c13f8c3994c2) (w 0x30fe03c89230682 0x30fe61f873d18b5 0x30fc62dc4831219 0x1545c04c3f84fe))) (q (q (w 0x30e25c0c6570caa 0x9fc2e089810e9a 0x1e44918341187e 0x2e042378c5b0dae) (w 0x24ba257c27f095e 0x32025c0c6570caa 0x11841a089770db2 0x2e042578483121a)) (q (w 0x12be03c892304fe 0x1cf43a68bd118e5 0xa0c32a8659095e 0x30fc03c8923050a) (w 0x248a142c27f0906 0x264c369807914c2 0xb8419644af850a 0x262c3678a289703)))) (q (q (q (w 0x12bc47986371453 0x256a142c2851326 0x1b7414a44af80fa 0x266a14ac6550cb2) (w 0x1e449182850e96 0xa1601887b680f3 0x2f46038822704dd 0x314a61fc69f0659)) (q (w 0x1e413f4c538bca 0x9fe06b87b680f3 0x1c223c6c78d0f2d 0x2d022bdc6ef0af6) (w 0xc22377c6df07e6 0x23ca62dc6970d4e 0x1bac07683491452 0x320631b898a98e7))) (q (q (w 0x125a646c57f068d 0x2d7c1e24c9380fa 0x2baa64ac1f3022a 0x2bae32a86590dbe) (w 0x318a64cca2911ad 0x8fc3b04c9d86a2 0x120c4c9423f8f2e 0xb1c4794c9f8c72)) (q (w 0x248c3ab840f168e 0x103e64f899a858f 0xd4461c4c9f98aa 0xb1c36a886118aa) (w 0xb1e4ce88610daa 0xb1c4bb87510529 0x262a163c99d1302 0x2ce4320857718ba))))) (q (q (q (q (w 0x25dc49b80d101fe 0xa545a388f3121a 0x248c4b48c7115d6 0x2674163873d0e96) (w 0x266c43086530cb2 0x1cfc30f42959302 0x21841a2899b052a 0xa5664f890d0dae)) (q (w 0x195431c8bd91325 0x291447942c78cae 0x1d2462a86411452 0xa5464f890d1336) (w 0x187e63888f2852b 0x3fc01f803d18f1 0xd3430f8922807b 0x229201fc86106a2))) (q (q (w 0x25dc53c85090e7a 0x31fc4b4821d01a2 0x1b2c30c88f3058e 0x191c4c58a2912b6) (w 0x19644ce803f0c82 0x266c43086570ca6 0x13fc2ac403f98aa 0x5a230fc5ff0bfa)) (q (w 0x1b7c608416986e2 0x256a32cc6550cb2 0x18e4323899318ce 0xfe4cd803f0e7e) (w 0xd1449186591219 0xa542d3803f06a2 0x1664285403f90c2 0x1a7c19742958eae)))) (q (q (q (w 0x1966242861a8a17 0x218632586431931 0x266c32086491931 0x104c1428272933b) (w 0x154c03e8b1314fe 0x82c593899300f2 0x235c01f83691302 0x3192142cc59151e)) (q (w 0x23cc19e899b0e96 0x24341428923133a 0x264c54788d70906 0x2f6462c4285964e) (w 0x2c9c4c9828512ee 0x22ea142c6570caa 0x272c25a498181be 0x13c225ac5af020e))) (q (q (w 0x4243b044f18b06 0x28a639e8aea8b07 0x24a2f6c5510bd9 0x37413f40938aa2) (w 0x1a4c55a427f807e 0x2bae3b88a0d145a 0x256c5ec84e712ed 0x3b431f864b1326)) (q (w 0x1af432b865511ae 0x18dc6394b27850a 0x1af424189930da6 0x301459382850e9a) (w 0x2c9e14286bd0e9a 0xa142ec8981007d 0x281c39e85e29303 0x243411d821d148a)))))) (q (q (q (q (q (w 0x19454e88a904e6 0xda403c80c704fe 0x23cc3ea803f03fa 0xa142ec81fd1302) (w 0xfc54788d706d2 0x243213fcb271246 0x235c10e8a13081e 0x1f9c3b880d5151e)) (q (w 0x142443e88f3156a 0x190c381440f850a 0x55403e895b1852 0x12a42078273029e) (w 0x235c1b480790ca6 0x2b9a0aac03f151e 0x226c48685af1452 0x8740e281f11426))) (q (q (w 0xda403c827302b6 0x35401f8a8f11ae 0x28343fe87e70ee2 0x142443e88f3156a) (w 0x9fc4ce8155050a 0x556593892312ee 0x55413fc07d18b1 0x55601f8a8f11ae)) (q (w 0x18fc32584b31325 0x266a207c6570caa 0x5560aa8c59058e 0x89c3eb8bcb1219) (w 0xfc03c836704e6 0x315436a81550d7a 0x24e2163c2850e9a 0xa1614284a98e9a)))) (q (q (q (w 0x23cc43084af058d 0xa1662a803f050a 0x1f5c4c9822b1901 0x24ba163c03f0906) (w 0xcf416c8ac1089e 0x23cc163890d04b2 0x9cc11d8051133a 0x195c141865504e2)) (q (w 0x14240aa80ef00f2 0xfc142892306d2 0xfc62a827f18aa 0x262c321895a84ff) (w 0x9cc12c822b17b2 0x2c9c4918369167e 0x43c46b87b700e2 0x25dc207811b0232))) (q (q (w 0xa0c32a815504fe 0x25a401f80790cae 0x16c07e813c807f 0x3f62e4872680f3) (w 0x2a820aac7510f45 0x1cf44c1887f0706 0x1e643fa858c84ff 0x9fe3a5827e8507)) (q (w 0x243c44e85c9114d 0x1cf43a58aa11306 0x21b45b5886e850b 0x307c01880e4858f) (w 0x1443f443838de2 0x7340b480b0881f 0x18455282df03b2 0x12843c287770ece))))) (q (q (q (q (w 0x12ec21e8441007a 0x14844e188b10332 0x6e426a86bd0a3e 0x1b5407f89a70a12) (w 0x1d5c2cc8588807b 0xf9c4594061840a 0x5a64f989108163 0x135400d847b0f89)) (q (w 0x269c0cc852f027a 0x142428f85210976 0x66636f8334827b 0x23a030c3b700c1) (w 0x156427b84ff0016 0x17f414f86630dee 0x1b2c39085ff0346 0x1d5c2cc8295076e))) (q (q (w 0x28c214ac03f040a 0x2cb443242df89f6 0xd6c531443d9096 0xd6c53d444181be) (w 0x120e1af819288f7 0x26344ca860716e9 0x12ce1af808c895f 0xa1a2c4c2530c61)) (q (w 0xfc19783d707ba 0x21941ad89108bc7 0x1956170847a8ca7 0x195e328864f0ee5) (w 0x110a259c6df0965 0x1fd43af87c708a2 0x114625d858d0fe6 0xca22c6c6cb13cd)))) (q (q (q (w 0xfc5334329807e 0x148425d81ac8e07 0x2e942c647278a3e 0x139a3afc03f10ca) (w 0x28c23b9c6bd01da 0xc1a3bbc5930b36 0x299c3d1478586ca 0x1c7448786650dbe)) (q (w 0x1e6601f86cb0dea 0x1ede36f83e11805 0x1f1e36f83e10e69 0x1e420b4c16911b9) (w 0x20223c8c4430f92 0x2e7c08687c9822e 0x1b3c1708b8d15ba 0x21944c789110ca6))) (q (q (w 0x185a329c03f11ee 0x19c445147d78d52 0x2bbc21047f38db6 0x1fd601f83650416) (w 0x28c2430c6650469 0x1b6c451886f8cde 0xf6e01f83da90fb 0xf62143c03f050d)) (q (w 0xfc35d43d9807e 0x1f8e01f87e28d77 0xe9a1d5c03f0755 0xfc54b43a7807e) (w 0x229e01f8ad89137 0x214a459c03f1679 0xfc5a94853807e 0x23ce01f8a5091af))))))) (q (q (q (q (q (q (w 0x2a6a486c03f1749 0xfc5de4923807e 0x25a601f8b2092b7 0x2a49fc03f127d) (w 0xfc526400b807e 0x260601f8be092ef 0x42007c03f001d 0xfc63b4011807e)) (q (w 0x264e01f8c369317 0x12f2080c03f0201 0xfc0a944bd807e 0x207e01f881e82a7) (w 0x244a4cdc03f13d1 0xfc4d84913807e 0x6ee01f81ba933b 0x2d324d8c03f1619))) (q (q (w 0xfc5ce49e9807e 0x28a601f8aca940f 0x23ba01fc03f1561 0x2c644388df0162) (w 0x27b442d81f91089 0x2936005801293db 0x23da1e6c3cd0f35 0x13ec33440b18162)) (q (w 0x1bd44fe85f90e3a 0x20523cdc6cd0ea2 0x20624fec00b0022 0x21f40058011001e) (w 0x21fa528c58f0b2a 0x2952531c92503d6 0xe844894a6785c2 0xf9c3aa84250842)))) (q (q (q (w 0x213c422885b13da 0x1d544c14845944a 0x289616288b293db 0xf843aa84250842) (w 0xf6a53dc20506ba 0x2a3e2128427075a 0xb2445383db0841 0x2932547ca8f058a)) (q (w 0xf6a526c011001e 0x2a5e21084270592 0xaae11482ab114d 0x31c47580611585) (w 0xf64489841c80c3 0x1aec17189129537 0x1b341d883070616 0x2a5c1d28912954b))) (q (q (w 0x1f6251dc1f11476 0x1092558c00b0022 0xe94560c3db1226 0x2b2e3a98a97076a) (w 0x132c0a78a830cd1 0x27cc5528c17152e 0xda43a986cd0762 0x2bbe1058aca95b3)) (q (w 0x60448983db083d 0x1d4c1d88ad9192e 0xf5c4894ad986d2 0x2f52586c4270842) (w 0x2c341d2890d1226 0x2c9e115826e9643 0x28ba59ec3f5050d 0x3444264a2f8d2e))))) (q (q (q (q (w 0xcb40d88bcc968f 0xfc14382e7070e 0x21401b4b4d8dbe 0x216c06888ea810b) (w 0x2e76331894296a7 0x702229c4530a5d 0x1b6c1f68737056a 0x13424adc95b050e)) (q (w 0x34447a44d187ea 0x3544254b9f90c6 0x21725d2cac31086 0x25125dec8ed01a2) (w 0x256a4a2c6db07ea 0xd8458944d189a2 0x21324adc8d912ba 0x2a3a5e6c3510682))) (q (q (w 0x2f561b18755040a 0x25025ecc755151d 0x29e25f0c6cf0452 0x92c23d4c058e86) (w 0x1f42a9816088f7 0xe8c1d98ac09823 0x4f2560c755152e 0x1b5435e803d01fe)) (q (w 0x30a60fc8888807b 0x230a082c10508a5 0x114e46d88c10f6e 0x30de367822917bd) (w 0xfa61f783e9050d 0x2d321f7c43d109d 0xf8420f82c50592 0x30e634f876e969b)))) (q (q (q (w 0x1e8c57d84e50bad 0xfe381803e98ab 0x1c820ddc16b0375 0x2dfa62cc6cd1246) (w 0xb8423d4b7f8452 0x278e2a989e288f7 0x1c9a3e4c7c91221 0x244c2114c5d8042)) (q (w 0xab2632c8b302da 0xb242124c6785d2 0x2ac2638c75507c2 0x3c4fe4ab1801e) (w 0x31ce1eb828693fb 0xab263bc0cd0419 0x1ac44954c7985c2 0x90a640c2ad18ff))) (q (q (w 0x24ac40c42438542 0x327e12689289933 0xf20b6c16d1535 0x5b40cf403d868a) (w 0x1334167808e9537 0xf6454d819b083a 0x30a4482416d82da 0x2a6e05a81bc899b)) (q (w 0x31c5d2829500c1 0xa1a030c84b11d6 0x244c1394295870e 0x56a614c229192e) (w 0x6ea650c0650222 0xb241ec41bb8216 0x31ca0d7c1af084e 0x1941344c7387ba)))))) (q (q (q (q (q (w 0x33c3b34247848e 0x10e464c4ca38192 0x278e03e89e29933 0x87a52eca5d1901) (w 0x289446b4ca58516 0xe745ab48d7961a 0x18c2512cba70b16 0x85401b4305860a)) (q (w 0x1c0a653c61b16af 0x1b7c1968269051e 0x32ae4d588a69953 0x32aa141c4bb0505) (w 0x8945664cab85c2 0x269451a816c995b 0x2b8c4e1416d875e 0x2bb24e1c5090a42))) (q (q (w 0x1fbc09e4a35818e 0x1eac3d68a0d0f02 0x5b606f816c95c7 0xa1a657c665050d) (w 0x11944334acd959a 0x10c45b98acc9963 0x9bc13982a31246 0x32ce114807d159b)) (q (w 0x202265ac2010839 0x186265bc07100ca 0xe9c1834cb9990a 0x10ec24d43a781be) (w 0x1fb636c87ec9977 0x1f42566c2291599 0x31a43f84cbd808a 0xcfc0ed89c298d3)))) (q (q (q (w 0xcc642433f819a 0x137a4e1c61d0c32 0x88414344df80d2 0x3216185830705c6) (w 0x32fe361857f15d9 0x2dfe5bf8a410865 0x42660c10b0025 0x1482661c5910b2e)) (q (w 0x13ec4994cc58036 0x235e10288d6998f 0x228a1e8cb9b07a1 0x270a5cdc66f0db6) (w 0x29325b9c08116e6 0x11d2664c58f0b2a 0x332e24b849b09ae 0x2e7c4ad81ff10fd))) (q (q (w 0x10ec588495b818e 0x70415a873a9623 0x8ac223861a999b 0x272e4e582f6999f) (w 0x8ac2238b57199d 0x1e04534813c96af 0x4f63cf87a5136a 0x1872668c0ff135e)) (q (w 0x111c669c6970d46 0x135465e4cd58456 0x142429789a70636 0x335e5a28434997b) (w 0x9bc12cc2a304b1 0xd740c942a384e6 0x79427a85e68327 0x1d1e3a38c8c99b3))))) (q (q (q (q (w 0x323652a85c50ced 0xb242048abf0e69 0x147c50785de8813 0x336e1c489ae941f) (w 0x6fa46bc35d11ad 0x1ebc55e4c6598ca 0x2ce457687e7034e 0x34436485090a3e)) (q (w 0xb9c6464abd81f2 0x102655f87330812 0x2bb2646c1cf0275 0x113c24a4cdd81fe) (w 0x45c3fc4cdf80b2 0x1b246684ce1821a 0x8145604cd181a2 0x2a5e4598a969583))) (q (q (w 0x338e0fe88b3084d 0x109254bc1fd152d 0x2a5e54b83e5058a 0x1f1c5c382450139) (w 0x27634f86990fd2 0x254bc1fd152d 0x618d82a10516 0x24a417389f71381)) (q (w 0xbe41c8821e93ef 0x84228439185ee 0xbe4290851f0a5e 0x294c50687ef145a) (w 0x142418c87ab0f5a 0x269a228c2d90d92 0xa0c28f44f389e6 0xf2c1e64b878a42)))) (q (q (q (w 0x16cc1e784508797 0xbca1e6c3390db2 0x294c50687b318ba 0x11143eb871c88a3) (w 0x11423d9c6cb0cc6 0x1bd45a644518d92 0x31925a6c35d1642 0xedc21182b5058a)) (q (w 0x300c36d873703d6 0x7745764c5d87ce 0x1ec1394c658b02 0x1df41418c4099cb) (w 0x3232141c13b15da 0x1dc466d4c4181f2 0x14b42bb87f10e42 0x34436485091672))) (q (q (w 0xa944bb4b398db2 0x336e0c083da991b 0x13943d14ce78e6a 0x2ad2674c6f50e66) (w 0x295e36480d514ae 0x269a60cc1e51831 0x15944fe4c6998d2 0x108414983da93fb)) (q (w 0xedc0fe8a87144e 0x1f4e36487d2950f 0x2a14675c6110a41 0x1fc43f58771141a) (w 0x1b2428480ff134e 0x7145724ced81a2 0xe241e486250842 0x4f417b8c2b0636))))))))) (q (q (q (q (q (q (q (q (w 0x3fc16c833b15c6 0x31ca19dc0d10d92 0xe6e21084270736 0x56a564c0731591) (w 0x218430e4cef80ce 0x1872430c6cb0c2e 0x18c2678c4470466 0x2bd44bb4cf380a2)) (q (w 0x108c13282c51282 0x2e7451342658d96 0x19c43af890d0aca 0xf6c3d1882d19d2) (w 0x190442e86cb0302 0x1c0442f86db10c6 0x25de1a5809e8ebf 0x21fa048cb890121))) (q (q (w 0x24a257ac8690c92 0x8ac5244b9d85ce 0x33de489827099eb 0x1b6c4f38ce90eed) (w 0x164c2cd8ab08eef 0x192436d89e719d2 0x1dde04886cb0eee 0x44005843310c1)) (q (w 0x1e8c6748565001e 0x279c51384cb19b6 0x24436586070db6 0x20b6338882c90c3) (w 0x21840488cdb121a 0x14a42278c8090c3 0x20944da80ef1716 0x160455a85af0fbe)))) (q (q (q (w 0x142443f889d01aa 0x16bc4964c818daa 0x1d2444b887919f3 0x32062848c810c82) (w 0x33ee4c1864112f9 0x2a5c565820b1902 0x3152640c3691476 0x336c4f387a30aca)) (q (w 0x260a62ac6cb0db6 0x3152577c36915de 0xda451d8acb0416 0x32062938c8118ab) (w 0x1b6c67ec6710c5d 0x2cfc13582390c0e 0xe9448689131452 0x21841b48c81076a))) (q (q (w 0x19244ca4c8185de 0x24b43a4899499ff 0x82c44c897f0b5e 0x2a5c5658a3b10f6) (w 0x320467f88d306d2 0x218a3afc5090ebe 0x22fa640c8490c92 0x9aa680c8f50c92)) (q (w 0x8a465689131452 0xf4a681c607192e 0x1e8c674820b03e2 0x336c36d89f310a6) (w 0xf4e43083650122 0xf4c429ccff11a5 0x2b6462a8b2487a7 0x2f144c34ad98a4e))))) (q (q (q (q (w 0xda44ab88ef1966 0x239403e82709a0b 0xe941d889131452 0xda46828ad9076a) (w 0x149c3af83ef07a6 0x315443143d38e02 0x23644dd852711fa 0x1d7e23b864b0c8e)) (q (w 0x2b66639810d0fc5 0xcf416c8a5715dd 0x204410e8ad9121e 0x244c59f826b1152) (w 0x218c43f88f506d2 0xe941da85091452 0x1d7c4dd83b1076e 0xf4c325864711b2))) (q (q (w 0x111c115894087a7 0x295e5148cf68ebf 0x295a1e9c75307a5 0x19da52bc36900fa) (w 0x1f1c5c54ad98552 0x3542cf88250aca 0x279c47a85810996 0x17642d7887f144e)) (q (w 0x1bd454b86cb1966 0x25744c6889d15de 0x218c46c83691476 0x18fc31c86371846) (w 0x21fa62ac3d30e02 0xda446c4d05876e 0xf4c31c863f10c6 0x16bc5c588249a0f)))) (q (q (q (w 0x33dc44e8581048a 0x236403e8a3b15de 0x18fc1d2890d12ba 0x218c68280d50c72) (w 0xf4c31c8c551a0e 0x18e462a83b111ea 0x1c0431c8c2307a6 0xf4e1e9863d07a6)) (q (w 0x9344508c731251 0x20b251dc36305c2 0x20b648683b507b6 0x29940e280ef1159) (w 0x10ac4fc4aef9642 0x218467f4c55885a 0x33fe31f825b05de 0x263443f8cdb0eed))) (q (q (w 0x191412d80cd10a6 0xe6a3bbc63f0c92 0x1fdc487898d06ae 0x283451c87270d52) (w 0x17402d825d0f5e 0x1fc43f58577038a 0x2eac41288ad18d2 0xd4c35e86d50a12)) (q (w 0x33fc5d086490c8a 0x2dac487405b98aa 0x1ddc02d80ef01fe 0x16e3248cff1742) (w 0x17636d8cdb0f45 0x16c2d38853131a 0x18fc324864504b6 0xe6e430885280b7)))))) (q (q (q (q (q (w 0x96c31f805b0762 0x2c00787f880b7 0x1af40f747278022 0x3fc07c84cc83df) (w 0x31f463980a8899b 0xd5c37882e119e2 0x214c46086070dc6 0x2a636688c911a2)) (q (w 0xd8c4d18d03120d 0x2ce4365898c8eef 0x218607f86d519da 0xd8c4f98c491549) (w 0x3fc43088f5115b 0x236437a8b4d121e 0x1af436a81350a4e 0x2b04102826490c3))) (q (q (w 0x2ef45a988ef19b6 0x99609a80d11586 0x23265428ca5135d 0x1e4c464858d1649) (w 0x15dc25d84430f96 0x31a441285210036 0x1fac3b88a0d04ca 0x7bc5d587490fe2)) (q (w 0x1b54284834501fe 0x18e41cd86410d7a 0x132c4fe426590c2 0x279c513873519d2) (w 0x1bd436d86cb19b6 0x2d34221c9a3120e 0x149c1cd82650b1b 0x9964308639026a)))) (q (q (q (w 0x163c67484cb1561 0x336c36d89f3144e 0x1b344688853119e 0x3fc0f78749115a) (w 0x190431c86bd0daa 0x2a45a687768f27 0x4d429382650f26 0x16c43086410c72)) (q (w 0x4d406880608153 0x9963e988f080c3 0x1edc31b836b0675 0x23141cd88bf08a6) (w 0x1b5409a870111aa 0xf4c05485a700b6 0x176c2ee8aec8677 0x16bc05880d103de))) (q (q (w 0xd142d386bd0a12 0x187c41f436b81fe 0x26dc52881c5039a 0x288c1e4866f113a) (w 0x1bd436d87a30e62 0xdac4c18bc5164a 0x4d4380852701fe 0xf4c05485a70daa)) (q (w 0x73632086370c16 0x734229cb4d120d 0xf4c09a85270c16 0x319443f41cd8676) (w 0x18e45cf889d18ba 0x1c0428485af06d6 0x2a42d386bd026a 0xf4c07f83450676))))) (q (q (q (q (w 0x2a140008c2a86d7 0x1b5409e8ae319a2 0xc07f83450d7a 0x2622000c2d90626) (w 0x2c202ec99100ba 0x171c39a40b18002 0x30ac55e83c90aee 0x336c647413d8dea)) (q (w 0x1bd409e8b2511de 0x1c0402e8ae30162 0xd142d386bd0daa 0xc4c00183d301fe) (w 0x2b8c09e80008b8f 0x171c31c899911ea 0x3fc001836b00c2 0x1b542938313068a))) (q (q (w 0xf4c05485a70d7a 0x4d4293858d039a 0x242000c33b07a6 0x71451a40618c16) (w 0x27cc5658aa50aee 0x1af4284834501fe 0x182c030845306c6 0x214a030c1350a4e)) (q (w 0x1bd431c8cdb191e 0x33720e6c8d911a2 0x15dc0e280c7068a 0x27cc5658aa50eee) (w 0x1840e68363169a 0x1af409a85090a4e 0x16c05480010b4e 0x31cc577400187a6)))) (q (q (q (w 0x29a401e406186ba 0x1ea44da86570f02 0xb644d7879f0f4a 0xf635e86d50a12) (w 0x2a6477863911e9 0xc4c001803d105a 0xe241d883b71586 0xcee0a4839a839b)) (q (w 0x1eda1b5c82d1345 0x1b541a680610b4e 0x4c1748b9080c3 0x299459f804700c2) (w 0xd74639824504e2 0x73419d891306d6 0xe941da805b121a 0x41d883b71586))) (q (q (w 0x18e44c3400187a6 0x1d4c000405b931a 0x11fc23e89f88003 0x73607f834518d2) (w 0xcee1b1822916e5 0x1740588ae30279 0x3fc0e680030b4e 0xd3435e86d50626)) (q (w 0x190c31e88f501a2 0x438086471846 0x4d4293858d07a6 0x1c0461188d907a6) (w 0x17600086470c96 0x34418980030079 0xf4030890e807b 0x1741c483b5121a))))))) (q (q (q (q (q (q (w 0x23641e988f501a2 0x191c32587011846 0xcec4c6405d8002 0x236402e86cd0762) (w 0x11dc32586470c86 0x16545fe40018002 0x1844179405d8b1e 0x2c6323892480c3)) (q (w 0x33f209ec33d16f9 0x73636d82871452 0x2ff41b5c445154d 0x73417586b50a2e) (w 0x1d7c4028cad1706 0x1b2c4eb86db0c0e 0x190431c891f1242 0x2c448b86f5124a))) (q (q (w 0x60008b991186 0xa1a1cdc0691961 0xfb459e427784ee 0xca433883aa87a7) (w 0x19dc57d4329877e 0x13145d688a4877f 0x114e36487b30cc6 0x9da23ec6f9195d)) (q (w 0x9de392866507d2 0xfa6331859b0e39 0x24ca2c6ca0d170d 0x11f439145c78986) (w 0xefa23ec3ab0e42 0xdd41e043bf99d2 0x171e2e3871c8bb7 0x9d223ec59908f9)))) (q (q (q (w 0x15bc0c245dd8ce2 0x30c2b885188c23 0xb9c3b483870187 0x195e2a689da8c3f) (w 0x18a2392c5cb0ef1 0xb8460546298dc2 0x1dde1ac8c788e63 0x288a3bcc3611171)) (q (w 0x1b643fb47938eaa 0x1f2e2a88a028f67 0x2f423e9c3611539 0x1d3413f47f786ce) (w 0xa163a6828484ff 0x4f2402c6cf19e1 0x1b2c1f4413d8d7e 0x10be2178a7c87d3))) (q (q (w 0xb6a0d6c42b0359 0x1b8462242db8d92 0x1f4621687d090c3 0x30a2452c3631955) (w 0xd7458648ad86c6 0x22fe1b18bd89173 0x31c2464c363151d 0x1b1438548f186ba)) (q (w 0x276e1b38cb28e17 0x2d5a4fcc369152d 0xd7459049fd80ea 0x11f6365847c9407) (w 0x1f12457c58b115d 0x170c64a47c58856 0x10b621687c09447 0x21223e0c7550fe9))))) (q (q (q (q (w 0x1b1451247f5908a 0x6be0f881ae908b 0x272512c753150d 0x1b3c5bf409d86ba) (w 0x5b61b2816c946b 0x15e219dc6cf0675 0xd8c155450f8a1e 0x13ce36c84f28557)) (q (w 0xc8a2bcc7531699 0x1b2c13b43238d4e 0xc361868cbc84ef 0x262a310c6d50c41) (w 0x81c5034a7d86be 0x288e2a78a22940f 0x6ba0ddc0d70375 0x7f40b641af86d2))) (q (q (w 0x2a1e1b18d0282db 0xc3213bc3ab04ed 0x1fcc4cd430d8db2 0x169c2bb83ab8f46) (w 0x3fc0ed8af115da 0x2a3e37a80010a12 0x209a54bc1f318dd 0xa442134827894e)) (q (w 0x131438e42918e3e 0x41c19c84f2953b 0x2a279c2d9079e 0x289a552c4fb09ee) (w 0x5ec1c34aa797f6 0x2b0e0ed813a957b 0x31b2565c5bb1339 0x1ac0ae4aef8b8a)))) (q (q (q (w 0x2124066886895e3 0x2c8606a886c961b 0x2ce642f80cd10f5 0x236259ec9231909) (w 0x260a5a6c6390c7e 0x2d5e4678b538c92 0x2dce44e86491109 0x139a5becbb70a61)) (q (w 0x163c3cc4b7f8d7a 0x1e663a88a310b76 0x2e1e46a86491331 0x23023b9c7730001) (w 0x16f42fe4b6d96da 0x1ac419745bd8b1e 0x3b453c4b998d46 0x163c1d54ba18002))) (q (q (w 0x2e843a58a310b76 0x2e0c3b98b570ea2 0xdac00086f50db6 0x2df45a688530c0e) (w 0x26da3b9c0910d96 0xff601e83fb07fa 0x28341c980610a41 0x73c3be828314a6)) (q (w 0x18628480f91882 0xc62141c361007d 0x212a1fdcae307f6 0xdd43d14b5786a2) (w 0x2ae655c884a9743 0x2ef63a686d51795 0x1b3459e4bd18d7a 0x248c5fa8286967b)))))) (q (q (q (q (q (w 0x18dc4ab4bd98d9a 0x18f44c34bf58c86 0x1baa4aacbf512aa 0x1f9c3c18c41050a) (w 0x2dfa142c3510daa 0x2dfe52d800106a2 0x18202dcbc500b5 0x22745ed85b50b66)) (q (w 0x1af436a86411332 0x1d2c53c406186a2 0x1c0407e8061131a 0x10ac5bf8cfb06a2) (w 0x296c18982850a42 0x18635e85090002 0x3f6354869b0e41 0x1bd43a88b911335))) (q (q (w 0x1b341ac82e11252 0x147c2bb8061164a 0x1424189824d050a 0x452d87730d7a) (w 0x18602d8b7f19f6 0x1b5459283fd03dd 0x2a3c13f41ef81fe 0x1b5436d87510dd6)) (q (w 0x1b3400083510d7a 0x96c030890703de 0x33ec0008a5b0ee6 0x1baa030c05b16fe) (w 0x3440668b2504fe 0x1b5452d835100c2 0x1e8a030c0010d7a 0x8242f585f705aa)))) (q (q (q (w 0x33ec2a98b130936 0x8e401880350952 0x1b8c00083f9164a 0x1f415b8271051a) (w 0xd8402d824d11fa 0x326201ac77300c2 0x317c0868117086a 0x188c3b980350eee)) (q (w 0x17f201ac06100b6 0x7cc2e48a9714a2 0xe4c2c641ef8aa6 0x2c642da85b30f56) (w 0x7bc44e894d09e6 0x24e439e874b1332 0x1c045928bd119f6 0x188c35e86d50a12))) (q (q (w 0x4d401188fd00b6 0xd4483834100c2 0x190443f40238002 0x2f44483423990f2) (w 0x227216ac001006a 0x41c4f188970c82 0x126a1fec8fd01de 0x147c21d8577198e)) (q (w 0x29443cd442b8a42 0x26d429685a71736 0x1d2c37a842b0fbe 0x154c1fe8a790e7a) (w 0x1b341b382d519f6 0xd448383410046 0x435e86d50a12 0x18403e805b0c46))))) (q (q (q (q (w 0x732011c77311fa 0x1c0c49486b105ce 0x9c41468035849a 0x16c126836104de) (w 0x33ea16ac8fd00fa 0x41a486bd09ce 0x2e8c27943fd964a 0x21fc44e859903fe)) (q (w 0x1bac39e874b03de 0xb5448383fd0aa6 0x1b54592834901aa 0x23f43b980010d7a) (w 0x8c030805b0c46 0x29e439e8c8283df 0x270449489070682 0x9bc13888f30552))) (q (q (w 0xd9c59e82810492 0x1f401180c703de 0x447e805b00c2 0xd245ab40238ee6) (w 0x40f7c6eb00c3 0x260a16ac6bd0daa 0xd21fec74b0e9a 0xd840118607195a)) (q (w 0x2984054442b8ee6 0x1b541fe82d50856 0x252437542d58002 0x41fe86d505aa) (w 0xbac1c342d58d7a 0x421581ee8953 0x2a20f7c6d50d7a 0x7be00081ef1272)))) (q (q (q (w 0x1da43cc88270331 0x734270870305ce 0x24c456b824d195a 0x1bd418986cb0c0e) (w 0x218c1b08ae08857 0x289c28f828f050a 0x266c33282250aee 0x1e64674870307e2)) (q (w 0x435e850908a6 0x1b7c37a83130d96 0x8c21589bb12ba 0x256a273c5270ee6) (w 0x10ac4dd84e701aa 0x1cf43a586e911ea 0x96c000852703de 0x7be16a80230ee6))) (q (q (w 0x29e2273c1111981 0x14b600081ef1292 0x2c6444e83ed1681 0x11f443f80d50726) (w 0x1b6c65681cd0502 0x8c3b986bd0c0e 0x23d437a873d05aa 0x4296874b121e)) (q (w 0x3fc1fd43ed83de 0x28c21fdc2d919a2 0x154c0f98a970b7a 0x22741e684f288fb) (w 0xfec431847d1716 0x1b54284870108a6 0x8c365860b0d7a 0x252400182d50bb2)))))))) (q (q (q (q (q (q (q (w 0x23d44cc86f50e7a 0x26ec4ae81ef121e 0x4296874b07da 0xf362dd8a3083df) (w 0x7fc1f485fd0436 0x2e7c43f85530b32 0x26ec4ae81ef01aa 0x1d2c37a88f507da)) (q (w 0x416a852d0e7a 0x24c45e641ef8046 0xa4225807d090a 0x2aa453c8337159a) (w 0x8a4000860717c2 0x86e3b9802303de 0x2f6412283270659 0x186c66987190e36))) (q (q (w 0xeec1ac82e10452 0x1f44ae42d5986e 0x1f442f432790c6 0xa14193863912ae) (w 0x2b3416a843b0a42 0x1af4284831306b2 0x7bc01187730002 0x2f2c4d142859376)) (q (w 0x1b5410d828505ab 0xb521f6c0010d7a 0xfb406388710436 0x7bc00086bd0daa) (w 0x255a10dc7730046 0x218a16ac95d0c72 0xcfc1d4843106ce 0x32b421d890f039a)))) (q (q (q (w 0x149c3038be10856 0x9fc01187730d7a 0x86c3a583fd03de 0x2be42db43ed8002) (w 0x189422a84bb0abe 0x1dd45728ae315da 0xa144d180ff067e 0x276c43180cd03b6)) (q (w 0xfb44dd899512ba 0x9fc37489471332 0x7bc10d874b0e9a 0x43b980230c16) (w 0x628486d50d7a 0x4ea011c3e119d1 0x20b44f341ef8666 0x9fe35f88e68437))) (q (q (w 0x1b5400082858dd6 0x165447143339686 0x3234213433f8b1e 0x9e41ea43ed8842) (w 0xa96152828684f3 0xf5612686e30cc1 0x44738a611231 0x10d449543fb8daa)) (q (w 0x20b42bc442b8872 0xfee199852707f6 0x1b6c3a885c90755 0xfec48043ab8dea) (w 0xb9c19a43fb8002 0xd1414244538e06 0x215c1fd86d90002 0x8141f642858002))))) (q (q (q (q (w 0x2dba1f6c3b70eae 0x129c2eb43fb8daa 0x144458b44558946 0xd840868c6688fb) (w 0x12fc26d800e89e7 0x4260848c008a23 0x1f8a296c3691941 0xba419a455f98e6)) (q (w 0x8e36f80228b1b 0xcf409d87a10279 0x1a94359832c8b67 0xd8c11083088b6f) (w 0x1ea44da84b48b7b 0x9ec13e83f6896b 0x28c43a78bfc8baf 0x1bd41fa899a8bd7))) (q (q (w 0x17de065813c87eb 0x19861a6835111bd 0x1c6e518874b17f9 0x17e216ac9bb05a9) (w 0x16ec38d474f89ee 0x19dc39b471b8b8a 0x1dd61ae8c128ee7 0x86a3ccc5c51735)) (q (w 0x25aa3cdc799067e 0x1f8e00089630e92 0x16ec38e866311c5 0x209e01187b7067e) (w 0x253c4a6c64712d5 0x256e3a5896a92af 0x232a4ddc63712cd 0x2a3e4b589e38c92)))) (q (q (q (w 0x259a54bc0011785 0x1b2c3cd8acd8c72 0x2a5c4b5895b1232 0x33a23cdc0010fc6) (w 0xf2a3f1c6df0e06 0xafe2038403057e 0xf2e27e84f91561 0x160a18ec23b0639)) (q (w 0x1f343ca41038206 0x1a403a881089f3 0x160e1148c1e89fb 0x1e563cd828510bd) (w 0x23fa3e6c33d06f5 0x2a5e487895b8c8e 0x2b8642f863910c5 0x2b964908637123d))) (q (q (w 0x21ee43d863910fd 0x21ce439864710fd 0x2be6477863d11c9 0x2c5e49286391241) (w 0x2c6667b83d71739 0x247e4928641123d 0xfd63a883f51295 0x252e07f83450275)) (q (w 0x2bda1e6c5c50799 0x1a944174af7859e 0x1b8c5c04b3d8d5e 0xd25abc24d06b2) (w 0xaa41364b7f86c2 0xa1c58a89c11703 0xb9417184331452 0x15ac2ce4b918d4e)))))) (q (q (q (q (q (w 0x85e08d82169737 0x2e762e0854d0a81 0x19044ac85611311 0x26264cc8b870c8e) (w 0x2e725d1cc7f14a9 0x2f663728b370d56 0x89c1ac8ca9060d 0x18ca5edc2e1049a)) (q (w 0x2642397c8610e5e 0x25d648589751312 0x24ea4c4c6391331 0x2fd6164893b80ea) (w 0x1baa4bac98912e9 0x1b4c53049898d16 0x300634e854097f7 0x69e0d381ab0275))) (q (q (w 0x147a0d5c261083d 0x34409d4a919522 0x8f611e823e9817 0x1c4211fc6991871) (w 0x3542c582f71402 0x2e9a388c39d0d8a 0x122e36180d50916 0x280634b86a31135)) (q (w 0x5f2609c7510fb5 0x6c405d8379031e 0xa644e380369853 0x122421a827d053e) (w 0x15042f286690902 0x1c8439186970d96 0x19a605d81b11852 0x232c4f4848117c1)))) (q (q (q (w 0x18e4324866d12ce 0x239c40583a90cfe 0x1bac20386bf0f7a 0x1c842e38a750712) (w 0x1baa33fc96b09d6 0x196c33f47bd8d6e 0x25ac16187bd0e3a 0x246441b83510a06)) (q (w 0x1b54000879b10ae 0x163c37b84a7095a 0x129c25685028cff 0x163c2fc85fd03ee) (w 0x25ac32b8acc8f7b 0x7cc0fb867f12c2 0x1ef42fe81c503f2 0x1baa3dec58f0bf2))) (q (q (w 0x21644bc83510e96 0x8cc258480b8d7a 0x150c24086c719a6 0x1b445a049e9873e) (w 0x27a45a0c91b1016 0x7140f9867f0b8e 0x5e42fc81f70f7a 0x5ec1e081b30362)) (q (w 0xa742fe81f903da 0x1bdc2c787210e3a 0x2544321897082f3 0x12b40bc850282f7) (w 0x17e42fe81f7094e 0xfd42ba41798b1e 0x5e62c786f702f2 0x6c40d985451681))))) (q (q (q (q (w 0x5e434b869d0aea 0x7cc0fb867f0f7a 0x7142fc86f703f2 0x220a0bcc58f0bfa) (w 0x1b1a0d8c9790e96 0x15d40d881b38cd2 0x129c49986970d3a 0x1bdc52580610002)) (q (w 0x63c202880a8363 0x1bdc0d886cb0e42 0x17e427f820f0002 0x5e42c785fd07f2) (w 0x24dc19489728363 0x7b6369818f080a 0x7de4b8864112f1 0x1a7436585750366))) (q (q (w 0x6c436881ed0e42 0x17f437b84a7041e 0x17e427f800102f2 0x5820d8c3f90b1e) (w 0x18744e383c105fe 0x1c842e38a7506f2 0x1a5c35184810912 0x101433485450a86)) (q (w 0x5e437b84a70a26 0x163c2fe81ff0bf2 0x7b632488cc8367 0xde40be83c1093e) (w 0x1a5c39085c714ea 0x125a194c97907f2 0x184c5bb847502b2 0x1ad41e086070c2a)))) (q (q (q (w 0x1c8438e85c714ea 0x56637b84a7095a 0x1b2c1fac64112e1 0x5622a2c00108eb) (w 0x271c0be82e5001a 0x1c8453a83790782 0x15142b886f7094e 0x163c37b84a70652)) (q (w 0x44bc81ff07f2 0xf044ed81ec82b3 0x1c842e38a751742 0x5642ba86a50d3a) (w 0x6c40ff81b312f2 0x17f437b84a707f2 0x163c2fc800102f2 0x6c620587a282b3))) (q (q (w 0x1bdc4bc84750e41 0x18e43f989728367 0x246c4bc81b3121a 0x21320d9c0010b1e) (w 0x23720f6c34d067a 0xca60f6884b068a 0x5640d986570fb5 0x342384159895a)) (q (w 0xde4614817d0a86 0x1c8434b8c528367 0x191c4a841b38366 0x1516000847192f2) (w 0x1c84391827d14e5 0x1b1c05d8c2902fa 0x144c20281b30dc2 0x56428182030a8a))))))) (q (q (q (q (q (w 0x17e437b84a7095a 0x5660bc858f0bfa 0xde44e3417d92ae 0x80e4ed89e28367) (w 0xf0620a820f0782 0x10561078c1113c5 0x259c32b828512c1 0x27544b045458c72)) (q (w 0x28e456a85450f36 0x63c0d983c1082a 0x17f42ba8c2906f2 0x56427f896b02f2) (w 0x5f42538a750b8e 0x1bdc2c787210bf2 0x6c60d8820e8367 0x292c473866106f5))) (q (q (w 0x1b5442b81b1040a 0x176c3d141b18f36 0x6c456a81ff0406 0x6cc352851312c2) (w 0x129c39085c714ea 0x25ac0bc85fd0dee 0x163c2fc817d09fe 0x1b2c5e1417982b2)) (q (w 0xa120acc15902f2 0xd7453241798f36 0x1a4c16e845082fb 0x6ce32489788363) (w 0x80e1a8834511f1 0x83e473800111d1 0x30fa16ec34d10b1 0x1e6c19943798d2e)))) (q (q (q (w 0xf062dd87c68667 0x28da20ac0011001 0x2cec4b286d50f36 0x209a228c7571406) (w 0x1bd43ab84510d96 0x22843e785e288a3 0x151617083b106ae 0x1bc41c180b316d5)) (q (w 0x26ea2b8c451040a 0x1e6c4b28571050a 0x2b3451d8178850b 0xcce199857192d6) (w 0x157c4b5863b12cd 0x307c1ab80b3045e 0x232c19986f10706 0x114410282850ae2))) (q (q (w 0x236090808c850b 0x2582199c45b0a81 0x1d3a142c2850e0a 0x299448644518b7e) (w 0x15122b8c35d0816 0x1bc42c183830166 0x151638285788707 0x294c179821d04d5)) (q (w 0xbce1a6813b0efa 0x24342b8824501de 0x23a42a28389082e 0x21dc0e280cd0706) (w 0x1c1442c88d71406 0xa14000875706ba 0x6ce0d988cc8707 0xa1614283830002))))) (q (w 0xcce2df854d0665 0x315c5988c4f086d 0x153427b845b0666 0x31b21c1c5bf0dca) (w 0x2a2c54d0b7e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,1491011),(2,1013430877135978650),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,810728206269186100),(17,1153060606720876727),(18,224307217989731),(21,7932955736241568268438),(26,1040432681274671273),(30,26297272793356932942725145),(31,828762948294221974),(32,6752314567678965612584),(33,1134999471584419880),(38,7969822190145161560199),(45,1884388),(46,9335065932723052347456),(48,98966247579705),(60,84628017358716988490416135),(64,8449478083853298245780),(66,59243416400319521383055493),(68,106390194929467234999345183),(70,74356870875547284786266259),(72,1867944),(73,64987179224159200287596694),(74,9076874545743393079471),(75,9334921799940239065116),(76,6678478045741919027240),(78,9445836474104786903209),(79,11274756136),(83,9445773403368434622639),(84,15436513332),(86,633901773675085733208218075309),(87,1035925232349929606),(88,12885499968),(96,70374448881689),(97,14363025563),(105,2596457949340068861777887034310688),(115,98966516727957),(118,11274821689),(126,1153060608063275196),(128,9445732866023918813356),(129,14647106643980540108804),(130,103367511400510442348732423),(132,767558490878600102642631122951),(145,869295344739147911),(151,963870386419859607),(152,15099961385),(156,2352987320683521356116354364768264),(158,1387141674270367764),(161,1076457629264707728),(164,11275132968),(166,70376529518648),(169,58337681405932864185557137),(170,1139545960756265150),(171,8412688189493968707782),(172,9445872500154973249752),(180,8117436687224165285940),(182,7121258456903845126297),(185,9224371956933029240979),(188,1139537711398584407),(189,125358688501846),(190,7121298996998146695318),(192,139103590424749),(201,869295344739205270),(202,7969930299079226892441),(203,995384038536683655),(204,855784546461073558),(211,84628312538155611974737940),(213,633883637795520632512018964645),(214,30225949719762040749342724),(215,9445602263832808644761),(216,567607605098255768130859108740490856660998),(217,14362673238),(220,12617964804669589348377),(221,67103500276667713489936531),(228,792320313167218020418930860061),(230,1040455771220181161),(235,792320314347832159134479155231),(241,576525631274541081),(246,100065759141941),(247,13023653535211940134932),(251,15302574166),(257,105565330546713),(262,12544348967910376710164),(263,139102583685172),(266,16913375373),(267,8523364151435908800665),(268,77380587521266241387331744),(269,1139544861647274177),(271,10773348923201055662084),(280,1062975419295572101),(284,15302098972),(286,2150098843603716459575852614696964),(287,9039760383413524357277),(289,10847144917140509089798),(291,55617081744409742328144007),(300,1035927981732978822),(305,833265998501306502),(306,8458210500013480715471594657038391),(314,1071983720276615343),(315,626473226191728011716364329117),(316,32038858770779428822024222),(319,12080554068),(321,824253301151441046),(322,9335065928873889161368),(323,12483674284),(328,42540427933790804335859852463794749600),(330,75564874335436931207626906),(333,999917878961823879),(337,69520023849408354581545094),(338,105015844151468),(341,77379701933420670235254944),(342,8523224525002509721750),(344,999917878961578119),(346,16040902799),(347,8523224525001905701000),(349,96718788228417968880738321),(351,67132504475158226238641893904241582112),(355,6678423998692394975260),(360,534850246823776878918754173062),(362,1884360),(365,93090424327067394069930009),(366,963853888912826421),(367,8302016732800856170608),(374,100067639189659),(376,11400610305692517679124),(377,30575814025617213684602714348589334548),(382,3514653),(386,74357461319992925010313350),(387,846777897163456660),(390,3813849396033140247262066893537280421779357700),(392,70376529256473),(394,11437260579666835849238),(395,68723839262745),(398,11437841605041729232918),(401,846828364875970002630224830549),(403,761183661088899096),(404,100067638968377),(405,855785096552431766),(409,9076811512392852299977),(413,8449509611799938769065),(415,1139534415615606868),(419,38690238328064460303278105),(426,1108005919353659542),(437,9335151505515361181897),(439,1139544861982818492),(444,1103486374659940518),(445,70376663482421),(447,316950432567971496792972238868),(448,65289115463598735545761925),(449,1013428127551529143),(450,9076897086833086128283),(454,5071206587893929989214439466221718),(455,138554371571901),(456,419276395221449458094800193338749927718916),(459,309520072839492420532810653728),(461,69823878770930478168055943),(463,1013428127148531847),(467,6789217066326187810969),(469,9335151506614805823647),(476,8523395679932774949014),(478,1040449724912705683),(479,9445872511700381974702),(480,9445858989355889598647),(481,9298023808193998979227),(482,8523395679932774531204),(485,8043721778971679006760),(486,123710025072752),(488,534854781771479588856430534789),(489,12819202207),(490,69823804974946435258982534),(492,106115691282591),(493,12953575596),(497,1013428677843796115),(500,9445872513899338244253),(502,76473561115164140952289437),(503,684615317376630808),(506,125358687789142),(509,70374583083033),(510,15033442369),(514,1139534415481462938),(516,2854830260649422322543227170651933830379045033),(519,7121271975400583651463),(521,7969822190145161552008),(522,1139490979067232343),(532,8449437548707872800916),(533,8523220013704153186436),(534,262474119257666047147497807878),(535,32039670540121858879045636),(536,8449455565305607004329),(537,108311694327940),(538,109411205955716),(539,116008275722372),(540,124804368744580),(542,869278299288141848),(543,12617996332616766644255),(544,1139511323186667673),(545,9445872482560505200694),(549,112163609419908),(550,9076770979996205965462),(552,77379554481080116186833097),(553,9076640358012275703958),(554,1008928926440464542),(556,12027736546106405347334),(567,963883583378350214),(568,14362935382),(569,1035945575462789254),(570,1139545410261360726),(573,6752323575429251383431),(574,12618104422856248451091),(577,869295344537772182),(581,309510702520548154450635014173),(583,240186060320566859056284057629),(591,1031423831812808851),(592,15053020595190753755202),(594,112709740839044),(596,9224227824150619832467),(597,113809252466820),(599,891803993201492068),(600,120406322233476),(601,869295345343078550),(602,124825169935409667409109023),(606,8449622213886123122823),(614,58337386136381010359820311),(615,135254359982121),(616,9445732859425305387158),(623,8523301086745326813319),(627,6641544022998964535348),(632,106390195055573521922261009),(633,1040432130579177619),(636,2679079),(638,905316443633033328),(645,9076901570639759335574),(647,316947712484904400320446332948),(648,1076480171736342663),(652,119861130453138),(654,1531274456545656852),(658,2596435660676373731903298160820244),(661,7121289990348714803329),(662,58336906516566133330575495),(664,13423149096),(673,999917878962077846),(674,9445746393866841956512),(676,1013428127551529110),(687,8523265057949247438998),(688,8523427204579471057065),(689,93696104730988573517668377),(696,76471679385118693416771734),(697,68725986754615),(701,114852675792886373586526293),(706,85770296369245),(708,9076838540037124972679),(710,9076653868810755031187),(720,65289115463598185789964436),(722,138553499295900),(724,119687567288493311217205314),(729,18135916674775919785852948),(731,950363987329343654),(734,73751596286481079238762665),(742,1139531116677685405),(747,864796144030818462),(750,127008962437295),(752,1126030763625996447),(754,9076798002144061571207),(756,819750800968704151),(757,8043708269823674818657),(758,64987179224159199817810068),(760,576525631274623001),(763,11363464595622852796441),(765,68010268698602297154412704),(770,65289410679069454651039877),(772,15436906723),(776,1004404982089474194),(781,129757741613220),(783,5071206585475893846501901630660791),(784,68725987008568),(788,1071983720276877513),(789,131404995559591),(793,130857387475110),(794,9076838540037729075366),(806,14020102025498824892508),(809,76167787430468789033402392),(810,824258248752439446),(811,1040455223679312073),(812,8707894637619850805385),(814,1026920778988101686),(815,8412688185645274824836),(816,105565196328985),(821,138554371571884),(827,131407076245678),(834,833250047998459944),(842,129359564235807841105625138),(861,9334921795542730481829),(864,106692426510479379246260280),(867,9076798003793396162710),(887,1153058958661312671),(889,9445859000901500125390),(895,74357940935341590908985522),(897,12819292332),(898,1139534415212847287),(901,114852675792889672121196597),(904,309521886043722871594081992733),(909,1013432525396639873),(913,1153060608667254972),(914,120410953269398),(915,981897982156275784),(919,8523364144838167806102),(920,1031424932129742981),(923,140753462083774),(924,841875394796600938701922123796),(931,4612122914324849532953),(941,178283314408939000453610389508),(942,67102393472023290916814995),(943,9003051565391755419781),(944,1787965337157812228),(945,93394242494713510052200468),(946,1823994134176776196),(947,1842008532686258180),(948,75566866777478066511241399),(949,15385107025613780828180),(950,316950432383504056055876722708),(951,75564874335441879278280861),(952,3547445),(953,9445768915713202307246),(954,9445602263833748308137),(955,1040432131384615062),(956,824251651548455047),(959,9076653869361651949718),(960,3514649),(961,3547417),(962,7121289988698641997972),(963,70376529264695),(964,3547421),(965,824256599485046934),(966,1319612968828518444),(967,69823878703367138647023751),(968,10810242428942808555524),(969,1126035161873916063),(970,9334863232799689334808),(971,1783483730447679532),(972,139103724904655),(973,16979599447),(974,65289410679057909309161607),(976,2531609),(977,1153060609338359998),(979,58337681405931763667304593),(980,3383607),(983,3547447),(984,8523368657784919367830),(985,11437373169657520111635),(986,1108016365452378302),(987,139103120662711),(991,3547457),(992,8301904131263621701780),(993,2596440612436530882432694040633366),(994,262473514794756239832910438404),(995,1153058958460068023),(996,76167972019532010070442038),(997,8191322753158112985223),(998,70376663474229),(1000,30830486416546749686530052),(1001,824255500174696583),(1002,554661821920362761248994148500),(1003,1130537662728151236),(1004,756685010740740136),(1006,1026900988382969956),(1008,102762974748764479068282900),(1009,1153060606720794796),(1010,9002857885867559002276),(1012,869295895434641574),(1014,316941969902775772945469136925),(1015,3514711),(1018,54709501580141129143402520),(1019,815244452427931781),(1020,900800198816596040),(1023,9445746396616225120416),(1024,80273342496852),(1026,1031448572972146821),(1027,3383655),(1028,1134987379439861884),(1030,9003042556543501705380),(1031,8302034753247350628512),(1032,80273342496880),(1033,963850593599782998),(1034,819735405523927094),(1035,1153060609338491102),(1036,1035908187637710950),(1037,684627416702812184),(1038,1008926177124515936),(1039,1013416031312650393),(1040,105014636109975),(1041,563014832392904760),(1042,3468402264857574031380),(1046,139103724642493),(1047,9076838540037326184583),(1048,93091900089111838659616788),(1058,37783433354946641343717405),(1059,619041958920279965994392551591),(1064,76171551048213166906933438),(1065,15436415078),(1072,8523395679381877997718),(1075,8412688185645274931336),(1079,1076487319165960304),(1080,1031424932129874068),(1081,13423050780),(1085,15436316700),(1086,76473081499819325693460592),(1089,125352916467768),(1093,534855084039827981211637301380),(1094,689133764974657566),(1101,9298258017367942070468),(1105,1139545961628704990),(1106,9076667382909313130665),(1107,106115557138606),(1108,7121235938906178003079),(1109,4665489063924366747346849066451097),(1110,1031430429688012936),(1111,38690238296525518076616724),(1112,10330568524683177787400),(1113,106115557081245),(1114,1026940575633997924),(1115,9335151503865019818162),(1116,9445602263833748250784),(1117,554661821809682296806736838804),(1118,65289927187903518518485139),(1119,1013416031178530976),(1123,75564874335441879278264467),(1124,1153027619627016352),(1131,9445746381770603176093),(1136,7416419872882549883013),(1137,119860593524820),(1144,8301904128514305892512),(1145,105015844151461),(1149,72240106916522971331068040),(1150,1867976),(1155,15302311990),(1158,139101174472878),(1161,106115355779241),(1162,1040455772025577638),(1167,15302393920),(1169,139100905971886),(1172,8523251547150365376678),(1173,1040455772025577641),(1174,316941969976553742040918384669),(1175,130857387704518),(1176,1040457421293019305),(1178,711652310518341665),(1179,14362787959),(1180,70374583181365),(1181,7416419876731310383237),(1183,828762948696899734),(1184,1099005318040944804),(1185,981897982155882520),(1186,1126026915335233695),(1188,100067638255673),(1189,10330568524683647590420),(1190,688201),(1194,15436906696),(1195,1638484),(1197,109963377516598),(1204,77378373754333815486283921),(1210,7181353014),(1211,11274756149),(1216,106115355779217),(1220,70376529264691),(1221,1139516820946346144),(1225,8043748802220925706372),(1229,77380587633871626241040558),(1230,1013429776953188487),(1232,70374448889911),(1233,15436529718),(1234,6936804533563372576901),(1235,12618104422856248696854),(1236,6383316631413488566420),(1237,74356059178275094828277929),(1238,8302025743848535761056),(1239,11363577188362450542617),(1240,77379554359465331444269213),(1241,972895731106570438),(1242,3383639),(1243,292179541232660548004851425302),(1244,3416445),(1246,7564052382712138514580),(1247,1108016365720461478),(1248,130857387319462),(1249,9003042556543166087317),(1250,140753462083795),(1252,16912490593),(1253,56830744089193580362101210735569977364),(1254,846777897163235461),(1255,93696104730989123407880214),(1256,93694961032856553415680031),(1257,12544308438262644121620),(1258,1013428677844287638),(1259,1040457421494231175),(1260,7932928714643804045462),(1262,12617964806318856790047),(1263,762606125262424593148619759641),(1264,9445872512251077689564),(1266,9002857885867424587923),(1267,1139544860908855484),(1269,114852675792886372512718908),(1270,141300197097568),(1271,7121159369465303056526),(1272,1139544861244620988),(1273,139102986444981),(1274,2596440612436604691929739217338390),(1275,8523251547150365327526),(1276,1153027618821611673),(1277,1013430876934512799),(1278,9298190447976543060101),(1279,977365238222061640),(1280,1135042911152996548),(1281,9445872482560169549984),(1282,10330901836137660358676),(1283,58337533764408135539343493),(1284,9335178535360133865692),(1285,828762948696793238),(1286,3416405),(1287,2596435660676447550407540109606932),(1288,833201119059836952),(1289,1387138925356941332),(1290,2596440612436604691929739217649696),(1291,8523413693780588945577),(1292,559606929959856526646206447656),(1293,9076838540038265970854),(1294,559594840701660380353788182552),(1295,21270000853023623231395072899421569044),(1296,61576208130069),(1297,8523409190179820527769),(1298,9335151485721332916377),(1299,1153060609204256956),(1300,1040433780048076967),(1301,70376529338423),(1302,93090424349583742737989661),(1303,1112492474403037332),(1304,119860593524848),(1305,106115691282516),(1306,69217792390001096586739844),(1310,9076901584935490994326),(1311,855785096552530070),(1312,8449437547607555735699),(1313,576525631274541109),(1314,8590385205),(1315,1013416029701980302),(1316,65289410674550461256761476),(1318,981897982156111924),(1319,972890232944377992),(1320,76472860125379091734855782),(1321,3416373),(1322,1040437629077045417),(1323,69822882543159460287029401),(1324,92367634571304),(1325,15302066200),(1326,69822882502625414171771012),(1327,1071983718196240553),(1328,70376663556149),(1329,725166958697775132),(1331,1040437629077069993),(1332,3514709),(1333,6641553030194527731764),(1334,725163659089313856),(1335,70376663719992),(1336,8301940144665598804025),(1339,9335052421375286984858),(1340,70374583345208),(1341,1013416031312748701),(1342,1139516820879048857),(1343,8523301086745796616327),(1344,9445872513899069612189),(1345,869294245496037512),(1346,11363577185613537116185),(1347,9335092958717990576297),(1348,21270183535851542844432484381137190932),(1349,2596457951153051578161181973782553),(1350,93394242494730004807254076),(1351,1376340),(1352,6896781871368011090964169355599892),(1353,120411020517574),(1354,126455112458280),(1355,13423263798),(1356,9298226478423836270728),(1357,67102393472023290447044755),(1358,77380587633871627314897093),(1359,316950432568012042933312421917),(1360,16912490561),(1361,6789194545579271790725),(1362,1013429776953188485),(1363,9445872513900344877244),(1364,1139536614974398628),(1365,76473634987712128386293907),(1366,93696104744503220824875046),(1367,2810167),(1368,981897982156013608),(1369,76473634987712128990462130),(1370,12544222866021097578525),(1371,9297992271997732044824),(1372,54407270269365307329486900),(1373,12617996332616766767159),(1374,75565944255605904046964895),(1375,16845750444),(1376,1013416031379857565),(1377,84627205701971148200394772),(1378,40546099102837638794618783209112641556),(1379,7708157487304587255841587886260244),(1380,60755311558116503454924933),(1381,1013432525732257927),(1383,38690238296523319187750941),(1384,2596457951153752716583163855863828),(1385,38690238449674296438202388),(1387,1071983720276615337),(1388,131407076245681),(1389,76473634987712128721838227),(1390,9002839869819446468756),(1391,93090424309049696622772249),(1392,15436283928),(1393,3467926510924654703377131268278102849885487124),(1394,126459139588160),(1395,106390194929471083625316381),(1396,70377133244471),(1397,1072182108116885335159970635805),(1398,2352987320683521464206593913700372),(1399,9445746394416597770400),(1400,65287897906426778783719557),(1401,9224480053219691053215),(1402,11275567132),(1403,58337681405931763667296401),(1404,126457260441652),(1405,1153060609338491070),(1406,6715317457704702353462),(1407,12618104419006816870422),(1408,779215655408902277),(1409,8523260544995784310824),(1410,12544348966810663755796),(1411,6789122479188067024919),(1412,66499000599473590939918484),(1413,93696104744499372399837215),(1414,6198808653876867432469),(1415,7785431306752970793092),(1416,125905088127045),(1417,68009493773195773224362132),(1418,1108012517093875847),(1419,15436611648),(1420,69822587354720234819076232),(1421,792320315380849827261744128025),(1422,75566940623001156840808595),(1423,113260906135695),(1424,6715317451105015078933),(1425,74357940935336640959070380),(1426,15302295604),(1427,8449437541010284544133),(1428,9076838541687533412518),(1429,9076811512942943682758),(1430,1139516820744765464),(1431,633897540553135672388972970128),(1432,999917878961954963),(1433,972895730301067411),(1434,70377133318199),(1435,1126023616330735799),(1436,8486204919017993052181),(1437,15100870713),(1438,1040447525889581191),(1439,828759099802173573),(1441,98967322034233),(1442,9076694401758298259591),(1443,6715299436706505596949),(1444,8744747577974843482260),(1445,7969822193993922060423),(1446,1376359),(1447,12581210930860203229206),(1448,604180027954741832651149353093),(1449,15033172009),(1450,77380587521266241387438240),(1451,1040435979809628329),(1452,77379554463065167451390111),(1453,77379554476576516559077533),(1454,8389140535),(1455,7969822190145161576581),(1456,633901169285962898889598427296),(1457,75566940564452161588019367),(1458,16913301628),(1459,2064501),(1460,74357129233564152391721113),(1461,106115154485398),(1462,12215189558),(1463,70376663457817),(1464,2596457951153752788644606385995844),(1465,11275583518),(1466,127008761233574),(1467,1022418282630906004),(1468,9445859000898815402159),(1469,9076622342514455814294),(1470,1638568),(1471,1040432130780635289),(1472,8818331890087829471368),(1473,127008761307337),(1474,1013428677844189334),(1475,1376363),(1476,1867817),(1477,819742001116930071),(1478,8449437547608159715461),(1479,4381478367606713826228097866858628),(1480,4685796226887568003430141805232260),(1481,7933050317332106633369),(1482,8523251547150365401238),(1483,8523368653936024158343),(1484,1022421581367271574),(1485,1135030266232406171),(1486,9076811512392852250822),(1487,810731503327289365),(1489,1040440378527244457),(1490,810733705034899477),(1491,12544348966810663952413),(1492,1135011022027219100),(1493,1540282755446382614),(1494,129757741613093),(1495,1108016365720871110),(1496,9445800424966601416864),(1497,65289410719601851297374341),(1498,9298194926832661831741),(1499,1638441),(1500,1013428126947401881),(1501,9297978755151536250903),(1502,522470888927928375),(1503,125355601207437),(1504,113260906021007),(1505,1867860),(1506,1884261),(1507,15302295669),(1508,125357748813876),(1509,576525631274623031),(1510,100065759207481),(1511,6752319063033396625460),(1512,436896998315532343),(1513,9445602261634255282336),(1514,1013416031178530973),(1515,9002857885867424759941),(1516,8302003217603390611639),(1517,69822218406320263755006085),(1518,130307430523045),(1519,9002857885317668872356),(1520,1040457421158785193),(1521,9261373529272213880982),(1522,968380035039142047),(1523,1040455773166313607),(1524,1153060607727689918),(1525,106115690315806),(1526,84627943571735746252578835),(1527,9002880406064719110308),(1528,130307430523052),(1529,19275672131033363205785930835484155924),(1530,7416460413526003228805),(1531,139102650900639),(1532,68010194790009567702106260),(1533,70375656923189),(1534,981897982156210240),(1535,62870636594536924620849285),(1536,9076901588234093125830),(1537,1139545960554700990),(1538,562997787881906232),(1539,106390195001530326931054624),(1540,767558489956262898957153460249),(1541,84627943571747291191779350),(1542,106390195055573522459525152),(1543,7121289990349184696480),(1545,9335088452921286385870),(1546,69218973103236599478550661),(1547,1139544861982597308),(1548,84628386293598462681448465),(1549,138551351058545),(1550,1153060608667033781),(1552,141304223629376),(1553,141295566585920),(1554,6789217067426303516838),(1555,108312969494662),(1557,11437373172956055117849),(1558,7932969250889076744342),(1559,138551351058529),(1560,767558489734897463723427094553),(1561,1008928926910218396),(1562,9445872510600266490044),(1563,1031427681043259561),(1565,981902380337037398),(1566,7969961829224622252167),(1569,9261364504478491115668),(1571,9297978721614351212598),(1573,74357461319984127709347974),(1574,67707815819711113755492488),(1575,972891882211819653),(1576,2596435660676447550407540109213716),(1579,8191327264457543311495),(1580,9445872513898734067886),(1581,1112492474403037348),(1584,84627943571747290721992712),(1585,70376529649720),(1589,106390194929471083625586717),(1590,77379554490087314904653984),(1593,106115691372716),(1594,1040429932092973222),(1595,12544348967910376710169),(1597,1139545961628442814),(1598,1139536614974202029),(1600,11275534360),(1602,73751411801025943365296276),(1603,74357719556396108056346774),(1604,102763306875732796166021140),(1605,68723839270967),(1608,8523413684433464918150),(1609,7969898772232433639577),(1611,1031430430090764457),(1612,59848580340443732211957862),(1613,84626873538978432130621448),(1614,576524530890579993),(1615,8523251547150365376681),(1617,15089819494548301324294),(1619,76170776127303093832450181),(1622,1139536614974136489),(1626,58337681405931764137042065),(1627,9297920205609078169724),(1628,73752924623201618802016388),(1629,972891882211311685),(1631,2535541386516779351824868166516756),(1633,1013431426018943123),(1634,102762974694719630111481861),(1636,9335065932723052249140),(1637,69521204585161854402232454),(1638,619044377067098614631819894934),(1639,1062975419631083653),(1642,1112515015532159109),(1643,74356280539203979342659716),(1644,106390195001530327400390673),(1645,139103590424767),(1647,936859236565573641),(1648,7379521872338403491912),(1649,77378373727307819205763225),(1650,7416419876731041906833),(1651,77380587633872726356902081),(1652,1153060609338237118),(1653,102762974766778877577830420),(1655,60755311558114304230326407),(1657,9076838540037124710535),(1658,4645206650088478516527827694837896),(1659,7121280983148990349448),(1660,316941969718299325008984662045),(1661,15302656096),(1664,12080971828)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2053331 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29f2142c7050509 0x238a142c2850416 0x15022bacc3b0002 0x1b7445145798d5e) (w 0xf9426d86768b07 0x18043ab8be90b06 0x17042a7820b0eae 0x10d421b8b2a8b7f)) (q (w 0x153c00780110016 0x16fc370858f0b2a 0x82c3ff85bf0f32 0x15022dfc7570a9e) (w 0x170430045c78dba 0x178e34b89e08bb7 0x3002309c5b902b1 0x1b745ce46158d2e))) (q (q (w 0x15042e1812a8c77 0x19a62a686e10f62 0x2f8a13fc6bd04fd 0x28f438e467f8d42) (w 0x1c4a2f1c67f0bc6 0x147233fc70f0d02 0x1e0c067813f0036 0x1a063fe8a0d1006)) (q (w 0x1a5e3378467125d 0x33822fbc39d0bed 0x1a863bb824d0fee 0x8a439887790ff1) (w 0x1a863508955093e 0x55636e85c102a9 0x8ac30e802904d9 0xec00d842e8d4b)))) (q (q (q (w 0x4ec09f851d0a3e 0xee34486ea8037 0x10be3fe8a0d0a36 0x145417481210189) (w 0x1a9c3598540818b 0x10d421b85408de3 0x2df422280908def 0x240c00089008e0b)) (q (w 0x1c4e45981a28e1f 0x2a62096c0b30259 0x1c4215474f8052 0xd84126826f0ef2) (w 0x44b147b189e6 0xd8c4538c848f7b 0xe543a284008f9f 0x1f6e2a786008803))) (q (q (w 0x160a3f9c6d71029 0x1af43f045838b82 0x17ee2cb85fa8fc3 0x1b7427184e9190d) (w 0x1f6a271c5d30382 0x273a2e9c7550b82 0x2b4c37547db867a 0x7e45ac47ff8d72)) (q (w 0x209e26085fc9017 0x19a23fcc6470ff1 0x49c3c5466988c2 0x228e33086ea9143) (w 0x10d42e3854d0ff1 0x20522e3c5c1086e 0x18e436b87d91932 0x10d435e86eb0c92))))) (q (q (q (q (w 0x171c40e85eb1267 0x12c425284ab07f2 0x1cac4cd49bb9002 0x1dfc366854b0b3e) (w 0x4c08d8b7b0882 0xd041a48943102a 0x1bd44dd833706a2 0x129425584350962)) (q (w 0x11062e386dd086e 0x222c3bfc5510ff1 0xd044a188150236 0x10d419b835101da) (w 0x1fe625884a50956 0x10d408d877f0a8d 0x1b3c44d477f886e 0x1d1c3208013116a))) (q (q (w 0x202421984391002 0x129425585c7103a 0x19043ee488b8962 0x1dfc445881a9377) (w 0x1baa3bfc4410dba 0x129425583f90bd6 0x205436b86b90962 0x171c40e87f90efe)) (q (w 0x202425884a50956 0x18c440c44418882 0x171e21a84390c72 0x229419681ab17bd) (w 0x22ca0d5c36305c2 0x23cc213409b8136 0x226c45a45eb8842 0x1b3c45a477f8c82)))) (q (q (q (w 0x324a3bfc6410efe 0x191c3ec87270aa2 0x12ac21a84330c92 0x30da393c4b1094a) (w 0x1f6400987f9914a 0xd141a9834d102a 0x12ac2208bfd1117 0x206c36e84a50962)) (q (w 0x24cc393c9bb0e4e 0x12ac2e0881d0e92 0x22d640084b1094a 0x24ce5fb87b70255) (w 0x1af412687f30dd5 0x171c40087d91032 0x1b7439386490c72 0x20242a789328b8f))) (q (q (w 0x171c3a4873f103a 0x1b7445a85410a96 0x10d4258844117fa 0x171e21b84a50956) (w 0x30ec3cd873f1011 0x12c425284ab0b8e 0x2763aa809c8e4f 0x124424b807b0a09)) (q (w 0x32643e688148fe7 0x1c9c21a86d50c72 0x171c61d86490fb2 0x1c9e25584a50962) (w 0x1dfa400c3e715ed 0x30ec2198439082a 0x129425584b10b8e 0x203a20ac7270026)))))) (q (q (q (q (q (w 0x2abc18a44398416 0x1c9e3a881588957 0x130c11a80270929 0x125644d86170532) (w 0xb841ab840f16d5 0x3840388bda881f 0x1ddc27981171026 0x21c431b89708eff)) (q (w 0xd24474877f12e6 0xd4442c83411206 0x45c23d477f81da 0x2164070877e88f7) (w 0x1dfe1a488e906a2 0x1dfc409849f03ed 0xd4442c80ed08f6 0xd2447483411206))) (q (q (w 0x43408b881281db 0x19403888128eff 0x1a3c3498ad0901f 0xbee361876305f6) (w 0x3212245c39d0915 0x2923b1c30b18ea 0x150a409c0ab09ba 0x312a45ac4e109ca)) (q (w 0xd9c2f6497199e6 0x271e30389149377 0x93467b82e7193d 0x15ac0c249cf86ba) (w 0x6ee0f481ba93b7 0x7a60ce83c30345 0x101a1e1c0310701 0x1b1a0efc39903be)))) (q (q (q (w 0x26d44e549e18b72 0x272e3be877b14a6 0x333c24d84fb1531 0xaac19d49e3888e) (w 0x1a3c34988448557 0x122c34687108d1f 0xe3a347c34d0d1e 0x2bac3fe47118762)) (q (w 0x26a411a48039006 0x21160878546846b 0x264e4c9845b0015 0x286c0098adb1451) (w 0x1d7c5f386e1195a 0x340405486cb0c0e 0x130452649e9964a 0x57226cc56509b2))) (q (q (w 0x2cbc3994a1b81ba 0x28e60da8600946f 0xf14092811f0ded 0x1bde1678aa2824b) (w 0x186430e84c70e9d 0x15fc473474f8456 0x314251ec5df1477 0x292e2bf86c30a12)) (q (w 0x29963998ad9083d 0x338a1c2c0c30709 0x98a539c1fd17a6 0x156316862f00aa) (w 0x2394131c64711e9 0x83a53ec4ff14eb 0x1b845d749e993d2 0x135c4f48af91792))))) (q (q (q (q (w 0x23d2551c20f09b6 0x2da2557c8eb0e92 0x27a42804acd8dca 0x2a8e5518cc90982) (w 0x6f609381eb0379 0x1b1c2a584870ab5 0x4a409084b0890f 0x23b430d822b090e)) (q (w 0x23a432d860d0dca 0x10ec34685090e12 0x1ae426c85250a3e 0x2834260859d0ace) (w 0x15dc2f387fd1372 0x23ac3a088e709d6 0x1412292caa311ee 0x12c4592822b0dee))) (q (q (w 0x1b9406284870252 0x159c2b584ad09b2 0xcdc55184c10b3a 0xd1446e86611686) (w 0x1fcc47240c59096 0x146c22784790876 0x23a42ab85090a5e 0x14940638137018a)) (q (w 0x1bac1a28b4311ba 0x1ff43fd8a0d136a 0x1ae42bb84eb0bce 0x239c47588f70e82) (w 0x2a8c260859d095a 0x26c0df40c59096 0x237416783df083a 0x212c19b83451686)))) (q (q (q (w 0x237c0e888870dd6 0x212c0f2883303ce 0x16742b580c5038a 0x1ae426c85a50982) (w 0x23ac55188f70e82 0xa1c38183868137 0x196c30b82310d3e 0x1c242ee86070712)) (q (w 0x26e4476843b0e1a 0x179c3fe86c1085e 0x48444384b103a2 0x23742438129024e) (w 0x1b5c37388ef11d2 0x1b4434386d30daa 0x15dc275884b0136 0x23dc3a086b909b2))) (q (q (w 0x15ac2b488e711d6 0x2a8c260859d0ace 0x3162a88acc8137 0x141209bc9311a01) (w 0x13cc5bf842b1602 0x4dc2328d01049a 0x2a42608501164a 0x2a4c23080a8826f)) (q (w 0x12b404d85010aa2 0x6fe55184c10b3a 0xf6c20a88b30951 0x894115824914ae) (w 0xb3c1b4827304e2 0x237a0f2c9d700f6 0x2a459281e5177a 0x140447a85051a02))))))) (q (q (q (q (q (q (w 0x4dc46e81bf11d2 0x12b42b4856b0136 0x1304475859d0b4a 0x26e55188f70d72) (w 0x29c44a489e31491 0x2ae4375807d066e 0x17bc35c8d01164a 0x239c36a809b0bea)) (q (w 0x29d455188f70e86 0xf0446e413791d2 0x31dc3f387831296 0x21ac4258ba503b2) (w 0x104c0758b12837f 0x6fc03e868513c6 0x2c942b485910c92 0x13dc52688f51a02))) (q (q (w 0x23a409b88df14ea 0x239c55188f70982 0x20cc2fa85ef0be6 0x293209bc09b14fa) (w 0x4dc53a84f70cae 0x26e260809b0152 0x26ca09bc4ad0b39 0x136c26b81bf938a)) (q (w 0x79600f87c483b3 0x10be36e8cdb19d1 0x121e3a986dd19cd 0x152a254c753085d) (w 0x304a258c6b3064a 0x131c54e44d78b82 0x136634e853b0926 0x2ffa280c073161d)))) (q (q (q (w 0x275c3c7406d80da 0x2f9a292c0a906d2 0x191c472453b8c0e 0x10e2292c8f50a4a) (w 0x17f22abc9ad1596 0xcc204dc6010136 0x156e37282e90242 0x64a2b3c075164d)) (q (w 0x26a2b4c93100a6 0x1bca04dc5c10eaa 0xacc40b456b8df6 0x167637a87351336) (w 0x14d629a85390e75 0x14e61b481f10fa9 0x112a2f7c6071959 0x197a264c02f0992))) (q (q (w 0xa922f9c07d08c2 0x4aa152c375051e 0x17042a08b850a2a 0x3d43b0460d8dba) (w 0x12ec0d6465f81e2 0x162225dc5210a3e 0x1bfa368c6e308ca 0x1c0c30f46e78a2e)) (q (w 0x9d415983348dff 0x1bfa3b0c6e304a2 0x181c371833506ea 0x1aac13e86cf05c2) (w 0xc2a37fc0bf0a2a 0xc7e1708375063e 0x187430c84c70cd5 0x187c5ca83a905fe))))) (q (q (q (q (w 0x1aac13e86cf0c0e 0x1bfa17fc0bf0a2a 0x1b3c05c82ff063e 0x1b8c30382e11646) (w 0xbfe13e82810d9e 0x1ad45c186fb0021 0xa7418780b91386 0x8bc30e8619098e)) (q (w 0x181c3718251050e 0xc7e17f86cf05c2 0x187e19a872d0d69 0x1b3c17080b30172) (w 0x1b8c303831f0c5e 0x186414e830e8173 0xa1a18fc6cf045e 0xbfc05c831f0bba))) (q (q (w 0xa1a05cc2e10c0e 0xc7c187866b0752 0x187430c89c30892 0x94c21a8233100a) (w 0x1b8c317862d04ea 0x2e436782e10c0e 0x30c491829484eb 0x22dc37a86710e06)) (q (w 0x1b3c170860718fa 0x1b44225429584ea 0x226c30c8233184e 0x1ad428c84a70cd6) (w 0xb8430386e3157e 0xa5614a80b90d9e 0xcc4e186d10865 0x181c117831f0c3a)))) (q (q (q (w 0xbfe05c86cf05c2 0x20142374295852a 0x1d8448a8053086a 0x181c14a82510ce6) (w 0x9d613a80b905c2 0x162214ac4151021 0x19aa225c6e308da 0x112418786190752)) (q (w 0x181c2198033184e 0x171c408446f8d9e 0xa1c237861d0466 0x1b8c318825105fe) (w 0x112c05c86cf05c2 0x19aa237c60704ea 0x2c28986b50e2a 0x18644e18449061e))) (q (q (w 0xbfc21a82330c3a 0x2e436782e10dc6 0x119c23086070896 0x2aca05cc27508de) (w 0xd4c43142758a26 0x229c1178bee85ff 0x2492237c6cf18e6 0x246a2c4cc1b1542)) (q (w 0x266a2e3c9790e96 0x160c02e81550ce2 0x1d2c3a4891d0f32 0x24fa02ec6f50e7a) (w 0x253a316c2e115ba 0x38c14a46738c8e 0x442c40e381b6 0x446646ff90ae)))))) (q (q (q (q (q (w 0x354457472d9196 0x114c1434761959e 0x1b8c4a085dd044a 0x25ec567887688a7) (w 0x122a3e2c96111d2 0x267c43f89790a12 0x11945be47d592d6 0xa0c11287788fe7)) (q (w 0xa54029846516fa 0x1fce3f982949023 0xb9c30c82250399 0x1b8c229861f098e) (w 0x21aa229cad70c0e 0x23dc473884b18ee 0x1f160a687c48c3f 0x21ae4b58ba50e71))) (q (q (w 0xa3c4de89890f89 0x199c112826d0c36 0x1c0c1f58185066e 0xcd43c58cd70b12) (w 0x114c34f86b70d96 0x1fcc0c9851901d2 0x11b402580531022 0x3c12980b90dc6)) (q (w 0x11ac31a404b852a 0x23ca074c2530dc6 0xcac138818585ce 0x1ec41b0807d055a) (w 0x10d4219849684db 0x9b6126826c87d7 0x90e22c84f90485 0x1072229c0cb1935)))) (q (q (q (w 0x73222cc1f106ca 0x1052235c6a90dfa 0x1b3c119830b05ca 0xd744d54415860e) (w 0x1d542e0877289f3 0x1b9427c83e114aa 0x14661a68c6089f3 0x8a31acb4d10a5)) (q (w 0x46c3bf40238ea6 0x1c9e2dd87268d6f 0x281a0bec3dd02f9 0x1b2c1b5477384fa) (w 0x16f61d685bc86d7 0x11f2296c1f10a59 0x82c2e9447d8db2 0xf0637d83c08ba7))) (q (q (w 0x2112228c54d08a1 0x17440ec477f8a2a 0xf761ee846e83b3 0x422237c6c30af5) (w 0x16641f641098db2 0x15ee3a48cd887db 0x6f2092c6e10249 0x17440df41bd87be)) (q (w 0x16661ce8760837f 0x2982022c0450485 0x1d44f142438e86 0x136635584d88ec3) (w 0x2392179c0cb05e5 0x45c3bb46a18d42 0x13cc5e487f70fba 0x1a843218931049a))))) (q (q (q (q (w 0x8a43bc88188eef 0x23bc4aa849f0e62 0x1dde350863d0eee 0x2a5a3e2c647121d) (w 0x33d414147778eee 0x2c94112807d164a 0x127c39882948507 0x2e457047f388f6)) (q (w 0x217c05c885c9023 0x2f3442a863d0c86 0x1f72422c35100c2 0x1b8c2798227168a) (w 0x2f244aa82e10f62 0x23d2429c6a10c86 0x8a43bc485f8172 0x214c42f847311de))) (q (q (w 0x2a5c350863d0c8e 0xd0419b88450eee 0x1d7c1f544738692 0x1b3c4d189d70d43) (w 0x154c59d807d093e 0xd241a088dd120e 0x1dde2938b3b08e6 0x93452487f71649)) (q (w 0x21162a9807d04da 0x214e4cb8637131d 0x1ddc1a4884500b5 0x21162938b3b08e6) (w 0x1fcc05482830f61 0xd242a98777108a 0xa0e2938b3b08e6 0x2f3403083511021)))) (q (q (q (w 0xd44141806194b6 0xeb45148ae08507 0x2dc4454473992e 0xc1c1848c5b139a) (w 0x268a3bbc6cf066e 0xeb44538a29048a 0x9ac13980490eee 0xd1419b8c971226)) (q (w 0x3092024cb3b0452 0x2d5c1eb8c731226 0x2d5c58b43d7849a 0x4b4438477787e6) (w 0x28fc1968ae50496 0x1fce36f82e116ae 0x20461478c37123d 0x20441358b03162d))) (q (q (w 0x1ddc3f987030442 0xcdc4278203068a 0xb1a3bbcb3b0262 0x133409c89110b16) (w 0x142435e8001068a 0x1b3c52d4139838a 0x31c17285bd0272 0x2734183805901ca)) (q (w 0x102c1108a83025e 0x2f5445f83db07ce 0xa0c3bb85d907c2 0x4be59d83370a4e) (w 0x8a439a86ed1589 0x296c30386db0d9e 0x4e641285a715c2 0x204489847304d5)))))))) (q (q (q (q (q (q (q (w 0x2cec19b8229192e 0x162c09c80c714b6 0x1fd44268843020e 0x1ba409885d907de) (w 0x2cec5ea812f05de 0x149c14187770eaa 0xd140248906825f 0x149c1418777025e)) (q (w 0x4be36f87f88093 0x1ddc02483d700b6 0xa0c59d83370a4e 0x11145d182d48093) (w 0x13942948943089e 0x1ccc39a861b0b4e 0x196c30786ed10ba 0x20a410e867f0e1a))) (q (q (w 0x1f7c53482fb136a 0x1b7c582858b073a 0xf045d2884307c2 0x212c3aa8ac103da) (w 0x1af400086d510ca 0xcdc02486e90a12 0xc8c0c941319676 0x4e61f0824d193e)) (q (w 0x187c3ef89b50152 0xd3446e8a7b0eaa 0x436a8131068a 0x4c60248b3b066e) (w 0x1240988661109d 0x89401a40498506 0x23e448f8b170f62 0x2cec19b88df067a)))) (q (q (q (w 0x245a098c2830092 0x137c35040b18162 0x2c403e8553162e 0x247c24f86cf0452) (w 0xa0c59d83370262 0xcf448341318092 0x18141e18b250f62 0x104c1cd8867086a)) (q (w 0x1f42a98b1300b6 0x23f459d83370416 0x9342b483d48507 0x29d419e82c7952e) (w 0xa0c59d82d50c0e 0x9ac12482d48787 0x325c19d8913114e 0x2cec19b83c30452))) (q (q (w 0x2b0407543c38506 0x1d84456841307df 0xf0c03e85531626 0x124098820b0506) (w 0x429383371676 0x113c5a78ba68093 0x2d9459288670472 0x3bc1f7876101ba)) (q (w 0xda40b1841302ca 0x142400086d500fa 0x14aa098c20b0aa6 0x19ac1c78a790526) (w 0xc424d861b09f6 0x59402480010066 0x2dd2141c5530416 0xa0c14a8b4b00a6))))) (q (q (q (q (w 0x82c2a981630826 0x4c431a80910c0e 0x181c0868c908507 0x267a1c7c6350122) (w 0x2db21e1c8db0c92 0x2bd424582d90966 0xf0c0af80d7016e 0x26b46618af4816f)) (q (w 0x117424482d90916 0x2dc086838f16da 0xa0c0398067052a 0x82c2a980490a12) (w 0x4c41e18d010c6a 0x120430d40b78002 0x67439e82150c06 0x405d8a79046a))) (q (q (w 0xa5466180910092 0x67631a845d08ca 0x6740ae84891359 0x119414a80d71986) (w 0x18d4105855308ba 0x2db416c848b15ea 0xf0c28480b706be 0x4c40248d010002)) (q (w 0x181c0068c90833b 0xa0e31a8091046b 0x12644ce85910aad 0x674141829500ce) (w 0x122c57a820b0aa6 0x2dc1af8b6d05b2 0x340400083c30a12 0x1e4a0cec1310092)))) (q (q (q (w 0x13ec44d8a010d32 0x111c0ae849b0266 0x24003807301ba 0xb642458af5033a) (w 0xf0c05b835f16da 0x24431a8d010c0e 0x142400085270262 0x2de10585530092)) (q (w 0x29e4265873d0c05 0x121424486171136 0x423282950826 0x18d430385530092) (w 0x8d2098c0910d9e 0x67604886350172 0x67414a8b4b16e9 0x24431a86070262))) (q (q (w 0xe6c14a41318aa6 0x2c4c456841300b6 0xd945d9813100fa 0x2de2a9820b016e) (w 0x39605b8ac101c9 0x1d8c517869b0c61 0x29fc67b83a101ca 0x22b402d8465049e)) (q (w 0x3961b1829500d2 0x714066858b15d9 0x3fc5ea88bf0472 0x2d9402d83d7120e) (w 0x451a813194b6 0x2dc02485090d7a 0x676072800d06c6 0x142435e80010261)))))) (q (q (q (q (q (w 0x265a098c3630092 0x31dc39c82358c72 0x21ec458877d141a 0x5f423982491346) (w 0x244c143805904d6 0x325c45685bd0612 0x36c09886cf0452 0xb940ce80c70166)) (q (w 0x142435e800101ca 0x4c202cc363016e 0x2dc02c8075115a 0x226431c889c80b3) (w 0x2dc56080e681b7 0x208c43140e580b2 0x1af400086d510ca 0x193c132890a81cf))) (q (q (w 0x12453c41318ca2 0x243c09e88f4833b 0x1e32132c73f0e0e 0xc6c10f82a106da) (w 0x2b8c14583190042 0x3fc01e82d9150a 0x147c13288f71222 0x294c50681310a42)) (q (w 0x142435e80010daa 0x1354022403d8006 0xc6c0dc8bab008b 0x18e407f82d91856) (w 0x1b5447b899f1222 0x1fac3d585090002 0x2eac31280448263 0xb64615831b0372)))) (q (q (q (w 0x1cfc48788f501fe 0x1b543d587eb0262 0x9945b241318a12 0x283401e851f0c16) (w 0x39c0ce813114a6 0x406380e506ba 0x11dc02485090d7a 0x39602c825b016e)) (q (w 0x21945b2860b0079 0x147c529800104ca 0xf635e8509141a 0x2dc02486bd0dd6) (w 0x39e36a805904b6 0x87e43280d111ed 0x2e7c10f873f0339 0x16405b800101ce))) (q (q (w 0x87e53d8ba481cf 0x21ec31c8ba7132d 0x40548a7b10d6 0x1fa2132c5090d7a) (w 0x9343688435017a 0xd74303893114ba 0x1640738a0d04ca 0x10340cf4265816e)) (q (w 0x2f4494820511ae 0x93411c82950176 0x16c106878f14ba 0x15dc1ae826516ca) (w 0x394073821f0a3e 0x283400080b700b2 0x31ca05ec6bd0a12 0x16c15b89cf0446))))) (q (q (q (q (w 0xd7405e807513fa 0x2f6072800101ce 0xc8c5d585a70201 0x39636a803f01de) (w 0x8944788a0504e5 0x2b8402d80e50592 0x2dc1ae821f0272 0x1cf43f5877d00b2)) (q (w 0x1b5435e80bd0dd6 0x1cfc43140e58092 0x4c4080c86501cf 0x16405e86eb01ca) (w 0x1af400086d504b6 0x16605b84770092 0x6e45d5825d0089 0x14243be87eb1162))) (q (q (w 0x1c1c522404581fe 0x294c50689af0a3e 0x2b8c18d8319008a 0x1af436a80d105b2) (w 0x3242022c0ff0a12 0x236205ec7d10072 0x12435e86d51046 0x1ad2072c0010786)) (q (w 0xa1c55f83870186 0x108c36d80550ce2 0x149c1e4819d0e7a 0x18d4303831f040a) (w 0x2bd41d782d70616 0x1b3c0638a0d18ee 0xc5b680451a02 0x2d3400083c30c16)))) (q (q (q (w 0x1560488049170e 0x330c143817117f1 0x18bc23284350ce2 0x30e36d8b83095e) (w 0x3fc02a83150476 0x19245068c7715ea 0xb5c18f880501ca 0x11468086350c0e)) (q (w 0x244305800316da 0x41e180b71902 0x12423b8b87169a 0x2f202ac0c700b2) (w 0x6e45d5844f09aa 0x2d3428487ad0fde 0x3fc04886350c0e 0x2f606480cf16da))) (q (q (w 0xdcc06182890479 0x1fbc65180250d2a 0xc6418681090476 0x32405e80550636) (w 0x1af436a80c7019e 0x31dc57a80ff0a12 0x20140728649141a 0xc5b680451a02)) (q (w 0x2d3400083c30c16 0x18d43038049170e 0x16405b8c810122 0xc04210402588ee) (w 0x85439e81a307b6 0x187430b8a79045e 0x148428f843b0aee 0x2bd410283af004a))))))) (q (q (q (q (q (q (w 0x142435e8a0d18ee 0x340436786350c0e 0x182c0018b6d008a 0x41e180b71902) (w 0x12423b8b87169a 0x69a012c0590122 0x291c3e88b73019e 0x13c3d983150072)) (q (w 0x19c411d82550bd2 0x135439f892f095e 0x6e45d586eb089e 0x943d5877d0fd6) (w 0x1af436a8b6d01fe 0x2d3423b80490a12 0x2dc64080010786 0x24431a86070c16))) (q (q (w 0x337c297402580b2 0x1df428486d50a32 0x2ec430b404f8fd6 0x1bbc2e484d10d32) (w 0x3bc07c8b7303f2 0xf8404886350c0e 0x169c4e5807880ab 0x1c1c2ff82f70362)) (q (w 0x1ce428f82050b2e 0x1540278a53141a 0x251c518844509f6 0x1cfc5c183c111b2) (w 0x12428486bd0e7a 0x182c00083c308ee 0x2e468080d10c0e 0x320431a8091004a)))) (q (q (q (w 0x1b5437580b700b2 0x7a2012c0490d7a 0x1baa027c2151692 0x401280558b12) (w 0x9602486d50d7a 0x327a02cc235133d 0x79203ccc7306ba 0x2de28d851f0c9a)) (q (w 0x236a05ec243109d 0x284a061c98f0c8a 0x82c2ac40c985e2 0x34003804a819f) (w 0x128c303893107aa 0x191c4af404b894e 0x39643987d50916 0x3e64af8647133d))) (q (q (w 0x3fe4f683db0e69 0x89434c8243124a 0x2492084c61b0c2e 0x199c23580ff180a) (w 0x1b6c30385d90212 0x2f8453a86d501f2 0x945be88fd05aa 0x27e2084c0010092)) (q (w 0x215412189170eaa 0x4243238959008a 0x2f8453a82d901ca 0x182c02485090daa) (w 0xc00080f90c46 0x23f416a804b152e 0xe012852716fa 0x16242ff80cf0bf1))))) (q (q (q (q (w 0x131425f86eb0e7a 0x12435e86d50006 0xe29380250002 0x162439f820b10c5) (w 0x3540668a750556 0x162439f8b8b104a 0x1b542c586eb0e7a 0x407c80490d7a)) (q (w 0x2df447e82d50096 0x17242d38527004a 0x1fac21f40458006 0x232444e8b9f007a) (w 0x1cf42c4873f13f2 0x191c44e403d8002 0x81401e40cf911e 0x11443986eb0b12))) (q (q (w 0x2a5c00185a70b92 0x1af436a85270096 0x23f45db8b7d0092 0x401280f905aa) (w 0x1cdc18e862e8007 0x229c19d403d8db6 0xf24022c9d114ea 0x19c451886fb0e6a)) (q (w 0x1cfc1e6803d0cde 0x1ebc375873d0b12 0x1b54083843f0fe2 0x181c5be80490d7a) (w 0x3e416a86db11fa 0xf60018001004a 0xf54029819300a9 0x1b542938931049a)))) (q (q (q (w 0x1bec437404b8c0e 0x1cfc1f387930e6e 0x17240ce873d0b12 0x12c54b803d019e) (w 0x23f45be80490d7a 0x9407c82d50db6 0x218a01ec0030002 0x12844398ca313f2)) (q (w 0x146c29085870b16 0x8ec18a87ab141a 0x41422784790c62 0x142435e86d513ba) (w 0x1b6c47e860716fa 0x25742c4873d05aa 0x3e439f8999128e 0x1ebc022404b8002))) (q (q (w 0xf242da804b0fe2 0x1cd413d80cf1716 0x157437d80ff0f26 0x23f45be80490bb2) (w 0xf42d382d50db6 0x3e439f85890e7a 0x1161898001004a 0x33c5c584ab13b9)) (q (w 0xf241f3844f0476 0x19bc39b892f0c5e 0x12418980451462 0xb5436d88fd0c0e) (w 0x1cf401e85a70006 0x407c873f0b12 0x149c2c482c7004a 0x23f43038b7d0002)))))) (q (q (q (q (q (w 0xa52001c02505aa 0x5bc0b5803d8016 0x1b5400186ea808b 0x32e2001c0490d7a) (w 0x181c3678be10452 0x23fc05c88e48093 0x170c55281248097 0x15632b854d1016)) (q (w 0x17043a886150b39 0xd5c639832c819f 0x2464001891a81cb 0x416070838081ff) (w 0x426362839d13bd 0x1662092c4470c39 0x1b84594413192ee 0x5ae07087848273))) (q (q (w 0x5be36e85c10bc9 0x5c62e1882716b1 0x64e4b9800112cd 0x6761a487430b31) (w 0x1e2a0cfc2cf19c9 0x1acc2a185e10c56 0x44c06285510d56 0xc4bd41a78baa)) (q (w 0x287a0d8c54f12da 0x286a0dcc2d90672 0x244c13541e580e6 0x7a61b18229192e) (w 0x8361ae83d710a5 0x1ee41ff82b904e5 0x8ec1c483150f52 0x38411387f7060e)))) (q (q (q (w 0x249c48883cf0682 0xb5c5c680c2842b 0xffc3dc87a90632 0xd0436b83070712) (w 0x8cc061421f879e 0x85446d82c1043e 0xc4bd811b1222 0x82442081c501de)) (q (w 0x82c49381f3113e 0x30e0d880e102ca 0x8320d8c5510771 0x249c47b86df0ff2) (w 0xd441a6809f1222 0x272453c8353068a 0x2c1a104c003130a 0x29cc617420d818e))) (q (q (w 0x37c47b8a450e7a 0x2eec39e81ae842b 0x4f418d86eb0712 0x244436a833d05b2) (w 0x93c1148852835f 0x36465b880904e6 0x8ec0d788f701c2 0x32447b41af818e)) (q (w 0x9ac404821d01b2 0x249c0d788a9167e 0x1f9c3d78771177a 0x85444085810fc2) (w 0x1af400189850a12 0x2444063820910ca 0x6be4e48a448193 0x249a10ac003130a))))) (q (q (q (q (w 0x325c5b2421f977a 0x23dc5de89271226 0x261448880c9042a 0x2022064c6bd0006) (w 0x85623d80e101b2 0x1de43e9828d007d 0x8d618988090f92 0xc411ec7b100b1)) (q (w 0x30bc67c4031846a 0x282c2598881113e 0xc408682e901ae 0x1424064821511ee) (w 0x8244328003130a 0xda410f8ab68063 0xc4c280310193 0xc610488650d7a))) (q (q (w 0x1af400180c91309 0x249a064c20910ca 0x856001898517a2 0x89411a84f310a5) (w 0x194a10fc23d0446 0x2dfc4cb863714c2 0x30bc10a8911043e 0x1b540018985124e)) (q (w 0x324018820910ca 0x87c5bf80588063 0x22b452188f6842b 0x26144e480f900fa) (w 0x244436a86bd0006 0x21940648031042a 0xc61e18b650412 0xa3c51b8b6105a5)))) (q (q (q (w 0x3261f084250842 0x85637d85cf0e69 0x87e4bd803112d9 0x8d608c810f1011) (w 0xb8407080d919ad 0xd9c26f8058847b 0x95607080d91012 0x118c12a822910cd)) (q (w 0x154407080d91012 0x25b4018897b00fa 0xe9c051821284ab 0x11841248195082e) (w 0xa8c3fb8273060e 0x46411a80c3044e 0x26ec0b281150236 0x25ec2a8807d04aa))) (q (q (w 0x28e1b3896d0062 0x3e2061c6991885 0x15443ce40a38146 0xb844ec41658232) (w 0x153c08783e2832b 0x8d605183c28427 0x2b212ac45f0931 0x191c4bc40ad876a)) (q (w 0x99605c897284bb 0x14d2141c24d1631 0x27a453a42898c56 0x23a400188e6851f) (w 0x1d1416181de8543 0xa8e51d88ea83bf 0x1ea44da8aff0631 0x1d424d42ab8db2))))))))) (q (q (q (q (q (q (q (q (w 0x130c30d42b9888e 0x333c26182b88583 0x4de25181368573 0x1ec2161c22311c1) (w 0xb0c52e42c7844a 0xbc601f8a75049a 0x196403f80290461 0x9ac15b82cb0526)) (q (w 0x14c01a8225058e 0x2f2403fc24d1262 0x1d0c451423185e2 0x23a43f486d511be) (w 0x4c425812105d2 0x23dc01a82c3179e 0x2f1c11889e90f1e 0x8c612682f100fe))) (q (q (w 0x53215bc4610e5d 0x23dc3a186b9066e 0x8c41ae88df13d2 0x23a42b08b248463) (w 0x1da2118ca750462 0x152a161c287157e 0x8c468042c796c6 0x37457842318152)) (q (w 0x2b34356828885e3 0x2e4c25984830a96 0xa261f086e50236 0x2f64356845b09f1) (w 0x1a3405b4301966e 0x28f205bc46f0e12 0x1d043fd88f509da 0x149c10788f711d6)))) (q (q (q (w 0x6b2186c8eb0b5a 0x147c28d8457003e 0x191c47385091576 0x177c3fe8641141a) (w 0x83c47b87410d72 0x26d423e849d0a4e 0x16b411888dd061a 0x28ec47588f509da)) (q (w 0x23ac293820f11ee 0x1d041948ae8803f 0x23dc11888dd11d6 0x23da186c527041e) (w 0xa8e293820f0546 0x1ae41188bbd11b9 0x23ac293820f11ee 0x239c06389d2862b))) (q (q (w 0x83c47b86b902b6 0x96c34282a30a4e 0xc34680807d062a 0x2c9406389fc8633) (w 0x340447385090a3e 0x149c10788f70d72 0x7c418c84e70546 0xc66186831511be)) (q (w 0x139c0098a9b02b5 0xae40a381c0863b 0x159c37b8a991782 0xc741158ccf13fa) (w 0xf9c59286071706 0x169c2d7888703e2 0x1a144758527041e 0xc5446f852504b6))))) (q (q (q (q (w 0x98c472830d00fa 0xe2440042b99a02 0x13d433c88330cfe 0x29a43fe88290bbe) (w 0x23dc3a08319141a 0xa8c4758527041e 0xc5434288df11ea 0x23941868d0104b6)) (q (w 0x19e405b430d84c6 0x26e43fd85df09de 0x10fc3f589b5141a 0x8c446e864111ce) (w 0x83c47b87410d72 0xa8c00f88eb0a4e 0xc34443826311ea 0x2c9200fc0a90572))) (q (q (w 0xef424b8013088e 0x237c29280a908c2 0x23dc3a08ae90682 0x23744f4807d0aa2) (w 0x23a468088eb0462 0x23da009ca75003e 0x2abc375401f851e 0xca413f88dd0dae)) (q (w 0xa82009c2310026 0xa82054c0130a9e 0x29ac05488df0136 0x8c446e83290682) (w 0x2ba2009c0130bb2 0x8c446e88f50e7e 0x12b42b540138026 0x4e009801e8137)))) (q (q (q (w 0x7e43f80cd10c5 0x992054c80f04e5 0x15d205bc9370da6 0x83e5aa872715de) (w 0x8c63cc863912e5 0x18e44b984750435 0x8c461d858f04c7 0x1654131423192f2)) (q (w 0x25bc118c9790462 0x1d2439f897b0b8e 0xe7409e426392f2 0x229c009413d81aa) (w 0x9fe64b801284cb 0xa3e2c785951875 0x30ea150c3b10025 0x1cd2151c5bb0b8a))) (q (q (w 0xc3636d82b98df6 0x24218ac58112d9 0x1dba18cc05b04da 0x17460d431d85d6) (w 0xba4090833480bb 0xc7e371853b0856 0xa5203fc07f0559 0x31b451842ad8216)) (q (w 0x165c2c88323879a 0x180c2dc82de8653 0x26a16fc5450bfa 0x15fc28f43398b96) (w 0xdb6068837e86a7 0x42608487a108a5 0x184c2a282191461 0x44b542198a9a)))))) (q (q (q (q (q (w 0x1704243805a86e7 0x132c518437f8dea 0x10bc51389e7071f 0x16cc1c4805b0d96) (w 0xce41bf898303a2 0x3dc1fc8c210dba 0xdcc4bc8bf7113a 0xca416f439b9442)) (q (w 0x1f5a16fc54d040a 0x1474379843b0d32 0x141c534805b0666 0x1a3c24587a50cb6) (w 0xb7c43f85f70b16 0x6bc4c189ed0b82 0xcf436e896b01a2 0xb7e1cd899f05b2))) (q (q (w 0x260c194c02512d5 0x267c16f89790c42 0xb7e19e895d0736 0x28c434d8c3501f9) (w 0x300c67486310b96 0x302461883c90476 0x74409d877b0f52 0x2884230889d01ee)) (q (w 0x20b4610897917ee 0x25741fc81af02f2 0xb6419e82ef0dae 0x3f616f86db026a) (w 0x2cf414d81390121 0x17042a6863b0c1a 0x4d4189846100aa 0xe6e001896a8537)))) (q (q (q (w 0x27b414d83a792f2 0xb7c4ae80fd1306 0x267c19e8ae881fb 0x1b5c1bd429b9392) (w 0x264c45a81be85bf 0x1b741aa43b59462 0x118466d805a86ab 0xa6c1b9897912ba)) (q (w 0x90400e81ac8773 0x29a4313818b0a3a 0x1a44286880705fa 0xbdc247879f0f4a) (w 0xe242bb80d50396 0xfa460b871d10fe 0x16c30586cb0cc6 0x26541dc8c7b0cda))) (q (q (w 0x1afc36b844f08c2 0x1bd436e82d9067a 0x12dc4b58bf7113a 0x291439e8355076a) (w 0x25e407e88630aa2 0x764ae829b06e6 0x6b626084c30bc5 0x14040d684d90a85)) (q (w 0xed400e85470efe 0x1cf4431855106aa 0x257407e8a450dba 0x7614d837312f2) (w 0x6fc4c6866f1789 0x2a4c5278a31085e 0x1cc1b989790aa2 0x116c29f86f2835b))))) (q (q (q (q (w 0x43c14a81ad08c2 0x1b7437a801d0232 0xdcc4bc8a450e7a 0x3f4431895d0536) (w 0x13ec19c8a30803b 0x260c2e986dd13da 0xe742c58a8c835b 0x6b209ec6bf027a)) (q (w 0x25e20d6c46108b6 0x260c0d682418652 0x945498978835b 0xa6e431855312d6) (w 0x27b42e984fb0645 0x154c105802512f2 0x260c43181ad0536 0x257407e801d12d6))) (q (q (w 0x22f40b28294803b 0x154c12080fd8c0a 0x6b600983650416 0x28d2120c9930c75) (w 0x195c31a805b06c6 0x90628a82410012 0xa6e27d87550bb5 0x8661d887570431)) (q (w 0xa6c12080b313a9 0xce42d142418a2a 0x1b744fd817100aa 0x28c202ac5d913da) (w 0x124a0b8cb5b0a8a 0x13dc1878c27004e 0x264c51886150de2 0x164458442fd852a)))) (q (q (q (w 0xebc07185fb05fa 0x90410c85c300aa 0x15241aa800a80ab 0xa5402a812b0536) (w 0xc4c1cd89790482 0x257400e81ad0026 0xa6c3aa817080ab 0x2bb4283816e8257)) (q (w 0x1ae41a2801f0b16 0x218c43f81c701ee 0x2274095896b02df 0x4c10c839f133e) (w 0x7402a83a7035a 0x8ec0f4405592ba 0x1184618805b0c6a 0x5bc582860d0d26))) (q (q (w 0x21fc1a286d70626 0x25e400f8863113a 0x1e64528412b804a 0x1b8423085c1019e) (w 0x4ac4cf837f0c46 0x1df43bd8a0d0f52 0x9400f89790276 0x7e444e80f712d6)) (q (w 0x4c02a81c5040a 0x740d68863068a 0x15341d3401f92ba 0x260a00fc95d003e) (w 0xdcc4cf801f0c42 0x14b4156405592f2 0x1e9c41f40cf8a72 0x27d40e281d507b6))))))) (q (q (q (q (q (q (w 0xc4c44e8b8b0b5e 0x267c2bf89c90dae 0x33a095c50906e6 0x14ba067c785044e) (w 0x20c2d4842d0206 0x26d43fe818709e2 0x28342d680390f12 0x143c14a87e70fbe)) (q (w 0x31c0708c8918a2 0xe1c0b38177019e 0x21fc41f846b03c2 0x4ac0b683d91002) (w 0x295c31b83a105c6 0x22b4541898d00b6 0x1541a188d9064e 0x26644ae813506ca))) (q (q (w 0x7400986d7128e 0x260c2bf86b91392 0x14241b9899f003e 0xd14310403992f2) (w 0x7c4c1803910c6 0x25ac4bc8373133e 0x15440f880fc8073 0x2fdc4e4405586ca)) (q (w 0x40e537896a8107 0x15443183450106 0x7400986d712ba 0x15601c801f1306) (w 0x3f2095c9c91105 0x4aa07ec3650aa2 0xd1436b86cd0d9e 0x5b639e88c88257)))) (q (q (q (w 0x28c20b7c0c112d5 0x2e2421784870aca 0x1bd460e88d90996 0x5b436683b113ce) (w 0xe3a0b6c73d1392 0x121c60b842f0aca 0xfe461089e70dea 0x40e36b810282e3)) (q (w 0x3f4431834502da 0x7c4c1895d0072 0x5ba0b6c01d0026 0x218c0cf86bb1392) (w 0x7c4c1895d040e 0x74009836302da 0xf6c55f838682df 0x22b402d4177850e))) (q (q (w 0x279427e829514fe 0x8441d789a50256 0x61e1b18983026a 0x89c0cfc5f300b5) (w 0xc9c2a888ad04e6 0x7c4ae818710c6 0xd8c0b680550072 0x5be0b7801d0026)) (q (w 0x61e06c810f0bd9 0x15440a0856f0d8d 0x218c0c680b502fe 0xc2434c812b070e) (w 0x2d6171830718b6 0x5da0d6c551033d 0x84409587cf031a 0x2d411381ad10c6))))) (q (q (q (q (w 0xb2416782e30862 0x104420b82c51226 0x4c4ae836302de 0xe400f8983003a) (w 0x5c202ac16d00aa 0x40a05ac9c90762 0x1b3c05a88d90686 0xc1a05ac0131306)) (q (w 0xec460b89f317ba 0x236405a8b888207 0x7400f803900aa 0x7e03e88ac803b) (w 0xe609780b90c69 0xd5c02ac3d700b5 0x7448780130072 0x243c00980390122))) (q (q (w 0x1b2c0b84039803a 0x4e4128890d016b 0x2dba095c37312f2 0x1df450683530d12) (w 0x21fc100883f1832 0x236435f80d10b32 0x267c4e4896b12ee 0x218c04886350256)) (q (w 0x260c00e890f12ba 0x16644b5412b8072 0xdea097c99f1392 0xa520b6c92d0d12) (w 0x18ac2a3416f85d2 0xf8463d84831726 0x25e408d86e50aa2 0x7f443f812f06e6)))) (q (q (q (w 0x243c4ae89770256 0x4ae01c8983003a 0x1cf44e483e115f5 0x16c2b880b4825f) (w 0x19dc0978a9f133e 0x714062844d0b4e 0x1b940fe887f1306 0x46c136817d0aa2)) (q (w 0x31435984b2818b 0x272452540c58236 0x25e41b985af0062 0x7144c180d5018a) (w 0x3164b581fd10fe 0x1b941ae82e90119 0x1b4c39e8b6e811b 0x9344898995083e))) (q (q (w 0xf84197832b05ce 0x1b941ae817d1166 0x1b4c1418994825f 0x29920b8c35d16de) (w 0xd745fa87e3006a 0x27241f086f5076e 0x4a414a81710e7a 0x23427e86e5025e)) (q (w 0x3bc12282f2806b 0xd740e28571121a 0x27242cc408d8712 0x308c3ba412f933e) (w 0x4bc380808d07f2 0xd443f8211059e 0x218c1a681a512d6 0x243c01c812b018a)))))) (q (q (q (q (q (w 0xd64c1895d003a 0x2361b98621133d 0x218c1a6803512f2 0x257401c812b018a) (w 0xd64c1801d121e 0x2b7c126825f11b1 0x1e0c3b88861027e 0x31443f380ef0b4e)) (q (w 0x3442bf8353197e 0x1b4c4ca846112d6 0x2dbc4bc868b0d12 0x25744cf89c90c42) (w 0xd3435f801d121e 0x242062c98303a2 0x25e4501890d016a 0x133a05ac90f06e6))) (q (q (w 0x280c46c80b5055e 0xdcc4bc86e518f6 0xfe4611890f07c2 0xd40628701003a) (w 0xef428a88aa816b 0x24c5af829505d2 0x24e08d855102ca 0x13ac4bb82cf00d9)) (q (w 0x7542ef8621107e 0x26d44fa887f0ff6 0x14244d3857f0f86 0x45c086829512d6) (w 0x16bc36a899f01de 0x24c4bc83731392 0x94c31a406d86be 0x21fc56482950496)))) (q (q (q (w 0x27242d78509125a 0x25ac049897906e6 0x1b4259848305d2 0x257405a886306be) (w 0xd44c1801d121e 0xd5c02a8090806b 0xd601a803880ab 0xe608982e91415)) (q (w 0xa5466a850b0e9d 0xf7c5cc81230072 0x24c4bc831906e6 0xcba01cc11303e2) (w 0x1b8c1298ac902de 0xe4098863510fe 0x4c4cf89c912d6 0x25e45b5832b06e6))) (q (q (w 0x260c0f880930226 0x1b8c31a403987be 0x822036c3df065e 0xb1a05ac3730c42) (w 0xe2460780af0baa 0xf7c195899f06da 0x1b435986ad0d4e 0x260c05a89790106)) (q (w 0x260c05a897917ee 0x31631f8994815f 0xb8400980af04a6 0xf7c195886300da) (w 0x25ac01c88d905fe 0xdcc5fb897880db 0x4c16b8109133e 0x20fc02f8b6b1416))))) (q (q (q (q (w 0xbfc0368a6303ea 0xe443183f911b2 0xb2449d829480bf 0x48c505803f05d2) (w 0x2dba01fc90f113a 0xfc02f406d9392 0x15201fc90f113a 0x188202fc4fd115a)) (q (w 0x267c02f88d905fe 0xd3405a405f86e6 0x2be4b588630026 0x49c08e897900be) (w 0x260c4878039007e 0x1a2455a4039913a 0x25e40418b6f12d6 0x30643be8a0d011a))) (q (q (w 0x298c0fa80cb107e 0x1254562403f87f2 0x2e7c2bf869d0e0a 0x25ac4cf854b1462) (w 0x175427187250c0e 0x1a1c048846117ee 0x236431f8b6f132a 0x49c04188630026)) (q (w 0x2364431803f0dca 0xf7c19b835d0026 0xe41ab835f12f2 0x243c4c18035113a) (w 0xd7c057895d003a 0x260c01a803906ae 0xd600e890f12ba 0x2f6201cc3570025)))) (q (q (q (w 0xa5201fc0c508c2 0x25e202fc1290242 0xfe487839b007e 0xfc46c8301074d) (w 0x257400e8035121e 0xfe2d18450803b 0xfa041c65b0ffd 0x25ca01fc4a3095a)) (q (w 0x2162046c6d50da6 0x1baa012c857004a 0xc43a40af84c6 0xc47140b590ee) (w 0x27844c940cb9876 0x1b942a681211666 0x1a2c3438a8a8213 0x44e1a6874116de))) (q (q (w 0x98a091c22d02d5 0x1ef44b7412b8f36 0x4c61c582da825f 0x25aa0b7c6e70021) (w 0x5c6431899f0e8e 0x2a015c53d0055 0x16ec18641778892 0x19bc23381be82fb)) (q (w 0x2b61f080ac831b 0x66a0d6c02f0e25 0x5e44a841bf93b6 0x2e6c0cd41c792be) (w 0xbc4031843683eb 0xb14135406382ba 0x144424c42018492 0x18ba104c4970c66)))))))) (q (q (q (q (q (q (w 0x86651482871702 0x15d2116c1190529 0x2c00780110882 0x8b41e2400b8b2a) (w 0x90408783c48483 0x94658a8b968483 0x125a12fcaa5189d 0x822136c465162a)) (q (w 0xf2028c04700a2 0x330c2c8800f801e 0x44007403d8b2e 0x15e44b88542801f) (w 0x19bc2e888168023 0x164c2cd800e8413 0xb5e549800e8537 0x3a0b7c2eb02dd))) (q (q (w 0x7bc60642db89f6 0x76451c88b483df 0xbc62e084d70b06 0x956007899d04a9) (w 0x4a04dc6dd0135 0x25c39142f3875e 0xc2204bc5770b02 0x205a17ec22f075a)) (q (w 0x1b742e889b309c2 0x27c52c86ea85ff 0x27c3c343018d7a 0xc6652c88cb0d7a) (w 0xf9c2ea811f0eb9 0x2fdc396411f83d6 0x25c33180908647 0x1d4c2e58ab11196)))) (q (q (q (w 0x10c01187b70e5a 0x3a431a40439182 0x152c3578515086e 0x1b7c55889930ba2) (w 0x94c63188d2812f 0xf8404f86b30332 0x1a2418040e98d72 0x221406881d118a2)) (q (w 0x15442d385d51092 0x118c0748c3d0a96 0x2dac00986b90dbe 0x1c145d68ade81d3) (w 0xd4c3f387710122 0x27c375868b0d12 0x5ca0ccc0d10d72 0x66404b86fb0b96))) (q (q (w 0x212406887ff0cb6 0x3a43ec82e90966 0x232c04f8b6b0026 0x4a409087d8812f) (w 0xec5764097812e 0xee0e886b901a2 0x2641ab841500a9 0x266009801d075e)) (q (w 0x1ff42508c0711b1 0x314450685b10b56 0x1bac3b3868906a6 0xec0e880f501e2) (w 0x235404f88c501a2 0x3740af403b8d72 0x28440fe811b0aa2 0x3c646083f91092))))) (q (q (q (q (w 0x6f427181990089 0x196c0f585d5024e 0x34401d87ff110a 0x1c00a809901e2) (w 0xf8404f88cb012e 0x5623b80431182 0x4c02284cb0331 0x232c09b884901d2)) (q (w 0x175409381bd17ca 0x11638085d9034e 0x1ffc2f3867911b1 0x27c01d80d10d02) (w 0x103c04c403b83a2 0x59402040978026 0x3c40fe811b0966 0x23041fc88491422))) (q (q (w 0x232c01d80968083 0x5402288850082 0x2df402188c108ee 0x2ac41f48090802b) (w 0x1bd401187b70b96 0x230400a88db0ea6 0x5b4009401594b2 0x27c26588cb183a)) (q (w 0xee19188850ea6 0x27cc009816d1195 0x172c4428ab10076 0x8c3db83230b4e) (w 0x2e454a4023813e 0x4c36088d10dd6 0x169c465859915ce 0x8c46d86b9013e)))) (q (q (q (w 0x1ffc33c81ee8077 0x232c424809f161a 0x4c61680ef11b2 0xec14488490226) (w 0x21a401188db07c2 0x21242ea82888047 0x8c0e581dd110a 0x230400a8a5910d2)) (q (w 0x1af446540158086 0x8e36a809f0dd6 0x233201dcbd70025 0x4ac46d40238046) (w 0xc6400a80230e82 0x11845ec8010802b 0x1b745be86350a9a 0x233c00188cd0b82))) (q (q (w 0x2fca008c8cb002a 0x1d2c46c40158b16 0x8c00888c28047 0x10606f80128047) (w 0x4a021c3950ed9 0xcfc4f9404585ca 0x4a04bc79902f2 0x1d540ec409986ca)) (q (w 0x5c3b240df8ba6 0x4fc0c580fb01e6 0x1e0c3c482bf0276 0x2b1a00bc1db0f7e) (w 0x3a636187e71056 0xaf41b881a904f1 0x5c58d84031586 0x6243c187bf072e)))))) (w 0x5e1cc81db0f12 0x78c2210025 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(1,15100207189),(2,1013430877135978650),(5,76472860120873842840051777),(7,14631420108),(8,12953387048),(9,1474612),(10,170160458990566450814098542693010970451988),(11,39553315478120725742351148391894640276115967647764),(13,3791507819277113487246078100291847129359654932),(14,12952928328),(15,8449514115399096279193),(17,11275345960),(18,1013427577392660504),(21,64987548226606215304986790),(24,138546787311701),(26,123158255239240),(28,106115288719412),(29,9002857885867223064628),(30,123709890871453),(31,77380550627777544346738844),(32,86321931657268),(33,316950432383504058804655792148),(34,12013690932),(36,8523427196331791556740),(37,8523427196324475748404),(38,7969822190145161560199),(39,623993416772076007855203000468),(40,69823509836049005923197063),(42,125357279076533),(44,16913318012),(45,1884388),(46,9003051557694569717873),(47,118209782145156),(48,83567246254104),(49,4381522933448164993406141788733585),(54,1134971983793397785),(60,8523265057399156080809),(63,8523427187535832826025),(64,8449478083853298245780),(65,71633577741650184907456532),(66,59243416400319521383055493),(68,106390194929467234999345183),(70,15436791927),(72,1867944),(73,7933005276387560652953),(74,9076874545743393079471),(75,76473081499803378344714324),(76,106115288473652),(77,1153047963344003287),(78,9039940547739987140777),(79,11274756136),(81,1135006623242330236),(83,9445773403368434622639),(84,529893953895860143051871764566),(86,77380587606821988514324653),(87,963835199228657720),(88,13423345728),(90,123709420699676),(91,1031441974559694934),(92,127008962437301),(94,7084234340175224152088),(96,70374448881689),(97,1130504673687797908),(98,15435956265),(100,633899656173292975842508669072),(101,1013429777288773836),(103,4543789647892395905143865542385812),(105,2596457949340068861777887034310688),(109,15436333086),(111,8302007728900203356313),(113,99516339626118),(114,74356059173770395689255078),(115,83571541778456),(116,130568711447863357174415380),(118,117653516066873),(120,95119098552372),(124,16913072252),(126,7933005281335228760217),(127,123709420994624),(128,138548666703896),(129,76473561128660095823421588),(130,65289115517646879346335877),(132,8302003219252859297939),(143,968380033428332691),(145,7121289988699245977733),(146,9003042556543233196165),(149,16980295809),(150,7895918115861831000198),(151,139103255052384),(152,93090424349585392206782489),(156,1040457422434017446),(158,38690238463172448453304349),(161,1076457629264707728),(164,11275132968),(166,70376529518648),(169,58337681405932864185557137),(170,139103322169534),(171,8412688189493968707782),(172,9445872500154973249752),(180,8117436687224165285940),(181,7121289988698641997957),(183,74357940935334443680751763),(184,9297843621872135577653),(187,1031444175261311109),(188,1139537711398584407),(189,125358688501846),(190,1153048513301143742),(192,139103590424749),(194,860288146155643045),(195,64987179224165797961343123),(198,1153048512697131215),(201,139103657705574),(202,7932928714644005372054),(203,995384038536683655),(206,562996687028002845),(207,68916741679858137630449796),(213,633899658054901407606826770601),(214,544753164003410268200985854085),(215,138544975110197),(216,8523395679382079217814),(217,14362673238),(220,2596435651003860257738106603831316),(221,8191345248066774179987),(223,4482878044082744748514611005898892),(227,69823362190027274249535560),(228,792320313167218020418930860061),(230,1040455771220181161),(235,792320314347832159134479155231),(236,1153040266292764879),(239,96718677764131257143500817),(241,576525631274541081),(242,65289410570969868984828037),(244,1031430429688012966),(246,100065759141941),(250,5111721884058499449252898944483468),(251,15302574166),(256,8523265057948710543524),(257,105565330546713),(260,9445872511700449288399),(262,6789122479187260792853),(263,77380587521266241991418016),(265,123709487784083),(266,1153056759235461279),(267,8523364151435908800665),(268,609136323133255925501959372936),(269,1139544861647274177),(271,16913186940),(278,968358042658816132),(280,1139534415145738326),(282,138550613057660),(284,15302098972),(286,74356280539203979544043669),(287,9039760383413524357277),(288,8523395679932774555780),(289,68727396114485),(291,55617081744409742328144007),(296,74357461319994025059098759),(298,68010121106628711629783175),(300,1035927981732978822),(302,14362001481),(303,8302016736648811298949),(305,14362353750),(306,106115557081140),(310,74357461319994024589295751),(314,76473634987712128990503090),(315,626473226191728011716364329117),(319,1031430430090666036),(321,8523265057949247414408),(322,139103321989303),(323,12483674284),(327,9335065932723589333078),(328,42540427933790804335859852463794749600),(330,9798992004),(333,139103053660317),(336,139101174472756),(337,1013432526067826774),(338,12819341489),(341,124824800923965350285336598),(342,716156463525970052),(344,999917878961578119),(346,16040902799),(347,8523364146487435247766),(348,1153056759437025470),(349,96718788228417968880738321),(352,1031439227391869092),(353,73752998410183410258919596),(355,5071211537235903418585006428446870),(360,534850246823776878918754173062),(362,1884360),(363,972895730838110406),(365,1013429776953229513),(366,963853888912826421),(367,70372502724661),(374,100067639189659),(376,633901773158721028627889643679),(377,106115556941876),(381,316950432383504056055675256852),(382,73752924474574033932140717),(383,9445872495206701088975),(386,74357461319992925010313350),(387,846777897163456660),(390,1153048513099817150),(392,70376529256473),(394,1134975282328608797),(395,68723839262745),(398,75564874335441878003196051),(399,571997517085974360764611608708),(405,855785096552431766),(409,9076811512392852299977),(412,1153056759973896407),(413,8449509611799938769065),(415,1139534415615606868),(419,38690238328064460303278105),(425,102763306875732796031778836),(426,120411020517526),(437,1139536614974398665),(439,1139544861982818492),(444,1103486374659940518),(445,70376663482421),(448,65289115463598735545761925),(449,1013428127551529143),(450,9076897086833354563739),(454,5071206587893929989214439466221718),(456,419276395221449458094800193338749927718916),(469,9335151506614805823647),(478,1040449724912705683),(479,9445872511700381974702),(485,8043721778971679006760),(488,534854781771479588856430534789),(489,12819202207),(490,69823804974946435258982534),(493,12953575596),(494,1031430430359216309),(500,9445872513899338244253),(501,7969898743641104498820),(502,9335151503314123161757),(506,125358687789142),(509,70374583083033),(510,15033442369),(512,792319408243763261819905810480),(514,1139534415481462938),(516,2854830260649422322543227170651933830379045033),(521,7969822190145161552008),(532,8449437548707872800916),(535,9445872502353526644929),(537,108311694327940),(539,116008275722372),(540,8302034753247350628505),(542,869278299288141848),(545,9445872482560505200694),(549,1040455773166428295),(554,1008928926440464542),(556,58337681405930114869616793),(565,138004212842665),(568,14362935382),(577,869295344537772182),(579,9335178527112857051329),(591,1031423831812808851),(594,112709740839044),(596,1139536614236217537),(600,74357129229051205103542439),(601,869295345343078550),(602,124825169935409667409109023),(605,56494542827986648748514142050712600580),(606,8449622213886123122823),(612,13423386765),(615,135254359982121),(619,1139537164663185614),(640,950370032562618505),(648,1076480171736342663),(652,10330559516384411435016),(654,1531274456545656852),(662,7121204408210355814535),(664,13423149096),(668,554661822252404154026010263700),(669,1040457422433755271),(673,999917878962077846),(674,9445746393866841956512),(676,1013428127551529110),(685,968375087236694163),(687,8523265057949247438998),(688,8523427204579471057065),(689,93696104730988573517668377),(697,68725986754615),(701,12987016787981905371153),(705,139104194666711),(706,85770296369245),(708,16913006721),(710,9076653868810755031187),(716,4722929479556069236765),(718,9445872511701321760988),(720,65289115463598185789964436),(722,138553499295900),(731,950363987329343654),(734,9002880402216092803241),(735,1139534415212847257),(742,1139531116677685405),(745,1013428127618572441),(747,864796144030818462),(750,127008962437295),(752,1126030763625996447),(757,77378373745327715944538272),(758,64987179224159199817810068),(759,1139537714687090857),(760,576525631274623001),(772,15436906723),(774,557138307605672078167529160838),(776,1004404982089474194),(777,9445872500154771898583),(778,1103503968993730758),(781,129757741613220),(784,68725987008568),(788,1071983720276877513),(790,9002839870919159234708),(793,130857387475110),(794,1884328),(797,1013428127752855750),(810,824258248752439446),(811,1040455223679312073),(814,1026920778988101686),(815,14647012049144898576388),(816,105565196328985),(820,4685793756448725631176386666446982),(821,138554371571884),(825,13422698580),(827,131407076245678),(843,127008761372879),(850,73752924623188422783451269),(859,824242854582845526),(872,1040455772226904199),(891,7121271967703062683781),(895,139102583455768),(897,12819292332),(901,114852675792889672121196597),(903,139102583701558),(904,1067465274826399925),(909,1013432525396639873),(914,120410953269398),(915,139103322202328),(920,1031424932129742981),(923,140753462083774),(931,4612122914324849532953),(935,76171329678278180098875525),(941,178283314408939000453610389508),(943,9003051565391755419781),(948,75566866777478066511241399),(949,15385107025613780828180),(951,75564874335441879278280861),(952,3547445),(953,7121222419309793493125),(959,9076770979995400216723),(960,3514649),(961,3547417),(962,7121289988698641997972),(963,70376529264695),(964,3547421),(968,10810242428942808555524),(970,9334863232799689334808),(971,1783483730447679532),(972,139103724904655),(973,16979599447),(977,1153060609338359998),(980,3383607),(984,1040432130579267737),(986,1108016365452378302),(991,3547457),(992,8301904131263621701780),(994,12214411318),(995,1153058958460068023),(997,8191322753158112985223),(998,70376663474229),(1004,756685010740740136),(1005,11437512784544503603222),(1006,1026900988382969956),(1010,9002857885867559002276),(1012,869295895434641574),(1014,316941969902775772945469136925),(1023,38690238400125903974105108),(1025,106691282632183030533759005),(1026,1031448572972146821),(1030,9003042556543501705380),(1033,7637744768020833730696),(1034,819735405523927094),(1036,1035908187637710950),(1037,684627416702812184),(1038,1008926177124515936),(1039,1013416031312650393),(1040,105014636109975),(1046,139103724642493),(1047,9076838540037326184583),(1048,93091900089111838659616788),(1059,619041958920279965994392551591),(1064,76171551048213166906933438),(1075,8412688185645274931336),(1085,15436316700),(1086,76473081499819325693460592),(1089,125352916467768),(1094,689133764974657566),(1104,968374537145335967),(1106,9076667382909313130665),(1108,7121235938906178003079),(1110,1031430429688012936),(1113,106115557081245),(1116,9445602263833748250784),(1117,554661821809682296806736838804),(1119,1013416031178530976),(1123,75564874335441879278264467),(1124,1153027619627016352),(1144,8301904128514305892512),(1145,105015844151461),(1149,72240106916522971331068040),(1150,1867976),(1155,15302311990),(1161,106115355779241),(1167,15302393920),(1169,139100905971886),(1172,8523251547150365376678),(1173,1040455772025577641),(1177,626464763194360261014361096326),(1178,711652310518341665),(1179,14362787959),(1180,70374583181365),(1183,828762948696899734),(1184,1099005318040944804),(1186,1126026915335233695),(1190,688201),(1195,1638484),(1197,109963377516598),(1204,77378373754333815486283921),(1208,74357461319984127709347991),(1210,7181353014),(1216,106115355779217),(1221,1139516820946346144),(1225,981902929958609095),(1232,70374448889911),(1233,15436529718),(1236,6383316631413488566420),(1239,11363577188362450542617),(1240,77379554359465331444269213),(1243,292179541232660548004851425302),(1244,3416445),(1247,1108016365720461478),(1248,130857387319462),(1249,9003042556543166087317),(1251,1040457421293019302),(1252,16912490593),(1254,846777897163235461),(1259,1040457421494231175),(1269,114852675792886372512718908),(1271,7121159369465303056526),(1272,1139544861244620988),(1273,139102986444981),(1274,2596440612436604691929739217338390),(1275,8523251547150365327526),(1276,1153027618821611673),(1278,9298190447976543060101),(1279,977365238222061640),(1284,9335178535360133865692),(1286,3416405),(1287,2596435660676447550407540109606932),(1288,833201119059836952),(1290,2596440612436604691929739217649696),(1291,8523413693780588945577),(1292,559606929959856526646206447656),(1294,559594840701660380353788182552),(1297,8523409190179820527769),(1298,9335151485721332916377),(1300,1040433780048076967),(1301,70376529338423),(1302,93090424349583742737989661),(1303,1112492474403037332),(1305,106115691282516),(1311,855785096552530070),(1312,8449437547607555735699),(1314,8590385205),(1319,972890232944377992),(1321,3416373),(1322,1040437629077045417),(1323,69822882543159460287029401),(1325,15302066200),(1327,1071983718196240553),(1328,70376663556149),(1331,1040437629077069993),(1332,3514709),(1334,725163659089313856),(1335,70376663719992),(1339,9335052421375286984858),(1341,1013416031312748701),(1344,9445872513899069612189),(1345,869294245496037512),(1347,9335092958717990576297),(1348,21270183535851542844432484381137190932),(1351,1376340),(1352,6896781871368011090964169355599892),(1353,120411020517574),(1355,13423263798),(1363,9445872513900344877244),(1364,1139536614974398628),(1365,76473634987712128386293907),(1366,93696104744503220824875046),(1368,981897982156013608),(1374,75565944255605904046964895),(1375,16845750444),(1391,93090424309049696622772249),(1392,15436283928),(1396,70377133244471),(1398,2352987320683521464206593913700372),(1401,9224480053219691053215),(1405,1153060609338491070),(1406,6715317457704702353462),(1410,12544348966810663755796),(1413,93696104744499372399837215),(1416,125905088127045),(1417,68009493773195773224362132),(1418,1108012517093875847),(1419,15436611648),(1422,75566940623001156840808595),(1423,113260906135695),(1424,6715317451105015078933),(1430,1139516820744765464),(1432,999917878961954963),(1433,972895730301067411),(1434,70377133318199),(1435,1126023616330735799),(1436,8486204919017993052181),(1437,15100870713),(1443,6715299436706505596949),(1448,604180027954741832651149353093),(1449,15033172009),(1450,77380587521266241387438240),(1454,8389140535),(1458,16913301628),(1459,2064501),(1461,106115154485398),(1462,12215189558),(1463,70376663457817),(1464,2596457951153752788644606385995844),(1467,1022418282630906004),(1468,9445859000898815402159),(1470,1638568),(1473,127008761307337),(1474,1013428677844189334),(1476,1867817),(1479,4381478367606713826228097866858628),(1480,4685796226887568003430141805232260),(1481,7933050317332106633369),(1492,1135011022027219100),(1498,9298194926832661831741),(1499,1638441),(1500,1013428126947401881),(1502,522470888927928375),(1503,125355601207437),(1504,113260906021007),(1505,1867860),(1506,1884261),(1509,576525631274623031),(1510,100065759207481),(1516,8302003217603390611639),(1520,1040457421158785193),(1523,1040455773166313607),(1525,106115690315806),(1526,84627943571735746252578835),(1528,130307430523052),(1531,139102650900639),(1533,70375656923189),(1541,84627943571747291191779350),(1546,69218973103236599478550661),(1547,1139544861982597308),(1559,138551351058529),(1561,1008928926910218396),(1563,1031427681043259561),(1571,9297978721614351212598),(1573,74357461319984127709347974),(1574,67707815819711113755492488),(1575,972891882211819653),(1579,8191327264457543311495),(1580,9445872513898734067886),(1585,70376529649720),(1589,106390194929471083625586717),(1597,1139545961628442814),(1598,1139536614974202029),(1605,68723839270967),(1614,576524530890579993),(1619,76170776127303093832450181),(1622,1139536614974136489),(1626,58337681405931764137042065),(1629,972891882211311685),(1634,102762974694719630111481861),(1637,69521204585161854402232454),(1638,619044377067098614631819894934),(1639,1062975419631083653),(1644,106390195001530327400390673),(1645,139103590424767),(1649,77378373727307819205763225),(1653,102762974766778877577830420),(1655,60755311558114304230326407),(1661,15302656096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2053331 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a079c3090025 0xe8400940fb8616 0x4861d680128227 0x4a09bc30f0025) (w 0xbbc075415f860e 0x36606c801281d7 0x4a070c0e10025 0x1b3c00941658d9a)) (q (w 0x5ce1b1801282db 0x4a0c5c3670025 0xd640094199844e 0x6a61ad8012834f) (w 0xf1a0dec2e10025 0xb8c00941cb85de 0x7761d4801283b7 0x4a0f5c2290025))) (q (q (w 0x8cc00941ef845e 0x89e18180128443 0x4a114c3bb0025 0x1f94009422f9506) (w 0x9e617782ec8467 0x4a144cb6b0025 0x248c00942bd939a 0xb865a88012857f)) (q (w 0x4a171c9690025 0xbbc5d442e596ee 0xc06520801285db 0x4a181c9f30025) (w 0x20400943079502 0xc2621480128103 0x4a185c49f0025 0x2cb4009430f9176)))) (q (q (q (w 0xc8e39880128633 0x4a193c7c10025 0x229400943298caa 0xd5e4568012865f) (w 0x4a1acca670025 0x30dc009435b97c2 0xd9645f801286c7 0x4a1b3c8c90025)) (q (w 0x2a1c009436d945e 0xdce63e801286e3 0x4a19dc33b0025 0xbbc330437f900a) (w 0xe3e2de80128717 0x4a1cbc2ef0f29 0x316400943999722 0x5e617781788737))) (q (q (w 0x4a1cfc7850025 0x1c4400941ab8356 0x2e605c80128743 0x4a1d3c3dd0025) (w 0x18b400943a988b2 0x1260248012875b 0x13a071c0e30025 0x394009404f85de)) (q (w 0x416082801281cb 0x4a0cac1950025 0x8d400941e983d2 0x28e0518012846b) (w 0x4a061c0c30025 0x8f4009416b82d6 0x33e0678012847b 0x4a07ec0fd0025))))) (q (q (q (q (w 0x15400940b7816e 0x48e091801280ab 0x4a0c3c1870025 0xbbc0e3401f803e) (w 0x40e0818012838f 0x2a22009c2fd0025 0x196c375868b0d0e 0xbf649b86ea85df)) (q (w 0x1af405743af84c6 0x181c09240af92c2 0x2bb40778288824b 0x16641d780af0d12) (w 0x3340e286bd04c6 0x2d42c5820b10b2 0x2584118821f040a 0xa261ac808c819b))) (q (q (w 0xf8436f809d0355 0x240c0de875514aa 0x33459d834505ba 0xd9404ec20b10b2) (w 0x10240e540cd9676 0x1b7c45c842505da 0x1d5440f88f107c2 0x27411880cd05ba)) (q (w 0xd92066cb3b066e 0x2cec0668903067a 0x1af41d740cd813a 0x6ca0d5c0cd12c2) (w 0x166405a81ab14f6 0x87c066896104c6 0xb8c06441b38462 0x1d5436f83e10072)))) (q (q (q (w 0x98c0d98a6f0512 0x6ac066809d12c2 0x1abc42386328073 0x1a5c3378a5f0d52) (w 0x95204ec4670ba2 0x184c2e0860d0562 0x135c27084a305e2 0x5542c187510a9a)) (q (w 0x1bf40ed86b48193 0x6ce27b82da819b 0x26a04ac0950ced 0x170430081b30cae) (w 0x72e172861c8137 0x1b842a086af1705 0x1b6c4b8423188c2 0x7449242558c0e))) (q (q (w 0x163c2ca89928513 0xb6e0ed8abc8563 0x2c4c1f6841301d5 0x29b44ff836900fa) (w 0x232c3af837102f2 0x25ac5e186490d96 0xfe44b385d908ee 0x25c4b340eb92ae)) (q (w 0x3ae0758960812f 0xb76303816d0c31 0xb8e5198753083d 0x5cc17181811785) (w 0x19044b241818542 0x9fc489818085c7 0xcf418d41819786 0x401842e585b2)))))) (q (q (q (q (q (w 0x2d540ac800e8063 0x17a0acc54d0a8a 0x153432b8b8504be 0x2494323891708c2) (w 0xecc0df81a285db 0x1d4c05641a384fa 0x294c5068a90815b 0x130421c41bf8d92)) (q (w 0x129213ec5c10ba6 0x23a06bc0dd01ae 0xc8c35b402d805a 0x3b405b80ae811f) (w 0xe9c0478a3e815f 0x23e057891b037a 0x7ac18589130151 0x1bac1a188cd04fe))) (q (q (w 0x258435e80b704c6 0x23c48180af1236 0x21b41ce8910811f 0x2be52289108153) (w 0x17e205bc6a30f69 0x15cc46042f18366 0x8c04f83470172 0x2332185c8cb0afe)) (q (w 0x1af4011809f029a 0x111408440239196 0x94424887d91896 0x195c2a681b304be) (w 0x27e23086e10c0e 0x1b840068b331895 0x9c1608504801b 0x313c24b83cb09b6)))) (q (q (q (w 0x14441284027888e 0x3401387d904da 0x118431486e10c0e 0x1a5c558400d813e) (w 0x212418588db06d6 0x230c303800d0aa2 0x44011809f119e 0x360a488d30a62)) (q (w 0x208435a86cb10a1 0x1bec3928255064a 0x27c00685130b96 0x8c370813908c2) (w 0x234c30385310022 0x5c074400d8292 0x132426281f48023 0x12e400d40178b4a))) (q (q (w 0x34048401b8a3a 0x1d4439382f0801b 0x2a011c54d0b82 0x19bc007400b8b1e) (w 0x8c2c180c90b2a 0xc4c013c54d0c26 0xe204fc1350eae 0xc4c0d540e98002)) (q (w 0x1b5c1a2837a8213 0x5240c086348293 0x3a404b86230256 0x25e09a809f0212) (w 0x215c2a9820b041d 0x9a04fc0e90eae 0x25c04f87570b7e 0xda400640278626))))) (q (q (q (q (w 0x27e3708208812f 0x1d5c084c42f11f9 0x5264a680e9004e 0x5244a7810901d1) (w 0x23f2084c0270eae 0x254437a85c1090e 0x9c4a780270002 0x1b2c2ca821a8293)) (q (w 0x101413c82748303 0x6ac0c0800e8357 0xb5436586070dc2 0x424013831311fa) (w 0x42407480ea8213 0x57a074c1490c7a 0x2df2075c1730332 0xcec47e4109804e))) (q (q (w 0x3a415081090293 0x198c0074027804e 0x1e6419f89f08213 0x1c7c5f887208303) (w 0x2b8405c8a5a8367 0x186030884e83eb 0x32104c6490019 0x24e450e420f86c6)) (q (w 0x7d457086470c0e 0xc4c324863914b6 0x218c1f0884f0e86 0x186c063808283eb) (w 0x1be223806f010a 0x20e36b86d51439 0x1d7c37c8b1d1035 0x181c2f786cb1452)))) (q (q (q (w 0x21629d86e10272 0x20c03c87cd1099 0x1d0434f825b0c46 0x7b4126826a84a3) (w 0x894164837b066e 0x216c3a080bd04a2 0x11dc041816d004a 0x219412d86070c46)) (q (w 0x9463238854804b 0x15fc3ff425590c6 0x31c42d873f04db 0x7b401b866910c6) (w 0x1a74012865b053e 0x111c667837f00ea 0x89412682550ebe 0x243038cad10ca))) (q (q (w 0x9201bc857000e 0xb063af829f8272 0x181c656803704aa 0x186414f8254806f) (w 0x181c65682250526 0x11dc04186ea853f 0x1cfc35c862304b6 0x181c656886510c6)) (q (w 0x89414f826b066e 0xe3a041c86304a2 0x1f34030816d008a 0x218c39f86d70dd6) (w 0x934127884d1036 0x219435c80370106 0x231a01bc607195a 0xf6c0e6846b05d6))))))) (q (q (q (q (q (q (w 0x1ad401282548107 0xdc23586db0c0e 0x2f41d18082804b 0x219401b8607039a) (w 0x39c2cc40bd8dae 0x219405e884310ae 0x145455581cc817b 0x5e436588590dc2)) (q (w 0x2f601b8607017a 0x2401b8703063d 0x2fc01240e7849a 0xe5c43281f5066a) (w 0x93417480e710b2 0x188c05e884d0dc6 0x131c01b866a804b 0x941ad81eb05ba))) (q (q (w 0x21402440bd8dfe 0xb7426380bd0cd6 0xdc01281eb06b6 0xf8449440258012) (w 0x3ca042c24d05d2 0xb741cc84c70742 0x7b40b681eb06b6 0x9419b8061010a)) (q (w 0x2601b86070012 0x9613f8a2903d1 0xb9c40d89130d49 0xf8403c8b1506f2) (w 0x7b4371824d0506 0x181c19b8061004a 0x206a03cc009006e 0x21641cb82c113ae)))) (q (q (q (w 0x2431182550272 0x1b2c3af8254810b 0x1cfc03c82de817b 0x213405e886510c6) (w 0x214127881b049a 0xb9c01540858012 0xafc6458864817b 0x7ac03c8033026e)) (q (w 0x213c1ad80b9109a 0x5b40ed8281004a 0x181c01b81cd010a 0x206c4eb80488067) (w 0x2604280090066 0x1b5c37586bd12ad 0x8bc0124033868a 0x1b2c3af8032806f))) (q (q (w 0x6ac02e887c80f3 0x1b8418980e90e36 0x10bc14d8c32810b 0x2494243821b01cf) (w 0x121a074c73d0d96 0x1741d2872101ce 0x1be404283fd01d2 0x1cf413186e10432)) (q (w 0x32b409a817900f2 0x250401486071552 0x30ca03cc6cb0456 0xda43908487144a) (w 0x1be4074805d074a 0x1b84042821907fa 0x1b2c39e879b04c6 0x1763038aa9195a))))) (q (q (q (q (w 0x2982042cc471201 0xc5444040e7985e 0x2ba404241798b0a 0x6ae3a0822b0f62) (w 0xd0419e80371231 0x214038857f0356 0x329a0d5c22b0f62 0xda40fe8201035a)) (q (w 0x6b606e80710456 0x28c0d680e7124d 0x1ec404286d70356 0x28e0bc85770456) (w 0x191c4808561129d 0x25ac310896115d2 0xd6c1c58c2f0afe 0x2442073c0a30012))) (q (q (w 0x191c36b895f142e 0x267c0d5c60716de 0x241ad80e7043e 0x5c2073cc2f0146) (w 0x7d64af81e98c8e 0xce05c80330109 0x28c004892703ea 0x7d60738447185e)) (q (w 0x30bc05180330011 0x253c0f480e7088e 0x111c0fa857f1232 0x1d3a019c0a301ce) (w 0x181c1ae807f0d3e 0x2436b806c80ff 0xcc03f80850146 0xdfc179833a80db)))) (q (q (q (w 0x181c0bc803300da 0x1a9c0ed82188067 0x25040148607195a 0x732036c22b0d96) (w 0x32b4036813703ba 0x1b2c303875f1386 0x15b40bb406d8456 0x28e57d87a30cde)) (q (w 0x1ad2073cafd1201 0x8641bb83750146 0x32b438c87150db6 0x250401486070c32) (w 0x28e11580330d96 0x1c8439e8a4500d9 0x1a5c00741378df2 0x5d60d08175070a))) (q (q (w 0x181c65681370431 0x1b2c11589410052 0x4de01980a30aee 0x1da438180bd07a9) (w 0x2f6303892b049a 0x4dc05e817501cd 0x15dc00382190df2 0x1d7c4e18aa9195a)) (q (w 0x250401780290c0e 0x28c019822b0d96 0x1743e6402f8db6 0x2f449b80790012) (w 0x250401482190df2 0x32b4115875f0db6 0xce00386cb0c0e 0xdf453b87170f45)))))) (q (q (q (q (q (w 0x9d428985cb04f2 0x1b2c303869702ee 0x2f430c803300bb 0x250401482190df2) (w 0x32b4115875f0db6 0xce00386cb0c0e 0x2f4019805d0e1d 0x186401482190df2)) (q (w 0x1b2c656875f1282 0x1b6c11580070c0e 0x1760b889248067 0x181c4a78a1712c1) (w 0x1d1c0d5821e80f3 0x1b543238a1900f2 0x181c12d862316de 0x1fc004858900ba))) (q (q (w 0x176019822b0f62 0x1ffc32d8ccf12b5 0x106400b407981a2 0x7f413989fd194e) (w 0x1c406e89f9035a 0x21b403c80091422 0x1764115825b0b32 0x24443a08901005e)) (q (w 0x2602e88f90066 0x2a443681e101a5 0x333c4fe865b01ba 0x1bdc41a84f512b6) (w 0x23e4004833703da 0x1d0435f802f0456 0x26019805d1222 0x10c06389fd12b5)))) (q (q (q (w 0x240401780090692 0xcc02e89110e82 0x179a004c05d121e 0x6ba00bc4f503c2) (w 0x2f2a004c0090066 0x246436b86b9185e 0x1b405c896d1202 0x241ad8029006e)) (q (w 0x181c19b874e805f 0x1bac004806d02da 0xbe01786bd0dae 0x1af4343868916e1) (w 0xbc3e2804a8067 0x24303837f0172 0x1b40148037185e 0x240a004c00906b6))) (q (q (w 0xa648289010006 0x1c2a017c4610c75 0x29a441585211622 0x1a2417b87a50ee2) (w 0x344530868b0d0e 0xde1ca83490d7e 0x7da025c6f51411 0x1cca02ec099011e)) (q (w 0x40a036c269055e 0x9cc006407982ca 0x59415080fa80ff 0x2f636e82b88147) (w 0xa8418184cb182d 0x254c323898281a7 0x34e0b280d281cf 0x4de34d86b101f5))))) (q (q (q (q (w 0xe7a0bac1eb0019 0xa220bbc04105e6 0xfe432481a18c96 0x192c00e41ab801a) (w 0x48e0908122835b 0x5aa0d7c3430ae5 0x2ec116416b8442 0x76c37e838702b6)) (q (w 0xf6c20e891304ce 0x7f40bb80eb01e2 0x5de04c804105e6 0x99420c88fb0e75) (w 0x3ac1ed80c30a6e 0x48c0cc80710702 0x2640878119052a 0x23f2087c3670dba))) (q (q (w 0x1c414a830101fa 0x264087815b00ca 0x3341c6860881fb 0x33637e81db0dba) (w 0x14cc5f382b500ad 0x1b7439d80cd0d5e 0x172c0bf40578dfa 0x98402b40cd8baa)) (q (w 0x19da02bc1db01e6 0x1a742a5846908da 0xe1c066873b00ae 0xb1413f81db0dfa) (w 0x15e36e841d1226 0x91a066c22f07b5 0x15c13282270832 0x4640328b8f019a)))) (q (q (q (w 0x3f407080d9052a 0x15e0bb809906ce 0x1a2436b851f1201 0x3ce1ab819e819b) (w 0x48416a802511f9 0x48c07940fd8292 0x3f403e855107b6 0x154407080f2821f)) (q (w 0x105c03640f380fa 0x3ac06182650836 0x17b408c82950332 0x61c03e810f01e6) (w 0x1b7404c805701fa 0x33ba02bc1ab00ba 0x149c067405d8222 0x1ab407d406d80ae))) (q (q (w 0x190444b40c38d32 0x5e423b87ed0512 0x33ec47e8239120e 0xfe45e1850900aa) (w 0x20c41787dc80ab 0x23f404880f101d6 0x190c01a408380b6 0x4dc1b680830c82)) (q (w 0x3ec0b6839f064e 0x190c14440838132 0x242067c98d07f2 0x33c39f805500da) (w 0x8d419380570106 0x26407d816d0146 0xa1c5bc841e8107 0x6bc487409187b6)))))))) (q (q (q (q (q (q (q (w 0x1cfc02a40a39306 0x7bc078800d0146 0x20402a40cf8e02 0x33c048873d0e02) (w 0x76c02b8327037a 0xdb4061839f0106 0x28c10480818132 0xc9c040c081001a)) (q (w 0xb2075c083037a 0x10740cd89a91302 0x17ac39584550c22 0xf6c14b81a2805b) (w 0x149c0fe802d0e76 0x264061836d00ae 0x1140ed839f064e 0x336c63d402d8106))) (q (q (w 0xb406740f38206 0xc9c02b83db07ce 0x1a7c0798235037a 0x2641b6839f0106) (w 0x8d401680ea81f7 0xdb4041869f01e6 0x5ac5c4402d8132 0x60c4f78111052a)) (q (w 0x30c1b68af3008a 0xa3416982a7001a 0xe7c0a9832700da 0xea404181db0132) (w 0x56a075c0fb005a 0x2efc15e819b036e 0x155402640f3846e 0x3cc0b5829500ba)))) (q (q (q (w 0x1b41d4828d01d6 0x3ec39d802d03e2 0x30c1b680570a4e 0x1141cf83270132) (w 0xa340a1402d8106 0x1b41f383a902a6 0x76c1cf83270132 0x202026c02d0106)) (q (w 0x1d4c20e823503fa 0xdb414380910552 0x76c19380990186 0x1340168083037a) (w 0x8d40fe80ce80bb 0x7bc1468079083a 0xc9c04c805700ba 0x13404181bd073e))) (q (q (w 0x1e4067823480bb 0x23cc39481ef19c6 0x13402e83db07ca 0x20c0ed81bd005a) (w 0xe7c04c8057064e 0x15c0018a8e805b 0xa52026c20b06ca 0xc040e583d1048e)) (q (w 0x26447e816d03d6 0x105c13280570a4e 0x1554016836703e2 0x2df402b8527009a) (w 0x7c52b805a80bb 0xa2410481130242 0xb402e847707f2 0xc04123813280bb))))) (q (q (q (q (w 0x264187805503d6 0xa8417980570a4e 0x106c20c873d009a 0x156016805d04ca) (w 0x15400686490145 0xb402682a1046a 0x168408282ac80ab 0x14b4016805d0836)) (q (w 0x664139406d80aa 0x1b4085814b052a 0xb402e84190132 0x149c02a85390a5a) (w 0xa22026c04d00ae 0x1340d540558c92 0xb436f832e809b 0x72016c1ab009a))) (q (q (w 0x5a026c63908ee 0x188c16a405d8ffa 0x12447e406d809a 0x11dc325800d05aa) (w 0x20ea024c02d01c2 0x2c141678a0d00ba 0x21e44be88a90b02 0x1040638025049e)) (q (w 0x1cfc0018509005a 0x34032822f0062 0x261a012c0570c92 0x3401282d5003e) (w 0xa5401a86490c82 0x1b401680d901c2 0x9602480570006 0xb8a016c0650019)))) (q (q (q (w 0x94324800d003e 0x944b580250ce6 0x2ac26e80a0803f 0x81c13d82cd0ee6) (w 0x9bc006402580d6 0x15441de83ea806b 0x1262a780de8083 0x24d444a81cf10b5)) (q (w 0x20e4001883680af 0x7340b7881480bb 0x17bc4eb836b1706 0x2db436d86cb0c0e) (w 0x2a9a032c9a3120e 0x24032406b8dea 0x268c4838b6d152e 0x19600f83188013))) (q (q (w 0xa8a036c01f0879 0x1a9c25840818b82 0x24636b87da8107 0x4a04cc6dd0671) (w 0x1744118401382da 0x26e2a6809a8143 0xb92051c54f04f9 0x1bd424340ab8dae)) (q (w 0x33e3a68c6a8187 0x8f206fc1bd01c9 0x1b0c1a940e58352 0x1e003802481d7) (w 0x2f2012c6db0609 0x1b6c16340bd87b6 0x18e0fd806281e7 0x3207dc2c90019)))))) (q (q (q (q (q (w 0x88c00640fd8596 0x3c6078800c8207 0x32082c2c50019 0xd74006410b859e) (w 0x4460b9800c821f 0x32089c2610019 0x1ec006407780ee 0x1f603e800c80f7)) (q (w 0x32038c0710019 0x664006406980d2 0x48e1b0800c8233 0x32099c1a70019) (w 0x9240064137848a 0x526127800c8287 0x320a5c24d0019 0x8ac0064153844a))) (q (q (w 0x1d603a800c82b7 0x320b5c24b0019 0x9ac006416f8316 0x5de134800c82e7) (w 0x95a006c2710019 0x5d430e417984b6 0x52c318417f82da 0x154403e84968307)) (q (w 0x53c0a8807e830f 0x5463718182829f 0x22ca0c1c74104d9 0x156c14a418b826e) (w 0x87a0ccc12300e2 0x67e07c80590272 0x68e091807d0069 0xcd20cfc19f16c9)))) (q (q (q (w 0x40c01a41a7856e 0x1d415b87030642 0x6ae0b582948353 0x120c25986ad01e5) (w 0x44420f40f39726 0x6de1ca8830835f 0x72e0ad8447194d 0x7360a5810f0fd1)) (q (w 0x104c0b181170529 0x58c016829482c7 0x58e0818176805b 0x5de0b581290655) (w 0x5e20edc73f1305 0xba42ad8a3f07e2 0x1f40338295077a 0x19e08d816100e6))) (q (q (w 0x120a039c3cf0371 0x6620b0c11702d6 0x96401a41798296 0x614006419980fe) (w 0xa1a0c2c32b0662 0x1c0c173832b026e 0x7c48e41b9927e 0xc220eec341067a)) (q (w 0x5ac19441e182ea 0xd3c1a08905022e 0x38406c82950dd6 0x26143a186b90daa) (w 0x241208bc527025e 0x21c00341e9948a 0x21e17484b2800f 0xa5407d807102c5))))) (q (q (q (q (w 0x1ac435982e90586 0x7340b0814b0d3e 0x76c5224071812e 0x7c293812f130a) (w 0x52c33889be82c7 0x1c636d8071039a 0x58e0b1890516a6 0x58c4bf86391305)) (q (w 0x21e086808682c7 0x77648281dd15d1 0x261448e87431271 0x7ae0b18527025e) (w 0x5d40b7830903b9 0x149c09789850e86 0x7ac0b1891d022e 0x19044c1864912fa))) (q (q (w 0x61401a41179306 0x7760b5806902c7 0x7ae19682a502e5 0x86c06185651039) (w 0x1b2c48e895306d6 0x33ec1fe86470c0e 0x2614097809f1306 0x18e44bf873d03b6)) (q (w 0x4dc06f412f9306 0xf6a06fc12104ca 0x43c0bb41db81e2 0x76c0af417787c2) (w 0x3a20d7c111035e 0x1bd439e86cb00d6 0x11dc47e8925105a 0x1d344e4812b0512)))) (q (q (q (w 0x11dc16a812f0e92 0x4bc3a4874d0512 0xd1419e806481d3 0x165443e82d48257) (w 0x1b74365859d0b1e 0x1e6c13185c10e7a 0x10ca097c74b01d2 0x124412f8515008e)) (q (w 0x153419985490932 0x3c27084db025e 0x1b2c2ce85950b1e 0x160c36e85c10e7a) (w 0x11e074879b04c6 0xdd40d9412f91fa 0x55a0d9c3f70bae 0x153415885f50b2a))) (q (q (w 0x11c09781590046 0x1e6c13185c10e7a 0x305414a404781d2 0x4be28a87cb0a02) (w 0x55e2ca858f001d 0x246401382851201 0x167436588fc804f 0x1cf416a809f02ae)) (q (w 0x1e6c13186dd0b82 0x4bc0d9415981d2 0xacc37a80491772 0x55c27482ff03b2) (w 0x6d42e086150b06 0x8c158854d170a 0x2c5a097c09b02aa 0x1e6409780c9050a))))))) (q (q (q (q (q (q (w 0x1cf40ac802302ae 0x3a43cd8263008e 0x257a023c5890047 0xfe401182890e7e) (w 0x1cfc4b54155808e 0x3a4131821f0006 0x44400941598046 0x140c00380bc8027)) (q (w 0x28c5118241001e 0x25c024854f0ba6 0x8c07c41b38b82 0xa1c0a9880c836b) (w 0x1a6437e800f0ce2 0x181c39a830d0e6e 0x1c1c23f851c83b3 0x28343c089af0a32))) (q (q (w 0x158c3d587ad14a6 0xf241f3889d01ee 0x55406888fd03b2 0x218c4b586dd0b82) (w 0x11c0ac82d50366 0x243c36b873d01d2 0x107a0aac1b50e7e 0x19c4143826501f6)) (q (w 0x44439a87370dfa 0x71400a887e83b7 0x6bc21389b1018e 0xf9407d8121113a) (w 0x76c1e483db07ce 0x11c074873d0222 0x561a286b90e7e 0x55447e86070d2d)))) (q (q (q (w 0x25ac4878863002a 0x1b742e081b50e7e 0x11c0ac82d50366 0x73200ac73d01d2) (w 0x1cf400a87c70d5a 0x3a40ac85c1008e 0xf9c003401585aa 0x3c281817d017a)) (q (w 0x153c2e980a30482 0x402003c5c10092 0x2edc00a40498046 0x1cf404d8158802b) (w 0x252051c01501d2 0x2cdc39b84610d5a 0x17041f08bd9021e 0xf240ec40958dba))) (q (q (w 0x3dc4db899716ca 0x25448886d70c72 0x1b7401f896d113e 0x564024873f0b82) (w 0xfe4011873d0512 0x8140e2801508ee 0x11c051820b03f2 0xfe402a404981d2)) (q (w 0x156023801508ee 0x1442a140498092 0x265c32b84610c1a 0x7e401f80950c72) (w 0x17042a6809b040a 0x1cf414481590e7e 0x5423b83f901d2 0x8c0238049003e))))) (q (q (q (q (w 0x54c30c401580aa 0x1fa011c6cb0cca 0x29201fc2930532 0x3414b8813163e) (w 0x11e03b80fd00fe 0x1260c281030355 0xeb202ac0f10465 0xb203bc10d01b2)) (q (w 0xb60de816f05c2 0xeb419480e10355 0x3332051c16f00ee 0x29636f85d507e6) (w 0x65205ec34d00c1 0x366099816b0252 0x594099822900a9 0x38608b896e80ab))) (q (q (w 0xb2030c35100c1 0x28c03b81470282 0xb6091816d03c2 0x78203bc16f011d) (w 0x23e06c813301c6 0x2912051c1570b39 0xd2463140e3802a 0x1afc00a88f91212)) (q (w 0x264c3bf829481d3 0x54c30d8445088e 0xfc02d85510dba 0x46c0ee81b906aa) (w 0x1f436e80e90246 0x5452282d50aa2 0x1d6c15d879681ef 0x3f65f680f50cbe)))) (q (q (q (w 0x15f401087910721 0x3f2010c51f0a42 0x1e0c605813f0032 0xa2c01087e70f7e) (w 0x1a2c3448adf05ee 0x5431c893d16de 0x4c406881e70d7e 0x645fd89948033)) (q (w 0x12ea00ccbc5002a 0x2dbc07a8689198a 0x29a4605813f17da 0x5400c87a50f02) (w 0x3440f38bc50d7e 0xdbc33a81088033 0x17340c8818f04ee 0x1bd42ea85e10d96))) (q (q (w 0x1f9c3be801a81eb 0x179c3c481bf09a6 0xe4c2c080cf0312 0x59c07a887b1006) (w 0x2942f082b50386 0x36c2ea83f3024e 0x1d1c02c86f50032 0x2b8402d81e701a2)) (q (w 0x6605e86bf002a 0x6200dc01514c1 0x66074852712ea 0x5400c8c631241) (w 0x247200cc0bd0d7e 0x5400c897f17f6 0x291407b82d508ee 0x1d440974019802a)))))) (q (q (q (q (q (w 0x21ec06e81ca814b 0x16425e819d052a 0x84c03e80a500b6 0xbba05ec2d50032) (w 0x56c02c861b072a 0xe0c14a84d7088e 0x1afc00a8c571662 0x16c1a4854d0b82)) (q (w 0x33c4d089a2819f 0xb5400a8ae101a2 0x2c5c00c80bd0692 0x1b4c00d89188033) (w 0x6a00cc01912ce 0x2d200cc019011a 0x6458b40bd83fe 0xec09b82be8033))) (q (q (w 0x24fc381805f065a 0x1b740de813300aa 0x394433403b82ca 0x1f42a8802d00ce) (w 0x322067c1330dba 0x29616a80a50076 0xb40ba84bd0331 0x2da064c16f00fa)) (q (w 0x17041bf83830cee 0x1b74099832d026e 0xa9403f40b7837a 0x1d4099820f016e) (w 0x36459882950232 0x29205bc54d0b82 0xfc33540a58032 0x5fc30c8445091a)))) (q (q (q (w 0xc1a06dc16d02ea 0x28ac4d140dd8dea 0x1af416a8015019e 0x268a067c019162e) (w 0x1af400a808f0f0e 0x2ed4008408f80b6 0x3044d1803b00b2 0x23c43d8b390b02)) (q (w 0x24f40678ae100c2 0x18e458b897f1322 0x4635e8019002a 0x2652047c0cf15c1) (w 0x1af400a8b17193a 0x540608910819f 0x3a600a85f081cb 0x28344dc89eb01d5))) (q (q (w 0x33c04740eb8afe 0x2ba44d140118022 0x16406480b700c2 0xb5400c801500b6) (w 0x4658b8011014a 0x40c9863912f1 0xb40748ae08003 0x410f8b5d1346)) (q (w 0x23435e801900b6 0x25aa008cb170022 0x4600889670c72 0x3200ccb670dd5) (w 0xefc3998105055e 0xb63a986f519b6 0x136008804d05a9 0x540268a451211))))) (q (q (q (q (w 0x2641f4800e811f 0x2663a986f50952 0x6e402480fb029d 0x154408d809300ce) (w 0x43c36f807d010e 0x19e0858cb48093 0x1ec033818b0019 0x842049c10f0216)) (q (w 0x2fdc4c5802d00f6 0xb6024810f0dbe 0xdec3fe86890ed5 0x16441e857f0af6) (w 0x1af400a80990126 0x11dc00e863907c2 0x12457080d1069a 0x21ec2cc80588127))) (q (q (w 0x25fc1a68093005a 0x54024863915c2 0xb5423b8011003a 0x252016c05b011e) (w 0xb43aa8bd908b6 0xb6047801105aa 0x332c0a380fb0371 0x56c22381cb00fe)) (q (w 0x1f404381611032 0x2dbc5704049821e 0x18e402d80010092 0x11dc008801d002a) (w 0xb4046808f05aa 0xb600180388003 0xe6085807b00fd 0x544d180c115c1)))) (q (q (q (w 0x1260088001003e 0x12436f80df041d 0x602d80110002 0x6000804d12cd) (w 0x4600a8a45152d 0x46c091817902c5 0x954303844b0296 0x447e80498db6)) (q (w 0x1acc015404d8022 0x1b2c01187030586 0x52c4e385dd0c0e 0xac3a380f88057) (w 0x2c447e80e70002 0x952026c011009a 0x2c5402981630246 0x1b6c30389c7004a))) (q (q (w 0x71a02cc8fd0296 0x4d43a3803104ba 0x134058805901ce 0x243a026c0010022) (w 0x291447c4059948a 0xa54381858c80b7 0xdc0ad815300be 0x1b6c00a8647133e)) (q (w 0xde0a586070896 0x1a7c1e4805f0669 0x186c30b840102b6 0x1c2c21d865b0cf6) (w 0x29a43dd882b0a42 0xbdc3d28a530ee2 0x2dbc34586870d12 0xdc4ae895f072a))))))))) (q (q (q (q (q (q (q (w 0x181c015804901a2 0x52c35e86db002a 0x23f41a480110002 0x4008804d05da) (w 0x46026800308e2 0x1f40c384470081 0xae09c814908c2 0xde00a8a451099)) (q (w 0xa54020c15b0249 0x3c14385131556 0x181c1b586cb0046 0x12609c81430292) (w 0x7a2026c015015d 0xdc024804d0e8e 0x543038b830056 0x293c007402b8db6))) (q (q (w 0x1f42a88a930142 0x2914483403788c2 0x69a015c0150056 0x33ac010404d8db6) (w 0x1a245298a0d15be 0x1bac67d877d0d16 0x34402680ef0276 0x1ac4450805714b6)) (q (w 0xac0a581510272 0x11dc35e80150692 0x16a010c03708c2 0x4e448f402b802a) (w 0x44010802b0296 0x24dc53040218002 0x27da015c021002a 0x68c006828d0e06)))) (q (q (q (w 0x1360a5807d0246 0x8442c86d50035 0x4008802b009a 0x145c020843680af) (w 0x8c1b582c3001e 0x25bc3a3821f0d96 0x6c3688b830daa 0x400886070bba)) (q (w 0x6e02b802b0042 0x33ec3a3803103ed 0x6e01080570036 0x54427804d00b5) (w 0x6c48d86d516de 0x400880150042 0x145402884368037 0x11840178b8504be))) (q (q (w 0x32a010c54d0cae 0x32a011c72706d6 0x2fc05d8445000a 0x13c0ae82950c36) (w 0x87401e81ff0396 0x6dc17a80b5018e 0x1f41a486bd145a 0x1764026802905b2)) (q (w 0x2e0c011821f072a 0x6c01085530c0e 0x172002c0010022 0x1cc05a81d305a2) (w 0xae1a480150392 0xf40dd81e50529 0x32ea017c1f30aa6 0x174346852309fe))))) (q (q (q (q (w 0x21dc0ef813d0b16 0xac44985c9005e 0xc4bc86bd002a 0x134014807d0692) (w 0x8c10f83950bb2 0x842a986071706 0x572015c00108ca 0xac06380d5017a)) (q (w 0x154c03e80010042 0x329c0a280348057 0xf3c446844702b6 0x1eec01580ef0122) (w 0x1e9452987a914d2 0x18c423280050f3e 0xa403e80030db6 0x2e0c01185d9009a))) (q (q (w 0x6c01085530c0e 0x2f02011c0110002 0x7cc24c81c109fe 0xf24449802b0b92) (w 0x2ac5568b0b01de 0x294c3d48a690f76 0x524002879f0f4a 0x181c5c180230476)) (q (w 0x24dc2a9807d0006 0x842ec804d0052 0xfd400080110036 0x4008802112f2) (w 0x1672002c01b0006 0x1b2c005836b0102 0x47419a40238ea2 0x24dc0a586d1052a)))) (q (q (q (w 0x1a7c0e783c91126 0x185c203840102b6 0x10ec32d867b0c36 0x1eec41585210e16) (w 0x1e94529877114d2 0x1a2c343868905ee 0x8c10f839516de 0x1b6c00a86071706)) (q (w 0x401080030d7a 0x21641fa80d10692 0x440108979000a 0x3fc00d80030002) (w 0x4008801b0042 0x3ec0818172800b 0xa544e086710586 0x156c1bc85b70d62))) (q (q (w 0x43c0a581cd02ee 0x140008a9707c2 0x172c14d859e8023 0x1b2c061821b00d6) (w 0x6e3a9809f105a 0x4600a8a450021 0x181c00d81511221 0x73435881508047)) (q (w 0xac01189068057 0x4002801108c2 0xbe08f82948047 0x8e00a8a450045) (w 0x744037802f1111 0x33642f3821d106a 0x28343b887fd05f2 0x1a2c06686790fce)))))) (q (q (q (q (q (w 0x197409c814906f6 0x2d1c426886d0306 0x166423b801d0d7a 0x14230802b03da) (w 0x15fc00a8001006e 0x7a4008802301c6 0x5400884610056 0xb0a008c0050002)) (q (w 0xde42db86b1015a 0x43c0a581cd014e 0x240a011c75307c2 0xc410f8023148a) (w 0x440028001002a 0x20d40ea8a148047 0x34318810b089e 0x8344fa402f8b5e))) (q (q (w 0x142427a81d5141e 0x11c1ed403d8b5e 0x22cc01e883500ce 0x540d2802f0286) (w 0x142404b86bd0db6 0xc7414a402f83fa 0x119455f82871166 0x18c407d810502b6)) (q (w 0x181c36d800d006a 0xbac0928294807b 0x2afc143876f047e 0x22cc20e80fb0226) (w 0x222401e81490286 0x25c0fe802f17d6 0x20d2017c60700fa 0x1ff410e80170072)))) (q (q (q (w 0x2a443680eb05f6 0x15fc483802f1642 0x24dc481890f152e 0x54038809701c2) (w 0x4400286bd0002 0x9200bc0230e02 0xf84195802b00a6 0x734358810f0296)) (q (w 0x8e0028001152e 0x5449b8b6f1099 0x1d407d800c804b 0x119433882950586) (w 0x16dc35882e91382 0x52c0e6802b06f2 0x8c01283e1021e 0x4400b80050002))) (q (q (w 0xdc003400d81c6 0x1ab459b40078eaa 0x20b42214011839a 0x26c54b40178eaa) (w 0x24442cc886d040a 0x7b43aa8015002e 0x3401680070022 0x545228001000a)) (q (w 0x181c5c18048800b 0x2448240078db6 0x67a004c0050076 0x400489110296) (w 0x3605c88fc8013 0x460028001152e 0x196c21d80330dd5 0x5d40b686190c3a))))) (q (q (q (q (w 0x5e35e80150c0e 0x24140308085120e 0xa52011c70111f2 0x156c06c89290352) (w 0x8c0de81330296 0x40048011006e 0x1d414a4009800a 0x80c375401180d2)) (q (w 0x1af400a8bca8047 0x8c42740258dae 0x24943238917006e 0x1af40008015004a) (w 0x2600483130dae 0x52c02a87031251 0xbf4011c1bd0266 0xc410f891b01da))) (q (q (w 0x1435e8001002a 0x2cd454b40258012 0x3600a80b1001a 0x19ac015c07d007d) (w 0x18742638337179a 0x5d40b68619002e 0xbe38086070172 0xd40af80690259)) (q (w 0x1c0c1f980f103d6 0x52c02683311252 0xce36d81bd0266 0xd647c802f120d) (w 0x5401783411105 0xac427402f8afe 0x131c19b82030cd6 0x5b430c80170c3a)))) (q (q (q (w 0xbc48f860702ea 0x340198937006a 0x401287010afe 0x532006c009000a) (w 0x2474070896f00c2 0x2435e8015001a 0x360de81cc8013 0x270c26383a102bd)) (q (w 0x5d40b686190c3a 0x5e47e81110c0e 0x9600080050012 0x4006801b01c9) (w 0xae002800900da 0x172c39280b31265 0xa4404f800f032e 0x34c150816500f2))) (q (q (w 0x24440b487530dea 0x1b40158311003e 0x3408886bd002a 0x940008461000a) (w 0x131c16b402b8012 0x186430e80db1706 0x1184303817502da 0x19040f1885c805f)) (q (w 0x1c0401789070dae 0x9423b801d0056 0x44400f86bd002a 0x40028009001a) (w 0x1b40f1870e8057 0x24dc35e8015043e 0xfc0228010805f 0x1874263866b0026))))))) (q (q (q (q (q (w 0x181c0ba816d0c32 0x30442e40118222 0x1c043208011120e 0x9423b801d005e) (w 0x24006801f002a 0x260158001000a 0x1d440b287990145 0x3e2008c5c10db6)) (q (w 0x1400480110042 0x2e454b40138002 0x400280090042 0x9601088fc803b) (w 0x760008009003a 0xa740af833715d1 0x18744e184c70cd6 0x181c0ba816d0c32))) (q (q (w 0x740128001002a 0x401080110026 0xfd2008c009000a 0x12c2ce80810cc6) (w 0x1d440b28799051e 0x25e400280010db6 0x5ea009c0090006 0x1400080b90066)) (q (w 0x216200ec0090006 0xa40028077062e 0xc009821f003a 0x25e41fa80090bb2) (w 0x24001801101fe 0xb401080168007 0x400280090006 0x253c09c8bc28007)))) (q (q (q (w 0x25ac000814b0c8e 0x291448040058006 0xc00a80050013 0x25ac0268672800b) (w 0x2582008c0010006 0x4442b800507f6 0x540048003002a 0x2e45e140058006)) (q (w 0x2600280030002 0x220a008c0031299 0x54008894f000e 0x24041a086d70002) (w 0xd0400c80030012 0x5400489010dae 0x6c5e140078006 0xc00080071232))) (q (q (w 0x24041a286d70032 0x246400f800d10ae 0x140008015000e 0x19f4044400d8006) (w 0x12d43dc87fb03ae 0x1baa008c0150682 0x7442bb89f50d06 0x246403283030256)) (q (w 0x542d781070022 0x1401189010daa 0xa1a008c0030002 0x8544a2871905b6) (w 0xdcc00783d30b9e 0x5d41b58b830c32 0x1b6c4ab8bc30c0e 0x400281650dea))))) (q (q (q (q (w 0x344b080111122 0x46001896b12c6 0x344b08bbd12c5 0x24480801116ce) (w 0x78c42b40138006 0x4c48c801f002f 0x445b380091202 0x5400689610daa)) (q (w 0xaaa006c0050006 0xf3c31987b9089e 0x19c40a181c9020e 0xe6c05a83891122) (w 0x2c06e81810756 0x1d4437a81650f32 0x25ac0028001002a 0x244808341001a))) (q (q (w 0x64001800712c2 0x24041a086d7002a 0x5a000c0030012 0x2464013801f16ce) (w 0x2448086d70002 0x140018015001a 0x432480c48003 0x1632480008007)) (q (w 0x1e08d83e101e5 0x9d2004c1b1176d 0xdac00785cb0106 0x2e2404e86070d96) (w 0x192c4ae8461099e 0x544cf80590db6 0x2e00280030002 0x63403185011899)))) (q (q (q (w 0x11842a883bd042e 0x10c5db8759018e 0x15fc380800307f2 0x2c2cc887f1306) (w 0x1400a80010696 0x35c0cd400d8236 0x94c00786110116 0x17442e582e70766)) (q (w 0x12cc0fe855f0906 0x2494003835f010e 0x21fc001811b001a 0x41a5800b0b32) (w 0x1640d28005002a 0x22003c005002a 0x1c44e85d5022a 0x1e00280030002))) (q (q (w 0x1c0400381710341 0x400289830016 0x40108bb6800f 0xa22003c003000e) (w 0x1b54018864b0486 0x4003800512f2 0xc05c8b88800f 0x40028007121e)) (q (w 0x54492834f0f0e 0x6b400286bd0002 0x25aa001c0050002 0x180010c92) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h52 h60 h81 h106 h120 h127 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2053331 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,Z817,Z1628,Z2486⟩,⟨⟨Z190,Z3959,Z190,Z190⟩,(R u85 Z1066 85),Z1845,(R u57 Z2915 57)⟩,⟨⟨Z525,(R Z4054 u106 106),Z525,Z525⟩,Z1328,(R Z2058 u120 120),Z3158⟩,⟨⟨(R Z668 u69 69),Z4136,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u85 Z1488 85),Z2342,Z3437⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R u1 Z45 1),(R u1 Z45 1)⟩,Z920,Z1655,(R Z2593 u116 116)⟩,⟨⟨(R Z352 u69 69),Z3981,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1140 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2935 121)⟩,⟨⟨Z554,Z4072,Z554,Z554⟩,Z1373,(R Z2141 u44 44),Z3207⟩,⟨Z722,Z1527,(R Z2378 u106 106),Z3564⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3916,(R u1 Z99 1),(R u1 Z99 1)⟩,Z956,Z1732,(R u60 (R u52 Z2658 52) 60)⟩,⟨⟨(R u65 Z449 65),Z4018,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1199,(R u101 Z1933 101),(R u57 Z2951 57)⟩,⟨⟨Z592,Z4091,Z592,Z592⟩,(R u60 Z1401 60),Z2217,(R u60 Z3276 60)⟩,⟨Z775,Z1547,(R u127 Z2414 127),Z3620⟩⟩,⟨⟨⟨Z164,Z3935,Z164,Z164⟩,Z1016,Z1799,Z2770⟩,⟨⟨Z499,Z4036,Z499,Z499⟩,(R u121 Z1265 121),(R u101 Z1996 101),(R u121 Z3039 121)⟩,⟨⟨Z615,(R Z4114 u106 106),Z615,Z615⟩,Z1428,(R u37 Z2284 37),Z3321⟩,⟨Z792,(R u127 Z1586 127),(R Z2457 u44 44),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z821,Z1634,(R Z2537 u81 81)⟩,⟨⟨Z287,Z3965,Z287,Z287⟩,Z1076,Z1851,(R u57 Z2921 57)⟩,⟨⟨Z532,Z4058,Z532,Z532⟩,Z1336,(R u57 Z2067 57),Z3179⟩,⟨⟨Z694,Z4142,Z694,Z694⟩,Z1500,Z2347,Z3458⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z1659,Z2632⟩,⟨⟨Z404,Z3989,Z404,Z404⟩,(R u85 Z1159 85),(R u101 Z1892 101),(R u121 Z2939 121)⟩,⟨⟨Z558,Z4079,Z558,Z558⟩,Z1387,(R Z2191 u44 44),(R u127 Z3246 127)⟩,⟨Z736,Z1533,Z2383,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,Z1757,(R u60 (R u52 Z2665 52) 60)⟩,⟨⟨Z463,Z4022,Z463,Z463⟩,Z1219,(R u101 Z1938 101),(R u57 Z2956 57)⟩,⟨⟨Z596,(R Z4096 u120 120),Z596,Z596⟩,(R u60 Z1407 60),Z2221,(R u60 Z3281 60)⟩,⟨Z780,Z1553,(R u127 Z2418 127),Z3639⟩⟩,⟨⟨⟨Z177,Z3943,Z177,Z177⟩,Z1036,Z1809,(R Z2802 u120 120)⟩,⟨⟨(R Z509 u106 106),Z4040,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u121 Z1277 121),(R u101 Z2000 101),(R u60 (R u52 Z3070 52) 60)⟩,⟨⟨(R Z642 u5 5),(R Z4119 u106 106),(R Z642 u5 5),(R Z642 u5 5)⟩,Z1437,(R u101 Z2310 101),Z3328⟩,⟨Z804,Z1591,Z2465,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z825,Z1640,(R u52 Z2557 52)⟩,⟨⟨(R Z298 u69 69),(R Z3970 u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1105 85),(R Z1865 u116 116),(R u57 Z2926 57)⟩,⟨⟨Z543,Z4063,Z543,Z543⟩,Z1340,(R u57 Z2080 57),Z3183⟩,⟨⟨Z701,Z4148,Z701,Z701⟩,Z1511,Z2359,Z3495⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,Z928,(R u37 (R u1 Z1678 1) 37),(R Z2644 u116 116)⟩,⟨⟨Z429,Z3997,Z429,Z429⟩,(R u85 Z1169 85),(R u101 Z1898 101),(R u121 Z2943 121)⟩,⟨⟨Z563,Z4083,Z563,Z563⟩,Z1391,(R Z2195 u44 44),(R u127 Z3258 127)⟩,⟨Z751,Z1539,Z2391,Z3582⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,(R u65 Z128 65),(R u65 Z128 65)⟩,Z980,Z1770,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z475,Z4026,Z475,Z475⟩,(R Z1230 u120 120),Z1957,Z2999⟩,⟨⟨Z603,Z4104,Z603,Z603⟩,(R u60 Z1413 60),Z2258,(R u127 Z3293 127)⟩,⟨Z784,Z1561,(R u127 Z2425 127),Z3651⟩⟩,⟨⟨⟨Z181,Z3947,Z181,Z181⟩,(R Z1040 u116 116),Z1814,(R u127 Z2850 127)⟩,⟨⟨Z513,Z4044,Z513,Z513⟩,Z1300,Z2026,(R u57 Z3112 57)⟩,⟨⟨Z650,Z4125,Z650,Z650⟩,(R u21 Z1461 21),(R u101 Z2320 101),Z3339⟩,⟨Z809,(R u127 Z1597 127),Z2473,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z847 1) 21),Z1647,(R Z2589 u116 116)⟩,⟨⟨Z332,Z3974,Z332,Z332⟩,(R u85 Z1109 85),(R Z1869 u116 116),(R u121 Z2931 121)⟩,⟨⟨Z547,(R Z4068 u106 106),Z547,Z547⟩,Z1364,(R Z2112 u106 106),Z3199⟩,⟨⟨Z715,(R Z4154 u120 120),Z715,Z715⟩,Z1516,Z2371,Z3522⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,(R Z934 u81 81),(R u101 (R u65 Z1704 65) 101),(R u60 (R u52 Z2652 52) 60)⟩,⟨⟨(R u65 Z441 65),Z4006,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1182,(R u37 Z1906 37),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R Z587 u44 44),Z4087,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1395,Z2204,(R u127 Z3262 127)⟩,⟨Z771,Z1543,Z2409,Z3614⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,(R Z988 u81 81),Z1788,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z488,(R Z4030 u120 120),Z488,Z488⟩,(R u57 Z1239 57),(R u101 Z1986 101),(R u57 Z3015 57)⟩,⟨⟨Z608,Z4108,Z608,Z608⟩,Z1422,(R (R Z2273 u106 106) u124 124),(R (R Z3316 u120 120) u124 124)⟩,⟨Z788,Z1582,Z2435,Z3666⟩⟩,⟨⟨⟨Z185,Z3953,Z185,Z185⟩,(R u21 (R Z1059 u5 5) 21),(R u52 Z1821 52),(R u52 Z2871 52)⟩,⟨⟨Z519,Z4050,Z519,Z519⟩,Z1312,Z2044,(R u121 Z3138 121)⟩,⟨⟨Z657,(R Z4129 u120 120),Z657,Z657⟩,(R u85 Z1481 85),Z2330,Z3408⟩,⟨Z813,Z1606,Z2482,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,Z818,Z1629,Z2487⟩,⟨⟨Z258,Z3961,Z258,Z258⟩,(R u85 Z1068 85),Z1846,(R u57 Z2917 57)⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,Z1331,(R Z2060 u120 120),Z3161⟩,⟨⟨(R Z669 u69 69),(R Z4137 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),Z2343,Z3439⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,Z921,Z1656,Z2594⟩,⟨⟨Z399,Z3983,Z399,Z399⟩,(R u85 Z1156 85),(R u101 Z1889 101),(R u121 Z2936 121)⟩,⟨⟨Z555,Z4074,Z555,Z555⟩,Z1379,Z2142,Z3208⟩,⟨Z723,Z1529,(R Z2380 u106 106),Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3918,(R u1 Z103 1),(R u1 Z103 1)⟩,Z959,Z1735,(R u60 (R u52 Z2661 52) 60)⟩,⟨⟨(R u65 Z450 65),Z4019,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1202,(R u101 Z1934 101),(R u57 Z2952 57)⟩,⟨⟨Z593,Z4092,Z593,Z593⟩,(R u60 Z1403 60),Z2218,(R u60 Z3277 60)⟩,⟨Z776,Z1548,Z2415,Z3632⟩⟩,⟨⟨⟨Z172,(R Z3936 u120 120),Z172,Z172⟩,Z1020,Z1800,Z2796⟩,⟨⟨Z502,Z4037,Z502,Z502⟩,(R u121 Z1268 121),(R u101 Z1997 101),(R u121 Z3040 121)⟩,⟨⟨Z616,(R Z4115 u106 106),Z616,Z616⟩,Z1431,(R u37 Z2287 37),Z3322⟩,⟨Z793,Z1587,(R Z2458 u44 44),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z822,Z1635,Z2541⟩,⟨⟨Z293,Z3967,Z293,Z293⟩,(R u21 Z1081 21),Z1855,(R u57 Z2922 57)⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,Z1337,(R u57 Z2070 57),Z3180⟩,⟨⟨Z697,Z4143,Z697,Z697⟩,Z1501,Z2348,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,Z925,(R u37 (R u1 Z1666 1) 37),Z2639⟩,⟨⟨Z405,Z3990,Z405,Z405⟩,(R u85 Z1166 85),(R u101 Z1894 101),(R u121 Z2940 121)⟩,⟨⟨Z559,Z4080,Z559,Z559⟩,Z1388,(R Z2192 u44 44),(R u127 Z3247 127)⟩,⟨Z743,Z1536,Z2386,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R Z1760 u106 106),(R u60 (R u52 Z2667 52) 60)⟩,⟨⟨Z471,(R Z4023 u106 106),Z471,Z471⟩,Z1220,(R u101 Z1939 101),(R u121 Z2977 121)⟩,⟨⟨Z600,Z4099,Z600,Z600⟩,(R u60 Z1409 60),Z2222,(R u60 Z3282 60)⟩,⟨Z781,Z1554,(R u127 Z2420 127),Z3641⟩⟩,⟨⟨⟨Z178,Z3944,Z178,Z178⟩,(R Z1037 u116 116),Z1810,(R Z2803 u120 120)⟩,⟨⟨(R Z510 u106 106),Z4041,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u121 Z1280 121),Z2011,(R (R u60 (R Z3075 u44 44) 60) u188 188)⟩,⟨⟨Z645,(R (R Z4120 u106 106) u120 120),Z645,Z645⟩,(R Z1444 u124 124),(R u101 Z2311 101),Z3331⟩,⟨Z806,(R u127 Z1592 127),Z2470,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3840,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z827,Z1641,Z2573⟩,⟨⟨Z308,Z3971,Z308,Z308⟩,(R u85 Z1106 85),Z1866,(R u57 Z2928 57)⟩,⟨⟨Z544,Z4065,Z544,Z544⟩,Z1341,(R u121 Z2102 121),Z3184⟩,⟨⟨Z704,Z4149,Z704,Z704⟩,Z1512,Z2365,Z3496⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,Z929,(R u101 (R u65 Z1692 65) 101),(R Z2645 u116 116)⟩,⟨⟨(R u65 Z434 65),Z3999,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1170 85),(R u101 Z1901 101),(R u121 Z2944 121)⟩,⟨⟨Z564,Z4084,Z564,Z564⟩,Z1392,Z2198,(R u127 Z3259 127)⟩,⟨Z753,Z1540,Z2395,Z3602⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,(R u65 Z129 65),(R u65 Z129 65)⟩,Z982,Z1774,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,(R Z1231 u120 120),(R u37 Z1960 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z604,Z4105,Z604,Z604⟩,(R u60 Z1414 60),Z2267,(R u127 Z3294 127)⟩,⟨Z785,(R Z1577 u63 63),Z2426,Z3661⟩⟩,⟨⟨⟨Z182,Z3949,Z182,Z182⟩,(R Z1041 u116 116),Z1815,Z2851⟩,⟨⟨Z515,Z4045,Z515,Z515⟩,Z1309,Z2029,(R Z3129 u63 63)⟩,⟨⟨Z651,Z4126,Z651,Z651⟩,(R u21 Z1462 21),(R u101 Z2322 101),Z3341⟩,⟨Z810,(R u127 Z1598 127),Z2475,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z849 1) 21),Z1648,(R Z2590 u116 116)⟩,⟨⟨Z334,Z3976,Z334,Z334⟩,(R u85 Z1110 85),(R Z1870 u116 116),(R u121 Z2932 121)⟩,⟨⟨Z548,Z4069,Z548,Z548⟩,Z1365,(R Z2138 u44 44),Z3204⟩,⟨⟨Z718,(R Z4155 u120 120),Z718,Z718⟩,Z1517,Z2375,Z3524⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3910,(R u1 Z90 1),(R u1 Z90 1)⟩,Z936,Z1712,(R u52 Z2654 52)⟩,⟨⟨(R u65 Z443 65),(R Z4009 u120 120),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u37 Z1910 37),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R Z588 u44 44),Z4088,(R Z588 u44 44),(R Z588 u44 44)⟩,Z1397,Z2207,(R u127 Z3263 127)⟩,⟨Z772,Z1544,(R u127 Z2411 127),Z3615⟩⟩,⟨⟨⟨Z149,Z3931,Z149,Z149⟩,Z989,Z1796,Z2753⟩,⟨⟨Z491,Z4032,Z491,Z491⟩,(R u57 Z1242 57),(R u101 Z1987 101),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z612,Z4109,Z612,Z612⟩,Z1423,(R (R Z2275 u106 106) u124 124),Z3317⟩,⟨Z789,(R u127 Z1583 127),Z2438,Z3668⟩⟩,⟨⟨⟨Z186,Z3954,Z186,Z186⟩,(R u85 Z1060 85),Z1822,(R u52 Z2872 52)⟩,⟨⟨Z520,Z4051,Z520,Z520⟩,Z1313,Z2048,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z660,Z4131,Z660,Z660⟩,(R u85 Z1482 85),Z2335,Z3432⟩,⟨Z814,Z1610,Z2483,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3774,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z819,Z1631,Z2511⟩,⟨⟨Z284,Z3963,Z284,Z284⟩,(R u85 Z1073 85),Z1848,(R u57 Z2918 57)⟩,⟨⟨Z530,Z4056,Z530,Z530⟩,Z1334,(R Z2061 u120 120),Z3162⟩,⟨⟨(R Z670 u69 69),Z4139,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1493 85),Z2345,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1657,(R u52 Z2604 52)⟩,⟨⟨Z400,Z3985,Z400,Z400⟩,(R u85 Z1157 85),(R u101 Z1890 101),(R u121 Z2937 121)⟩,⟨⟨Z556,(R Z4075 u120 120),Z556,Z556⟩,Z1381,(R Z2143 u44 44),Z3209⟩,⟨Z724,Z1530,(R Z2381 u106 106),Z3569⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3919,(R u1 Z104 1),(R u1 Z104 1)⟩,Z967,Z1750,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨Z455,Z4020,Z455,Z455⟩,Z1213,(R u101 Z1936 101),(R u57 Z2953 57)⟩,⟨⟨Z594,Z4094,Z594,Z594⟩,(R u60 Z1404 60),Z2219,Z3279⟩,⟨Z777,Z1550,(R u127 Z2416 127),Z3635⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,Z1026,Z1801,Z2797⟩,⟨⟨(R Z507 u106 106),Z4038,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u121 Z1271 121),(R u101 Z1998 101),(R u121 Z3041 121)⟩,⟨⟨Z617,(R Z4116 u106 106),Z617,Z617⟩,Z1432,(R u101 Z2304 101),Z3325⟩,⟨Z795,(R u127 Z1588 127),(R Z2460 u44 44),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z823,Z1636,(R u52 Z2553 52)⟩,⟨⟨(R Z294 u69 69),Z3968,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u85 Z1103 85),Z1859,(R u57 Z2924 57)⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1338,(R u57 Z2074 57),Z3181⟩,⟨⟨Z698,(R Z4144 u120 120),Z698,Z698⟩,Z1504,Z2353,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,Z926,(R u37 (R u1 Z1672 1) 37),(R Z2641 u116 116)⟩,⟨⟨Z406,Z3993,Z406,Z406⟩,(R u85 Z1167 85),(R u101 Z1895 101),(R u121 Z2941 121)⟩,⟨⟨Z560,(R Z4081 u106 106),Z560,Z560⟩,Z1389,(R Z2193 u44 44),(R u127 Z3252 127)⟩,⟨Z747,Z1537,Z2387,Z3578⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3924,(R u65 Z125 65),(R u65 Z125 65)⟩,Z971,(R Z1763 u106 106),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z472,Z4024,Z472,Z472⟩,Z1222,(R u101 Z1940 101),(R u121 Z2979 121)⟩,⟨⟨Z601,Z4100,Z601,Z601⟩,(R u60 Z1410 60),Z2254,(R u60 Z3283 60)⟩,⟨Z782,Z1558,Z2421,Z3645⟩⟩,⟨⟨⟨Z179,Z3945,Z179,Z179⟩,(R Z1038 u116 116),Z1811,Z2806⟩,⟨⟨(R Z511 u106 106),Z4042,(R Z511 u106 106),(R Z511 u106 106)⟩,(R Z1282 u81 81),Z2019,Z3105⟩,⟨⟨Z647,(R Z4122 u106 106),Z647,Z647⟩,(R u21 Z1449 21),(R u101 Z2313 101),Z3333⟩,⟨Z807,(R u127 Z1595 127),Z2471,Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,(R u21 (R u1 Z836 1) 21),Z1644,Z2574⟩,⟨⟨Z309,Z3972,Z309,Z309⟩,(R u85 Z1107 85),(R Z1867 u116 116),(R u57 Z2929 57)⟩,⟨⟨Z545,Z4066,Z545,Z545⟩,Z1362,(R u121 Z2106 121),Z3193⟩,⟨⟨Z707,(R Z4150 u120 120),Z707,Z707⟩,Z1513,Z2369,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3902,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z930 u81 81),(R u101 (R u65 Z1698 65) 101),Z2646⟩,⟨⟨(R u65 Z437 65),Z4001,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1171 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2945 121)⟩,⟨⟨Z565,Z4085,Z565,Z565⟩,Z1393,Z2201,(R u127 Z3260 127)⟩,⟨Z756,Z1541,Z2400,Z3610⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z983 u81 81),Z1782,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,(R Z1232 u120 120),(R u37 Z1969 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z606,Z4106,Z606,Z606⟩,Z1415,(R (R Z2270 u106 106) u124 124),(R u127 Z3300 127)⟩,⟨Z786,(R Z1579 u63 63),(R u127 Z2427 127),Z3663⟩⟩,⟨⟨⟨Z183,(R Z3950 u106 106),Z183,Z183⟩,(R u21 Z1045 21),Z1817,(R u127 Z2852 127)⟩,⟨⟨Z517,(R Z4046 u120 120),Z517,Z517⟩,Z1310,Z2031,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z654,Z4127,Z654,Z654⟩,(R u85 Z1475 85),Z2325,Z3351⟩,⟨Z811,(R u127 Z1599 127),Z2476,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3870,(R u1 Z42 1),(R u1 Z42 1)⟩,Z883,Z1653,(R Z2591 u116 116)⟩,⟨⟨Z346,(R Z3977 u120 120),Z346,Z346⟩,(R u85 Z1111 85),(R u37 Z1873 37),(R u121 Z2933 121)⟩,⟨⟨Z550,Z4070,Z550,Z550⟩,Z1366,(R Z2139 u44 44),Z3205⟩,⟨⟨Z719,Z4159,Z719,Z719⟩,Z1519,(R Z2376 u106 106),Z3525⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3911,(R u1 Z91 1),(R u1 Z91 1)⟩,Z941,Z1726,(R u60 (R u52 Z2655 52) 60)⟩,⟨⟨(R u65 Z446 65),Z4013,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1191,(R u37 Z1911 37),(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R Z589 u44 44),Z4089,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u60 Z1398 60),Z2211,Z3264⟩,⟨Z773,Z1545,Z2412,Z3617⟩⟩,⟨⟨⟨Z155,Z3932,Z155,Z155⟩,(R u52 Z999 52),Z1797,Z2764⟩,⟨⟨Z496,Z4034,Z496,Z496⟩,(R u57 Z1245 57),(R u101 Z1988 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z613,(R Z4110 u120 120),Z613,Z613⟩,Z1425,Z2276,Z3318⟩,⟨Z790,Z1584,Z2445,Z3670⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,(R u85 Z1062 85),(R u52 Z1828 52),(R u52 Z2878 52)⟩,⟨⟨Z521,Z4052,Z521,Z521⟩,Z1314,Z2050,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R Z665 u69 69),Z4133,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1484 85),Z2340,Z3433⟩,⟨Z815,Z1622,Z2484,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,Z820,Z1632,(R u121 Z2516 121)⟩,⟨⟨Z285,Z3964,Z285,Z285⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1849,(R u57 Z2919 57)⟩,⟨⟨Z531,Z4057,Z531,Z531⟩,Z1335,Z2064,Z3174⟩,⟨⟨Z693,Z4141,Z693,Z693⟩,Z1496,Z2346,Z3456⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,Z1658,Z2620⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,(R u85 Z1158 85),(R u101 Z1891 101),(R u121 Z2938 121)⟩,⟨⟨Z557,Z4077,Z557,Z557⟩,Z1384,Z2170,Z3210⟩,⟨Z734,Z1532,Z2382,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3920,(R u65 Z116 65),(R u65 Z116 65)⟩,Z968,Z1754,(R u60 (R u52 Z2664 52) 60)⟩,⟨⟨Z459,Z4021,Z459,Z459⟩,Z1216,(R u101 Z1937 101),(R u57 Z2954 57)⟩,⟨⟨Z595,(R Z4095 u120 120),Z595,Z595⟩,Z1406,Z2220,Z3280⟩,⟨Z778,Z1551,Z2417,Z3637⟩⟩,⟨⟨⟨Z176,Z3941,Z176,Z176⟩,Z1027,Z1808,Z2798⟩,⟨⟨(R Z508 u106 106),(R Z4039 u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,(R u121 Z1274 121),(R u101 Z1999 101),(R u60 (R u52 Z3061 52) 60)⟩,⟨⟨Z618,(R Z4117 u106 106),Z618,Z618⟩,Z1434,(R u101 Z2307 101),Z3327⟩,⟨Z796,(R u127 Z1589 127),(R Z2461 u44 44),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,Z824,Z1637,(R u52 Z2554 52)⟩,⟨⟨(R Z296 u69 69),Z3969,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1104 85),Z1862,(R u57 Z2925 57)⟩,⟨⟨Z542,(R Z4061 u120 120),Z542,Z542⟩,Z1339,(R u57 Z2076 57),Z3182⟩,⟨⟨Z700,Z4146,Z700,Z700⟩,Z1506,Z2358,Z3493⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3898,(R u65 Z68 65),(R u65 Z68 65)⟩,Z927,(R u37 (R u1 Z1677 1) 37),(R Z2642 u116 116)⟩,⟨⟨(R u1 Z408 1),(R Z3995 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R u101 Z1896 101),(R u121 Z2942 121)⟩,⟨⟨Z561,(R Z4082 u106 106),Z561,Z561⟩,Z1390,(R Z2194 u44 44),(R u127 Z3257 127)⟩,⟨Z748,Z1538,Z2389,Z3579⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,Z972,Z1765,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z474,Z4025,Z474,Z474⟩,Z1225,(R u101 Z1941 101),(R u121 Z2981 121)⟩,⟨⟨Z602,(R Z4103 u106 106),Z602,Z602⟩,(R u60 Z1412 60),Z2256,Z3284⟩,⟨Z783,Z1559,(R u127 Z2424 127),Z3649⟩⟩,⟨⟨⟨Z180,Z3946,Z180,Z180⟩,(R Z1039 u116 116),Z1813,(R u127 Z2849 127)⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,Z1288,Z2025,(R u57 Z3111 57)⟩,⟨⟨Z648,Z4124,Z648,Z648⟩,(R u21 Z1456 21),(R u101 Z2317 101),Z3337⟩,⟨Z808,Z1596,Z2472,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 (R u1 Z842 1) 21),Z1646,(R Z2588 u116 116)⟩,⟨⟨Z331,Z3973,Z331,Z331⟩,(R u85 Z1108 85),(R Z1868 u116 116),(R u121 Z2930 121)⟩,⟨⟨Z546,Z4067,Z546,Z546⟩,Z1363,(R u121 Z2109 121),Z3198⟩,⟨⟨Z710,Z4152,Z710,Z710⟩,Z1515,Z2370,Z3521⟩⟩,⟨⟨⟨Z87,(R Z3907 u106 106),Z87,Z87⟩,(R Z932 u81 81),(R u101 (R u65 Z1703 65) 101),(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u65 Z440 65),Z4003,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1180,Z1905,Z2946⟩,⟨⟨Z568,Z4086,Z568,Z568⟩,Z1394,Z2203,(R u127 Z3261 127)⟩,⟨Z763,Z1542,(R Z2406 u63 63),Z3613⟩⟩,⟨⟨⟨Z139,(R Z3929 u106 106),Z139,Z139⟩,(R Z985 u81 81),Z1783,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z486,Z4029,Z486,Z486⟩,Z1235,(R u101 Z1985 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z607,Z4107,Z607,Z607⟩,Z1421,(R (R Z2272 u106 106) u124 124),Z3306⟩,⟨Z787,Z1580,Z2430,Z3665⟩⟩,⟨⟨⟨Z184,Z3951,Z184,Z184⟩,(R u21 Z1053 21),Z1818,(R Z2855 u120 120)⟩,⟨⟨Z518,Z4048,Z518,Z518⟩,Z1311,Z2042,(R u121 Z3137 121)⟩,⟨⟨Z656,Z4128,Z656,Z656⟩,(R u85 Z1478 85),Z2329,Z3359⟩,⟨Z812,Z1600,Z2481,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3872,(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,Z1654,Z2592⟩,⟨⟨(R Z349 u69 69),Z3979,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1112 85),(R u37 Z1882 37),(R u121 Z2934 121)⟩,⟨⟨Z551,Z4071,Z551,Z551⟩,Z1372,(R Z2140 u44 44),Z3206⟩,⟨⟨Z720,(R Z4163 u120 120),Z720,Z720⟩,Z1524,(R Z2377 u106 106),Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3914 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,Z944,Z1729,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u65 Z447 65),Z4017,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1197,(R u101 Z1932 101),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R Z591 u44 44),Z4090,(R Z591 u44 44),(R Z591 u44 44)⟩,Z1400,Z2214,(R u60 Z3275 60)⟩,⟨Z774,Z1546,Z2413,Z3619⟩⟩,⟨⟨⟨Z158,Z3933,Z158,Z158⟩,(R u52 Z1005 52),Z1798,Z2768⟩,⟨⟨Z497,Z4035,Z497,Z497⟩,(R u57 Z1251 57),(R u101 Z1995 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z614,Z4112,Z614,Z614⟩,Z1426,(R u37 Z2278 37),Z3319⟩,⟨Z791,Z1585,(R Z2456 u44 44),Z3707⟩⟩,⟨⟨⟨Z189,(R Z3957 u120 120),Z189,Z189⟩,(R u85 Z1064 85),(R u52 Z1834 52),Z2883⟩,⟨⟨Z522,Z4053,Z522,Z522⟩,Z1325,Z2055,(R u121 Z3150 121)⟩,⟨⟨(R Z666 u69 69),Z4134,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1487 85),Z2341,Z3434⟩,⟨Z816,Z1627,Z2485,Z3760⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

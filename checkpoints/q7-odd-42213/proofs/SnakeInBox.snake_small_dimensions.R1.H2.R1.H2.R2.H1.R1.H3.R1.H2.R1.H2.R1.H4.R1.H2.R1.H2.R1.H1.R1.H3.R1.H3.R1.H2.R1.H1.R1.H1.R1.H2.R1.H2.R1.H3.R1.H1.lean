import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2610518 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3211609) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433773) (lf 14027382981) (lf 8855513644349823500462)) (node (node (lf 86321394720901) (lf 92368640737296) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 14027432081) (lf 2072821)) (node (node (lf 1507464) (lf 1925283) (lf 1507464) (lf 1507464)) (lf 12953526441) (lf 53332690001999) (lf 14093884496544902398014)) (node (node (lf 1335331) (lf 1597524) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 13282196226605860044840) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3424615) (lf 4630814725) (lf 4630814725)) (lf 7315365933) (lf 1925327) (lf 141303419363505)) (node (node (lf 18143082831881) (lf 98966515908636) (lf 18143082831881) (lf 18143082831881)) (lf 12282405043) (lf 6376054855) (lf 16712130743)) (node (node (lf 981886983952621714) (lf 11275075624) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026805) (lf 1144036915530088606) (lf 141304359002361)) (node (node (lf 12148121765) (lf 17047249022) (lf 12148121765) (lf 12148121765)) (lf 140200551833759) (lf 1908905) (lf 3244331))) (node (node (node (lf 2617434119) (lf 3441009) (lf 2617434119) (lf 2617434119)) (lf 3154436111) (lf 15906611405) (lf 1007715)) (node (node (lf 12013707411) (lf 100066161770526) (lf 12013707411) (lf 12013707411)) (lf 101716973625493) (lf 1794139) (lf 1153058410315186360)) (node (node (lf 990895282651873420) (lf 12080472116) (lf 990895282651873420) (lf 990895282651873420)) (lf 106115557187765) (lf 15906414757) (lf 3227907)) (node (node (lf 127004935774343) (lf 138552827412566) (lf 127004935774343) (lf 127004935774343)) (lf 141300197744825) (lf 13429734148749316948012) (lf 3473719))) (node (node (node (lf 9731907719) (lf 3375485) (lf 9731907719) (lf 9731907719)) (lf 35737416622121) (lf 13893165199) (lf 2056403)) (node (node (lf 12147990677) (lf 12214255651) (lf 12147990677) (lf 12147990677)) (lf 9076653869361651925158) (lf 68725987057749) (lf 14020088513050675347516)) (node (node (lf 104464276209806) (lf 136351656640566) (lf 104464276209806) (lf 104464276209806)) (lf 9298023808194401632412) (lf 131407277777063) (lf 3522833)) (node (node (lf 10920940892388331913224) (lf 16108052592) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 13758931077) (lf 69826572574799) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3539291) (lf 1597573) (lf 1597573)) (lf 1433763) (lf 127557309087940) (lf 62129856946281)) (node (node (lf 112711552966797) (lf 9664364560) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833297) (lf 1728595) (lf 8523817079)) (node (node (lf 32437673631771) (lf 16644333688) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433594024) (lf 69825498701855) (lf 141304358985967)) (node (node (lf 811043) (lf 1597536) (lf 811043) (lf 811043)) (lf 140200686117051) (lf 1908967) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3260777) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 1679437) (lf 9445818464107210014928)) (node (node (lf 936828446616682632) (lf 10469670940) (lf 936828446616682632) (lf 936828446616682632)) (lf 12550824083) (lf 122609976631495) (lf 16577781975)) (node (node (lf 51129237069845) (lf 131952670539816) (lf 51129237069845) (lf 51129237069845)) (lf 68723570860061) (lf 53332690051153) (lf 141304358969537)) (node (node (lf 30239724216359) (lf 876628) (lf 30239724216359) (lf 30239724216359)) (lf 9371810785588751483038) (lf 16712016041) (lf 3457325))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (lf 91277957943850287122137102) (lf 6376005711) (lf 679987)) (node (node (lf 945853788618653843) (lf 10603986974) (lf 945853788618653843) (lf 945853788618653843)) (lf 9002839869819446395028) (lf 14967087323) (lf 8389615707)) (node (node (lf 52229017165847) (lf 138550545711156) (lf 52229017165847) (lf 52229017165847)) (lf 139100906021045) (lf 1062977070576468132) (lf 3326211)) (node (node (lf 6715398561535624495238) (lf 1925216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1153027620231151800) (lf 16175177901) (lf 3391803))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (lf 35737416605737) (lf 8781650092566125265038) (lf 1728691)) (node (node (lf 30238650327059) (lf 1597475) (lf 30238650327059) (lf 30238650327059)) (lf 1107989974220161190) (lf 68725987057693) (lf 141304224768237)) (node (node (lf 999903581552459918) (lf 13087801408) (lf 999903581552459918) (lf 999903581552459918)) (lf 69823350956091) (lf 9076870068535266394310) (lf 3211543)) (node (node (lf 128105521160359) (lf 16913358972) (lf 128105521160359) (lf 128105521160359)) (lf 56630687948871) (lf 69826438094895) (lf 3244363)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (lf 1053944579064430754) (lf 127557309071496) (lf 62129722499121)) (node (node (lf 9961593097067841052678) (lf 15771762704) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 7084346957107568115856) (lf 5839151123) (lf 8523800663)) (node (node (lf 87421711769747) (lf 17046986878) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665754) (lf 140202699612375) (lf 140204578824383)) (node (node (lf 1859747) (lf 1925315) (lf 1859747) (lf 1859747)) (lf 106115691307167) (lf 132506789404841) (lf 3375401))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (lf 15906218149) (lf 7315628109) (lf 9445818464106941382832)) (node (node (lf 936845489248239752) (lf 10469859356) (lf 936845489248239752) (lf 936845489248239752)) (lf 33538661720085) (lf 135254360342726) (lf 1693419988264583272)) (node (node (lf 85837127537679366701088780) (lf 100067638165556) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738221912093) (lf 6510321745) (lf 141304224686273)) (node (node (lf 56627600613383) (lf 16912449620) (lf 56627600613383) (lf 56627600613383)) (lf 35738221944865) (lf 1007723) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (lf 16040468655) (lf 7449862223) (lf 2007267)) (node (node (lf 29139004465157) (lf 131951999451166) (lf 29139004465157) (lf 29139004465157)) (lf 11437260579116744491030) (lf 14698569883) (lf 17114833147)) (node (node (lf 34636696838159) (lf 13087719478) (lf 34636696838159) (lf 34636696838159)) (lf 106115557073053) (lf 1892455) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 17046683744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 680003) (lf 16980484301) (lf 3375425))) (node (node (node (lf 1187977) (lf 3408255) (lf 1187977) (lf 1187977)) (lf 62126769446953) (lf 62128917192781) (lf 8121131093)) (node (node (lf 47832447049751) (lf 1335380) (lf 47832447049751) (lf 47832447049751)) (lf 12953526455) (lf 139103053766813) (lf 9445872513900345131196)) (node (node (lf 35736342749201) (lf 126456722931776) (lf 35736342749201) (lf 35736342749201)) (lf 35738356146207) (lf 9076870068535266164902) (lf 3293467)) (node (node (lf 128104984289417) (lf 138554572243056) (lf 128104984289417) (lf 128104984289417)) (lf 15503843527) (lf 132507192058031) (lf 3178833)))) (node (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (lf 3288702989) (lf 1794253) (lf 13577312605488242360368)) (node (node (lf 113810124972175) (lf 139647641436176) (lf 113810124972175) (lf 113810124972175)) (lf 3691421747) (lf 981902380672499858) (lf 7986667575)) (node (node (lf 120407060603027) (lf 11274838056) (lf 120407060603027) (lf 120407060603027)) (lf 12550824091) (lf 122609976598687) (lf 9445881521099733975230)) (node (node (lf 10773096719422698307588) (lf 16644595832) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200551866551) (lf 16712081641) (lf 3506473))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (lf 3288719399) (lf 15906513101) (lf 958515)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 11363716796102272647188) (lf 8120885333) (lf 1153058410315284712)) (node (node (lf 86322065875085) (lf 12080283700) (lf 86322065875085) (lf 86322065875085)) (lf 68723570810925) (lf 12986944728738600452128) (lf 1157563659344281792)) (node (node (lf 88859811084653856798556166) (lf 14362173526) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1441187619047604256) (lf 2056427) (lf 3522869))) (node (node (node (lf 22541129293829) (lf 3473785) (lf 22541129293829) (lf 22541129293829)) (lf 12819226767) (lf 14966989007) (lf 2023651)) (node (node (lf 10537312403) (lf 11274616867) (lf 10537312403) (lf 10537312403)) (lf 11437512784544503480342) (lf 68725987057755) (lf 17114816699)) (node (node (lf 86441664369572614550798350) (lf 126456051843126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100905971885) (lf 108203214782563847118798886) (lf 3211529)) (node (node (lf 10920688686960707141640) (lf 136354877866086) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1728707) (lf 1957999) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 3539327) (lf 24740957921293) (lf 24740957921293)) (lf 97318524493969) (lf 16174948559) (lf 7852433461)) (node (node (lf 12349243528) (lf 1335392) (lf 12349243528) (lf 12349243528)) (lf 12953526453) (lf 138553297830044) (lf 9445872510601273245884)) (node (node (lf 53328528777233) (lf 136352327729216) (lf 53328528777233) (lf 53328528777233)) (lf 69823216705591) (lf 62129454243881) (lf 3490077)) (node (node (lf 8560118009301034123400) (lf 139654889193596) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023109831) (lf 140203773452463) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3227993) (lf 1106053) (lf 1106053)) (lf 1417379) (lf 13356277897) (lf 9372026984762365821102)) (node (node (lf 95118293082253) (lf 98965710602256) (lf 95118293082253) (lf 95118293082253)) (lf 132503030833321) (lf 132505178579089) (lf 16980549813)) (node (node (lf 12349243528) (lf 16107044899) (lf 12349243528) (lf 12349243528)) (lf 136902151184553) (lf 69825498701911) (lf 14093884496544365527102)) (node (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (lf 69823216607263) (lf 1621361844068098088) (lf 3195173))) (node (node (node (lf 9463472261) (lf 3457383) (lf 9463472261) (lf 9463472261)) (lf 7315234829) (lf 1794243) (lf 141303419347153)) (node (node (lf 82209907429036952849072140) (lf 100066027552796) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12148170899) (lf 6376054807) (lf 17114783975)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 68723839311931) (lf 1144036915530023070) (lf 141304359002353)) (node (node (lf 12148056197) (lf 14362001492) (lf 12148056197) (lf 12148056197)) (lf 140200551768223) (lf 16712081641) (lf 3260715))) (node (node (node (lf 4764917767) (lf 3457393) (lf 4764917767) (lf 4764917767)) (lf 7449468967) (lf 15906480269) (lf 1007699)) (node (node (lf 14161191059) (lf 105563719991326) (lf 14161191059) (lf 14161191059)) (lf 6936804533563976614036) (lf 6376104027) (lf 1153058410180968632)) (node (node (lf 8117414155484147122316) (lf 15772057652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187741) (lf 16443285669) (lf 3252619)) (node (node (lf 100617059360903) (lf 139652339056726) (lf 100617059360903) (lf 100617059360903)) (lf 141300197744817) (lf 13429788191944845393964) (lf 3506487))) (node (node (node (lf 11342520455) (lf 3391869) (lf 11342520455) (lf 11342520455)) (lf 62125695688745) (lf 16040845519) (lf 2056371)) (node (node (lf 12147925125) (lf 12215148598) (lf 12147925125) (lf 12147925125)) (lf 1107989974287311026) (lf 53332555767837) (lf 14020088513050675216444)) (node (node (lf 122056462254222) (lf 138550679928886) (lf 122056462254222) (lf 122056462254222)) (lf 1564735) (lf 128108608413863) (lf 3490067)) (node (node (lf 101716705222823) (lf 16643981419) (lf 101716705222823) (lf 101716705222823)) (lf 1613957) (lf 69826572574767) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 114362498449544) (lf 62129856946225)) (node (node (lf 918828891648401540) (lf 117657408552976) (lf 918828891648401540) (lf 918828891648401540)) (lf 132504104607913) (lf 5839167571) (lf 8121147495)) (node (node (lf 50029859676187) (lf 16912449571) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 69825364418639) (lf 141304358887647)) (node (node (lf 1351843) (lf 15435874371) (lf 1351843) (lf 1351843)) (lf 106115691372719) (lf 15638257833) (lf 3211559))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (lf 15906250925) (lf 7315529805) (lf 9445818464107210014896)) (node (node (lf 7674638247921714299016) (lf 117658213859356) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 1108007568553951430) (lf 16577781943)) (node (node (lf 51129505521685) (lf 136350717116456) (lf 51129505521685) (lf 51129505521685)) (lf 35738221977645) (lf 53332690051105) (lf 141304358904001)) (node (node (lf 56628003282983) (lf 1925204) (lf 56628003282983) (lf 56628003282983)) (lf 1581121) (lf 893035) (lf 3457327))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (lf 11879702695) (lf 7449747535) (lf 111830139851395718072385586)) (node (node (lf 1220629) (lf 126454441230366) (lf 1220629) (lf 1220629)) (lf 9002857884217955877012) (lf 14832853147) (lf 8389615675)) (node (node (lf 17044242358287) (lf 139650057355316) (lf 17044242358287) (lf 17044242358287)) (lf 139100906021021) (lf 1099005867595432100) (lf 3350935)) (node (node (lf 8486322024707362447522) (lf 16107044960) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1153027620231119024) (lf 139104396091597) (lf 3522875))) (node (node (node (lf 11342520453) (lf 3539325) (lf 11342520453) (lf 11342520453)) (lf 62125695672361) (lf 1712209) (lf 9224480056518695862450)) (node (node (lf 47832446984211) (lf 1335363) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719541) (lf 68725718556749) (lf 141304224653533)) (node (node (lf 18144022470673) (lf 12885590080) (lf 18144022470673) (lf 18144022470673)) (lf 35738356211759) (lf 9076870068535266394278) (lf 3277079)) (node (node (lf 101716705222821) (lf 17046683755) (lf 101716705222821) (lf 101716705222821)) (lf 56630687883271) (lf 110620845065368920025317422) (lf 3293515)))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (lf 1417261) (lf 12175328519692063703106) (lf 13577312605488510992464)) (node (node (lf 9961593105863934074886) (lf 131951059927056) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8855301943827497320616) (lf 14698602707) (lf 8523800631)) (node (node (lf 102815008792731) (lf 98967321215016) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 122610245099679) (lf 140203773386943)) (node (node (lf 1351717) (lf 16107044931) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 16712016103) (lf 3408169))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (lf 12684992653) (lf 7315496973) (lf 9445818463007429755056)) (node (node (lf 1543675923) (lf 15771861020) (lf 1543675923) (lf 1543675923)) (lf 11363464594523139899412) (lf 135254830145734) (lf 141303956299961)) (node (node (lf 85837127663781805736280084) (lf 105565196386356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311917) (lf 6510321697) (lf 141303956250817)) (node (node (lf 56628540203047) (lf 17046683732) (lf 56628540203047) (lf 56628540203047)) (lf 11806208975238779502624) (lf 1941739) (lf 3424565))) (node (node (node (lf 891803995215036551) (lf 3408249) (lf 891803995215036551) (lf 891803995215036551)) (lf 12819226791) (lf 7449731087) (lf 2007251)) (node (node (lf 46732801187861) (lf 136350046027806) (lf 46732801187861) (lf 46732801187861)) (lf 11437512784544503578662) (lf 9224371956933029675162) (lf 16980599003)) (node (node (lf 52228882882575) (lf 12214501430) (lf 52228882882575) (lf 52228882882575)) (lf 139101174472877) (lf 57731273482279) (lf 3547567)) (node (node (lf 1384489) (lf 15435915366) (lf 1384489) (lf 1384489)) (lf 811075) (lf 16980484269) (lf 3408193))) (node (node (node (lf 11342585993) (lf 3441023) (lf 11342585993) (lf 11342585993)) (lf 62125695639569) (lf 53331750395921) (lf 8121131061)) (node (node (lf 47832446984199) (lf 14362001443) (lf 47832446984199) (lf 47832446984199)) (lf 12416639145) (lf 139103053652125) (lf 9445872513900345000124)) (node (node (lf 53328528793617) (lf 12885778496) (lf 53328528793617) (lf 53328528793617)) (lf 69823350956079) (lf 9076870067985174806694) (lf 3326235)) (node (node (lf 8560118009301034123428) (lf 139654083887216) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 15503909063) (lf 140203907735759) (lf 3375445)))) (node (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 1925325) (lf 13577312604388730732592)) (node (node (lf 927837190414786694) (lf 86871887822876) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 6241820693) (lf 17114800375)) (node (node (lf 120409073885339) (lf 13087604776) (lf 120409073885339) (lf 120409073885339)) (lf 16845856923) (lf 140202699579551) (lf 9445881521099197104318)) (node (node (lf 11611218085) (lf 16912449603) (lf 11611218085) (lf 11611218085)) (lf 140200551866527) (lf 1974505) (lf 3522857))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 4228259887) (lf 14832738501) (lf 1007735)) (node (node (lf 5570224147) (lf 139648446742556) (lf 5570224147) (lf 5570224147)) (lf 11363716799950764670996) (lf 8120967255) (lf 9445854497302812360888)) (node (node (lf 103914386186389) (lf 117659824472116) (lf 103914386186389) (lf 103914386186389)) (lf 68723570810909) (lf 1859683) (lf 3162371)) (node (node (lf 100617059377319) (lf 15772336214) (lf 100617059377319) (lf 100617059377319)) (lf 1441187618913386528) (lf 1941613) (lf 3359031))) (node (node (node (lf 1188959098322862084) (lf 3539321) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040583343) (lf 16040730831) (lf 2023635)) (node (node (lf 12147925139) (lf 11275624488) (lf 12147925139) (lf 12147925139)) (lf 101717107957927) (lf 68725718605909) (lf 16846119099)) (node (node (lf 86441664369572614550765582) (lf 12214689846) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139100905971869) (lf 108203214755541699262988326) (lf 3293453)) (node (node (lf 10920940892388331929636) (lf 138553901154406) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1859779) (lf 69826572574823) (lf 3522881))) (node (node (node (lf 42333143965709) (lf 85771570872336) (lf 42333143965709) (lf 42333143965709)) (lf 132503030849705) (lf 14027448465) (lf 16980582645)) (node (node (lf 1212552) (lf 15435874339) (lf 1212552) (lf 1212552)) (lf 136902151184565) (lf 1826911) (lf 2089087)) (node (node (lf 53330676293661) (lf 138551351017536) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705567) (lf 66527500754985) (lf 3522845)) (node (lf 8560118009301034107016) (lf 118211393151111) (lf 131407143362735) (lf 3424599))))) (node (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 15638077639) (lf 9372022478413690945710)) (node (node (lf 112710479126669) (lf 100065222246416) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 16174948497) (lf 2007221)) (node (node (lf 1269787) (lf 16107462768) (lf 1269787) (lf 1269787)) (lf 16711688377) (lf 69825498701903) (lf 14093884494345342271550)) (node (node (lf 319523) (lf 14362894422) (lf 319523) (lf 319523)) (lf 106115691405495) (lf 16175145191) (lf 3227941))) (node (node (node (lf 10000343173) (lf 3539303) (lf 10000343173) (lf 10000343173)) (lf 90673421238059478307602444) (lf 1925339) (lf 141303419347121)) (node (node (lf 82209907429036952849072136) (lf 105563585773596) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12550856883) (lf 5839052823) (lf 17114783959)) (node (node (lf 18143888236565) (lf 11275165736) (lf 18143888236565) (lf 18143888236565)) (lf 33539064504349) (lf 1144036915261587614) (lf 141304359002305)) (node (node (lf 6641602578041397330052) (lf 786516) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084410014100092207262) (lf 136905372803241) (lf 3309867))) (node (node (node (lf 4765048839) (lf 3482023) (lf 4765048839) (lf 4765048839)) (lf 4228243471) (lf 8707854109071898083468) (lf 1007667)) (node (node (lf 12013756563) (lf 10603888670) (lf 12013756563) (lf 12013756563)) (lf 9002857885867424759972) (lf 8255135771) (lf 2056315)) (node (node (lf 990895282651824268) (lf 131953475846196) (lf 990895282651824268) (lf 990895282651824268)) (lf 139101174472891) (lf 1099008067021586628) (lf 3260675)) (node (node (lf 127005875364007) (lf 15435874400) (lf 127005875364007) (lf 127005875364007)) (lf 141300197695665) (lf 16980517101) (lf 3522871))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 35737416622097) (lf 14966972559) (lf 1859795)) (node (node (lf 99516339626117) (lf 12885426211) (lf 99516339626117) (lf 99516339626117)) (lf 1107986675685277862) (lf 68725987057741) (lf 14020088513050138345532)) (node (node (lf 122058542669978) (lf 139650191573046) (lf 122058542669978) (lf 122058542669978)) (lf 35738356244535) (lf 127008828350631) (lf 3178773)) (node (node (lf 97318121824393) (lf 16644923512) (lf 97318121824393) (lf 97318121824393)) (lf 13758931077) (lf 69826438291535) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 1925295) (lf 127556637982856) (lf 62129856913457)) (node (node (lf 918828892453707908) (lf 9664462864) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030800529) (lf 6107603027) (lf 8121147447)) (node (node (lf 10404369013426366930962) (lf 16912769148) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341787) (lf 69825364418591) (lf 141304358887615)) (node (node (lf 1368227) (lf 15436636262) (lf 1368227) (lf 1368227)) (lf 106115691372703) (lf 136905372803303) (lf 3227943))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (lf 12684992677) (lf 5436448781) (lf 8892402629997261095088)) (node (node (lf 936845489248256140) (lf 10469769244) (lf 936845489248256140) (lf 936845489248256140)) (lf 1482805) (lf 122060220809414) (lf 16577650871)) (node (node (lf 51129505521677) (lf 138549740404776) (lf 51129505521677) (lf 51129505521677)) (lf 35738221977629) (lf 6510338081) (lf 141304224751857)) (node (node (lf 30239321546759) (lf 16107044948) (lf 30239321546759) (lf 30239321546759)) (lf 35738356260913) (lf 909419) (lf 3211569))) (node (node (node (lf 11208351879) (lf 3391859) (lf 11208351879) (lf 11208351879)) (lf 12819243183) (lf 6375989319) (lf 2023669)) (node (node (lf 29139004465171) (lf 10604077086) (lf 29139004465171) (lf 29139004465171)) (lf 9002857885867424645268) (lf 14967070931) (lf 8523833435)) (node (node (lf 34636696870935) (lf 105565330604086) (lf 34636696870935) (lf 34636696870935)) (lf 106115557138605) (lf 1099008066618687652) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 16643981408) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153027620096901296) (lf 139104396091565) (lf 3277117))) (node (node (node (lf 1122437) (lf 3359103) (lf 1122437) (lf 1122437)) (lf 62126769446957) (lf 62128917192783) (lf 2007157)) (node (node (lf 30238650327047) (lf 1597603) (lf 30238650327047) (lf 30238650327047)) (lf 12416639157) (lf 68725718556701) (lf 141304224653501)) (node (node (lf 35736342749213) (lf 117660629778496) (lf 35736342749213) (lf 35736342749213)) (lf 35738356211743) (lf 8781695141208057757862) (lf 3162395)) (node (node (lf 101716168319113) (lf 17047576702) (lf 101716168319113) (lf 101716168319113)) (lf 12027664488512300269574) (lf 140203907735783) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 1695949) (lf 13577312605488510992432)) (node (node (lf 87420906365063) (lf 136349106503696) (lf 87420906365063) (lf 87420906365063)) (lf 8855301943827497320592) (lf 14430134419) (lf 7986798679)) (node (node (lf 120407194837147) (lf 100066832859176) (lf 120407194837147) (lf 120407194837147)) (lf 12819325083) (lf 140202699612319) (lf 9445881521099734106334)) (node (node (lf 29140078370853) (lf 16107724912) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117023) (lf 136904835915945) (lf 3424553))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (lf 15906349229) (lf 14027432133) (lf 1007733)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (lf 11363716799950764785700) (lf 1108007568553951430) (lf 141303956283577)) (node (node (lf 85837127663780156267462668) (lf 12080144436) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723839311901) (lf 53332555735073) (lf 1157564759124345024)) (node (node (lf 56628540137479) (lf 14362083414) (lf 56628540137479) (lf 56628540137479)) (lf 1441187619047702576) (lf 1958123) (lf 3473717))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 100949364644900102929432590) (lf 2007219)) (node (node (lf 46732801122309) (lf 138549069316126) (lf 46732801122309) (lf 46732801122309)) (lf 11437512784544503578646) (lf 1810525) (lf 16980598971)) (node (node (lf 52231030431767) (lf 117659958689846) (lf 52231030431767) (lf 52231030431767)) (lf 139101174472861) (lf 61029942616103) (lf 3383707)) (node (node (lf 26940786663461) (lf 15772467302) (lf 26940786663461) (lf 26940786663461)) (lf 1614019) (lf 139104127393965) (lf 3440961))) (node (node (node (lf 1384585) (lf 3473791) (lf 1384585) (lf 1384585)) (lf 62126769446929) (lf 62128917192721) (lf 8389566549)) (node (node (lf 10256777031044682629126) (lf 14362632278) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 136901614297257) (lf 121510666272924) (lf 9445872513899808129212)) (node (node (lf 53330676293663) (lf 15772155968) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956063) (lf 1908841) (lf 3391773)) (node (node (lf 8560081976655523119240) (lf 138555109113976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14430036103) (lf 140203907735727) (lf 3391829)))) (node (node (node (node (lf 4630618117) (lf 3359079) (lf 4630618117) (lf 4630618117)) (lf 4094009381) (lf 1695939) (lf 141303419363565)) (node (node (lf 927837191354318991) (lf 10940022812) (lf 927837191354318991) (lf 927837191354318991)) (lf 3557187603) (lf 102762974726246480931749908) (lf 16712130791)) (node (node (lf 120407194820755) (lf 11274977320) (lf 120407194820755) (lf 120407194820755)) (lf 9224227824150620029082) (lf 140202699514015) (lf 9445881518900173848766)) (node (node (lf 12148088997) (lf 16913031292) (lf 12148088997) (lf 12148088997)) (lf 105015642808479) (lf 2040041) (lf 3162411))) (node (node (node (lf 1543626759) (lf 3375473) (lf 1543626759) (lf 1543626759)) (lf 7449485359) (lf 15906480325) (lf 974931)) (node (node (lf 82814444134824463330082835) (lf 92369580261406) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101716973740197) (lf 8120967253) (lf 1153058410315284664)) (node (node (lf 990878240020267148) (lf 12080382004) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570745373) (lf 13060772241828601151522) (lf 3187075)) (node (node (lf 127005338443943) (lf 131955757547606) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421873) (lf 68727060930637) (lf 3408183))) (node (node (node (lf 9731907719) (lf 3187075) (lf 9731907719) (lf 9731907719)) (lf 16040452239) (lf 14966972615) (lf 2023603)) (node (node (lf 99516339626131) (lf 12080021539) (lf 99516339626131) (lf 99516339626131)) (lf 105015777091751) (lf 68725718605853) (lf 2072701)) (node (node (lf 122608365592731) (lf 15772074038) (lf 122608365592731) (lf 122608365592731)) (lf 139100905906333) (lf 108203214782563847118569510) (lf 3244303)) (node (node (lf 10920940888539839889416) (lf 139653412798566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1613893) (lf 62129856897103) (lf 3547567))) (node (node (node (lf 24740957888517) (lf 86871082516496) (lf 24740957888517) (lf 24740957888517)) (lf 106114751783057) (lf 132505178595473) (lf 2040053)) (node (node (lf 1507476) (lf 15436374118) (lf 1507476) (lf 1507476)) (lf 12416622761) (lf 69825498701915) (lf 14093884496544902529118)) (node (node (lf 53330676293649) (lf 139650862661696) (lf 53330676293649) (lf 53330676293649)) (lf 34638307647519) (lf 66528037642281) (lf 3359007)) (node (lf 385069) (lf 127008023044231) (lf 140203773255855) (lf 3490135))))) (node (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (lf 1925293) (lf 15637995657) (lf 1974385)) (node (node (lf 112710479093893) (lf 105562780467216) (lf 112710479093893) (lf 112710479093893)) (lf 132504104607917) (lf 1080978823360118928) (lf 2023543)) (node (node (lf 17044376608787) (lf 16643981347) (lf 17044376608787) (lf 17044376608787)) (lf 16711622825) (lf 53332689936415) (lf 115457101795695841518534718)) (node (node (lf 417827) (lf 786499) (lf 417827) (lf 417827)) (lf 106115691405471) (lf 16712016103) (lf 3260709))) (node (node (node (lf 11074084997) (lf 3178857) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 1053962173398220994) (lf 132507057660081)) (node (node (lf 792713258540826760) (lf 13087506460) (lf 792713258540826760) (lf 792713258540826760)) (lf 12282388627) (lf 103367511432038389123694614) (lf 17114783927)) (node (node (lf 51129505521691) (lf 15771959336) (lf 51129505521691) (lf 51129505521691)) (lf 68723570860085) (lf 6510338141) (lf 141304358969585)) (node (node (lf 1368103) (lf 15435874388) (lf 1368103) (lf 1368103)) (lf 9371810785588751548590) (lf 16175145129) (lf 3326251))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (lf 7449468943) (lf 1695823) (lf 811059)) (node (node (lf 14161240211) (lf 117658348077086) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 104576584825608357357961242) (lf 8523849851)) (node (node (lf 1302559) (lf 136351522422836) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 1099008067021586596) (lf 3293443)) (node (node (lf 127005875298439) (lf 876640) (lf 127005875298439) (lf 127005875298439)) (lf 869299194305118384) (lf 16175177933) (lf 3359035))) (node (node (node (lf 9731907717) (lf 3441021) (lf 9731907717) (lf 9731907717)) (lf 62126769446959) (lf 16040714383) (lf 1859763)) (node (node (lf 810733704834072708) (lf 12886237248) (lf 810733704834072708) (lf 810733704834072708)) (lf 1107989974287311014) (lf 53332555702301) (lf 14020088509751603462204)) (node (node (lf 122058542669966) (lf 12885450816) (lf 122058542669966) (lf 122058542669966)) (lf 35738356244511) (lf 131407143297191) (lf 3293461)) (node (node (lf 101716168335497) (lf 16912449643) (lf 101716168335497) (lf 101716168335497)) (lf 1630279) (lf 69826438291503) (lf 3195211)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (lf 1532067) (lf 127557309087880) (lf 62129722695761)) (node (node (lf 43433863667727) (lf 126453501706256) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607889) (lf 5704933395) (lf 8523800679)) (node (node (lf 10404369013426501148690) (lf 17046683683) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 8254873627) (lf 105785658228184424664186910) (lf 141304358756543)) (node (node (lf 1466531) (lf 1925187) (lf 1466531) (lf 1466531)) (lf 140200686117047) (lf 16175145191) (lf 3309863))) (node (node (node (lf 13221601413) (lf 3178861) (lf 13221601413) (lf 13221601413)) (lf 11611185293) (lf 5167947789) (lf 9445818464107209818288)) (node (node (lf 936845489248256136) (lf 126454307012636) (lf 936845489248256136) (lf 936845489248256136)) (lf 29140480991253) (lf 135254830145746) (lf 2039929)) (node (node (lf 51131384569877) (lf 139649252048936) (lf 51131384569877) (lf 51131384569877)) (lf 68723839311925) (lf 53332689952801) (lf 141304224751809)) (node (node (lf 56628540153895) (lf 16643981396) (lf 56628540153895) (lf 56628540153895)) (lf 35738356162593) (lf 876643) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 11879702671) (lf 7449731143) (lf 2056437)) (node (node (lf 46732801122323) (lf 15771877406) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 14967070875) (lf 8523833403)) (node (node (lf 52228882915351) (lf 12214362166) (lf 52228882915351) (lf 52228882915351)) (lf 139101174472885) (lf 1099008067021340836) (lf 3449251)) (node (node (lf 8486322021408760414342) (lf 16912449632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 581699) (lf 132507057627309) (lf 3350935))) (node (node (node (lf 11342585993) (lf 3383707) (lf 11342585993) (lf 11342585993)) (lf 35737416572945) (lf 53331750412305) (lf 8389599349)) (node (node (lf 47830836371463) (lf 688163) (lf 47830836371463) (lf 47830836371463)) (lf 136901614297269) (lf 68725718491165) (lf 9445872513900345131228)) (node (node (lf 53328528793629) (lf 12885688384) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956087) (lf 9076843046387410583718) (lf 3277083)) (node (node (lf 128105521225897) (lf 136355548954736) (lf 128105521225897) (lf 128105521225897)) (lf 14430101703) (lf 132507192058063) (lf 3359055)))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (lf 4094042157) (lf 1679555) (lf 13577312605488510795824)) (node (node (lf 96217938927759) (lf 138548129792016) (lf 96217938927759) (lf 96217938927759)) (lf 1466419) (lf 14698569875) (lf 7986798647)) (node (node (lf 102814874558611) (lf 105564391079976) (lf 102814874558611) (lf 102814874558611)) (lf 16845889723) (lf 140202699579599) (lf 9445881521099734106302)) (node (node (lf 29139809902597) (lf 16643981379) (lf 29139809902597) (lf 29139809902597)) (lf 105015911309471) (lf 15638257833) (lf 3457321))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218125) (lf 14832771277) (lf 958563)) (node (node (lf 5570207763) (lf 136349911810076) (lf 5570207763) (lf 5570207763)) (lf 11363716799950764785684) (lf 6510272597) (lf 141303956185273)) (node (node (lf 85837127663781805736230924) (lf 13087703092) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33538661785629) (lf 6510223393) (lf 1157564758855909568)) (node (node (lf 88858040197222780681601030) (lf 126458199326806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1441187619047702560) (lf 1925347) (lf 3506485))) (node (node (node (lf 22541129293831) (lf 3449251) (lf 22541129293831) (lf 22541129293831)) (lf 16040452263) (lf 14027448519) (lf 2056439)) (node (node (lf 10182981046450943836164) (lf 139648580960286) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11437512780695877238806) (lf 53332555817045) (lf 17114816731)) (node (node (lf 86441664369572614550798358) (lf 12214599734) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103915996946589) (lf 108203214782563847118798918) (lf 3178761)) (node (node (lf 57727112241189) (lf 131956831289446) (lf 57727112241189) (lf 57727112241189)) (lf 1630403) (lf 9298240007368015970476) (lf 3473729))) (node (node (node (lf 15944059559941) (lf 3506559) (lf 15944059559941) (lf 15944059559941)) (lf 91882494582086001678942224) (lf 12396716465226540220432) (lf 8389566517)) (node (node (lf 12416360585) (lf 786467) (lf 12416360585) (lf 12416360585)) (lf 16711622839) (lf 138553297944732) (lf 9335178535360133824700)) (node (node (lf 35736342732817) (lf 131954281152576) (lf 35736342732817) (lf 35736342732817)) (lf 34638576148511) (lf 66528037642343) (lf 3440925)) (node (node (lf 8560118005452542083208) (lf 139654620758136) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15503777927) (lf 140203773452495) (lf 3490133)))) (node (node (node (node (lf 2483200005) (lf 3408231) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 1794255) (lf 141303419363537)) (node (node (lf 927837191354310790) (lf 92369446043676) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 1761367) (lf 16712130775)) (node (node (lf 981886983818403986) (lf 117659019165736) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 1144036915530088654) (lf 9408965512754617893054)) (node (node (lf 11342749829) (lf 17046683715) (lf 11342749829) (lf 11342749829)) (lf 140200551833775) (lf 16712016041) (lf 3195179))) (node (node (node (lf 4764852231) (lf 3408241) (lf 4764852231) (lf 4764852231)) (lf 4228243495) (lf 13758931085) (lf 974899)) (node (node (lf 10403094675) (lf 98966650126366) (lf 10403094675) (lf 10403094675)) (lf 103916265447589) (lf 189124053745748) (lf 1121531563521933496)) (node (node (lf 990895282651873428) (lf 126455917625396) (lf 990895282651873428) (lf 990895282651873428)) (lf 95509714830349899919622172) (lf 1892579) (lf 3195139)) (node (node (lf 100616656707719) (lf 136353804124246) (lf 100616656707719) (lf 100616656707719)) (lf 106115691389105) (lf 68727060930605) (lf 3424567))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (lf 1450033) (lf 16040714439) (lf 2056419)) (node (node (lf 10537312389) (lf 12080930868) (lf 10537312389) (lf 10537312389)) (lf 855785096552530086) (lf 53332555767885) (lf 14020088513050675347548)) (node (node (lf 122608365592719) (lf 131953610063926) (lf 122608365592719) (lf 122608365592719)) (lf 7084401006900703232156) (lf 108203214782563297027211302) (lf 3457297)) (node (node (lf 10920940892388331929608) (lf 16107044971) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1679557) (lf 62129856897071) (lf 3211591))) (node (node (node (lf 9887797121270329483268) (lf 9663963152) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607919) (lf 16174948557) (lf 16712114357)) (node (node (lf 12349243528) (lf 1925155) (lf 12349243528) (lf 12349243528)) (lf 16711622837) (lf 53332690034719) (lf 14093884496544902529086)) (node (node (lf 10625756950164884652048) (lf 688195) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 69823216672815) (lf 1621361844068098150) (lf 3211553)) (node (lf 10994736881380318609442) (lf 8486466157489704943750) (lf 9372026984762366017742) (lf 3178841))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27ee0b6836d076d 0x268c4fec4bb1349 0x12f425c89b493ff 0x197417349ff93fe) (w 0x195416642df85be 0xa8417142c38586 0xb9e3638700859b 0x842500c6930702)) (q (w 0x1c021c4c3890726 0x5231ec63d0c86 0x22a501c06500da 0x193c37a4a05887e) (w 0x145c25546f58df2 0x21bc3fc46f98d4a 0x281e43787ba8ff3 0x218a504c5091401))) (q (q (w 0x20464088a0b90ca 0x283621f843b0285 0x15262a486510a9d 0xdfc2a7c1a905a5) (w 0x1e043d0819903fe 0x1cec3a0873d0e86 0x26a507c6930002 0x176c37f4a1184ba)) (q (w 0x196c33087149427 0x1c0432282d4942b 0x1d4443987c3142f 0x1d3e3fd87fd0e9e) (w 0x3c43fdc29905a9 0x286636886ee8ffb 0x21b250dc6a5095d 0x287e4308a1d90de)))) (q (q (q (w 0x12ca510c6e30e02 0xfbc256c4ad0cb6 0x2896505883e9447 0x47a513c6130dbe) (w 0x245a08fc2a7054a 0x2862514c979060e 0x26c250cc67b0e42 0x25ba515c9ad0b8a)) (q (w 0x28be4e78a2d8e5e 0x1bba518c2ff0d86 0xe441084a338cae 0x21943ba4a35870e) (w 0x21b443788508eeb 0x1b4439286f2946f 0x1ecc42b87769473 0x1dde19b82b3026e))) (q (q (w 0x28a251dc8650fa5 0x1c844bd4a3d860a 0x1cbc4be4a3f8e52 0x1b02520ca3f13f2) (w 0x1f9a360c6c30c9a 0xc0449546c390be 0x1bca514ca29147a 0x21bc4074a3d8da2)) (q (w 0x212c3254a4390da 0x19ec35c484b8eaa 0x291e39086c0948b 0x292617e82ff1255) (w 0x1eca525c7210d71 0x18dc35847b390ae 0x293e1fa8052949b 0x27d44fb872512f1))))) (q (q (q (q (w 0x281c3d74a419482 0x1b02529c2d314a3 0xe841714a558b52 0x21943fa4a578d4e) (w 0x29662e285448feb 0x15ba52dc7550f5d 0x205c40a4a5d87e6 0x297e51d87b0902b)) (q (w 0x21dc530c8150a71 0x1314187810e94c7 0xc3e35682e2821f 0x251a262c3f30961) (w 0x29265248913060e 0x12ca532c6d10de1 0x12ce352851b07ea 0x1c02533c3f50959))) (q (q (w 0x21bc3e84a6986de 0x29b650387d094d7 0x1b02537c3b905a6 0xc1c44f4a718b46) (w 0x1da407a4a73916e 0x91412082d28ed3 0x9163dd82d28483 0xaca53ac2990571)) (q (w 0x270a159c2bb0c72 0x20f215dc69b0d3e 0x29e640e8a7790de 0x29ee33f867b1291) (w 0x1bd253ec51b0959 0x1d443bc4a7f8b8a 0x1de633d89ae8ea3 0x104c3d2880d0fd5)))) (q (q (q (w 0x1a7c35e4a8183fe 0x1a0c33d89469507 0x16a62d486be950b 0x1e9a543c3f50029) (w 0x29d23d3c1ff0e96 0x194c2584a5394a6 0x1a7c1fa86bf1513 0x1ec443288529517)) (q (w 0xa643468a52951b 0x2a3e35382e294a7 0x286a548c3630771 0x290c5004a938a36) (w 0x38449c4a018a72 0x10d42074a439152 0x21943d84a95881a 0x24244cc8014952f))) (q (q (w 0x13cc2e586f49333 0xe661cc82109533 0xeea535ca6b10d9 0x205c3fb4a9b94be) (w 0x2a1e1eb8a868fef 0x215254ec6690961 0x2a863ea8a9f90ae 0x2a961dc8aa38d62)) (q (w 0x24ba553c86f1039 0x1b343804aa9860e 0x196c33482e49557 0x2abe36984d2955b) (w 0xb92558c0bf02c1 0x1e940ff4ab38d4e 0x2ad634d86bc8f4b 0x2ade49083071399)))))) (q (q (q (q (q (w 0x134a53bca7710d9 0xb9255cc4970232 0x6340c788e30d5a 0x169c14581f89577) (w 0x2afe53683b6957b 0xcc560c0310a95 0x1ece3d988669587 0x1b8a433c85710cd)) (q (w 0x13a43714ac58f66 0x2704397896c958f 0xada564c33b065a 0xcb44fd8acb94be) (w 0x3640b088ab118e 0x32c5618015017e 0x255414c830512da 0x94c12a82ff1276))) (q (q (w 0x63418382f70392 0x2b3620180fa9587 0x270a567c07101f5 0x2b461b789bd0e4e) (w 0x2b42566cacd0a95 0x2b461dd83b704e2 0xdbc349827114dd 0x1c8439689c3137a)) (q (w 0x140d28acc94df 0x8044d186791586 0x63418382f70392 0x1a7435f82ff1276) (w 0x1442b1856507e6 0x16ec2a3400587ae 0x218c15a86e70326 0x2b443e9874d0f62)))) (q (q (q (w 0x29bc4e084e1065e 0x29a537c6790532 0x5ec44588ab0102 0x280c00a8a6f02fa) (w 0x95412589a3000a 0x25540e4896d1276 0xbdc18282ff123e 0xf5c35f86b9060e)) (q (w 0x1440d3818d0d3a 0x161f985650ac6 0x12501c0710201 0x287c53440058cfa) (w 0x2182537c6c70d26 0x14cc3714ac3940e 0x1f4443083b7159b 0x1a4c16987bb10de))) (q (q (w 0xb4a568c6c706de 0xdbc34986e31586 0x10e42a24ac38d8e 0x2b5617f893895a7) (w 0x2b5e17b82ff1261 0xb4a56cc2f712a5 0x19f435f4adb86de 0x25ac39489b295bb)) (q (w 0xdbc55f82d295bf 0x28ec4314ae18d26 0x2b42571c3b71477 0xa644b589b3065e) (w 0x26c4129871715cb 0x193c336867b0392 0x2b5418282f7060e 0x63436086b915b2))))) (q (q (q (q (w 0x21943c9466d834e 0x37c0814ae78f62 0x1e5442b87d495d3 0x22a409c80a695d7) (w 0x23140b080fb1112 0xdb402a817d02f6 0x1f4c16981d90776 0x1d543a687bb0f26)) (q (w 0xa6415a87af0f62 0x152c21e85d695db 0x9c457681930a8e 0x94c1258727135a) (w 0x2b94197820104aa 0x19dc4b5891d0392 0xc1417b83070d32 0x19f435f8ad915aa))) (q (q (w 0x15940d3818d1362 0x1425b866d1356 0x1a7402885630ace 0x58409c80fa95cb) (w 0x22a44628071014e 0x5f40bd81751112 0x1eec3aa87d10772 0x9c412a82530496)) (q (w 0xa6448e81c905a6 0xbdc183869306de 0x26cc4d68ad915aa 0x1c8439686bf12d6) (w 0x19b4572867b0e5e 0x1440d3818d0d3a 0x1425b85670ac6 0x1174267851e800b)))) (q (q (q (w 0x2b4222ec16702c2 0x19aa28fc32f0cee 0x2b1415a466d8db6 0x2b6633b833b09d2) (w 0x17ac20986c3106d 0x2b960c981da8d87 0xee2576c1930a8d 0x1c52577c17506ea)) (q (w 0x215c3df4af18da2 0x1c0416987bf90e6 0x1e84427874095e7 0x8c42eb4af58002) (w 0x84257bc5450a96 0x215c3ca4af986b2 0x21060ed88410f2b 0x1b8a57cc34915f1))) (q (q (w 0xad257dc74d10c6 0x1d541224afd8532 0x45427884d2848b 0x2b6e3498ada8eab) (w 0x19aa57fc5d10a89 0xb4a580c2a90daa 0x2c163498b038532 0xd2e1a5835d0421)) (q (w 0x59c0b18315074d 0xe9e3a58748862b 0x8423a4c2a30191 0xb241638397045a) (w 0x19aa3a5c2a1059a 0x1b1c36f4b07854a 0x2c161b78b049613 0x2bca585c6c70dc5))))))) (q (q (q (q (q (q (w 0x1b1c34985090702 0x2c3e43086e2961b 0x1b8a588c67d0d71 0x297c1db4b1395c6) (w 0x1ff258bc2b7162b 0x1b6410847fd8d32 0x2c6651d86e08db3 0x2c6e19786770776)) (q (w 0x1b8258ec5bf0dc1 0x1d040004b1f8c16 0x19f42a247418e86 0x2c860c985488e87) (w 0x124c3364b238b76 0x2c9601a81a48cdb 0x1f9439e882f0b81 0xa841624b278826))) (q (q (w 0x2cae15089429653 0x1f123cdc7530f35 0x2cb616987c58ea6 0x502597c1bd0421) (w 0x1d4c3dc4b318226 0x1ee657a81fe8ea7 0xb4a3d0c7a103fd 0x1fa42094af58c8e)) (q (w 0xd061a082108fd3 0xd1e1ab83470421 0x210a599ca3b0dcd 0x204e4098843908a) (w 0x2cd6390872713e1 0x2cd44fc872d13e5 0x2ce624a8b00966f 0xaaa59dc22d058d)))) (q (q (q (w 0xbbc16640c5818a 0x2cf62e985468557 0x259fc6450e01 0x1e5a39dc73d0e76) (w 0x16e436c473d908a 0x1e5e36887168db3 0xb4616c863f05a1 0xb5a16cc4e31145)) (q (w 0x18e45894b418532 0x2d0e3638ae106de 0x1c7a58dc2711635 0x1ad41714b458742) (w 0x2afc5814b478caa 0x2d2e27d84ae9693 0x2d3615b86450dc5 0x1d363a687b110c6))) (q (q (w 0x3223b6c85d0ed9 0x1edc5a647b18222 0x1e42431c67710d2 0x1eee3dd8b4f90de) (w 0xad25a8c36d1605 0xc643354b15962a 0xce4370431b8636 0x95404d4b538b7e)) (q (w 0x2d5e13783ba96ab 0x1afa5acc33b1149 0x2b725adc2ff0cfe 0xd341a04b5d860a) (w 0xd360d182c88683 0x2d7e1dc8a6d05a1 0x2d8634e85631621 0xbbe33f82ef0d75))))) (q (q (q (q (w 0x175c57b8b250a8d 0x2d8e00289d0964b 0x1a745b2c2f715b9 0x1b42084b678ac6) (w 0x152c3a181a50872 0x19f4592867d07be 0x2d6c0e989c9031a 0x6345b381c90402)) (q (w 0x15942b180510d3a 0x1439381d30e42 0x1afa2b2cb6116c6 0x158c34e86af156e) (w 0x158e33e8565000a 0x18aa2b2c2f705c5 0x27a318c6310872 0x1674360425584aa))) (q (q (w 0x2d862ce86be964b 0x1c1e2ab86410e0d 0x2a025b1c5db0df9 0x18625b3c1090216) (w 0x21ca5b4c6fd14ee 0x14fc2b74b6b90ae 0x12c25b6c69d0b0e 0x2dc63568b6f892a)) (q (w 0xd0e1a183510421 0xb921a8c59d081d 0x117c3014b7380a2 0x17942f38a8096eb) (w 0x2de629f856a96ef 0x7325bdc5930d7d 0x1240804b7d84a6 0xb8c5b98b7c96ff)))) (q (q (q (w 0xd325bec4b105ca 0x1a8456e434d81c6 0x2e0e32085569703 0x25125c2c4ed0dc5) (w 0x296c4364b878b46 0x296e00e807e90db 0x2da25b5cb6b1041 0x21144114b698d8e)) (q (w 0x2df655d8b7c9047 0x26b240ecb4f1039 0x1b45744b4f8b46 0x40401280fc95d3) (w 0x1a742c38adc804b 0xe2c14382109713 0xf261e483cd070a 0x1b8c1e6c86710a9))) (q (q (w 0x219e1f3855a90ab 0x26c25c5c1130639 0x1bc25c6c66f0ce2 0x12c2b74b8f8b8a) (w 0x1b7c512861a9723 0xe9e1d380008dbf 0x4cc09b807916cd 0x1b1c36f407982d6)) (q (w 0x28960d182c28dbf 0xe621d4c3130751 0x95c1704399873e 0x1a9c368839f0e2e) (w 0xb3412982e485c3 0x1aac1664b938542 0xb345c983a8972b 0x2e5e1fb840e8753)))))) (q (q (q (q (q (w 0xb7a59dcb3b0591 0x18525ccc1a706c6 0x9bc4494b9b8bb6 0x1f743ed4b9d84e2) (w 0x2e7e1cc82cc8fb7 0xb1c5c9874b0751 0x1a9c5cf43a98542 0x11a604c84688e97)) (q (w 0xb8615082e115f1 0x26b25cfc6d90e2d 0x29a5d0c88904e6 0x1aea5d1c049009a) (w 0x215c41046bb8b32 0x215e1678aba9043 0x2aee2e383df0a89 0x2e961a983450421))) (q (q (w 0x25da5d3c53f0ad1 0x1bfa5d4c88704e6 0x17d436c4bab8d8e 0x295a5d6c71d0e32) (w 0x197c2a64baf8542 0x1c625d9c6ef1763 0x2ed636c82110736 0x1c6e38d86570e39)) (q (w 0x281238ec4671421 0x13412a4a05805e 0x28460268b5484ab 0x72a0e7c18d039d) (w 0x16d430241cb831a 0x17fe2da85fe8c0b 0x18021ffc3d707fd 0xf6424c46018b6a)))) (q (q (q (w 0x7260c681c88933 0x7320e8c18d03a1 0x16d430141cd831a 0x175e2d985d68c07) (w 0xaaa0d2c18b0349 0xc6406242ab8d42 0xbbe35082ee818b 0x2dd218cc2ed175d)) (q (w 0x16ac2e14b558b6a 0x17062d585c08b87 0x6e20dbc185036d 0xf3c1f641b9830a) (w 0x17ae2d685ea87db 0x66229ec5af0a79 0x19cc53a41998306 0x29d63408b3c8b5f))) (q (q (w 0x2d1a2b2c6a10ac9 0x1a745bd4b3d8d42 0x2dd63478a12968f 0x29a25bdc6890e01) (w 0x19cc5294a698d26 0x2ebe3408bb294a7 0x28c23a7c6930e9d 0x1a4c5794a318cfe)) (q (w 0x1c1e347870695e7 0x2df25bbc5ad16ed 0x60c5074b7d859e 0x1d1e3a38000941f) (w 0x239fc73f0001 0x1d8c05e40018e8a 0x1d163ce81fe817b 0x7fa3b1c79f03fd))))) (q (q (q (q (w 0x1ea411241ff8f46 0x9263d58248844b 0xc423cec7c70621 0x1f2c188479f8f92) (w 0x1e8e3f284128623 0x104a3d4c7e70825 0x1fb420947ab8fd6 0x11563f784548827)) (q (w 0x131a3e3c807098d 0x206c29e44c79012 0x192e426864a8a7b 0x1e723bec86f0ef9) (w 0x21bc22a479d90de 0x1e7e432879e88ab 0x192a3e3c8650f8d 0x21143af464b90ca))) (q (q (w 0x89642282248ebf 0x2f2124c8450491 0x1f743bd40bd902e 0x1d863ee87608ef7) (w 0x20d2188c7dd0621 0x21743a247c990ba 0x1e8e42e87a28e8b 0x1cfa3c1c85f0f05)) (q (w 0x217c3b1473f90be 0x1ea642f87a88ec7 0x1e323c2c84f0f09 0x213c3f0478d909e) (w 0x1f7642788028f97 0x20a23c3c83b0f0d 0x20ec00047e19076 0x7fe41d81fe8003)))) (q (q (q (w 0x1d9a3adc80d0eb5 0x20343b84767901a 0x1d1e40687468ee3 0x1dca3d5c80d0f55) (w 0x264400a47738f9e 0x107620e80148f9f 0x521ecc3d90029 0x23a400a43d587aa)) (q (w 0xf5e1eb80148fcb 0x521edc3db0029 0x108c00a4417882e 0x1f9e48d80148847) (w 0x523f5c9810029 0x267400a47ed92d2 0x200e4d080148fdf 0x52403c9950029))) (q (q (w 0x254400a4809930a 0x205e4c68014901b 0x5240dc9890029 0x229c00a4829926e) (w 0x4e0098426802b 0x109a41ac8ed084d 0x3c21340098012 0x109e4808834801f)) (q (w 0x3123e7c9010f9d 0x6043f240c5831e 0xf6e0c883da8303 0x1f9a29ec1890a79) (w 0x23c43f547e591b6 0x1fae47387ec8fcf 0x200a3f6c90d0fdd 0x241440347ef9222)))))))) (q (q (q (q (q (q (q (w 0x201e47a88089007 0x205a404c8e31019 0x23e440d480d91fa 0x206e46f8828902f) (w 0x2df200ac89d0029 0x2a8c1dd48298d5a 0x20ee1ba8aa4906b 0x2116196832f1171)) (q (w 0x213614e829b0f71 0x213e15982b7032e 0x2400780131331 0x1d343e9485d93ca) (w 0x19e419684ed0776 0x3c416a485f81a6 0x1aac2b7486586da 0x1ac454682b690df))) (q (q (w 0xe64547489d8532 0x239e55083b6914f 0x1ac2474c32d1069 0x23b61ba88e791ce) (w 0x2bc438c825b0749 0x176c49f491b8da2 0x9d45524937928a 0x25a655189fa92a3)) (q (w 0x260619783351141 0xad24c2c32d13f5 0xe2c1e549899536 0x26362ec86fe8797) (w 0x26461268259014d 0x26560d581b10f71 0x8424cec6d10e31 0x2aaa142c28504fa)))) (q (q (q (w 0x11c420949a189fa 0x19842584a8d88da 0x2a8e13883ba9537 0x2a960c2818303b5) (w 0x1b4c28984930ea9 0x2aae24a80c88eab 0x3740888b7d8546 0x1eac41885c281bb)) (q (w 0x2ece14f82d49063 0x2ca25dbc6a51339 0x144442e4b2985d6 0x146c1ca8bb69773) (w 0x10fc0464bbb8e4a 0x2ef60d7855a811b 0x1be2220c4410de5 0x144c42e4bbf87de))) (q (q (w 0x19141694bc18a32 0x2f160d682d69787 0x2f1e04a8083014d 0x1c025e4c2eb05c5) (w 0x1b844f3437b86f6 0x1b8a5e5c5ab0b62 0xca61948bcd8d96 0x1bfa5e7c6a50e3d)) (q (w 0x7725e8c23b047a 0x2f0c5e84bd38326 0x1fc25e1c23b0472 0x2bc223bc4770f46) (w 0x1c8c5db47f18e46 0x2f5e323855a97ab 0x2f325ecc23b05a5 0x10c2ad4bdb8646))))) (q (q (q (q (w 0x146c46a4bdd8082 0xd8c1694bdf93f2 0x16c42d686fc97c3 0xda43678b7a97c7) (w 0x2f9e1f9856897cb 0x2f225f4c5ed0b1e 0xd41ea4bc98542 0x2fb600f81dc97d7)) (q (w 0x2faa5f7c6831361 0x13ec2564beb8316 0xee25f9c3e717e3 0x1b3c37f4bf586e2) (w 0x2fe600983d697ef 0x2fee13082690f49 0x4c004800f100d 0x1a3c2f54bfd9376))) (q (q (w 0x77a5ffc7010e06 0x12c2600c3b915d6 0xeda601c6ad07ea 0x1b3c5ff4c058fb6) (w 0x1ea4540883706d2 0x1c1431d870297ff 0xee4382ca6b0e07 0x13cc278885c980f)) (q (w 0x302e5b587029813 0x29a2606cbc10959 0x281c50e82d50c8a 0x1cac1c48bac981f) (w 0x9fc1c48b9e9823 0x1c025cfc72b050e 0x17b43184c13943a 0x1cac2f68b9f0b1e)))) (q (q (q (w 0x30561f384ac973f 0x305e2c783f3081d 0x306623c847f10b9 0xdbc571cae31615) (w 0x307636a86f09837 0x209260fc00f17d5 0xcd45894c218f8a 0x2c641db4b1389d2)) (q (w 0x141427e87aa9633 0x141427e87e89847 0x309e34986fe984b 0x30a64d9851b1189) (w 0x1c0a615c8790e05 0x1c845324c2d8bb2 0xa1c13f8210985f 0x30ce27089629863))) (q (q (w 0x2fe61f783f517f1 0x200a61ac6971779 0x30de4f08013001e 0x30e63e88a0705a9) (w 0x14e2607c693181d 0x1042409c61b1026 0x30f62408c3b87c2 0xccc2df8b330775)) (q (w 0x30fe1f984ac9667 0x303a620c47b081d 0x1a42074c0f86de 0x95c0e44c43890a) (w 0x30f2622c56f0ad2 0x12142074c3d80d2 0x2a542434c4780c2 0xa42044c49881e)))))) (q (q (q (q (q (w 0x6bc5af4c4b881e 0x313e12d8600989b 0x30ba5dbcbb715e2 0x120420544418882) (w 0x1a603483e1185f 0x14e2628c49507b1 0x1b1c37e4c5388d6 0x315e2fa871698ab)) (q (w 0x31662848375180d 0x316e34d87270d71 0x2fd262ec45b0c05 0x1141f64bf584ca) (w 0xdac0d982d298bf 0x6d416b4c618d2e 0x319628884aa98c7 0x15aa5f4c6a517d1))) (q (q (w 0x1bec2b1c5690ac6 0xcbc3704c678d36 0x13e420c84f698d3 0x168c39986c089ef) (w 0x31ae239853889f3 0x289e2ed86c7144d 0x5940b182590135 0x31b603881028137)) (q (w 0x31be03680e30205 0x2dea638c6a70f2d 0x12643354c7389f6 0x2e9461883ca98eb) (w 0x2e421a2c3c9068a 0x171c31943c98092 0x2ad63948ab48797 0x21c2408c8110a71)))) (q (q (q (w 0xb9c57dc6c715f6 0x1e5a5c8c4e90676 0x1cc41a24c778e4a 0x37c0338102868b) (w 0x31e62cc86be8207 0x2ad263dcaad0961 0x11d430d4c7d8cfa 0x320603283d898ff)) (q (w 0x402641c59d15b9 0x176c3814c8580ba 0x32261ba8509190f 0x152a645c59d16b5) (w 0x1c02646c64d0cb2 0x37c3f24c8f8d9e 0x142b54c9181b2 0x14fc2a340058ad2))) (q (q (w 0x325639386ba9927 0x325e2c3853f0e85 0x1aea64cc1c716d9 0x14fc00246bb8e5a) (w 0x2d8a64dc69d0b0e 0x28cc35d4b638d1e 0x13d235dc67d0b8a 0x29dc3094c9d882a)) (q (w 0x327e34d899c94ef 0x1b1c276833b1441 0x15d42a54a218cf2 0x328e2ce86b89943) (w 0x12dc4bf4ca58cf6 0xed458f86fe994f 0x212c3e9887110c2 0xf4414c832f0c96))))) (q (q (q (q (w 0x2c7e1b786c707a6 0x32a638d825d02cd 0x512655c4bd12fd 0x25fa656c08101be) (w 0x32c64c18caf8972 0x15a2655ccab130d 0x1a8c2fb8cb387e2 0xcbc4258b0e996b)) (q (w 0x2c3e1e983d10532 0xc2265bc6a917cd 0x32e607d80fd00ea 0x32ee2e286810ddd) (w 0x3ea65ec07501f5 0x34c15b4cbf80da 0x330e35484b09983 0x1312662c2310349))) (q (q (w 0xf3c5de44c58d52 0xfcc2064bbd87a6 0x1b441a986f0998f 0x16a2664c5d30d02) (w 0x37c65f45a9860e 0x37c03380fa997f 0x1c8434d8ca49997 0x51401180fa994b)) (q (w 0xfcc2b8402381be 0x333e1f784b0999b 0x316a653cca7130d 0xc145414cd18b46) (w 0x3356397867b19a7 0x327a66bc30501f9 0x1a7435c4c9f8e42 0x127266dc59319b3)))) (q (q (q (w 0x30e41db4cdd89aa 0x288e28c8a2299bf 0x3ea670c67d19a5 0x9bc1dc4ce38196) (w 0xcbc55f8b5099cb 0x19f464a4abf86da 0x339e3638a68992b 0x155a674c67d1945)) (q (w 0xf3c2ed8b7516d6 0x1d40804ceb87a6 0x1a742c686b899db 0x33c62c386b899df) (w 0x33ce35c869f1305 0x12b267ac2fb0d81 0x5d41dc4cf787f6 0xc1c35f4cf986da))) (q (q (w 0x15e46754cfb8d3e 0x1164249800e99d7 0x103c54a84b1095a 0x151a67ec0490d3e) (w 0x19f46784cff8b8a 0x134424c4cf18d3a 0x2c7e33b8b1e89a3 0x151a680c2ff1711)) (q (w 0xbfc3604d03857e 0x1c5462787189a0b 0x20943e28ada989f 0x33ac2af86451a0f) (w 0x6bc1e983cf0bb6 0x140c67343cf86de 0xa6433b82b68abf 0x342619682b699d7))))))) (q (q (q (q (q (q (w 0x1c6a685c3f51529 0xfdc2064d0d8be6 0x32be65789969a1f 0xada688c2990c95) (w 0x36c5be4d138532 0x30762e28c1c96fb 0x18ba68ac8510d61 0x8dc2eb4d17849a)) (q (w 0x346629f854a846f 0x2e3a68dc05501f5 0xdbc1da4b8f8d02 0x347e036840a9a3b) (w 0x2c7a666c6a91999 0xccc58e4b1f8d26 0x2ef634b8bbc963b 0x348614c836f05a9))) (q (q (w 0x3412691c3cf12cd 0x8d42eb4d258b32 0x34a62ca86be9a4f 0x262a695c30714a9) (w 0x1a74182899f1a46 0x167435c86c10d36 0x34ac48c894f0d32 0x34ae13886189a47)) (q (w 0x348c6794d2d8bb2 0x185a679c67d0b3a 0xcbc15a4d239086 0x2db467e8c449a5f) (w 0x30ae3e28c2a99fb 0x33f2698c4950989 0x33f62c983f30d3e 0x1546714d338a7e)))) (q (q (q (w 0x1e6c3a981df056e 0x6bc2bc8bbd104a 0x24641388d331316 0x329c4c1898f060e) (w 0x253c19786790532 0x1a7c2ce8add12fe 0x262a5decca71306 0x246434983cf1a66)) (q (w 0x19ec39085a9133e 0x253c4c78bbd1336 0x329c4c1869f19e6 0x259c1828c82879f) (w 0x329c4c1869f079e 0xf3c6458934879f 0xf3e65389830d3e 0xf3c4c985a316b5))) (q (q (w 0x1384587498f8d3e 0x259c4cd86930d8e 0x316c399872d133e 0x264c4c3894f0d72) (w 0x1a7c33e8679079e 0x264c2d1898f126a 0x260a1e7c97f079e 0x2e3a1e7c3cf194e)) (q (w 0x1a7c588494f8da2 0x25fe04280b092cf 0xd6c5c7498f8906 0x14fc2a2499f8da2) (w 0x2c460bd83b6961f 0x265a5dec06501f5 0xf3e1e78c8b9956 0xf3c3568b651915))))) (q (q (q (q (w 0x32ae24984ae994f 0x19942a58cc50a89 0xbdc6574cc58ca6 0x32be6538983079e) (w 0x32c2679c0650201 0x2e044cb4ca7994e 0x16741e78caf194e 0x1ab41744b819916)) (q (w 0x171439186ee9917 0x1af2653c6810da2 0xb7a657c67b0e42 0xcc07f4cb1871e) (w 0x12c63d40298052 0x148a69ac6ad0092 0x16745b24d378832 0x1a845b24d398d42))) (q (q (w 0x34f611781a49a77 0x2d1269fc1190191 0xe841744b458d4e 0x350e3348d418d4e) (w 0x1f9a6a2c32f076d 0x26ac00780090026 0x36c07187e69a8f 0x12bc1fe8c509a93)) (q (w 0x1ee2628c6a9095a 0x318416b83650166 0x16645b247b985a6 0x9443014b658d5a) (w 0x1a7433d86be9a97 0x353e35185689a9b 0x354621884c30825 0x15c2583c6ab160d)))) (q (q (q (w 0x2a026a9c5ed0d46 0x6926aac37906fe 0x1d0c1168035806a 0x29fc377865f0a8e) (w 0x6da6abc72d0b8a 0x35662ab855b0486 0x21f2234c47b08d1 0xe9a6adc17d02ea)) (q (w 0x31c26aec0cf01aa 0xc4c1084c718732 0x1bcc37782351abf 0x27840048c369ac3) (w 0x7c1d38d50986f 0xad437182b70dc2 0x359617882de9ac7 0x213415b4d679422))) (q (q (w 0x1a942498c64909b 0x1b1c19d8ac698cb 0x35a619c86e2958f 0x1e140798bc50331) (w 0x35ae3d287a10e8e 0x18026b6c21f0dcd 0xad26b7c25d08ce 0x282c54b83391ada)) (q (w 0x60c0c38d2e9adb 0x35c617b80fc9a5f 0x1224325867511dd 0x140c479869f095e) (w 0xdbc3de8af309f6 0x35c4470869315b6 0x23940c48187030a 0x346c0ec464b8d8e)))))) (q (q (q (q (q (w 0x9c456d87c10e7a 0xc1c17b88d911c2 0x23860c18187030a 0x9c443f806f11b1) (w 0x238407e487f84ea 0x242c39689030196 0x32c66b88e50c96 0x238606580fc8c97)) (q (w 0x19dc0ec8ae71a5d 0xbfc18388dd11b2 0x21fc4708183030a 0x32c66b88e500aa) (w 0x1c8448587271206 0x32c07d864b121e 0x19dc697464b91ee 0x207640e855890ff))) (q (q (w 0x239a470c5db0ab1 0x1ac2697c33502da 0xeda6b9c73d10b2 0x7145bc4d7582da) (w 0x23bc25e88f696f3 0x35e669a81009aef 0x1bda6bdca071a29 0x14fc5f34d7d863e)) (q (w 0x302e605855897cf 0x12d26bfc7bf0dfd 0x360e38f8d818cc2 0x2d826c2c661095d) (w 0x2d8617f869f0cfe 0x23dc5b084b711e5 0x140c37e4b6191de 0x35dc4834d878d8e)))) (q (q (q (w 0x1ac25b0cb61120f 0x10e42084d778afa 0x23da6c5c5451b13 0x319a6c6c8ef096e) (w 0xc1463e4d8f8bda 0x36463918b8e98fb 0x60c0c3864b0571 0x61e5b088dd0cf2)) (q (w 0x2de2325c5f51749 0xa945c54b798d56 0x1a9c1c78c769717 0x363e2c68d8e9b27) (w 0x23cc34f85990d71 0x1b8a6cac67d1b1a 0x13846cbc6c710d6 0x23dc4878753065e))) (q (q (w 0x1cb439381871216 0x2d8446e86791b2a 0x259c47948f791de 0x23dc47287331b1a) (w 0x1a3c47048f78b32 0x1ebc553858711f6 0x23dc4818189030a 0xf8c0c041898aea)) (q (w 0x34cc64c8b71081a 0x15e402a88fb07e6 0x9c455281d90aea 0x60c47f818503a6) (w 0x23dc4818d8d11e6 0x23ca0c0c7b50e7a 0x236433e8d8d19f6 0x60446c859f0302))))) (q (q (q (q (w 0x23cc34f8b5c8303 0x60e0c088e51b1a 0x23946c68cd311e5 0x243a0c2c67d0302) (w 0x60c0c287290312 0x23ba0c0c18111ca 0x242a0c1c181030e 0x3384479418590fe)) (q (w 0x6120c3c1831b1a 0x23940c186b90cf6 0x1a7c0c0859d030e 0x36344798b6111ba) (w 0xf8c036840c8303 0x18cc22d86048307 0x35ec58141858c56 0x6262e686f4830f))) (q (q (w 0x2d8a43fc5770d61 0x32c65e48d996d6 0x6060c0890691bb 0x8da29ec3d30a79) (w 0x1c9466442378886 0x239634d8cae91c3 0x3072002c69d0009 0x1cb435d48ef8d02)) (q (w 0x23ce391899e8d77 0x354247bc5931a99 0x1a6443248fb8b56 0x23fe3568c7a90cb) (w 0x2fd2220c6d10881 0x19dc563490382e2 0x2276346889c920f 0x2c4a418c5ab1061)))) (q (q (q (w 0x1a8c5cf490b82f6 0x259e3498bc2921f 0x31624cfc6a5176d 0x19f46ab4aa582ea) (w 0x23a633988e8958f 0x25a2476c68911d9 0x1a2441d49698d1a 0x2c4e1368b329077)) (q (w 0x1486290841f0a49 0x14962b686590ae1 0x11022b6c69b1929 0x1a446c344418e42) (w 0x2276339889c8ae3 0x2b1a487c41b121d 0x19dc5c84ac78b32 0x24ac03988949667))) (q (q (w 0x2d763478c0a80e7 0x2d8626b84df0825 0x1bd25c8c013183d 0x2bd42ac4b9f887a) (w 0x8ee11e823b15eb 0x2ede005800301cd 0x2f0e075829f05ad 0x25925fac0db01f9)) (q (w 0x147a605c6890d1a 0x86c418451f8532 0xed260ec6130c32 0x1a4c14c8c1f9872) (w 0x8cc6af4c3986de 0x58c09e813f04b2 0x10407a423382ca 0x12b262cc2d505a6))))))))) (q (q (q (q (q (q (q (q (w 0x12c2564c7b80a2 0x28de51b86b0992b 0x291634f872d1489 0x1e25b3c18116cd) (w 0x6045bb40798302 0x213e0c0884e96ef 0x1cea4cac1811329 0x604000473b8302)) (q (w 0x1cfe0c0873e8003 0x1d021d3c181074d 0x6043a347418302 0x1e960c087a48e8f) (w 0x1e823d3c1810f4d 0x6043a247a18302 0x1d8e0c087628e8b 0x2ffa0ffc18103fd))) (q (q (w 0x6045404bff8302 0x2fee0c08bfa9503 0x35523dcc1810f71 0x6044264c998302) (w 0x32be0c08d62909b 0x35aa65ec1811ab9 0x18fc59f41818302 0x26c439689ac967f)) (q (w 0x17842f289d69993 0x36406f899899a7 0x33ee25b89ae99c3 0x18d459f8175162d) (w 0x35361ba85090e02 0xf40ac4d5191ba 0x32f40868d5582ae 0x357626485229aaf)))) (q (q (q (w 0x24ac6afc4bd1239 0x27fc3558be69ac7 0x2c0c4a984bd134e 0x12f42ba857b03ae) (w 0x16245f341d78d62 0x2fe426780c897cf 0x12bc2588c0307ae 0x199c0c8866507c6)) (q (w 0x166c2e285470a92 0x176c5bb89ef0852 0x27942ec8be713b2 0x283a6b5c6ad0d02) (w 0x258460780b301da 0x27d467d89bf1ad6 0x2e046b1819503ae 0x1c0c2d685d9167e))) (q (q (w 0x1b3c31a89a105ce 0x32c1ba85090e02 0x1f5454f87d1140e 0x2a5c15a801f0326) (w 0x5d46a883b70fa6 0x14243808635167e 0x1e920ebcd4d06ea 0x3b41218d518e8e)) (q (w 0x14246078b050166 0x24b40ca8a070b5a 0x19f469c85a912c6 0x26c425b89c10d3e) (w 0x7c28483750e06 0x35ae2ce8a44981f 0x16a26bdc91f1252 0x29526c3c67b0d3e))))) (q (q (q (q (w 0x361c4de83070e5a 0x1f844024a559af6 0x1fa26bdc4bf0b06 0x361e23884bf0fba) (w 0x2d605980b502ad 0x35c086876d0ec9 0xfc2538a548edb 0x1d1439d8471032a)) (q (w 0x26842d6863d0f46 0x2d400f87010d9e 0x5d40ad8453048e 0x1e8e28483750e06) (w 0x24a6c6c6af097d 0x1d043ae87e908e6 0x1ffc6c684a7007e 0x1db409485390f46))) (q (q (w 0x55c0ad824708a6 0x1fe400f85ad0c7a 0x1df46078175016a 0x1c0436787031342) (w 0xfe1ba850905ce 0x17ac0ca85831ab1 0x24e41c85ad0f42 0x55e0cc857f03bd)) (q (w 0x8f412188270f02 0x16c04981fd0bce 0x112c54687e908e6 0x24e41387570b5a) (w 0x4a43f4845302b1 0x1e3c049853909ce 0x3bc3a08747074e 0x16b459f8865094a)))) (q (q (q (w 0x1b3c32089a10e06 0x2d43b280d70e02 0x7c1ba850902ea 0x24e35787ff097e) (w 0x7f42f3823d02ad 0x6546bd8bdc82af 0x1f840ab87a10bd6 0x200440287dd0f06)) (q (w 0x14e42258d87097e 0xf40ac876d0252 0x1cec07780410076 0x16b401f80930f92) (w 0x2a9c00f86af0c82 0x1df45038175016a 0x1c0436787031342 0x295201fc3750a12))) (q (q (w 0xec0ad4093832a 0x7fc121824702ae 0x4343b787870fc2 0x55a077c5ad1aaa) (w 0x20ac3ac824300b6 0x1d1c39f87a10f12 0x11cc04980ef0e82 0x1abc2d6850908e2)) (q (w 0x104c3b98d568127 0x34c29c844b0126 0x303c01f84b70936 0x1c04367801f0b5a) (w 0x2d438182e71342 0xdd428481750efa 0x1f643ca88151702 0x5d41db87d10faa)))))) (q (q (q (q (q (w 0x2c540eb8d4d06ea 0x1c0431a8b3f02ea 0x276201fc3750a12 0x2562049c9bf17ce) (w 0x1a4c0498c9b1a72 0x1a1c348868f0d12 0xdd438185d9007e 0x301443c403f8a12)) (q (w 0xfe0ba8375007e 0x24e11882270c59 0x1e2205ac73b0ead 0x6da077c1990e8e) (w 0x2772086c7a10f1a 0x205a0abc69b0d3a 0x27240098009001e 0x172c23f862882b7))) (q (q (w 0xdfc6bf8b02836f 0x12ba0ebc1b30bce 0x91e24a82438d5a 0x31da225c43b173d) (w 0x1a2c4ee44538c96 0x63459744738d12 0x139e1768b92897f 0x15fe63d8c95149d)) (q (w 0x196c31ec2f105c5 0x7c077464b8cd2 0x31ba077c2b5056e 0x82c1af468785f2) (w 0xff42b747018402 0x2d323abc6a90382 0x282c54b84ed01a6 0x1db61cc871e8eb3)))) (q (q (q (w 0x1dbe33c832d1981 0x32da3b9c3bf1711 0x16d425c8bfd0b12 0x16dc21284210836) (w 0x26ac3b9878393ca 0x1e1e0718a248ee7 0x1f3a3c4c4b91355 0xefc3c38bf519e6)) (q (w 0x1e244dd43bd877a 0x77c02a81008f0f 0xb4c3e0873d0f13 0x33ca3c6c299035e) (w 0xefc676478f877e 0x2ab441487868f47 0x1e344ae4787854e 0x249c0e6857b0f0e))) (q (q (w 0x1a2c3c787cf0f46 0xefc1b1820d04be 0xef44a1877313aa 0x2c0c3dd81de8f0f) (w 0x1540f88927035e 0x40434b857504be 0x250c3b989d506c6 0x1e1c4f286c1077a)) (q (w 0x7321dec3c3077e 0x404172804903e2 0x257435086bd0caa 0x1e1c4f286c1077a) (w 0x1dcc1e183bf041a 0x2c0a0f8c3bf004a 0x1b1c50943bd835e 0x151c67a80348787))))) (q (q (q (q (w 0x1ccc33e85990e86 0x1cce2db85b3040e 0x1ac23b9c4bd02b5 0x7823c3c6c710aa) (w 0x106c3b9478d9ae6 0x1dce4d584250842 0x1cce399878f93ca 0x249c4f085790f11)) (q (w 0x6bc16f895c8f13 0x7c412f8789034e 0x7c61e289270e66 0x2ff43c4c69f1905) (w 0x56c4f685db0ae2 0x2794397872913d2 0x7c43c88a1d0ee6 0x278421284210836))) (q (q (w 0x15720f8c3c50e66 0x12dc4d543c5982a 0x10862df8a808837 0x7c4212c3051649) (w 0x6bc0ef41f18f1e 0x1cce18081f08ae3 0x7c23d1c4bb1375 0x27520f8c73319da)) (q (w 0x2722399c1f10b0e 0x16d43998005800a 0x1cce0f889d50b6e 0x1eee2a380350a89) (w 0x1f262db85b3040e 0x2e223eec6a318ed 0xbc407e47e1860a 0x26ac39987828ff3)))) (q (q (q (w 0xa4a0f8c1f113aa 0x26ec65b858f0b2e 0x8342da82070972 0x27944d581f10b6e) (w 0x15ac0f18b888e67 0x1a742db85b50b2a 0x163400245958e66 0x81c39985950526)) (q (w 0x7c42db820d0b6a 0x16560278314800b 0x1cce1dc8175119d 0x3ec06f80d907ad) (w 0x287459f82d28f07 0x1ffe42d88510f8a 0x1c7a400caad095d 0xdbc46789ed0a36))) (q (q (w 0x16d42dc836306da 0xdbc35289ec8b73 0x19ec52545b98b72 0x2b72413c69b100b) (w 0xcac3d348398d36 0x297c1da48558642 0x179465e88fa919f 0xadc3708b0b036a)) (q (w 0x282c58186ff14d2 0x1f4c5038a1d152e 0xdbc14c83b50fa2 0xcbc36386790d1e) (w 0xb24070836091f7 0x12dc4e44361858a 0x1afc34f89bb1356 0x19f42a381eb13c3))))))) (q (q (q (q (q (q (w 0x16dc2d9877313ca 0x106e20d89ba83d7 0xbfc2dbc67d13c1 0x103a3b9c67d0f92) (w 0x7ac3b949e180e2 0x6bc5eb8ada8ee7 0x2a9c42d87c50d1e 0xe9c3f14a1390a2)) (q (w 0xf521f6c44f07da 0x10246218b71188e 0x1dcc3d189e4889f 0x2cac64547e39392) (w 0x5ec1dc836311d2 0x28960f8897504be 0x292e32a82a10f91 0x37c22783f50f9d))) (q (q (w 0x28944598acf01b2 0x216c50987db12ba 0x249c2bd868f1202 0x1dcc4f2800513aa) (w 0xa4424289c912ea 0x7c410381eb0526 0x26aa227c7e3041a 0xf9c4f047cf8ce2)) (q (w 0x12143e786b1089e 0x83410382930522 0x7ac493857b0d1e 0x1dcc4f2800513aa) (w 0x1cfc3b4444f83e2 0xd8c1d087328e7f 0x1cce0f8897504be 0x2b3a3b4ca4b05d1)))) (q (q (q (w 0x5ec4a188b301c2 0x97c2dc83b91606 0x16a2dcc1f112ea 0x16e43d1405b816a) (w 0x2d600289d50d16 0x257435387330ed1 0x1f143ed80b50b73 0x15ec3e786b110b6)) (q (w 0x144ea868b124e 0xa4422789ed1392 0x7c4106820703d6 0x2d40d785b8816b) (w 0x1f3c358885b0fb6 0x144ea868b0af6 0x113c4f689c9124e 0x121431440b583d6))) (q (q (w 0x2d44f287270b73 0xa44149844f13da 0x8342da820703d6 0xa4a05ac1f10b66) (w 0x83410381d30b36 0x249a0f5c0b503e2 0x2d605a81eb0b42 0x7ae326865d0589)) (q (w 0x1ac431c863515e5 0x26540ed42c58ffe 0x78c0f28100889f 0x81c14980b503c7) (w 0x311a0f2c1f1041a 0x81c14881e50b36 0x8340e6805103e2 0x2d40f180b5000a))))) (q (q (q (q (w 0x2d602884b0800b 0x1f220f1c5df1501 0x79617d83030cfa 0x7c618382ff0f91) (w 0x7c2103c6c70dc1 0x1afa106c6c10cfa 0x7942db42fb8d3e 0xbee17d841a83cb)) (q (w 0x19ec0f889c90cf6 0x106e33f82fa8607 0x224427d817d0a71 0x12dc4dd8485095e) (w 0x13845858869102a 0xbec32686531356 0x83439a862d08d6 0x19dc2d985b5000a))) (q (q (w 0x25d418189e9065e 0x250c41c89ed03ca 0x1ad40f840058836 0x3ba002c20d000a) (w 0xef415b82d50166 0x2c1458e81b50532 0x1f143638677065e 0x21c450588790ea6)) (q (w 0x27220f2c36f0786 0x13645bb4005800a 0x162ce800483e3 0xed20f2c68f03c9) (w 0x83634783c314d6 0x1bf217dc31f056d 0x20ba181c5050bca 0xda45fb441b8e8a)))) (q (q (q (w 0x1e840d687408b67 0x16de3548be68b6b 0xed2314c6810ded 0x10ac2e1473384e2) (w 0x1da63638b628857 0x19bc3448a3705cd 0x186410d86128ee7 0x6e43b1878a8f47)) (q (w 0xdcc1b487a48373 0x1f2650881668f17 0x23a23e7cb8316e9 0x19042ac47e384de) (w 0x21a62ed8b631073 0x2a02448c17b11d1 0x1c405748b389b2 0x249e07987409203))) (q (q (w 0xad2002c0050f1d 0x1d4c1da8b0303aa 0x1daa0eac7db0f8a 0x1ec23c7cc590002) (w 0x5f467247b1854e 0x257634085469287 0x18624bac0d50e81 0x77a224c4510892)) (q (w 0x44c0b049ab84e2 0xcfc0ff87cc9377 0xcfe18c88c883ff 0x255a3e6c0650fd9) (w 0xbb4559433f867e 0x27562c48d529393 0xb8a4f2c2f11961 0x15ba4f4c2f1071e)))))) (q (q (q (q (q (w 0x645f649ed838e 0x6400f81e09423 0x272615089c8944b 0x292e0ca832b0565) (w 0x323a1bdc6cf06f5 0x6545074a5586f2 0x2540294a0f8532 0x297e10b81da80a7)) (q (w 0xba24f4c6a713d1 0x10c42e14a6b8d4e 0x13ac26d87e89567 0x17142cd854889d7) (w 0xcac190844e9657 0x2cbe39189ca889f 0x34f25a6c73112dd 0xcac1da4b93805a))) (q (q (w 0x2f5e392896e973f 0x2f9e0ca83370565 0xf1a5f6c29b1095 0x3ac05e4c058456) (w 0x15760d7855c817b 0x2eca607c5850a89 0x174c0d24bb381d6 0x4bc09583b69887)) (q (w 0x303e29f8c0e825f 0x8421c4c0050711 0x1451a4211800a 0xd2e002834a946b) (w 0x2bda1a3c005068d 0x141a04af7800a 0xd0e00283428683 0x2e921ccc0050731)))) (q (q (q (w 0x1457c4ba5800a 0x2ed60028bb495f3 0xb821d4c0050751 0x143a542e1800a) (w 0x229e00288a68e97 0xa12004c0050011 0x140074285800a 0x4e0028012801f)) (q (w 0x30c2608c0051821 0x141a24c31800a 0x2fe60028bf8868b 0x33f262cc0051ac1) (w 0x146384c77800a 0x31ee0028d3298e3 0x2e42119c0050465 0x143b64b91800a))) (q (q (w 0x12fe00284be8edb 0x2742002c00508a5 0x206a19fc93d067e 0xdac3d244538012) (w 0x16242f68d4e991f 0x240098808992b 0x32f600987ec9963 0x24009800f1019)) (q (w 0x33f639589ca99eb 0x114e009800f08a5 0x34ce00480130fc9 0x1b9a69ec3a30421) (w 0x191415a4d4d865e 0x34662c58d189aa7 0x32f6004800f1979 0xad407782150769))))) (q (q (q (q (w 0xc8419587a49aab 0x356619a889e9aaf 0xb226a9cd530dc5 0x59a6b0c18f0316) (w 0xe6c38d8d7b9ade 0x2ed65da82110d46 0x1c6a654c3a31951 0x32a45da4d878bb2)) (q (w 0x32a613c80a6976b 0x363606c80df102d 0x4fc04181130421 0x6626cac34b028a) (w 0xe5c10847818f02 0x94457c4397873a 0x11fc0db86f10c66 0x8ca0dbc6830b96))) (q (q (w 0x1b243e342338222 0x1f1e1ae86f684a3 0x32c2699c00f1a65 0xe141084cb1801e) (w 0x366627188ba870b 0xe126cdc5df0c31 0x4411943858716 0x367610f82b48467)) (q (w 0x1e2c37f860b0769 0x1b1c19786e116a6 0x2d4e5e883b48c17 0x15aa5e8cb770e05) (w 0x1c8451e4d9f96aa 0x36860cd8a74947b 0x2e0a02fc05f178d 0x174c1084bc78bb6)))) (q (q (q (w 0x151c21e85d69b47 0xd1c1614da58a96 0x1f6c424434781c2 0x1bb637685469b4f) (w 0x17a694c69d1a51 0x16f4210405f8502 0x17f62fe871e8843 0x36a62e383df0a91)) (q (w 0x2d4a6d5c4c909e9 0x35bc38f4b5386e6 0xc1c5c44dad82ce 0x36c61f18c8c9b5f) (w 0x7425b9cb7307ad 0x7ec0fb81d18496 0x106e20d85c08497 0x287e5858a1f0abd))) (q (q (w 0x21926d9c47f0c65 0x1a644ac48658532 0x11d430c4db58d2a 0x5f413a83b89b6f) (w 0xae419581989b73 0x9e41084199856e 0xdac6a842798502 0x9d463f428186ca)) (q (w 0x323e1b28c8e9aa3 0x7fa6ddc375190d 0xc2e185821d843a 0x31d6062811118e9) (w 0xc52507c197141d 0xc562fd846308ce 0x96c12e845d16d9 0xe2222ec60304ae)))))))) (q (q (q (q (q (q (q (w 0x238638c85fb91c2 0x26726dec3551471 0x2676368871708c6 0x180218ac31508b9) (w 0x19e4688445d84ae 0xb437581449a23 0x2a026dfc54b0a8a 0x37c6df4dc18bc6)) (q (w 0x152a6dfc68107c6 0x310e34085451886 0x370e1f181a30a95 0xf7c5c884790c65) (w 0x151c2a286d31862 0x371e4778c309b8b 0x371267fc68119fd 0x1a045c788ef0cbe))) (q (q (w 0x17e43ee48ef8b8a 0x244a3eec5fb174a 0x34626e2c9450afa 0x21a268cc3e3033e) (w 0x1e26e4caa7143a 0x299203cc13700f6 0x166c477407b8ba2 0x29961ef8afe91df)) (q (w 0x194c327811b09a5 0x2bfe2f78cb28237 0x31c25c5cb8b0421 0x31c61a5835d0bea) (w 0x2e3c3dd822d0a8d 0x171434086570cb2 0x151a659c5990e5a 0x1bda6e5c7bb044e)))) (q (q (q (w 0x34f26e6c6d309e2 0x1614649439b8736 0x1a8417b86bc9927 0x34f60bd83ba8d7b) (w 0xa4a6e7c6010f2d 0xa4e05880a9049e 0x9467980d91019 0x4026e8c2f701fa)) (q (w 0x1d1c6ab4dd385ee 0x368e36a8da29bab 0x1bdc2e983971715 0x174427986ee9717) (w 0xef43df8c869baf 0x376e50782b49bb3 0x17642ed8c9b12b1 0x24405083b89bbb))) (q (q (w 0x1cf412487d103b2 0x6a458287c1140e 0x1d046ab875d0bc6 0x2461b782710e8e) (w 0xd2c3798da30de9 0x1d764ce8dce8143 0x1dba6d1c31306bd 0x84c3dd4dcf8532)) (q (w 0x37861338d569bbf 0x2d120f1c5dd03c5 0x11125a2c3a11af6 0xf7c2798481010a) (w 0x65415a4d7b8ba2 0x113e158844e9bc7 0x1b41f18ac101f5 0x31e06384d09583))))) (q (q (q (q (w 0xc761528b07063a 0xa641b788cf056d 0xbe017808c89a3 0x36a2046c67b0881) (w 0x1a645e144418b36 0x2c1e3448c54919f 0x2eca584c66f1611 0x1a4c6904bb38d32)) (q (w 0x31561838cec9787 0x344a690c6851b85 0x163c57f4da98ce6 0x370e3408dd695ff) (w 0x35da6b4c6771ad1 0x15dc5cd4d778cde 0x15c62bd85709baf 0x1db21e1c68f0785))) (q (q (w 0x1ab4400476d8d4e 0xef634b83bc9003 0x157202dcb8100b5 0xa7c05e455d8d2e) (w 0xc0e3478302817b 0x3532634c67718d1 0x1c8c6384d4d8cee 0x28634080a098e3)) (q (w 0x1d626b6c6771ad9 0x1a4c0eb47598cee 0x1ffe34987fe83af 0x3722210c5ab0841) (w 0x16b40f14dc98d1e 0xea66b083a883c7 0x21a211dc1b30475 0x1a045c548698d1e)))) (q (q (q (w 0x37663498dd89717 0x113a3dcc6970f71 0x1a640c0444f944a 0x32be33b8cae8303) (w 0x1d6205ec4910179 0x36411944918676 0x8ee34b823a8467 0x182a3acc34b1715)) (q (w 0xbfc47b460b8cee 0xfc418a846891ef 0x108c04a816288d3 0x1b4c27881151572) (w 0x23e46bd846902b6 0x21e43238b2c88d3 0x2cb62ed8c8716ba 0x27425aec72d1a49))) (q (q (w 0x1afa5c5c4b7194a 0x3ea692c6a105ee 0x15a41fb84031b1a 0x1f1443c87030bb2) (w 0x45608a8c749bcb 0x135453a8a050281 0xae424e84690326 0x379454b87f509f6)) (q (w 0x1bec245849f0f7a 0x34e44ab82990cf2 0x33646df872d0d3a 0xf7429f859d0cf6) (w 0x69c18a856a940b 0x1a7437d83ab160a 0x1ba457643158a7e 0x281454b81150572)))))) (q (q (q (q (q (w 0x36fc62183150f7a 0xdbc1d5849f1192 0xc7c29f869d0532 0x9c4268832d115a) (w 0x19e4490872d1396 0x19ec66c8d3912ae 0x15a208ac93d0b3a 0x1f141f38879185a)) (q (w 0x14343fe874f094e 0x1a7429f811501e2 0x167449e86910916 0x45669c895706de) (w 0x323437983dd19b9 0x129e33d86b90cae 0x176c6ec84a10ab9 0x129c39689cb0af2))) (q (q (w 0xadc15c831f0326 0x1f0454b87f51046 0x4544e283bd0f7a 0x16744ab836f0532) (w 0x248449e86791a72 0xef208ac4b70916 0x4545c5448b94a2 0x28b4212896e822b)) (q (w 0x157208ac4b7022a 0x1ef440f82d7094a 0x2a5c17d44a7835e 0xb44610855c85f7) (w 0xdbc59684a30942 0x1a4469c8957035e 0x2d744e585db0af2 0x23944e888f7138a)))) (q (q (q (w 0x28c2250c4b705fe 0x1b7449084a10b3a 0x315408a84a1896e 0x195c33182e8822b) (w 0x1d3e32f86f68dd3 0x156a3fec59b14b1 0x76a472c2d31842 0x12dc4e648f78af2)) (q (w 0x103208ac115140b 0x1ae2516c3e30b3a 0x19ec39685a31966 0xc546f28c429463) (w 0x1a742c9849f0a7e 0x255c1b78dd9138a 0x1b44e5893d1242 0x128c07888c901f6))) (q (q (w 0x762078c8ad12ae 0x11a40d6888d00ae 0x143428588c90122 0x36fc6218de509f6) (w 0x271c5c0849f0a7e 0x1f0439e831f0756 0x27444ab836f127a 0x164c4e5892104e2)) (q (w 0x24634e867b19b6 0x2444e28579089d 0x30e43e082b10e7a 0x32c13880f11786) (w 0x255c49089c71702 0x272c45689d1127a 0x25bc51784248123 0x33c06a8a310122))))) (q (q (q (q (w 0x12dc250893d01a6 0x281408a86dd1a72 0x14741d185fc8123 0x934264871a81e3) (w 0x166c0db862b09ea 0x17d44798cbb0b8a 0x1c8c3688b8f15f2 0x161c2fb8c66836f)) (q (w 0x32944e642b18a7e 0x301a048c091096e 0x20e45ba43158bc6 0x2252227c1af0747) (w 0x30ac6304469959e 0x33ba250c36f0bce 0x20b42c144a38e5a 0x24446e81148a17))) (q (q (w 0x24842bd89c48123 0x143625c8090822b 0x24fa2c1c0d51ba9 0x1e922fec9450aee) (w 0xc84195878b062a 0x18402943159bc2 0x26723c5c1c707ee 0x1d6c3d2482d871e)) (q (w 0x23ce3ee8a3891bb 0x28be0c7818d05c9 0x28c61db8de10771 0x1e92126c24d0421) (w 0xada19bc325066e 0x2e7445e4a398536 0x29660ca818094a3 0xeec1db836917f5)))) (q (q (q (w 0xf3c14c8a5894eb 0x2ae40094a59859e 0x2bb66388a989573 0x2e0439d876501ad) (w 0xdfc0d48b028ecb 0x2246138889096bb 0x2e2e13882751101 0x2f125fdc0950151)) (q (w 0x3443a340f381e6 0xc1c6944bc5819a 0xcde5e283369843 0x20b25e2c6811925) (w 0xc144be482d8d4e 0xc1417f89329857 0x30e62fd899c985b 0x2af2621c4590c5d))) (q (q (w 0x1255ec30100ea 0x18ba002c3530712 0x228a2e6c5cd0452 0x253a63ac94d065a) (w 0x11e4207494f800a 0x2b1c32f8d029927 0x171465d86bb14fe 0x9841dc46bb8b32)) (q (w 0x97c3174ac786e6 0xdbc174895699b3 0x6bc6e44cdd86c6 0xedc1368c8e9a07) (w 0x2f8c4f54d298776 0xcc413483ba97c7 0x36fe2c484108663 0x11ee240847b1a65))))))) (q (q (q (q (q (q (w 0x249a6eac3830e05 0x355c69440eb81d6 0x261445e49278f56 0x35d24c2c913113e) (w 0xcb444e4d75865a 0x11e423f80089bc3 0xcac6ce8dd69bcb 0x2cc3b24dd784da)) (q (w 0x1cb439889789bcf 0x5ec0be887a9bd3 0x24bc1b7891490f7 0x159c22f86009bd7) (w 0x198437484b504ae 0x12d635387190e36 0x159e1f985970add 0x277a2cbc32f1631))) (q (q (w 0x1c8439389e71636 0x2e22374c5b10b56 0x19cc358471b85ee 0x278c25e89a89637) (w 0x1ac24adc95b1a72 0x256c4e343cd879a 0x2504634897292b7 0xd8c27d87029bdb)) (q (w 0x2e9a400c2df1002 0x194c2554ba78bde 0x37c662583d49bdf 0x105423f86050125) (w 0x211401f40938402 0x2cde4bd8b3711aa 0xeec1b682711229 0x34f26f9c175076e)))) (q (q (q (w 0x141c29c4d3d84e2 0x1e9c2108a8d0a0f 0x18ec36482d30352 0x1b9c5ed8b130c8a) (w 0x281c1b6816d1216 0x20543e98a0b0fa2 0x13a419a89fb0fb2 0xbfc33a893893f7)) (q (w 0x12b41f9893e9beb 0x1404224893b0af2 0x1084546853909f6 0x11264a08b810f4e) (w 0x1b24224836b0a9d 0x1b9c5ed86450c76 0x282c42188150dc6 0x1f4c3eb87d9140e))) (q (q (w 0x9c458983bb0fa2 0x306c4a58727128a 0xcd40bd84e91bea 0x24cc183891315ae) (w 0x252449e82ff060a 0x16d2224c2ff1142 0x183c22a45018352 0x10c28781df0c12)) (q (w 0x1d04405803b007a 0x11563d087630842 0xf40ef86090491 0x1a6422a873f0076) (w 0x14041698b0505a2 0x1b8c26e81290f3a 0x281c3eb8b8118d2 0x1f543ca8a0b0fa2))))) (q (q (q (q (w 0x33415a8197032a 0x2a5c14c8677056e 0xf613883b50fa6 0x18ec36585011605) (w 0x2e04066803d08ab 0x65415b87d1140e 0xa6433b82b5032e 0x9c41da87d3152e)) (q (w 0x282c33b8bcb115a 0x211413883b50fa6 0x26c201ec449139e 0x2a5c14c88b90ede) (w 0x143e42283b50fa6 0x114428082490f41 0x1d040ca8caf0f3a 0xa6433b82b5032e))) (q (q (w 0x11540768153029e 0xad40ca819701d2 0x53e50382990cee 0x1fa427584dd0ec9) (w 0x1e9226ecb810e82 0x23e047814b0f3a 0x1374047812902b1 0x31a437185bd029e)) (q (w 0x3b4074874708aa 0x281c3be87d71702 0x65415b8a0b0fa2 0xa6433b82b5032e) (w 0x9c41da87d3152e 0x4243cf408f82da 0xb4422a85010297 0x65c456808f019a)))) (q (q (q (w 0xad415b8bcb032a 0x282c01e850f0cee 0x1f443e98a07152e 0x21145c08271076a) (w 0xb4201ec4490532 0x20bc280873b01da 0x10c409485c10f3a 0x34422a8c690dc6)) (q (w 0x35d43e88a07019a 0x19dc0b68b15032a 0x19dc58b8bcb0532 0x1f4c505816d0532) (w 0x654280408f9aea 0x1f4458a8ae10f3a 0xa64094812f0256 0x376a094c0d1019a))) (q (q (w 0x6b43e287530622 0x306c561886b024a 0xa6406681291616 0x2a02092c6c70cee) (w 0x114421881270f3a 0x1bfc5858c690986 0x9a450e886b19ce 0x13443d7875304c2)) (q (w 0x1a4c0928b17056e 0x272c39389d10d8e 0x22b44e78677138e 0xa644228b81007a) (w 0xf618389210892 0x56a092c0d31349 0x11842a3854b087a 0x32ac25681670cca)))))) (q (q (q (q (q (w 0x6044da851b1526 0xa645c08193032a 0x31dc6d64127938e 0x146c54986610cca) (w 0x89409686e68253 0x49c3a38c8f0b7e 0xd941b583631702 0x1ed41b688c9138e)) (q (w 0x1d4c43587af140e 0xadc54b87d30776 0x9c433b8299024a 0x16fc03e8224824f) (w 0x4b627689a480fb 0x4d400e849d1349 0x4b43718643021e 0x65c03e8c8f0ee2))) (q (q (w 0x1ed41b689c7024e 0x21ac3db87f70ea2 0xa6409282b70ea6 0x59203ec2710cee) (w 0x271429f8c670e16 0x2f44678105035e 0x26d434c80f300fa 0x1ebc3db8a070252)) (q (w 0x272c33b8125056e 0x1acc39389cf1192 0xd8c2248299108a 0xf449088ad06da) (w 0xc1c35a86b705ee 0xf601e836f13a2 0x255a03ec85f12a5 0x1f201ec2f7007a)))) (q (q (q (w 0x2594393895f04e2 0x258c460817b007e 0x1f642289151146 0x22d4047c36d011d) (w 0x2f6422892911a2 0x1ba442f89fb1189 0x43e0bd867704e2 0x261448e84910fa5)) (q (w 0x1154371410f821e 0x33c06a8a071416 0x2c5c58987d10fa6 0xdb40ba8df309c2) (w 0x22c444d8a731152 0x1abc33b80bd021e 0x1f414c884505fe 0x11245c0830705ee))) (q (q (w 0x2f6182803d0e6a 0xdb433c80d3162d 0x22e446a89b102f6 0x1f414c8845017a) (w 0x112418382f7007a 0x235c047892e817b 0x19dc0bd84e91836 0x226c01f88ba811f)) (q (w 0x181c3938b37011e 0xc145c0807d017a 0x112442282f7060e 0x1440e4407d807a) (w 0x23b2047c56b0ad2 0x237403f40bd865a 0x14602882e880ff 0x43e49c850d1275))))) (q (q (q (q (w 0x2464df80910ef1 0x1eea092c45f0c5d 0x22a093c547045e 0xae0a0813f0056) (w 0x351a094c6ad0961 0x61a096cbfd0a1a 0x1994255412f835e 0x9c340854b191a)) (q (w 0x53e3268a32826b 0x2a6a0acc64d1bdd 0x2a2437741878cae 0x1b9a0a7c187029e) (w 0x148a112c6e50c6a 0xb4625684b1099a 0xc4628285e10e05 0x11562fb83f91a9d))) (q (q (w 0x1e82275c5bf01dd 0xa24058450f97b6 0x323c60f4289890a 0x276232809c8a9f) (w 0x1b4439b415f82be 0x220a232c6f50dee 0xe3418745b580e2 0x170619c8de2861f)) (q (w 0x19843628c73095d 0xa9c06446098cae 0xf64255460f892a 0x12f43f3462f87ae) (w 0x255428689528d67 0x1e9c41985c28d6b 0x1b9660987d08b87 0x152a374c32d007d)))) (q (q (q (w 0xcbc01f473b8b0e 0x1b2c36484208ee3 0x1df619783b48ef3 0x1af639a867d0d79) (w 0x15ba3cec50d1349 0xfcc3cfc18d0322 0x114a405c8f50d52 0x37c2422c5170a22)) (q (w 0x1aa46988409016a 0x147c47c489b87e6 0x206c42b88b19012 0x1c006869f16b6) (w 0x168c522890d0022 0x237417b88b091bb 0x2d6c522881b121a 0x442ed88030b46))) (q (q (w 0x22c634f800d000e 0x194c38b8a930749 0x168c3938c5b0c9e 0xe9634f820f0412) (w 0x80c413867d1b49 0x167446ec1910316 0xd821d2c2f7074a 0x62c0c782030cfe)) (q (w 0xe943c44361841e 0x20340d788b0874b 0xbdc3f28c771012 0x340038011060e) (w 0xe9448887890322 0x1c00887eb0bb2 0x35fc1de43a5801a 0x2024406869306de)))))))))) (q (q (q (q (q (q (w 0xbdc3f28c771036 0x1b1c3c4830705fe 0x1c00887eb0322 0x20e2458c3a5001a) (w 0x29144828b750af2 0x1f1441188790b3a 0x20340d783bd0f82 0x202463b869306de)) (q (w 0x64417f82f71036 0x1a7c33d85a90fca 0x1e24008800d000e 0x1fac48888b1121a) (w 0xe9400680070022 0x167462d88dc874b 0xe961d288b18cfa 0x7cc125806f0529))) (q (q (w 0x6340c5800d0406 0x36920f9c59f0412 0x80c36e867d0b0e 0x28ba101c1910316) (w 0x4440486a105ee 0x3522125c00d000e 0xbfc16483610a1a 0x62c006818f0cfe)) (q (w 0x336a0c7c3a511ea 0x63434e856b0c3a 0x19f40c585990a8e 0x2b4447c42958322) (w 0x1f944888299035e 0x34e42d48c5b1012 0x19dc00680070022 0x151c2e2890d065e)))) (q (q (q (w 0x64433e818b0b32 0xef40da8d5486c3 0x1f143a98b051766 0xa64370886b0fb6) (w 0x2444125836f0d8e 0xa5440683610d36 0x17144868677065e 0x19f42cc85470b76)) (q (w 0x1fac47581910316 0x63c40d83a511ea 0x44003800d1212 0x154418381f2852b) (w 0xa54484824b059e 0x208c43c83a283e7 0xef42bc87c10f8a 0xdbc0f987e5035e))) (q (q (w 0x206c3f585db0496 0x44003800d031e 0x23d434a8295120a 0x1d720c7c909074a) (w 0x1fba0f9c69b0e42 0x44484818f1162 0x367a0c7c00d000e 0x24342c38b6d104e)) (q (w 0x63c47e869d0406 0x6440c68909052a 0x17145e2418f8412 0x1c00887e68323) (w 0x12f447c4203801a 0x63e0c782038406 0x3642104c5d10a99 0x3543c7424b8da2))))) (q (q (q (q (w 0x360a14ac299019e 0x59c352846108ce 0xe8e067897486c3 0x1f9a1d2c30509f1) (w 0x1c3c488f5096e 0xc1447c8011001a 0x80c4848007831e 0x80e1bc8bf6801b)) (q (w 0x155a230c5db1549 0x376227cc55918be 0xf5c258467f8702 0x136c37147eb87b2) (w 0xa641978cde901b 0x1ace359815a9163 0x18ba46ec4e10ec9 0xf5c256462f8a36))) (q (q (w 0x1a7c359899891d7 0x10741ec83d70962 0x23b600684170846 0x15bc2b482570c05) (w 0x23f62bc8d0291eb 0x1f14411887910d1 0x1a7c3f549058f82 0x164c62247eb801a)) (q (w 0x105c20e86b2921b 0x25d600686b38846 0x21742ce867d15ed 0x108c1ed860712ea) (w 0x3420b841d07aa 0x4b43f649858dba 0x105c20e88ed130a 0x2432211c00d0846)))) (q (q (q (w 0x2b4c57b47ed8d3a 0x38c403490d8812 0x174403498581b6 0x2421149fb80ce) (w 0x1845fd4a2f986e 0x89451d8aa280c3 0x29ce3c489c29467 0x354a546c17d16ad)) (q (w 0xeea54dca971416 0x1b8a568c26f02e2 0x29342ad4ad38c82 0x1e4439e8aa710b2) (w 0x2cde1fc8ba6949b 0x23da5a0c1af1681 0x144c65548f784e2 0x19dc1978b1496af))) (q (q (w 0x2ece138877c974f 0x2f1622f84630959 0xcf619e85bf0449 0xba2dfc2711069) (w 0xbc46bc402f845e 0x19f429f873a97fb 0x12f461589f68e77 0x29cc4fb4c1393a2)) (q (w 0x29ce4d984bd096e 0x100c591cb231a99 0x1f4c2588a0b1536 0x22643f78a8d092a) (w 0xcbc036807100ca 0x282c5918a9a983f 0x121444c8a8d0fa6 0x138460f832f0822)))))) (q (q (w 0x252c52289f90cf2 0x168c183892f05fe 0x270c25e89f70576 0x2c8e5398c13096e) (w 0x1fbc03e80d90191 0xfd45fc8513099e 0x199c33284b1095e 0x144c46b4c2b9222)) (q (w 0x2fe43e28cab16a2 0x188c373840f10d6 0x1a5c61585470b76 0xf8c35c89dd035e) (w 0x2444220867d18f6 0xbdc4b28307125e 0x168c52289f9065e 0x311c2ff1296)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(2,77078356160951919358484642),(3,2039971),(4,119860593524869),(6,163),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(17,120958896808069),(18,1507461),(20,13221953669),(21,66498447197157976588894352),(23,108312969576589),(26,887308094182588581),(30,77682782190751096599478337),(31,4685909879624235917343),(40,9076694405056833142919),(41,7305658338148032249991),(45,81073589989720068),(47,6383334645262242160775),(48,936836143399403655),(52,112713230590085),(57,1116968032187777040),(60,3166850113202627106908418604445470220431294481),(61,9445881522748867059900),(62,77682782190751096734187585),(63,262466260059102798556430442500),(70,1148557009912176828),(71,609138438975003871658447847592),(72,1139547061610004600),(73,76775681921134051743604901),(77,8191282197671789592710),(78,1004398385019617423),(80,9445872497402972487837),(90,1108003719927357575),(94,2576165636215955190222519139557405),(98,100067639189659),(99,14363025563),(110,968373436358566035),(117,14647106643980540108804),(119,51177630760659505729110241412768743430),(120,9408965512752537133215),(121,93696104843578564000686087),(129,101165607035013),(134,262460819745340580137078677510),(135,139102583685172),(138,1035920281392980064),(141,9039904516195933970589),(143,981885336094474395),(146,77380144848943670346965168),(147,73753182904654541010305165),(148,118211594469559),(150,1139530566855147724),(151,2454463750953809626538921423183913),(154,626467785767262819102820999301),(165,1032478867289171909012273487901),(167,9445872506202152952006),(171,136905774579814),(172,134705074331846),(173,119860593524832),(175,1004407731942195343),(192,3456759799952514301659015063176339587286056964),(193,15570878597),(194,633902075796053850299794063534),(195,16846086342),(196,9445872508950931800237),(199,1573027),(200,139104396042404),(204,6247705149968904236928393518678020),(210,810742502202318980),(219,1148557009375109282),(220,262474118076930293647676858374),(228,819750800968704134),(229,1035927981531660455),(230,1035923583082487942),(231,1035927981128999046),(232,1035927981732978822),(234,71946858883413538964472055771764768809),(235,4686022490505305563183),(241,279808000370424893023302664236),(242,314474553079777614694311190581),(245,1112492474403037348),(248,21104030009139818081447655068085469228),(249,77078356174462170967818414),(255,307041168638452088749129302044),(257,14093884494345341984823),(259,14020097521899197530172),(260,9335151503864684380324),(262,314474553079777614144354091056),(264,102266259734690),(270,307041168638452088749129244700),(274,1711436585126035516),(281,999920074226901139),(283,138554573168781),(285,108210298305266000844955695),(288,11437512780695877312527),(289,122060220809399),(290,15237542063728671211558),(291,122060220588179),(292,128452426897000134244352014),(293,140204713058492),(294,860289795288826018),(296,126035128804232467466305562),(298,113260906135695),(316,837766848812695697),(320,2150098845719631841347876782391300),(322,869296994543485073),(324,1085462627684024456),(329,594274090083926928477748560008),(330,421969742839399217873995683109368123006982),(341,136901949841589),(344,140204444541135),(345,1387141674136010772),(349,136905774579798),(353,846777897163456660),(354,314473344338429959794820833318),(358,1107989974287311029),(360,9372053993164111397022),(364,6715317457704702353462),(367,104465954168998),(368,633902378470018916152197423266),(371,14093884498194169839678),(375,1153058409375260853),(381,15385435801578570661908),(385,14093884496543895789647),(389,307041168638461097597651427356),(391,7932969247590541836447),(392,14093884491595690663998),(394,8194407950801318875095517702299680),(396,140200014946463),(397,9076897086833086128283),(398,5071206585475893846501901630660791),(404,14020088509750529450013),(408,11806208965891655467037),(411,262463237855265752723526688774),(414,14020088508101261893661),(415,567506333231120414),(416,869298644079460514),(417,869298643609600157),(418,9335137974922451017890),(419,6789217066326187851933),(421,1139514621251829917),(422,1098979476296319109),(424,136903157923976),(432,9408839394920540651679),(445,14093884494344268242975),(450,869299743725289634),(452,1148524020670759074),(459,860288145685758111),(460,1148522920622260386),(461,1148522919883980959),(465,14647097636781151133702),(466,16712081601),(467,1842008532686258180),(468,628947897897755379609068019860),(478,11437445230550093045801),(481,14093884498193834369086),(482,886432171443952325678225743910),(484,9076843046387410083975),(485,9445818460806795862192),(486,1715937986401435752),(487,1491011),(490,887298196832829572),(491,896305396087570564),(492,950348591616016516),(493,124804368744580),(502,33550864654078496276004868),(511,1035945575865442438),(521,15053020595190753755202),(523,923326993851793540),(525,33853944816841031409844268),(526,932334193106534532),(528,309519165997544756919495245870),(529,80273342496881),(530,17181909185),(531,119860593524899),(533,1639378441399312428),(544,16174915748),(548,9482761497894420971572),(549,1153060606586691772),(551,520010942184163554826595495348347022532649),(553,981897982156111924),(554,9408884439714182652111),(558,1080995317645164711),(560,38387564200849226951163935),(562,626472622282310627745756348604),(564,136349374939152),(569,139653412757623),(571,277330608654923736974124138512),(573,981899629007347752),(581,11400551742402673942569),(584,1878069769794920477),(588,119861130453138),(592,38387195225417763256680495),(593,1139547611298930919),(595,8437774582217663672195160685821993),(598,14899929286),(601,140202162249863),(602,77380661375799829842084023),(607,1040433780048076967),(610,15503909074),(611,130568489947322884614144026),(616,314471831225602389870454898708),(622,2535563671855190644012429787316228),(627,135252212621487),(629,3434484921033274554085603151239220394750787590),(635,16913244316),(636,7261909810680282510471119617310798),(640,2150098843603716459575852614696964),(643,106389051208812818512216095),(645,1837534626181881896),(646,16979255381),(647,8032775075259130361906439567818796),(655,38388006895667805359087654),(656,139652943757470),(658,1071984270166769830),(670,27381252195),(676,129757942939812),(679,67128407373934418065678652638176313366),(686,108202919607636518030991401),(687,115457101809195093984813111),(689,75264709141079201391853694),(690,136901949841586),(691,9076838540038265708710),(694,140204444623032),(696,89464975227449398050234376),(703,122060220252295),(705,17613995112394178188941906138840055814),(714,628940642682630724100044349575),(715,309521886338974364513270669344),(724,136905708437673),(727,11363739315200122454036),(729,14093884494345342033979),(730,98965240840208),(731,15973802199),(732,9445818464107210014865),(735,2454463750954141672437497425371168),(736,93091900318791571029205033),(737,37480722275684918933962796),(742,77380587593335930254500013),(747,1135039063399170220),(757,13503521126143398363182),(765,1148557006153965730),(766,8855473082259047522356),(767,1144046262788341966),(768,1080995317645164718),(769,1144046262788145326),(770,1144045712428351662),(772,14094442994026591232062),(773,549959783289143256090528917142545979940917),(775,968374535534575763),(785,23204115270283197293846955634385661327167973982273),(788,1139548160517701820),(791,631423776906279862148512399492),(792,9445818464106941358256),(798,1107991623957405874),(805,116011430297783),(822,74357940935341591244529842),(831,314470925933343350887830331423),(835,12953493637),(857,729663412976517241),(858,139102583701558),(861,77380587629368028023193768),(862,9372081033455854944439),(864,140754200363192),(865,2271904730338006202848682145497134),(876,1148555905367113890),(879,2576175539736601708340870654853168),(882,11843381719552337100862),(884,4685909879623765975069),(886,77682819061747089103364260),(890,1153060608667254972),(892,1148536116574019782),(896,864795044384989340),(897,1720444884026638398),(898,1445725306757038142),(899,7748766872050519959116362566647870),(909,16711999671),(910,131401304367238),(921,11806425149670295044137),(925,136904701411492),(926,3481897),(927,25994340227052891329839108),(928,1787965337157812228),(929,1121526065158439108),(930,1751958533056086060),(931,1823994134176776196),(932,945855437886095507),(933,9408668240540769550498),(934,126035128903311657187844116),(935,9335151509363719110844),(936,3514653),(937,3547445),(938,1139531116677685405),(939,8560329705974398263431),(940,626473225859519980254772060317),(941,3318029),(942,633902378470275652120437309614),(943,3481873),(944,3547409),(945,1769972931565568044),(946,3099179116718851145732),(947,3318037),(948,14093884498193834369118),(950,77078245444448234050519202),(951,11363577191111095369757),(952,4686035998006323879967),(953,4686036011203080994878),(954,3416349),(955,1866112920293351043608965686657036),(956,37783470270965980770877486),(957,3547421),(958,11806479192865823432752),(960,1747420847360221188),(961,896305396825784454),(962,3252517),(963,314474553374993101358482817084),(964,16711868600),(965,1040432129908023431),(966,299617157098853683939135225864),(967,421969742839352174943318742096617521856516),(970,3449129),(971,9445881522749001547966),(973,3547433),(974,16979329111),(975,1108013067185733795),(976,1783483730447679532),(977,13577312605488242360365),(978,1819512527466643500),(979,1842030525603495980),(980,14499618272979467206722),(981,14942340130748496445506),(984,7748456757111532191891),(985,3121461),(988,3456759802610970310560007358970267057571020804),(989,73753182904654541010337960),(991,3137847),(994,3547447),(995,76473782561670216291819677),(996,8191282214715092361360),(997,3252551),(998,1134987379641188476),(999,63477898215840277688793395428265082942),(1005,3547457),(1006,9408979015304142626978),(1008,16711999681),(1009,2454463747325593096465756769722385),(1010,756685010740740136),(1011,80273342496852),(1012,14610298737421724516418),(1013,1121514514514231428),(1014,75264155684695099590377606),(1015,1143994578694602878),(1016,9408979023553701462238),(1018,3416405),(1019,3514709),(1020,12953510036),(1021,11437512784544503603222),(1022,1139544862318411972),(1023,13909417040410885677094),(1024,115460348701911729182859374),(1025,1080944183911415920),(1026,1148557009912512744),(1027,963850593599782998),(1028,819735405523927094),(1029,127558852304982),(1030,114852565098911131306205244),(1032,14056855885013754445856),(1033,2292179711696774801765023678332960),(1034,3514721),(1035,80273342496864),(1037,810728206269186100),(1038,89767096033440752204529702),(1040,3449191),(1041,3481959),(1043,140204713124072),(1044,69521167673649961752740008),(1046,9445881522746383933623),(1048,37480722203628425615786028),(1050,299617157098853693286259228704),(1052,108203399286036679835312166),(1053,314473344264642967556124311583),(1056,13614165527149926465572),(1057,3481969),(1058,9408843898519966613556),(1061,124826092412252981700476978),(1062,419247152002633912475140212974032112369668),(1063,419247152002633912475140212974033521770502),(1066,15089914069593136472110),(1067,118209849516195),(1070,1117012568181407864),(1071,37782068102212808392048669),(1073,15790975927630359339028),(1074,11437373174605322559519),(1075,108206203191132585085124646),(1076,945894393560867997995703713830),(1078,3137845),(1079,8560329705973257527462),(1085,702640713217089569),(1087,13872496543863466238055),(1096,2454463750047115234808000911056925),(1101,70126220901799928511389858),(1102,4464580473187998277652),(1107,9408668240540568223906),(1112,309520675531379683284700364822),(1113,20771337609745775615891122542405337132),(1127,1396163716931960851),(1132,13245334269153927553118),(1134,309514329703691233527890755588),(1136,633902378470293669816944828578),(1138,2393581855892524201324165458182182),(1139,299617157098853693286393544736),(1140,299617156655956188533887336477),(1141,8191322731717166416004),(1142,118207298977924),(1143,9445872508949119860898),(1145,77078356151939224357576866),(1146,628947897750361596845895565510),(1147,89464680079549715785760804),(1149,2576175535806559587752570792615984),(1150,124826276857168573564903465),(1151,968382783885336742),(1152,114361021636750),(1153,1441187618040832017),(1154,93998668456996079970009126),(1155,14020097521897922011165),(1157,37783433390982034291671069),(1158,76171329727821077353644228),(1159,9408924972109419520162),(1165,5192928284428498061084938158391454),(1171,3568273057008844520987282489614878585668354080),(1179,8855473082259450224692),(1185,11806353092076256960529),(1191,77380661434359820882288802),(1192,2454463750954141672437497559515153),(1197,876598),(1198,1139540463667921060),(1203,14094708658021262041135),(1204,299616552193046385068060434461),(1210,80273342496889),(1215,7674768869354344947848),(1216,810733703222796349),(1218,963869836059918422),(1220,287221736372624968617094840352),(1222,14094388902452215595070),(1223,8892253978219175354504),(1224,860283745827127432),(1226,2150190453584585897409895756611588),(1228,1116972980930379896),(1230,9445881522749001294014),(1231,633902378470248625024578281678),(1232,14093884494344469831742),(1237,89464680084053315413131272),(1245,855786744209186958),(1252,140200014946470),(1258,1148550411634393254),(1264,127557309087889),(1266,140200686051494),(1268,140200686051506),(1270,74357498236005667501957255),(1277,963850594338021462),(1278,8120885332),(1279,1753209),(1280,2576175533993503016825790451154975),(1281,1507473),(1282,136347495620693),(1283,3383607),(1284,14093884498192760234015),(1285,3416445),(1286,7564052382712138514580),(1287,421971238626495623837783361260723659489286),(1288,10920940888539839766533),(1289,933445176853336168330711982121),(1290,1153061708313116883),(1291,945879886451055134943434170390),(1292,1148557009912430812),(1293,140202632470738),(1294,3383679),(1295,2576175539736011340463570250334263),(1296,314474553264204533479919493149),(1297,14430101663),(1298,10920940892388331790341),(1299,2576175539736601708340871393149008),(1300,101712879157288),(1301,130300450308180),(1302,136902486327429),(1303,8855419053362740609158),(1304,1000352269977598010409617891360),(1305,309519165960660268824102510624),(1306,869299742987010207),(1307,1724945185656176744),(1308,11363716799951167463444),(1309,3121473),(1310,9408979025203170083004),(1311,1157565308677881920),(1312,1157494381789249600),(1313,81919253839900),(1314,1139547611097530583),(1315,1148557009912398008),(1316,101712879058984),(1317,11363487112520941248532),(1318,89767206749933991480573990),(1319,968365188880334983),(1320,72541747994534427215929374),(1321,36572293687334791633207316),(1322,14093884494344268242999),(1323,1148519072331612319),(1324,421967749017621098016838501415330152333316),(1325,9887797135016103903245),(1326,9076843046387410722982),(1327,89464347848994209547993124),(1328,15827743316089871400992),(1329,14130642861308592652320),(1330,1139544861714432205),(1331,14899929223),(1332,14093884496543291547703),(1333,1148522370866495654),(1334,2629943),(1335,14056991010045139886135),(1336,140754200436920),(1337,139650325790817),(1338,1000352270494106844473351020576),(1339,14130714927699797540944),(1340,3023207),(1341,136905640345652),(1342,140202162569375),(1343,1153060609002799292),(1344,262470492037476332793191841836),(1345,1153058410180829368),(1346,139104663568436),(1347,968383332164452484),(1348,135256373649606),(1349,1121523864993988743),(1350,11806353092076122742801),(1351,1148522370933645490),(1352,1441256888481480736),(1353,140202162667679),(1354,127557107761288),(1355,3416373),(1356,9445872508949925167261),(1357,126035128903311657187844132),(1358,135254360244403),(1359,3449209),(1360,3088705),(1361,11806425149670160670752),(1362,4685968444011913281567),(1363,3383655),(1364,1144051206965936168),(1365,968371786755506323),(1366,116010826260646),(1367,9335052421375286984858),(1368,855771350375227534),(1369,1639378441399410732),(1370,1148554810553278648),(1371,101712879419432),(1372,75566055071188231870718099),(1373,1099010815800656077),(1374,132504104542374),(1375,309520675531348156986790510623),(1376,134155989696645),(1377,2576175539735826751410799137669158),(1378,11400650854583918886972),(1379,11806488200064071442464),(1380,77682671352606235182931997),(1381,11843332145867213127700),(1382,114852565098911131708653601),(1383,1212561),(1384,11806208974137992667153),(1385,14020088509750999482428),(1386,136901613486132),(1387,136901613240372),(1388,37783433305389451108974621),(1389,11437553318590417354790),(1390,136905708339384),(1391,1157562001888280640),(1392,38385793119740276106379296),(1393,314474553190408538990710325280),(1394,10921215642752396894246),(1395,2531625),(1396,12349317253),(1397,2629929),(1398,633902378470253114877692625053),(1399,11806488217657465503775),(1400,9445881522749001547998),(1401,38387896201690914952200230),(1402,7261870196599025378302320429162534),(1403,76171329727821077353693380),(1404,1139514621721690274),(1405,14130777986341454708796),(1406,11363716799950899028004),(1407,1108018014988288207),(1408,76473634987712128386293907),(1409,11437512784544503603238),(1410,11437553318590417379366),(1411,14093884498194371297374),(1412,14020097521899533074524),(1413,14020097521899197399100),(1414,38388006895662307465281567),(1415,1099008067021627588),(1416,11806353092076257116189),(1417,37783212016539602115731488),(1418,287221736446443471758726299680),(1419,287221736446443471758726266900),(1420,309521886338974364513270726688),(1421,1693419988264484917),(1422,114852565098911132782436397),(1423,38388006967726499579748405),(1424,129757942939685),(1425,9372031464715244544085),(1426,17181909176),(1427,277331515939624790701357154348),(1428,9002880406064719110308),(1429,139104395755684),(1430,2576158207669025284389225705693222),(1431,1157565308946219104),(1432,8117414171977157157004),(1433,314474553264218049226603929629),(1434,1157565308677881968),(1435,9076883579334148415695),(1436,76473634987712128721838227),(1437,9002839869819446468756),(1438,1157562009875103927),(1439,1720444882952634419),(1440,93696104915636158239940630),(1441,314474552304843223513463832608),(1442,77078245453459833969107103),(1443,136905574113464),(1444,292173496603584993958035767328),(1445,135254360342623),(1446,1157564208629153856),(1447,136904834941012),(1448,93696104744499372399837215),(1449,945882908765622199109221318703),(1450,1144046262788087982),(1451,135254628819103),(1452,7084252354570109820981),(1453,136905708339381),(1454,93696437024583479422476329),(1455,19647332212727234408218646),(1456,123314344747336099095494722),(1457,14093884496544566927454),(1458,136905372655799),(1459,2150128559605231334346751075393563),(1460,2576175540341064627155384631164976),(1461,3137895),(1462,136904701427878),(1463,135254360244371),(1464,118210789040275),(1465,609126650177158998776142250116),(1466,14093884496544566927422),(1467,314470321470415540720478142508),(1468,1071984270166646959),(1469,14093884496545103724606),(1470,118209647952019),(1471,12349399175),(1472,67),(1473,108203399286036679835312198),(1474,114852565098911130903347229),(1475,1121524412400402484),(1476,16711999672),(1477,756683909819277361),(1478,16912425077),(1479,1153060609606951100),(1480,981897982156251301),(1481,98967322140813),(1482,1040435979876753589),(1483,1044962121102721159),(1484,101167351193639),(1485,111225861386506744800010288),(1486,1080943079768596521),(1487,11806208975238309740589),(1488,1080943081043664937),(1489,792725353370058887),(1490,1139516821281816738),(1491,37781330218939061262123040),(1492,8855301925678172479529),(1493,14093884498194169970750),(1494,633902378211998707192077582498),(1495,9445872506202152796324),(1496,1130537662727880868),(1497,96718677764131257546350633),(1498,77380661375799826956173471),(1499,98966516703367),(1500,77078171589914098054824056),(1501,1148557007630377119),(1502,1212551),(1503,140202162667727),(1504,9150589481488032718968),(1505,11437553318590417379350),(1506,16040779983),(1507,886403456061535570322036416582),(1508,1107991623957405877),(1509,1711506404651393084),(1510,14020088509750529458235),(1511,9408965508355497582782),(1512,63473212919793457863606151971569352748),(1513,10921215642751927107592),(1514,9408979020803647135934),(1515,1157565308946088000),(1516,93696104699460627078701094),(1517,14020088509750529499195),(1518,108203214755541699262603271),(1519,9298163434072474353694),(1520,11437841578103627202598),(1521,1720514703551979614),(1522,14093884495993535733819),(1523,11363433064927097757716),(1524,1148550411634622679),(1525,108312969494662),(1526,1022575349041176426090307477557),(1527,134702322122836),(1528,14430027871),(1529,14429184071),(1530,12349513875),(1531,14093884494345342009403),(1532,8043748802220791185540),(1533,7674561686727914750087),(1534,118210453495943),(1535,4259615214973086965939501976721855834537443372),(1536,257511175503540295367743766536),(1537,118211594346631),(1538,8744625990132632584365),(1539,38387453479834795660148768),(1540,9335169515514481582200),(1541,139650191532151),(1542,9150553446643297149048),(1543,1099010816069132484),(1544,77078097884006443927306402),(1545,1144016018634088512),(1546,14899929159),(1547,1085494518219407496),(1548,1117025213370474616),(1549,314474553190408538990576066592),(1550,61147003104704681136571173945312116802),(1551,23204081800105265377149633694205162588985182560297),(1552,136905574113449),(1553,122408425186410819356295234),(1554,119688342092277903713206338),(1555,14093884496544365264951),(1556,1004420922860011550),(1558,136901613322292),(1559,923346788416626824),(1560,1085473625552068770),(1561,9297978721614351212598),(1562,108202698242201285109932073),(1564,77380661434359818600587426),(1565,1044949476517675141),(1566,127557107327109),(1567,15503966423),(1568,1044948926292172936),(1569,77380144857966263838302384),(1570,609136625549358428175966994566),(1571,1085495066833854599),(1572,8855482103757121126536),(1573,127557309087877),(1574,255035295425001063863829135382),(1575,633902378359595187678180262094),(1576,1040453574143000708),(1577,12987449133546267705376),(1578,2039977),(1579,77380661420849022000152751),(1580,633901773896676362166604251298),(1581,1148554810553671912),(1582,1144046262788169902),(1584,11437445232199360462895),(1585,93696104915636158038458375),(1586,140202431144134),(1588,14020088513050138124341),(1589,106389051217826614702506001),(1590,12349243537),(1591,12349513861),(1592,77078356138405333248000157),(1594,7084369465202650300469),(1595,9187519004480523124904),(1596,1121531563522007224),(1597,1121523315238158504),(1598,17114800321),(1599,111225344855152483302244369),(1600,950348591616041092),(1601,16712122552),(1602,12349218951),(1603,14093884491596093440062),(1604,115457101755155197662339103),(1605,968378385771675814),(1606,135805256892580),(1607,14905446628856175190060),(1608,756691059061342248),(1609,1085495067438268552),(1610,1148550411634622662),(1611,136905037242564),(1612,2576128490155799620174094440783916),(1613,136905171460193),(1614,121510666297500),(1615,1148557009912316094),(1616,1099002567047020649),(1617,140754200477940),(1618,17114833145),(1619,140204713058524),(1620,6457121613859492298888),(1621,135254830178519),(1622,990895282651799685),(1624,981897982156128310),(1625,9335174033410109112488),(1626,1148545463832297679),(1627,1071984270166999255),(1628,1116998272919437460),(1629,1153060609606951132),(1630,1135026966690889852),(1631,1286277),(1632,93091568137790504300855325),(1633,127008023134406),(1634,8560239617486827618436),(1635,1044962121572974728),(1636,1157562001754292308),(1637,10537279621),(1638,1071984270166909094),(1639,135254360342735),(1640,140204444647665),(1641,1080990362929848399),(1642,139104932782273),(1643,16711688340),(1644,9445818464107209818161),(1645,140754200461543),(1646,74355505694857298419654719),(1647,292173496603584993957834391574),(1648,1116979029250982008),(1649,1114133),(1650,11806208975237504303121),(1651,14093884498192558989367),(1652,17181909238),(1653,11363757332347545362452),(1654,1507497),(1655,1153058410181042407),(1656,17181909223),(1657,1507463),(1658,1035947774888738918),(1659,122060220784775),(1660,11806353092075787255839),(1661,136347495702615),(1662,1157565304919687264),(1663,1139543212446990500),(1664,16711999669),(1665,1022576860013929463193736241193),(1666,140754200363189),(1667,13245334237813953413158),(1668,93091568047714663261249556),(1669,1044953324808372359),(1670,9445881516150320914622),(1671,1044962120297414791),(1672,1032478869355378396349382189109),(1673,11363716799950899027988),(1674,1855549574849921128),(1675,77380144857966262831538351),(1676,134155922120837),(1677,1212425),(1678,11806488200064943972400),(1679,114362498449541),(1680,127558516908165),(1681,15680241429891399680048),(1682,136905574121655),(1683,1135039063399170237),(1684,1000352269977598010409483690016),(1685,111225344864159681416273961),(1686,111229993457177055105392681),(1687,2535600817613557656686692804059165),(1688,15503909011),(1689,981897982156013608),(1690,968375087236456583),(1691,1144036914724708510),(1692,2039991),(1693,16712007863),(1694,96718234970215894344867869),(1695,8080619758073603588243),(1696,1148518522240155807),(1697,1148533915738488991),(1698,11806479192865823432736),(1699,119860593524820),(1700,99515802632276),(1701,1144046262788145329),(1702,14020088505352482988085),(1704,111225344855152483302383633),(1707,14905446628856040955950),(1708,6198808639032118452264),(1709,711647912471830561),(1710,1144036915731349662),(1711,92367097700392),(1712,1098979476296196244),(1713,136350716928040),(1714,106115624263846),(1715,7600927857562304512143),(1716,14020088513049064284205),(1717,139104932995287),(1718,15385147558008279416877),(1719,131957436235919),(1720,16711606420),(1721,1337635617702314088),(1722,11806208975238309601309),(1723,13872514559911377379369),(1725,139101979517073),(1726,9335178535360133824573),(1728,1130538761300140230),(1730,138005219885271),(1731,1153061707239112815),(1732,1067480668794552456),(1733,9003056067342384005256),(1734,86321663098976),(1735,1148554810352263394),(1737,1148557009173881015),(1738,626464157218677831915835392145),(1739,15938558905564990767164),(1740,9371648620262064889941),(1741,111225344837137533896097839),(1742,93091568245876895357747245),(1744,1139538264241578153),(1745,7084410015749225414812),(1747,3023169),(1748,11363739317949035880468),(1749,122610379227292),(1750,631424986976148929156377723039),(1751,16711999657),(1752,135805256630405),(1753,9445818463007429730480),(1754,126456051982423),(1755,111225344864159682556985361),(1756,11806425167262682431505),(1757,115457101755155197461012511),(1758,9408979022452780179613),(1759,127007553257608),(1760,21103786620225480697445307646606786604),(1761,1153060609606656157),(1762,8855247895680609230900),(1763,77380587593311189900599458),(1764,124826276857169123925016614),(1765,73753182904654541010378920),(1766,9335151509363181977757),(1767,11363577191111229612061),(1768,1121522763334656102),(1769,16711606408),(1770,14093884489946221633567),(1771,500946821961624773695481621470613831303213),(1772,314470925933343354736255344681),(1774,75262347457872778935148598),(1775,73753182904654541010305069),(1776,36573843258874080027451412),(1778,132505782591621),(1779,3099179117818564100100),(1780,1157564208629350464),(1781,9371765736939972976680),(1782,114855037223830736656498795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610518,get4 s2610518 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610518 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c54682891131 0x64c5c980351536 0xcbc60f8b230c46 0x252c4fc867909c2) (w 0xc1c17f8a45125e 0x27dc4e182bb0b46 0x29cc60984bd096e 0x55c2b140359366)) (q (w 0x3041eb41578a7e 0x36fc1ff40318062 0x1bfa1ffc00300da 0x287426e8ce708a2) (w 0x1f4400f80cd0082 0x2e9c58b8cdf09de 0xa645708c1b076e 0x19dc1b786930d8e))) (q (q (w 0x5c467244ef866a 0x188e4c08a328ac7 0x1b9e5638c230f49 0x16d2488c5cf1b65) (w 0xfbc00445b582fa 0x2ce425f4a7397f2 0x1aa46d085671036 0x1a0429f8d190eae)) (q (w 0x12fe2ba8dc50bfa 0x326c29f8bc511e9 0x181c2b3c3f30d3e 0x29222fec9470aea) (w 0x24f42fe893f0af2 0x2a1434f86bf104e 0x181c08784bf128e 0xdbc10644bf8aea)))) (q (q (q (w 0x260457d8ce6841b 0x1d5e6168ad70bfb 0x31da4c0cd391261 0x161c692853f1842) (w 0x97404f4a858cfa 0x2c8e652894895f7 0x328a59cc5a91225 0x24dc2274bf98e5e)) (q (w 0x2a9c50e8c7b127e 0x1a4c1b783b90fa2 0x12fc591894b059e 0x35ac4a2827103a6) (w 0x2e0a227c949021e 0x28742568b7507ce 0x301c3e884fb154e 0x2d8a5bac68f0772))) (q (q (w 0x1ea46128b838d9a 0x377a3e5c7df0f96 0x13e429d85c30b3a 0x11c423685bb0f96) (w 0x28744218d2b0c2a 0x24d43e887d7154e 0x12fc2868a7b1282 0x35ac4a2827103a6)) (q (w 0x252c3478949021e 0x299453947cb9646 0x13ec2ce84ad1956 0x237c320853b16c6) (w 0x1a7c591894b14f6 0x304e4a48d6b128a 0x69c1f38a9d05d1 0x2e0a54ec5590aae))))) (q (q (q (q (w 0x11b41108a810dce 0x20f4695861508e2 0x24d46098a9d154e 0xd8c347869f1282) (w 0x12fc5ba837306d2 0x9c459183bb1296 0x25240878d6b128a 0x11c411085c28dcf)) (q (w 0x21d44218d2b0c2a 0xdcc3e583bb0dce 0x24fc49b8b7506d2 0x9c425f894b1282) (w 0x2c8c2278931128a 0x113e4a4810f1ad6 0x2c8c22785930acd 0x2ce44a4810f1ad6))) (q (q (w 0x2524087869f14f6 0x299c27d8b2c889f 0xdbc49f87eb035e 0x244c06c80df0d26) (w 0x16a4567893118f6 0x5f44508dd31106 0x29ec227817b0b6a 0x251425f869f1296)) (q (w 0x25240878d6b1646 0x113c5fc8932889f 0x2524087869f14f6 0x6bc596410f927a) (w 0x113e2bc868f06de 0x2bd2087c10f1271 0x363a25fc7c51042 0x24e22b3ccef0ca2)))) (q (q (q (w 0x1e2449d85b5896e 0x1b9e27089388ca3 0x15723e5c67d19a1 0xc144a347eb87ce) (w 0x1b9e373810e9143 0x1bfc43c84bf10e5 0x19444a344bf8d26 0xf2a328c93d1142)) (q (w 0x11021e5c59b08fe 0xf2c12f81db0326 0x9fc5d28dc69143 0x24d60b8883a84ff) (w 0x2cda154c2a90191 0x171c60749378d52 0x25261e68b089283 0x24e2233c46715f5))) (q (q (w 0x280253dc93d097a 0x285437c4a018a12 0x2bee1b78c268df3 0x1f3a584c69f1955) (w 0x1f3e2ed8aa7143a 0x1e1e33786890f0d 0x23ba591cbdd18c5 0x1bca59bc731174a)) (q (w 0x198459cc6f70c3a 0x2dd63298665196e 0x2e0e28483750e05 0x114e289851908a5) (w 0x30e213fc73104fd 0x1a944704bdd8d4a 0x1c945ee48e18e4a 0x2fe653984ac97bb)))))) (q (q (q (q (q (w 0x15ba607c3e70aad 0xfcc29f858904ae 0x17fe2ff86030d52 0x251a609c0650815) (w 0x2fac206494794f6 0x306e0368c8094f7 0x111260fc4151a6d 0x1fc2610c3e1010e)) (q (w 0x17cc28b87f18d4a 0x16162c289368be7 0x330a49bc6a51821 0xa9c1724c1187fa) (w 0x2fcc2ae4c258d5a 0x21a2615cd03184f 0x81a434cc871732 0xd0c59842078cde))) (q (q (w 0x313a13ec27d050a 0x96c57843438dae 0x2cc6368871918b2 0x180a5ccc36f1285) (w 0x100c39d4c2d84b6 0x16740f381ed0ade 0x29ea0f3c69d0a7e 0x9320f6cd3107e6)) (q (w 0x12c2114c3130452 0x19142e0424d880e 0x216c3a98677163a 0x182203c8531416) (w 0xe1c4dd4a7b8902 0xfdc4f64285850a 0x30b42b543878d56 0xc7416382dd0732)))) (q (q (q (w 0xba24ddc2a10d56 0x1aac0e28b7904b6 0x4c55d89ba963b 0x21bc174845f0626) (w 0x1a14150853f0d56 0x125433082050022 0xb1a4ddc4970186 0xc4e150831305ba)) (q (w 0x10f42eb8aff0025 0xafc55dc54b0a8e 0x1aac18e8b950692 0x198410286850a7e) (w 0x15aa18ec497092a 0x30c18e83131376 0xc4e342853f0d56 0x1d245ca82c11575))) (q (q (w 0xc6c36a86db062e 0x1aac10283130cd6 0xc4e34282a10a7e 0xc5e4b583351151) (w 0x151c11a80db0595 0x14fc0e282110342 0xc4c00886850542 0x151c2e48c2c8637)) (q (w 0x19ac10882c10e22 0x30c58e82e905ca 0xc4c00886850542 0xc6c2b5886f08be) (w 0xb2a18dc6ab0a7e 0x1a140d08547046a 0x8d458e8210846b 0x14fc00883130636))))) (q (q (q (q (w 0x14fc1c340118542 0x1f9c28688068627 0x26fa18dc0110626 0x12e44cc431d93fe) (w 0x14fc690831a8dab 0x71c69083d68637 0x1aac2b58569031a 0x2faa2b5c0110a7e)) (q (w 0x175c57b8547070e 0x1b6433584990832 0x1a14150853f0d56 0x15ac2f6831b0022) (w 0xcc1c383d48637 0x14fc0d082350a96 0x8d600886850542 0x151430e82ef0da9))) (q (q (w 0x1f9c40383d511ea 0x1aac18983d7083a 0x15ac00886850a7e 0x14fc69082350636) (w 0xbbe00682a1163a 0x27b2189c4231005 0x175a18dc6ab07fa 0x151c00483490bde)) (q (w 0xcc5f583e50596 0xd26342853f07aa 0xd242a581a311d9 0x71411a82110cda) (w 0x1aac2b785690f3e 0xc6c00886850542 0xbbc1f9853f05de 0x241f282088023)))) (q (q (q (w 0x26f2104c6850346 0x2ca211ac91f1356 0x1a141c283410342 0x2cec45383a88343) (w 0x162400842ef8542 0x2474286891e8023 0xd065ce8ba88637 0xba62b9871305d1)) (q (w 0xd2644681711191 0xe164d7850d137d 0x94624684db04a1 0x1d8c1e883d317d9) (w 0x86c2f588370f52 0x130c11e860d0862 0x2c2c6348bcb08a2 0x2dec37f83b50d62))) (q (q (w 0x28743e9885310d6 0x1a243d78a970ea6 0xcbc363866f0dba 0xe1e1ff81a4847b) (w 0xf54189858f0819 0x11fc20843a987ae 0x55e2c3815687a3 0x68c16382a30845)) (q (w 0xe22151c2c30d0a 0x166c4ae4389801a 0x86c37043d38b8a 0x2c2a1fec333076a) (w 0xdbc19a83b51476 0xa641c08af2883b 0x126613e80b0891b 0x2420afc25902bd))))))) (q (q (q (q (q (q (w 0x19ec25140918cf6 0x128e392882c84b3 0x55a26dc69f16b5 0x1c9c2b341578aa2) (w 0xc60c580308acf 0x29920c5c5131611 0x1a4c52a456b8d02 0x80e34982028adf)) (q (w 0x7920d0c38b0341 0x1cc447741e5963e 0x3ce34c80f28ae7 0xd822f5c67d0d75) (w 0x16ac2e143618a3a 0x170633b85c08a3b 0x2ed22e1c5170df1 0x63444d45ef801a))) (q (q (w 0x183633b8a9a831b 0x1f3a336c68b1499 0x358417746998d1e 0x1aae34b8b2285df) (w 0x129a35dc6971659 0xbfc3ab44a78d2a 0x1e60b580788dab 0xa520b5c6ad1539)) (q (w 0x19dc27542959702 0x2a4127809e89d7 0x16ac6f6409f8162 0x93e1ef89408153) (w 0x1b6635383991759 0xe261c4818f0731 0xe664d3857b1239 0xf5c1ec81291011)))) (q (q (q (w 0x1b2426186e28253 0x2242e784448db7 0x82c300876c8113 0x2f640ed46f9840a) (w 0x16241f1854a8e23 0x14fc2c48a5c8eaf 0x21453d476d8d52 0x28744c6862c8f3f)) (q (w 0x2c643e885750b76 0x19bc36383b711ce 0x1f3e0bb8ce48f53 0x184a401c50d134d) (w 0x200c4db482d8a3a 0xfd469f83d69007 0x1a7c674483794e6 0x226e14c8b1690df))) (q (q (w 0x3f401280db0f99 0x2e6a3e6c2ff0202 0x2a844a148a78af2 0x12dc4e748ed8d62) (w 0x76c139805a91df 0x145438c405b83ba 0x1a6c39a48f58dae 0x2bf419b85ae9283)) (q (w 0x23bc4d8495d8ce6 0x26ae25e89b0931b 0x18dc47249bb939e 0x1a3450986b10c72) (w 0x36c5b94637835e 0x285a472c2a101c6 0x1f344fa49ed8702 0x1e6c57247cd9376))))) (q (q (q (q (w 0x1ac45508562942f 0x1562526c36d0d1a 0x10722efc5df0356 0x16a220ec67509da) (w 0x24f22d4c69f0cfa 0x2a2466846e78dce 0x20546294a558d3e 0xf7c3ec840914bb)) (q (w 0x251413883b90b3a 0x1944499893d14aa 0x16a448986e70d5e 0x146c45f817506da) (w 0x24cc27d893d108a 0x206a204c6af0ca2 0x214034848117f6 0x2e1c2074069983e))) (q (q (w 0x2804577846b04e2 0x1a422988bf02ea 0x17f434f8b6f00e2 0x220c37389390cea) (w 0x339c43c87db1732 0x24f4204894b09f6 0x1abc3288933021e 0x1a64c085a91226)) (q (w 0x1543ec8a5d0821 0x30041dc859d07be 0x25142bc81af04e2 0xdb41f98cd1127e) (w 0x244c3738d391262 0x211403484fb0b52 0x24cc28d88bf02ea 0x19f449e86af0ca2)))) (q (q (q (w 0xfd403887828813 0x21e43ed8b9888a7 0x2b5c2298ce71106 0x24e433a87890daa) (w 0x13ec03484091296 0x24cc087893d11be 0x244c37386af0ca2 0x114c25640698b52)) (q (w 0x1f6c5cc88830813 0x24f446f8ce710f2 0x1a435786511266 0x19f42ce86b90892) (w 0x2b5c08786dd0d3e 0x17f62d489130f12 0xf6453983e31b15 0x32ac33284951836))) (q (q (w 0x237c25683f51436 0x167433e80690d3e 0x12bc1ef8cc48ca3 0x22fc0c58a73197e) (w 0x252c2fe850917e2 0x1e2435c84490ca2 0x1b7446f867d0b3a 0x16a434f893d021e)) (q (w 0x11fc61d406980d2 0x8c421c8386821f 0x1cec64b8af7121a 0x24ec2da893c870f) (w 0xdbc588406980d2 0x31c062866a8893 0x31e3668b76818b 0x287434c8bf3190d)))))) (q (q (q (q (q (w 0x1a603489468b53 0x1d122dac64b0485 0x69c3b645fd86d6 0x19ae2ea84648ca3) (w 0x1b562bd8c151425 0x1a341b6817112a1 0xd0e20f834282e3 0x1c42373c6c715b1)) (q (w 0x6a60d487c50f36 0x1c46069833b1b51 0x1a2226c44d0aad 0x138c4d8434f869e) (w 0x196c17682ee8e77 0x3b43b2465b8ca6 0x1d1666f801f01d2 0x1a23b2c5171771))) (q (q (w 0x304418940118022 0x206e5e38b628f07 0x26f4422c4b71359 0xe9418289cb0f12) (w 0x220e4c689c0874b 0x269a1a1c5110685 0x17240c248bf835e 0xe461df8a350722)) (q (w 0xefe2e087b31ad1 0x92246fc33b1139 0x9042f381b30476 0x259c124491386fe) (w 0xdfc12085e70366 0x92625e89ac8483 0xc4a498c3a513de 0x24ce69883f31826)))) (q (q (q (w 0x32fc07d80650625 0x1a942888caa9273 0xcec2768ac49277 0x272a388c6730e22) (w 0x33cc18949319262 0x20a249ecc6f17ea 0xc4c1538d31092a 0x20a66798ced004a)) (q (w 0x24421e6c3cd040d 0x12416f4287850e 0x202e2c7880a9223 0x1ab442b81a11791) (w 0x68603489ff05d6 0xbae27084e91151 0x34498838b166d 0x215e3ce89b48717))) (q (q (w 0x18f249fc5731261 0x17143dd86590cce 0x684156859b0d02 0x24c449f83530716) (w 0x6840dd8abc8343 0x34498893f174a 0x7c627281f08343 0x255c4aa84b712a5)) (q (w 0x1df451d8c6886a7 0x36bc63d83528717 0x180c10087ba86a7 0x2b1c6ab8a748c07) (w 0xfcc1f1890c8c7b 0x175c3dd493f8a7e 0xd4e38d83528f77 0x170a1f2c3e50011))))) (q (q (q (q (w 0x2ab21fcc5f707f2 0x170e3c18423038e 0x2c2a38dc0711ba5 0x13cc6a347838f66) (w 0x187c62e494589e2 0x95c0248947881e 0xd4c1678b6d0fda 0x12dc4e8494b8a7e)) (q (w 0x340403449519386 0x79c0de894692cf 0x33a46418c7b0eda 0x25442c983f302ae) (w 0x26cc1a982cf0d3a 0x332c02e83d883cf 0xcbc675494781f6 0x260628d8c5092a3))) (q (q (w 0xa524c6c0c502d1 0x2c1415c82958082 0x1a4c3e287531786 0x280633c829906de) (w 0x21ac3e282951785 0xdbc28f803f1616 0x284e19786790d26 0xa6416a829505a5)) (q (w 0x1f141db8175052b 0x3b42c14a558fb6 0x28045e182b50572 0xb3c1e787c50ea6) (w 0x252a2c1c6790532 0xb3c34e808f16aa 0x33c42c3853f06a6 0x1b0c0fe8b26811f)))) (q (q (q (w 0x79c1b7896e83fb 0x3140b246c386a6 0xc665871c94bb 0x29724c0c98102ce) (w 0xd4c167867d0a7e 0x1c2c38489810d3a 0xab45c48157007a 0x1c84464896f0df6)) (q (w 0xdb467889671303 0xd4c1b186c312de 0x26d2361c7e1031e 0x1f44503886518f6) (w 0x1c344e789810efa 0x161c6788157104e 0x9c45c482ff00d2 0x25bc16785671396))) (q (q (w 0x63c37d83531242 0x55e6d787e10d86 0x1b74303873519e1 0x7522b3c1570fc2) (w 0x11440fe41d58532 0x339c37f84c30862 0x21e458586e103fb 0x1a433b81d510d6)) (q (w 0xf3c34e855116b6 0x24844e386c3059e 0x1b1c1a986931b5e 0x55c0f387e112de) (w 0x55e2b389cb0b1a 0xcbc261cb5b00d1 0x159c4e5858d02ae 0x55e3f0896f0d3a)))))))) (q (q (q (q (q (q (q (w 0x26d41a982cf18f5 0x36bc0ab89cf0f3a 0x2f2c0fe8c6882af 0x75443588791616) (w 0xb3c1e786930d8e 0x14020fec677065e 0x1b2c58182d50166 0xa6416783cf0c76)) (q (w 0x25b4286896a8acf 0x164c5ad83868b1b 0xe1e29f867d0d3a 0x25b40ab84b712d5) (w 0x36bc1a982cf18f6 0x19dc4b346c38fc2 0x1c431080b08d97 0x55c33e8c9b19b6))) (q (q (w 0x8ae1158dca8c43 0x1c45ad80b10526 0x1a7433e853f0b0e 0x188436183ab1b5e) (w 0x18861b781fc8527 0x2d6c093861d046d 0x14fc33e869d19b6 0x36bc64d81278b0e)) (q (w 0x8de36e829302ae 0x2632149c3c9172d 0x1cd438587090e1a 0xd4c16785470c3a) (w 0x326c29f86c30756 0x2d6c33e8cdb02ae 0x5a230ec69d0b0e 0x79c08e85150e1a)))) (q (q (q (w 0x28741ef855f1722 0xad411887af192e 0xfc41eb8193034a 0xa4c622871d0c3a) (w 0x2d6c0348299065e 0xd4c167869d19b6 0x1b0c1d5818f1b5e 0x161c29f867d0dba)) (q (w 0xffa28ac1571936 0xc62283f107c6 0x1a7429f85870a2a 0x8dc6d78353059e) (w 0x187c66d42378d96 0xfc60ab8c9b0cfa 0x1c24386804d1319 0x1cd45b687ed0e16))) (q (q (w 0xe1c66d8b5b0802 0x161c64d845b07e2 0x1a7411b867d0a7e 0x55c6d78353059e) (w 0x13636e86c30756 0xfdc5b68ba31891 0x161c29f869d0792 0xeec4328a50846f)) (q (w 0x22f21f8c7db0f8a 0xdb43e988d11546 0x151c0c98b150c1a 0xfc44358d4d0b76) (w 0x2ae405584d51ab6 0xc4c23384010806 0x1eec11582370fda 0xcbc1c383df07c6))))) (q (q (q (q (w 0xac438587090532 0x2d6c39a807d00d2 0x1a7466d8b47024e 0xeac6d78353059e) (w 0x14fc33e86c30dba 0x2ae0ab8c9b0b0e 0x1a43b881fd1179 0x363c0f3836f1a02)) (q (w 0x154429f80ab0c0e 0x1b0c0ab8daf06a6 0x136365804d0dba 0x1c2c384870d14b9) (w 0xb3c34e8cdb0e6a 0xd4c36186dd0756 0x55c64d853f0cfa 0x2ae02688c71a02))) (q (q (w 0x181c6c7862103cd 0x49e36e83530aa2 0x151c2b385bb0715 0x64c0cb8195140e) (w 0x2ecc5d38b170fa2 0x2ac138836d02ea 0xcbc33b8127137a 0x161c68080690532)) (q (w 0x247c4dc867d0a7e 0x55c6d78353009a 0x38407e404d8d86 0x2a1402640ab85fe) (w 0x1b8c2b384ea809b 0xb3c1e78b131a9a 0xa6458b8ba7003e 0x2f2c54b87d1140e)))) (q (q (q (w 0xcbc1db87d31416 0x2372093c6dd0cee 0x2cc076812709d2 0xdb458b8ba7003e) (w 0x5d433b8299065e 0x13441388828167 0x180a093ca850b0e 0x2e6444441e784b2)) (q (w 0x1a745ad81e683fb 0x79e2c3853f0cfa 0x1cd2096c12d1979 0x117c096856b049e) (w 0x326c63d8cf11296 0xd4c167867d0a7e 0x1b0c1d581571b5e 0x4b60938593009a))) (q (q (w 0x30b455781610a41 0xd4c16786d3018a 0x336c20f81e70dd6 0x964047825d0cfa) (w 0x14fc2c38b5b1106 0x49c026869d025a 0x3160ab8c9b1b5e 0xffc5c980a7090d)) (q (w 0x306c1ec875707c6 0x352c12e80c5092e 0xfdc4418259011e 0x1a7466d894b16b6) (w 0x1346d783ab031e 0x106420f86c3024e 0x161c29f867d025a 0xb3c63d81571936)))))) (q (q (q (q (q (w 0x2cc2026cdaf06a6 0x2ac034408f8e42 0xfdc1e4840c8157 0x245c6ac892c818b) (w 0x4c0078a2e824f 0x55e3df8afa825b 0x79e2fb851715e1 0x4b2115c5bd1845)) (q (w 0x19ec04686f30992 0x4b2046c6d10e42 0x6e211bc4f109e6 0xc8458b41b98642) (w 0x1b1c0ab8bc284b3 0xce46ce86e082af 0x4ac15b42b18cee 0x19dc14c84ef1616))) (q (q (w 0x1254257412b866a 0xa641b78b1686a7 0x1a7c24984b0870f 0xf260d788f68717) (w 0x2c0a1f8c3650bf9 0x12dc48e43ff8f8a 0x24843c4845f923e 0x119e1d586af1452)) (q (w 0x119c243c4bd1255 0x13ae2338d62892f 0x2472147c28f12fd 0x2482277c91f0972) (w 0x357c49044eb89d6 0x3332290c92b0a2b 0x17642db455f8b1e 0x17fc2318c3e8acf)))) (q (q (q (w 0x345c38b45878b6e 0x17346d145938bea 0x21ba2e6c6d10e2e 0x324456745f78e4e) (w 0x2204241808500c2 0x245c0bd817d113e 0x195463c406188ce 0xd8c6f5856505ee)) (q (w 0x2474270806115c6 0x1dc41978677117a 0x24bc34f8467122e 0x136a030c92d0bee) (w 0x18603080690b32 0x15965498661189d 0x1adc20884390e85 0x24540f2892f189e))) (q (q (w 0x248c35782f71492 0x10542338917009a 0x1f943c483e11252 0x198434f84ad07ea) (w 0x125446d8c1b0cca 0x180e2ce8a948bfb 0x12ba30eca490f11 0x22c22fec69f0bfa)) (q (w 0x22f40ba836d0166 0x79434b892f1526 0x1e2417b8a49122a 0x13449186af125a) (w 0x2ce4948467122e 0x12542548c1b0c05 0x24b446d85fd0166 0x19dc3a6406180c2))))) (q (q (q (q (w 0x38607080688953 0x34ca030c06108bd 0x1a22fec18b1446 0x1abc30e42ab8556) (w 0x22f423389170ee2 0x180e49680610bfa 0x29cc30ec5170959 0x2ca30fc8db1a66)) (q (w 0x17dc030861f0926 0x117c030c603125e 0x4ec11481608167 0x8a63278bb08277) (w 0x242c0bd8645162d 0x1a222fc677065a 0x4c47542f985f2 0x1a22fbc00f0012))) (q (q (w 0xbfc034435786ae 0xb26164806885ff 0x1a2166c2cd00d1 0xb2c03442c7858e) (w 0xb0e16180688597 0x1a2301c68500d1 0xab407340e581ca 0x36e06d806881cf)) (q (w 0x1a2071c0e300d1 0x1a0c03442c18582 0xbf617e80688c3f 0x1a2176c2ed00d1) (w 0xab41af42a18542 0xaf615e806886bf 0x1a20cec19d00d1 0xab418441a38346)))) (q (q (q (w 0x69615681a48613 0x1a215fc2bf00d1 0xd64034435b86b6 0xc6618c806886b3) (w 0x1a2310cb3b00d1 0xb84034464f95f2 0x1a0e3a5806885c3 0x1a21a6c34d00d1)) (q (w 0x2fbc03440dd81ba 0x1a7663780688d0b 0x1a235bcb7d00d1 0x1d2403446c39a92) (w 0x1b865fa80688d97 0x1a2375c2ad176d 0x7ac03446878d0e 0x139e273806883d7))) (q (q (w 0x1a2380c2ad0e01 0xd1c03447099392 0x1c366828068868f 0x1a238ec2ad1965) (w 0x6dc03447499a42 0x1d2e1568da2836f 0x1a23a6c2ad1971 0xab431144db89b6)) (q (w 0x2a615680a88c47 0x1a2177c2ef00d1 0xa8c03442098412 0x1df63e680688547) (w 0x1a23ddc8e500d1 0x261403447bf927a 0x1a632d80688f9b 0x269a156c2ad0b99))))))) (q (q (q (q (q (q (w 0x33022e6c9af009a 0x1943e6465b8532 0x1f8607e87cd8202 0x166c20747ed85f2) (w 0x1d5e29f875690cb 0x3d41bb837d0f49 0x600087470ed6 0x77207ac1950565)) (q (w 0x7762bc85db103a 0x175a3a3c379141d 0x151c21e8d27180a 0x2f23b5c659191a) (w 0x12a43e940bd8ce6 0x1d84052481d9546 0x20e631d88388ec3 0x24ca437c5031b91))) (q (q (w 0x1bd2463c3f31a3e 0x24244fa8a410fba 0x203a46ec3ab0df6 0x2044483480f91fa) (w 0x6bc5a1481189d2 0x23ae17682cc91cb 0x214a47bc33512d1 0x25da254c6b10952)) (q (w 0x28dc64349339262 0xb4c3238c34927b 0x216c42887c5154e 0x216c3cd88a09297) (w 0xe64450c1af0d62 0x23c4337890f134e 0xe66395868d03a6 0x1cac478894f1361)))) (q (q (q (w 0x145c6a38399135a 0x26b447889370a22 0x1c521ccc9b30d4a 0x1b5e35286d70a22) (w 0xce40ed821b040d 0x14344774207832a 0x193432e82c88437 0x19d419d8b848593)) (q (w 0x6bc34b894a8e2b 0xd8c6c3855c91df 0x23c642888ef154e 0x3f408080d913f5) (w 0x5360a68b02926f 0x6b60d680ed05ad 0x53614c814d05ad 0xf7c2e3859b0a89))) (q (q (w 0x37c06c84169297 0x253e33d8a3c882f 0x259e14c832d19bd 0x25524bfc1af0a3d) (w 0x27044da897f1a76 0x26dc62d872d1386 0xc144b686b9009a 0x222a35cc91f0d7e)) (q (w 0x21ac3ed8a8d0e36 0xcbc33b84e10dc6 0x268c4bf89550d8e 0xa7426e471b923e) (w 0x292c2e081b1144a 0xb9c5ff83af040e 0x1eac31e860b0a56 0x282c50e8b530606))))) (q (q (q (q (w 0x13643ed879b0ea6 0x216c42988510862 0x15ec35883cd0f0e 0x26e4347871b137e) (w 0xcbc33b891f1306 0x12f44d141b18d8e 0x6c44db804d137e 0x166c6f284108363)) (q (w 0x19146838838840f 0xebe4118838853b 0x176c1e6c7c1097e 0x12fa26cc36f160a) (w 0xada26ec1af06de 0xa641978a130f06 0xfc43c0460b89c2 0x3543a98a5515fa))) (q (q (w 0x1c6e62a89be8c7b 0x1bc411b80f10695 0x26fa078c6d10dde 0x33444df46f19a72) (w 0x1e0e0f188388f03 0x2d223c3c69b1905 0x33a44df4823865e 0x26fc4e187210576)) (q (w 0x166438e86b89303 0x6bc4c084d9137a 0x1344db86f112aa 0x24438d891f137e) (w 0xaec2cc86b88123 0x26d404889c10362 0xaee4df871b0cfa 0x6bc3c98d1b0469)))) (q (q (q (w 0x1344db871b123e 0x17743bc4981937e 0x14dc6a686e31a56 0x2ecc551836b0a66) (w 0x281c50588430fa2 0xcbc33b87bd0f82 0x2a8c3208acc930b 0x1cf455387d70d56)) (q (w 0x346c3dc82350f22 0x2bf42e080cb003e 0x26e454b8a0b19d6 0xa640d7832f0cee) (w 0x270415d89bd130a 0x26d438d891f0122 0x260c4df804d136e 0x1eac3bc84c68d57))) (q (q (w 0x17742de80bb0172 0x186c0008c8f0ea6 0xec0ca8ceb1a56 0x14cc29685370036) (w 0x2a8c11a83c90196 0x1f4c3c9883f1302 0x2c0c63082d70d56 0xaec4de8271130a)) (q (w 0x26e434b81af0532 0x26fc02689b71306 0xcbc4da871b123e 0x255201dc0911382) (w 0x26fc01d80919a72 0x1c740d889c08077 0x19f43c086b91386 0xec2ba8579137a)))))) (q (q (q (q (q (w 0x26d44df804d136e 0x1f8201dc71b123e 0xee4df803b05fe 0xec4b683050f99) (w 0x25b44df8cd7137e 0xebc3e040b98076 0x6bc1e683bc8177 0x27040c986e68363)) (q (w 0x1674641872f0ed6 0xec4b68305164a 0x19f414c8607136a 0x270a11ac9bf0172) (w 0x25b41828235156a 0x8d64df867d0076 0x2a5c15b8ac91649 0x8d41b183bd0f7a))) (q (q (w 0xec4b683050532 0x2e44d180d30cf2 0x1344db871b123e 0xe944df8091137e) (w 0x2464df803b12da 0x26fc01d83a512d9 0xec212896c846b 0x24dc45542bb937e)) (q (w 0x25b44df83050122 0x8ac36f40918076 0x222c139847516d2 0x13841df87a50122) (w 0x6c40eb83791346 0x27042ed86c70cee 0xaec394872f1386 0x260c4dc86970532)))) (q (q (q (w 0x15e401d896d136a 0x26dc38d891f046a 0x255405c89bf009a 0x10e42eb403b8de2) (w 0x2e61318d9a8123 0x315a115c5891a1d 0x20c430d42358e56 0xaee14b8a8e84c7)) (q (w 0x34221bdc50906f5 0x298c6dd43af8ce6 0x131e39685ea879b 0x2e2a047c69b011d) (w 0x83452480e118da 0x1abc69c891503ca 0x282c58584ed113e 0x247433a876910e2))) (q (q (w 0x14de347887e841b 0x29242ebc0e101f9 0x24ac1068127065e 0x19d436e89170a6e) (w 0x1da44398a9f123a 0x119c43f892a824f 0x1da44398a9f024e 0x49e347891d0cea)) (q (w 0x322c0868dd70541 0xd8c6f5836f008a 0x206c0d3823f0c8a 0x210c5f28b630e06) (w 0x1d4c5538a1d1b92 0x14dc42d885110b2 0x247449286710aee 0x1162ed868f0df6))))) (q (q (q (q (w 0x19043478aa702d5 0x1c0c6f5836316c6 0x43648f86fb0bb6 0x9b415a821f0c29) (w 0x2acc30a420d8656 0xae401083ad093a 0x861068199056e 0x1e1401080cb1ae1)) (q (w 0x8343d387a11066 0x4343d787f3107a 0xd8c1b98deb0556 0x16cc32286350c86) (w 0x1bec4928b630e06 0x11449585db0d1e 0x8648e821b123e 0x247c0228d391255))) (q (q (w 0x13ac48b891d0436 0x8841da410d824e 0x17f20ccc26d0c2a 0x2bbc45e859d0ad6) (w 0x227c42a80aa841b 0x14e455984e31066 0x248410683b10c22 0x24942dd86f70cbe)) (q (w 0x1a0448e821b123e 0x83618f8199125a 0xfbc1ef84c11a65 0x136c4f08411124e) (w 0x11c4236859d00e2 0x24842358919124a 0x184c30a8b8b0762 0x247410d891f041a)))) (q (q (q (w 0x19e431e8d12841b 0x2484588889f0156 0x247410d8925041a 0x6cc3ed81990ea6) (w 0x43448a8deb0d76 0x21d443b8843102a 0x1a3c37d802110f2 0x245c022892b0bb6)) (q (w 0x49c10d891f09d6 0x11ec4f04021923a 0x220444f84530716 0x1f6c3a98db91b9e) (w 0x24546f58c8710f2 0x1e2449082f709b6 0x11449580210aea 0x86c48f84eb122e))) (q (q (w 0x1bec48e88db024e 0x11605989208043 0x14840108929098e 0x18603089208043) (w 0x145c28885d11a65 0x2cc047831b1432 0x236c6af892b0cfa 0x864908021125e)) (q (w 0x39604080e50289 0x1482086c21515f9 0x860108923009a 0x16ca030c4c700c1) (w 0x49e593841b08a2 0x1d8c32087df09f1 0x6663478bf70dfe 0x1994106c69f095d))))))))) (q (q (q (q (q (q (q (q (w 0x1454495802109f6 0x8427d820c842b 0x299a106c5151256 0x4d4486421f89f6) (w 0xf8c2ce867d145a 0x29cc0138d88826b 0xf8c3a181350a96 0x1254249821f07b2)) (q (w 0x1842ce8215041a 0x236c28a892b0cfa 0x13bc010c02109f6 0x184022892a80c3) (w 0xe1a010c0210636 0x1fea022c0d3065a 0x121a030cb030082 0xc2209ac91d1a72))) (q (q (w 0x8360368ae9145a 0x1f945b7869f0e99 0xd44184420d841a 0x33dc07f821588b2) (w 0x33da106c20d00ca 0x32446798065042a 0x167426d420d841a 0x8dc539820c842b)) (q (w 0x35ac10a84f109e6 0x247c25e892b0166 0x247446d8135096e 0x11209ac3ab0042) (w 0x34e410a89150cf2 0x5ec18d8487123a 0x247409a889f09ee 0x329405940218042)))) (q (q (q (w 0x844978d5f1256 0x8424b89168043 0xd2a010c921123a 0x11fc2e58a990b26) (w 0x4d63a9865a8167 0x19ec4cf8c9d011d 0x1a7c02687210686 0x1dbc3d98714841b)) (q (w 0x1fdc24e86490c86 0x14344d9421f90c6 0xc0401042219386 0x21740268cf4847f) (w 0x1d7438086f28557 0x25409043018da2 0x81418dc141014e 0x2fc20c81a5044e))) (q (q (w 0x2fe04281450282 0x8160e1839d1915 0x34ba113c6c91019 0x30cc4a943518cde) (w 0xbac39d88b886e7 0xb6616c89528717 0x821cec3e3198d 0x370c1af419d833a)) (q (w 0x804105808d025a 0x7cc4ce8c9f11ea 0x1c8434d86d1009a 0x7ce357803a811b) (w 0x87a105c0971951 0xe043b9421f81a6 0x7ee0fd802086bf 0x1a1c17c86e1102d))))) (q (q (q (q (w 0xec617c8788875b 0x321c38185671389 0x10661fa84ad09f6 0x106e21e84390815) (w 0xeb4228c2f919e5 0x194c33482c6875b 0x11ee25e89a688cf 0x1b0a243c4bd1189)) (q (w 0xbe403280fd097a 0x12f44a943ad875a 0xea44058312892f 0xeb417c81008753) (w 0x131e4c88210875b 0x13ae67986e11331 0xec41d6868705f2 0x119c25843ad8fda))) (q (q (w 0x1d92025c0ff0096 0xbe407e43b18ba2 0x15d458789d885f3 0x7860ec81e1035e) (w 0x108a233cd39135d 0xbe407180db08a2 0x108e4fe89ae85f3 0x12e41d683a51409)) (q (w 0xe9421182f9075a 0x8217cc3ad05f2 0x1a84641406380c6 0x108e18284b712ae) (w 0x114625b8c7d13a1 0xc146798d8d01f9 0x12dc02689c48973 0x124425c88ac89df)))) (q (q (q (w 0x31540108579094e 0xbe425b84230532 0xe9422884ef0bb6 0x1d440a681328847) (w 0xec182878888a3 0x1572211c6af0846 0x176c2bc876916d6 0x12e63c4803a894f)) (q (w 0x108c18286af0436 0x108c66a89b08847 0x23f43d744ef9106 0x13bc397842489f3) (w 0x16c50882b8884b 0x1ebc1f588cf0e8e 0x21bc25389050f22 0xa6433b8b810a06))) (q (q (w 0x176c0d786c7097e 0x269425c80210af2 0x109418283ab15be 0x31541d282f91352) (w 0x34e44a986af0b9a 0x16e1828b250846 0x1142182c59f0041 0xe963d787b7140e)) (q (w 0x273a0fbc1f70041 0x34c41d443eb91be 0x4d44d243a9893e 0x2af4010855d104a) (w 0xd3c18f89570ce6 0x95c2ec8355115a 0x23e45d285f1138a 0x2af408a413587ce)))))) (q (q (q (q (q (w 0x2e942f88257026a 0x1db44e2411591f2 0x56a09ac9cb0aee 0x306c57f834f952a) (w 0x163c47c8665099a 0x109617686828847 0xdb416986390d61 0x1e7458d83ac88a3)) (q (w 0x25ba1d6c8530d1a 0x6bc34683ad08a2 0x56a1d6c8530f7a 0x1e9a228c5190a26) (w 0xedc1dd836904d2 0x33821b4cac710aa 0x289a253c05b19e6 0x379a25cc5bd09ca))) (q (q (w 0x5ec00a44bf803e 0xbb407e4015902e 0xb943268620899b 0xa844888049072e) (w 0xd266ad83488093 0x21ec44681771159 0x9c16484e7068e 0xbb407180f900ce)) (q (w 0x205a033c3ab031e 0x3e403480490f62 0x1260c782ed01c2 0x36c00acc850029) (w 0x22b40bb888d099a 0xeac17688c90092 0x5443d404980ce 0x19c17680e101b6)))) (q (q (q (w 0x56176804901fa 0x5b40ba85d71159 0x4b200ac2ed002a 0x28d2024c5110a2e) (w 0xa140b380a70106 0x32b4404805d012a 0x19e11988e306aa 0xc240818c851011)) (q (w 0x2642034c0670466 0x1740b181670272 0xf5c2ca804f128e 0x1a7c25684af1996) (w 0x20e119867b011e 0x32c412983fb00a5 0x25c042805d02ce 0x3946ca81451012))) (q (q (w 0x20c034835b01c2 0x1d54471823300ce 0x105c02e899080a7 0x5740a0813d0696) (w 0x8a437b4067810a 0x2fc37a87370cf6 0xc47180e10276 0x10e42418095014e)) (q (w 0x1740428bfb086a 0x584089827901f6 0x146c02e8095014e 0x14646588067010a) (w 0x2022034c8e30eaa 0x105c09e8ccb0222 0x32c404288e300d2 0xc6a034c7550a32))))) (q (q (q (q (w 0x36420b811301ee 0x9f40a28141078e 0x214033806906aa 0x1d5447185191962) (w 0x44c09c84c680cf 0x14c0b1816700be 0x17447186b500ce 0x17602e80fb012a)) (q (w 0x37c040820b1b29 0x8cc029880900de 0x238c02e86b500ce 0x13cc2788cb080a7) (w 0x17e34087fc80bb 0x2662003c00707a9 0x82003c00712ea 0x1a9431740678b4e))) (q (q (w 0x20628c8cf680d3 0x2d72041c00d0ae5 0x16c405440958d26 0x29e3528342812f) (w 0xa3a054c6a303cd 0x145c61f40bf8906 0x23e33d808e81cb 0x8d207cc675044d)) (q (w 0x1b4447041038726 0x4e62bc85de8227 0x196a09dc2ed0f75 0x34628413d8cf2) (w 0x5761f18206828b 0x2e2030c68d00c1 0x1346e840b98af2 0x59e10786f882c7)))) (q (q (q (w 0x25220c7c5ab164d 0x109c2fb41e78d12 0x2f60b680bc840f 0x24fa105c6c716a5) (w 0x1a3c40d420f8b12 0x8a634989ec844f 0x772078c00d01e1 0x1a2449e41dd8d1e)) (q (w 0x9e60cb8a58846b 0x90213ec68f1225 0x1c8c15642418d2e 0x65c08000850b) (w 0x153a10fc33b043d 0x1a243d4428f8532 0xb261838020855b 0x169401043078d82))) (q (q (w 0xa0e14180208637 0x82145c28b0041 0x168401043438b16 0xe4e2c88020868f) (w 0x8217ac2f50041 0x9ec010428d851a 0x7be0f7802084f7 0x82037c06f0041)) (q (w 0x1ac010407580ea 0xbce179802080d7 0x820f4c1e90041 0x6f401041bb8376) (w 0x7060e08020837b 0x820cdc19b0041 0x6fc010419f833e 0xbf617e8020837f))))))) (q (q (q (q (q (q (w 0x820fcc1f90041 0x74c0e7402183ea 0x72e0e981ca839f 0x7320e4c1d30391) (w 0x74c0d241cd83a6 0x7d60e98290834b 0x6920e9c1d30611 0x1d0c2a582318462)) (q (w 0x8c42a242918cfa 0xb2435f42318a96 0xf1e33e869f0613 0x10321eac4db0522) (w 0x19c20643fb80ea 0x1c1eb842780ea 0xa4221ac313001a 0x2664003843507b6))) (q (q (w 0x12dc403400792ea 0x205c3f3800709b6 0x26642cc89751332 0x15a2003c31312ea) (w 0xc4c2f6800d07ae 0xc4c1c987ef07b6 0x82148c7ef0d46 0x2421ebc2830336)) (q (w 0xbcc17240918c4e 0xd843e443db8d5a 0x25c21b0cd410742 0x84221ac04d00b6) (w 0x29fa13dc28304f6 0x24245fc44839bd2 0x353220fc41f082a 0x1d9420444c789c2)))) (q (q (q (w 0x13be4fb84cd9af6 0x36e464489f5112a 0x20f43ed8a1d1a8a 0xdb40ba89091092) (w 0x64c1d182b889e7 0x69c0da80210f42 0x2d4412f826d0642 0x1d4c67c83b718c2)) (q (w 0x5d433c87db0f8a 0x9b61b682990d2e 0x131c64484ef13e9 0xd1c136886b10f2) (w 0x265c4f1890900ea 0xef45368cf884db 0x2d42263c36d04e2 0x185c3e88555140e))) (q (q (w 0x11d413a8d511b72 0x13cc263826d112a 0x23fa136c69706da 0x33841fa84ef837e) (w 0x13ce179807501fe 0x1a2283c46d0a0d 0xe1454984b3092a 0x34a21c2c9f51212)) (q (w 0x32fc45b450d9596 0xa021c2c4e3070a 0x10e16b8b030086 0xa0603a8067081d) (w 0x2b228ac72315d9 0x1532023c0b1008e 0x692056c443005a 0x1534222822f005a))))) (q (q (q (q (w 0x4044888006805b 0x18e03180068887 0x36400344458202 0x1fe40128bfd0a33) (w 0x2d2c1af452185e2 0x12b229bc957139e 0x1bfc27d8641181e 0x28745538381046a)) (q (w 0x1a2433986b110a2 0x34d428c42358bb6 0x1466012810101fa 0xfcc2ff845b1895) (w 0x27142db81c10752 0x15f42bb813500ea 0x1a09ac6070aea 0x17fc22d82931896))) (q (q (w 0x1aa42db85890a7e 0x34c437d829387e6 0x15161f1840c88b7 0x116c2c783f30305) (w 0x13142118c508a9f 0xfcc698845b0a9e 0x2192211c8f90d52 0x12c41688c1b08f2)) (q (w 0x2c522a7c8f916de 0x64c5a6831f0692 0x171467f8cbb0dee 0x3bc18f81408acf) (w 0xf5c24782b10116 0x6d468887531416 0x22b443c8871034e 0x1c44173848d0aa6)))) (q (q (q (w 0x159c4e786c706be 0x196427d8d5d099e 0x153c25681870c9a 0x11e424283e302b6) (w 0x1d41408427152a 0x19cc34481470df6 0x166c21189c5130e 0x22e1c08299134a)) (q (w 0xe04045857b025d 0x108c4e286730d12 0xb4460d8c928117 0x255c3568b710962) (w 0x51c37d859b0116 0xc7c09f408b91f2 0xaf402582a281df 0x2b3c446404b9396))) (q (q (w 0xb0c17e857d149a 0x2a4c4ab88c90096 0x272c35286690542 0x2712025c2f912de) (w 0xf240ed812f8ca2 0x1a34358885b0f36 0x64c4ab857d04e2 0xb1c16582ed05fa)) (q (w 0xbe44b789cb0096 0x232428d85ee8097 0x216c3ed873306da 0x4fe34689cb1aee) (w 0x255c09f82fd0f7d 0xd5c4e78739084a 0x1abc47c831f06b6 0x12a09fc2f912de)))))) (q (q (q (q (q (w 0x12e338813f0c06 0x3094547839f0399 0x1940038d31054e 0x4fe07f806d00ea) (w 0x69c151cd1b03bd 0x1ac442d879b04e2 0xbcc2be89c50d16 0x14844b789cb027e)) (q (w 0x322c15389388563 0x19aa15ec2b1073e 0x2efc108815b046e 0x322c32a8669054a) (w 0xc7c1978363139e 0x1abc47c88350772 0x1ac442d87db1276 0xd22161c52112de))) (q (q (w 0x24e456784950f62 0x199417484ac858f 0x1a9426283f30cd2 0xaf434582c285cf) (w 0x9c42be82e7138a 0xb1c4e5813f05e6 0x119215ec52112de 0x231c39c84370696)) (q (w 0x15841f0841b0e2e 0x306c4a38c4902b6 0x71440b86610ca6 0x34c426283f301ca) (w 0x23e415e82dd0562 0x24ec29086a50d5e 0x8dc23241c5827e 0x1c5c41a8739063e)))) (q (q (q (w 0xb744e286010d16 0x25bc35781c3038e 0x322c0af8a4e8387 0x145c0ad841b0386) (w 0x19843298669128e 0x300c1fa806514ce 0x9c416381c50016 0x25bc09f82f30afa)) (q (w 0x1a9447c85211276 0xeac3a6400b9396 0x19b42b841c38d5e 0x27141f38273035e) (w 0x1546988b6f111a 0x3ec49c8acf047e 0x25bc4e586a501fa 0x2e00589570386))) (q (q (w 0xfcc0728c65069d 0x15f42bb8075138a 0x2c02541c38aea 0x272c0e189a50ce2) (w 0x7a45bf400b93fe 0x8040d2854c8097 0x16240e2c1cb07be 0x285c42d41cb859e)) (q (w 0x1a2c1ef86b10a9a 0x71c4b789c504e2 0x12c0e589570a42 0x194c4e581c3034e) (w 0x106c35284b10cca 0x12b428b800f152a 0x12e1fa80651276 0x12040d282010139))))) (q (q (q (q (w 0x106c1ef840b0a9a 0x199432984b30397 0x145c00786a50962 0x293c1fa893b095a) (w 0x21402341e980ca 0x25bc0b8888d0902 0x255c679823f03de 0x2a5402581e907b6)) (q (w 0x23243348517001e 0x12cc49d84b1095a 0x37c07083f500ca 0x272c0e1800b1b1a) (w 0x269433889ff0d4a 0x11e08b82a88017 0x9ec316870b0c65 0x1c24a8a1b008e))) (q (q (w 0x104420b83e1087a 0x23e454a847f07ea 0x2dba025c06700ea 0x23e4003893b14e6) (w 0x379414041718d4a 0x23e40b8893b14e6 0x5c64ff800b0096 0x24ec140847902b5)) (q (w 0x27fc025817107ea 0x306c43241718016 0x29cc5df847916de 0x70e35288f902b6) (w 0x27142bd868b1141 0x9bc15141e987e6 0x15ec67e866d12de 0xf9c30381e9035e)))) (q (q (q (w 0xfcc4e283f5082e 0x7a647c8453111a 0x20d41a48d431525 0x25bc4e7832f04de) (w 0x255c29085150e12 0x2234345857b03d2 0x23e41f98453138a 0xe24144815e83d3)) (q (w 0x74c070415f9916 0x306c05f894719e6 0x40c526896e817f 0x255c05f888d013a) (w 0x10fc0038a4f02be 0x306c2bd840b07c2 0x61c46489c50cd2 0x2dbc4ea84b1095a))) (q (q (w 0x70c23f81e914fa 0x1abc47c81711276 0x269433889ff0d4a 0x19944a5409d8016) (w 0x2fe35284b10ca6 0x20d41a4851b06c1 0x25bc4e7832f04de 0x139c345857b05b6)) (q (w 0x223409f85210a2a 0x105c0e781cd138a 0x2fc1fa83f308a6 0x12e35288f90096) (w 0x2a4c511849302b5 0x57e23c8280817f 0x24ec0e1417194e6 0x19c4005809d0096)))))))) (q (q (q (q (q (q (w 0x1ac2005c9ff134a 0xdb444d404b91de 0x2d445368bb2813b 0xc141e341c386da) (w 0x32fc24a8006839f 0x70c4648a930966 0x272c4e78697035e 0x34e43e5872112ae)) (q (w 0x271434d8ce9042a 0x273402d896f009a 0x3fc5458d8c83d3 0x7a41648075060a) (w 0x36b2144c00b139a 0x18740ad42a39b0a 0xaa649d88f914e6 0x1254031c06b00c5))) (q (q (w 0x273a035c4b1152a 0x15c0bf42b1994a 0x1d8c3d0877f0746 0x1704675836b06ca) (w 0x1ebc551873303be 0x271c4c387d10f22 0x5fe138832f0532 0x9e415a8ae70791)) (q (w 0x233c1698c6106ca 0x15e40e1817f140e 0x19d414c81af065e 0x255c26189cb0592) (w 0x16743e58c83134a 0x1a6c09189c71a72 0x271414489b50d2a 0x273402d896f009a)))) (q (q (q (w 0x2c4e682b10016 0x1eac075828e8017 0x89436485bd0fd2 0x3ae19786770dc6) (w 0x12a20bfc36504f1 0x5fc1e442898ce6 0x1cf416988cf18c2 0x1a5c3d787b5140e)) (q (w 0x25ba0bfc1af0532 0x214c24882f911ee 0xa3e338868d0d62 0x306c158c5891529) (w 0x56c69888f9098a 0xaf61f9893b01ca 0xee403d8271165d 0xc7c19687db0c3e))) (q (q (w 0x1a34358896910b6 0x27fa161c36d02da 0xaf602689cd057a 0x1a041d682fb00f5) (w 0xb1e14c857b17ae 0x19c4163828f139d 0x25bc17c80d30af6 0x19944a58dac851f)) (q (w 0x146c1ca86610ca6 0xaa414788c91526 0xa3e4e286a512de 0xb1e2bd80d31bc1) (w 0x38c05681a3006d 0x306c03483e1058e 0x2fc3298665092a 0xde47c8a930966))))) (q (q (q (q (w 0xd444e782c30551 0xa3c01b88c906da 0x19c44e2857b0d16 0x273c170807a806f) (w 0x2d41a8870f0ca6 0x9540e683630afe 0xcfc18c84e7059a 0x1bec47c82ed0e12)) (q (w 0x1a944e2857b0d16 0x1a64ab82a9082a 0x17a056c66500bd 0x7343898c8b0cce) (w 0x10ec0568c030486 0xeac03d86ef050a 0xaa423f85cb0b26 0x239a056c6a50da2))) (q (q (w 0x27142bd868b0ce2 0x322a05ac8ad065a 0x2b42c98655039a 0x1a94391847f0b96) (w 0x272a05fc6d10552 0x194c60142558b7e 0xd8c39180ad017e 0x22b41968255016a)) (q (w 0x19c44e2868b0af6 0x2d62768288815b 0x2d1205fc32d01a6 0x232428d83a117aa) (w 0x273c36880ad02da 0x1a2c4568069017e 0x1a64ab89c50af6 0x273c276833b0511)))) (q (q (q (w 0x1bac0e682571b26 0xbc44f280d3027e 0x255c034896f05f2 0x27fc345857b006e) (w 0x27144d2800b115a 0x209c01e4037857a 0x1a6c2ce8c8319d2 0x21ac5698c34807b)) (q (w 0x1a63d78753154e 0x17643238be1179d 0x281c553855d186a 0x4ca056c1af0d2e) (w 0x25ba05fc16d16ce 0xdc4e6805b007a 0x146c50a40378016 0x273439c89ff1526))) (q (q (w 0x1a6c1648adc807b 0x19845e28c4e850b 0x27fc3528a930a36 0xf64e68739007a) (w 0xf4142c3050509 0x15441d580370c0e 0x1c9c183403d8dba 0xaa40878a86851f)) (q (w 0x2a4c53e84951836 0x23e414789cd13fe 0x43e01b8067006e 0xf6087803d1395) (w 0x1a744ab80cb1bc1 0x2a4c3348a5701fe 0xcb444e8956851f 0xa3c17e82f301a6)))))) (q (q (q (q (q (w 0x8344e68075150e 0x2a4c28d8a7d092a 0x43c01e89cf10ae 0xdc00588ad11f2) (w 0x83617980fe807b 0xf6464803d1349 0x43e2bb810f1395 0xf408782851399)) (q (w 0x149201ec8c9006e 0x29f2087c3f70382 0x1344e689ff07e6 0xf6464803d138a) (w 0xa3e179809d12ad 0xdc154c0750201 0xdc33c80d3051e 0x2c456803d02da))) (q (q (w 0xbf4154403d934a 0xf601e828f806e 0x22b401e832d051d 0xdc03a400b8016) (w 0x25bc11f8100807b 0x2e0058037007a 0x13ec228835f1191 0xf60058586806f)) (q (w 0x30ac147c23f0551 0x2a9c01e89c50bb6 0xbe433986b110a2 0x272c09a89d10d12) (w 0x2c4b7805b139a 0x13ec0d383c4807b 0x2a9c50e88691002 0x271468a82bd8bb6)))) (q (q (q (w 0xf44ab82f10846 0xbe433989cb026a 0x25bc02d89cd0d12 0x2d201ec00b13a2) (w 0x32c03a89a50af6 0xfcc4e287f90202 0xcec17889d10d12 0x273400581a1139e)) (q (w 0x22b401e860700b6 0x2d64b782f90a42 0x192c4d283631441 0x2d425684b109f6) (w 0x1a2417c81a1139e 0x2c4e8805b139a 0x22b4356803d0c0e 0x310a05ac96f0a42))) (q (q (w 0x2a5422842c388c6 0x2744045859b1192 0x16c4e682f90016 0x12b4032803d12de) (w 0x108c4e842c787ea 0x22c4e842db8016 0x273417c803d0016 0x114216ec96f00b6)) (q (w 0x196416e88c91296 0x205c2568b6f0c9a 0x60e163803d0306 0x294a16ec59b0079) (w 0x7ec0d3819319c6 0xbe411f828b03f2 0x12a11fc05b139a 0x19cc11f804b8af6))))) (q (q (q (q (w 0xf400589d10d12 0x273417c80b512ae 0xb6c4e2896f00b6 0x8fe16e818307ce) (w 0x19cc11f804b00e9 0x255c00589d10d12 0x16c4e682f9016a 0xf9c16d89c512de)) (q (w 0x1102025c2dd0306 0x12bc01b866d17a6 0x8c402f864d139e 0x15ec1f382f9007a) (w 0xa3c0d7805b139a 0x27144b7800b13a2 0x15405a895705b6 0x125416e81830806))) (q (q (w 0x8fe163806d102e 0x1104049c0930349 0x8fc32c8b5714e6 0xf417c88f900da) (w 0xa3c16e818305b6 0x274402583811192 0x25bc05a89570016 0x9fc08a862a8097)) (q (w 0xfac5a680830b8a 0x3ec0658d8d115a 0xf417c88f90096 0x15ec16e8183058e) (w 0x271405a8957051e 0x25bc02d89cd05b6 0x25bc02d89cd13fe 0x7e4152827a807b)))) (q (q (q (w 0xf6a025c2f307b6 0x36c4ff8817037e 0xbb407f82a101c6 0xaf42a789ca816b) (w 0x3fc4e2813b0af6 0x1a2447c82ed0022 0x456356800b13a2 0x363404584191395)) (q (w 0x158c44680fb08a6 0x1ac4456885b0fb6 0x108c4e2857b017a 0x23241ba868911f2) (w 0x19cc01e800b13a2 0x13ba08ac1150277 0xbcc0804183950e 0x328208ac115037f))) (q (w 0x205c01886b107ca 0x58454b804f10a6 0x47c1d784b1199e 0x19543338669054e) (w 0x274401e8689052e 0x19cc3568b570016 0x18c1230196 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150148362716445149295238034014212),(2,77078356160951919358484642),(3,9798992004),(4,119860593524869),(5,2089056),(6,163),(7,119860593524871),(8,15503646772),(9,119860593524883),(10,100609676443681),(16,8560081975006121230376),(17,120958896808069),(18,1507461),(20,13221953669),(21,66498447197157976588894352),(22,4949492319301976595413297862713385),(23,108312969576589),(24,35726856497684467577283018302438154269),(26,139654150996065),(27,4523509717491118054415734651224119),(29,14362280022),(30,786496),(31,4685909879624235917343),(33,28317910111544479158702226548901871791285265907716),(34,314471831963494670816973684765),(35,945858736622305427),(36,1148549861341847756),(37,596757224566015142690764685352),(38,2040039),(40,9076694405056833142919),(41,76472675477760281395994678),(45,2040001),(46,9335047910076594757686),(47,139104396001476),(48,11437526295343385714695),(49,9799016488),(51,16175145000),(52,51343966925626357035674394081697914921),(53,9076843037589908275240),(55,9731907624),(57,1116968032187777040),(58,1122344),(60,386578382959305066761281567924922548912145),(61,9445881522748867059900),(62,77682782190751096734187585),(63,262466260059102798556430442500),(64,118211392823431),(65,139104395731132),(68,72845898136035275568423069),(69,596752086003840255688073191455),(70,631425893781194083677647396917),(71,9408979025201693687970),(72,1135037412252459180),(73,5152328796552643804226143910273065),(74,11437553313092724973609),(75,1711473419906539573),(77,8191282197671789592710),(78,287221736372633977464543240212),(79,62871743390167550533894278),(80,9445872497402972487837),(83,9445881515601102069975),(84,9445881522747994726607),(85,16711393332),(86,68626567915882336072864278090709655593),(89,5192928284428645743150858201481373),(90,6752120887053914636328),(92,13577312601638340780073),(93,11474428817081627369510),(94,38387859353240412939870237),(95,25942836127355921462632722268036149248402267545620),(98,9076843046387410567303),(99,314473948543080836582510903340),(109,10000425012),(110,968361341596360756),(112,10537312308),(113,10000310324),(114,140203236450511),(115,702643465285042229),(117,2329486769000774954205589980249645365086154984430896513028),(119,990878240020267069),(120,5192928284428498160190521594863773),(121,11437373169107428777991),(122,11363464594522804396052),(124,1711436583985127484),(129,9408965512754818982063),(134,93091568025197764837515309),(135,1071984270166253608),(137,9408979010357816729762),(138,1022653932798421501450323435616),(141,9039904516195933970589),(146,77380144848943670346965168),(147,34894767849227302456351525277814587190979089252396),(148,7932829615108083712054),(149,7708078258839841491549495354630173),(150,131956026753228),(151,118204345876519),(154,9371914329892374519904),(156,108203214796074095909134377),(157,945851175606618499709508427817),(158,11363577188362450542621),(159,1148536114828992660),(162,127008492937348),(165,1032478867289171909012273487901),(166,93696104699462275607814171),(167,9445872506202152952006),(171,38388006954214600514904086),(172,134705074331846),(173,119860593524832),(174,132505781993605),(175,132505044303912),(177,136901479866470),(179,631424986754742959876469121207),(181,7261635009754919196802422227656802),(184,72845824380585278170218536),(191,6267544374017579297857590547357737),(192,3456759799952514301659015063176339587286056964),(193,532369834232653785539399417896),(194,633902075796053850299794063534),(195,16846086342),(196,9445872508950931800237),(197,136903896260767),(198,8560329699926749085863),(199,33853944744784538091667500),(200,139104396042404),(204,4259929638372505564529667108835480893705797676),(205,11611185192),(206,11073388584),(207,11074052136),(208,1139516820878729328),(209,11074052148),(210,774709854475821097),(212,1072091741169988442425332670500),(214,93696104699460626541699079),(216,314470019275912664308439752745),(219,1148557009374953524),(220,17614339910880350967769306588158156806),(221,100617059360808),(222,127005338427432),(223,12282036264),(224,127004801294376),(225,2535593388460282881308258346516511),(226,40546241089627125861854137062999367721),(228,819750800901324841),(229,332153145329201821091750545996763101569065),(230,1035923583015108649),(231,16711868456),(232,1035927981732978822),(233,9150449853405432553513),(234,8782575547291691768124030245576745),(235,4686022490505305563183),(238,314470925933361357588751745032),(240,402935533451752783364038463569854342660104),(241,279808000370424893023302664236),(242,38388006967746290789048373),(243,38388007003782237519675484),(244,9408807837831472611369),(245,1112492474402897972),(246,8560329699923728597126),(247,128105521225768),(248,2576175538225075449395465035399212),(249,16711860310),(250,7084346957107567919145),(251,8560118003803140194344),(253,8560118009300698333224),(254,792325151158059392655660867625),(255,307041168638452088749129302044),(257,1720444884026351671),(258,7932924208295196221575),(259,999918978473771212),(260,9335070434673411792948),(261,945882908765635709908103430191),(262,100615247167528),(263,9298258023415591657605),(264,102266259734690),(266,16711868468),(269,8322211925),(270,307041168638452088749129244700),(271,309520072064697645889489379357),(272,139654957023358),(274,1711436585126035516),(275,945894393560867997995703713862),(276,115463853326531619520241686),(277,127006747459719),(280,73753035303663857673084969),(281,999920074226901139),(282,4361032538129263103672664084357151),(283,1139542661952815261),(285,108210298305266000844955695),(286,765085332285368784425711026229),(288,1052364497245899770231578312751),(289,122060220809399),(290,15237542063728671211558),(291,122060220588179),(292,131949516423265),(293,140204713058492),(294,1108013615867904137),(295,134156593717453),(296,15385147559110341468186),(298,39879294337298429996709227182044815392),(300,287221736446438968159098896404),(305,500916249433725888358710319855722331242540),(310,22655672922455104412610670184452813390708142940191),(316,51509734987502575441508606129801043986),(317,1085469776657268776),(318,8620910540316525224013882622099503),(319,1139543209829343394),(320,132505111412776),(321,132503030833192),(322,17114800168),(323,9445818460806594437293),(324,309521584181288437595578474516),(326,132503030603816),(327,1581096),(328,8523053361275547402280),(329,1144046262251348114),(330,6287839156976330528628998995689493),(334,314473948506191866878059012134),(336,12282388532),(337,631423777828923345247898419359),(340,1507368),(341,981897982155620454),(342,40047212550011432054132979680590397472),(344,127007351947400),(345,1387141674136010772),(349,1148522370933645363),(350,8377167536142372381234372583161959),(351,103916265316404),(352,101715899752500),(353,9445818463006825767088),(354,314473344338429959794820833318),(356,16711622696),(357,9002857882567748780084),(358,1107989974287310900),(360,9372053993164111397022),(364,819740900598718518),(367,104465954168998),(373,85770296369245),(374,12416639028),(375,74357940782199960312643636),(377,12416639016),(378,136901614297128),(380,1581108),(382,12415565864),(383,16711622708),(384,2854842515468004562997050579441383273061908533),(385,14093884496543895789647),(386,16712015912),(387,140754200363048),(388,1121531563521933352),(389,307041168638461097597651427356),(391,7932969247590541836447),(392,14093884491595690663998),(393,131951194325124),(394,8194407950801318875095517702299680),(395,864776898751397949),(397,136905372803112),(398,16644751446),(404,14020088509750529450013),(408,11806208965891655467037),(411,262463237855265752723526688774),(414,14020088508101261893661),(416,1080969473349263401),(417,15638257704),(418,9335137974922451017890),(419,1908776),(420,86871082803233),(421,1139514621251829917),(422,1098979476094623796),(424,309521584181288422752305537053),(425,135254830145683),(428,139100905906228),(436,1012731670886960647221872500768),(441,1135007168165814326),(445,14093884494344469569567),(450,631424379302983174978024480853),(451,314471831225602389870454767636),(452,140200551833772),(453,138548934877277),(456,42540448193913860576672023174561677471),(457,132506789404712),(459,860288145685758111),(460,4361195961628732665867532608397353),(461,1148522919883980959),(462,1044962121572483205),(465,14647097636781151133702),(466,420608613493348021315209816303284129079316),(467,1842008532686258180),(468,1040449720550473860),(471,93091752515155400356765716),(472,77078356169956921603448952),(478,11437445230550093045801),(479,37783433282871452972195881),(481,14093884498193834369086),(484,89464680079549716725309476),(485,140753663271088),(486,21103786600415720133422095515993243679),(487,1491011),(488,1085495067304034440),(489,139104396001444),(490,9187523508080150610052),(492,950348591616016516),(502,33550864654078496276004868),(504,14352044306644888641580),(508,1153061707843297487),(509,127556637982760),(510,940931148534693700615275003949),(511,15975411826677053300774),(515,113945870693639722681868329),(516,999917325649158289),(521,15053020595190753755202),(523,923326994590113926),(525,130305886830728),(526,38388006841624609830600733),(527,1117014767808667768),(528,309519165997544756919495245870),(529,127008022454368),(530,1148518521837469748),(533,1639378441399312428),(538,16710942784),(544,16174915748),(545,855785096552267908),(546,101164868730920),(548,96718751479049958212427805),(549,1153060606586691772),(550,886400735498763035597200941135),(551,38387564200847577683779625),(552,1004420928095117408),(553,968383332164542609),(554,9408884439714182652111),(557,131956899242111),(558,1080995317645164711),(559,37782510824075525559132180),(560,38387564200849226951163935),(562,626472622282310627745756348604),(563,12281905236),(564,136349374939152),(569,139653412757623),(571,277330608654923736974124138512),(573,126451958202465),(577,9335137989766125912128),(579,86869539561502),(581,11400551742402673942569),(584,1878069769794920477),(587,100063679094838),(588,4462645154196358469107155039518856),(592,38387195225417763256680495),(593,1148557007093506231),(595,869295893689573496),(598,14899929286),(601,140202162249863),(602,77380661375799829842084023),(604,2576175539736601690325922725101645),(607,3099219652964123844614),(609,136905708339252),(610,15503909074),(611,279805582297312133344009723935),(614,631425893744187989044654907512),(616,314471831225602389870454898708),(620,314470925970277376929588224038),(621,136904768675892),(622,314473646274736963220765335593),(629,1116993871516991540),(633,9150553435095673274408),(635,16913244316),(636,93394205547188215022542889),(640,2150098843603716459575852614696964),(643,106389641527147772424486943),(645,1837534626181881896),(646,549915581042350186385196155090118658752532),(647,8032775075259130361906439567818796),(650,77078356138414129341022365),(652,118209849516189),(654,4575283464424686731308),(655,38388006895667805359087654),(656,118210453495965),(667,41875671872365040520824366171329134623),(670,27381252195),(674,127556637491333),(676,129757942939812),(679,76775866429098938678362208),(686,108202919607636518030991401),(687,1085498367583903910),(689,11806208975237504294929),(690,5192928282312656551875744227770527),(693,139103792021709),(694,140204444623032),(695,1720444882952609847),(696,89464975227449398050234376),(705,589390163151646873623953309622167633428498),(706,132506655056079),(707,139654084747479),(710,139102583783488),(713,633902378359595188228338614447),(715,309521886338974364513270669344),(724,124829523547181439458795582),(727,11363739315200122454036),(730,999917327729803447),(731,15973802199),(732,9445818464107210014865),(736,11363757328498919055401),(737,594281042255993991428075192433),(742,8053899348),(761,1148557009375387855),(765,1148557006153965730),(767,1144046262788219086),(769,2007092),(770,1144045712428351662),(772,14094442994026591232062),(773,2576175539736011313440872974442549),(774,15385147558008749203492),(775,968374535534575763),(783,16980549684),(785,3164365417335621246404594833367072),(788,1139548160517701820),(792,9445818464106941358256),(795,2576165632589140860415081416417321),(805,116011430297783),(807,1139514621251829812),(831,314470925933343350887830331423),(834,134698496589876),(844,124826276857169123924820030),(857,729663412976517241),(858,139102583701558),(859,118207835955252),(862,9372081033455854944439),(864,140754200363192),(869,945840594076459060),(874,7647018130938571280943393435738153),(875,1153061708313092311),(876,77380661380303427321823394),(877,14020088509750731038780),(882,11843381719552337100862),(884,4685909879623765975069),(885,85771907293237),(886,77682819061747089103364260),(890,1153060608667254972),(897,1720444884026638398),(898,1445725306757038142),(899,7748766872050519959116362566647870),(902,140754200363060),(921,11806425149670295044137),(927,25994340227052891329839108),(928,1787965337157812228),(930,1315858312389827324391628231970459787811061781),(932,127558516514868),(933,7084410015748688412725),(934,1116998272919175221),(935,9335151509363719110844),(936,3514653),(937,3547445),(938,1139531116677685405),(939,134155922079877),(940,626473225859519980254772060317),(941,3318029),(943,3481873),(944,130869171668525777130995720),(945,1769972931565568044),(946,9408956492909435781240),(947,3318037),(948,14093884498193834369118),(950,15503909030),(951,11363577191111095369757),(952,4686035998006323879967),(953,4686036011203080994878),(954,3416349),(955,1866112920293351043608965686657036),(957,3547421),(958,16912449588),(961,487304788603388880635069062198890726785062),(963,17114800312),(964,16711868600),(965,1040432129908023431),(966,299617157098853683939135225864),(967,421969742839352174943318742096617521856516),(970,3449129),(971,9445881522749001547966),(973,3547433),(975,923325345322639495),(976,1783483730447679532),(977,13577312605488242360365),(978,1819512527466643500),(979,1842030525603495980),(981,14942340130748496445506),(984,7748456757111532191891),(988,3456759802610970310560007358970267057571020804),(991,16107634740),(994,3547447),(995,76473782561670216291819677),(997,17114800369),(999,11806208975237504278545),(1005,3547457),(1006,9408979015304142626978),(1008,117660092907572),(1009,2454463747325593096465756769722385),(1012,14610298737421724516418),(1013,108206203155103788065808425),(1016,9408979020804720935127),(1018,3416405),(1020,12953510036),(1023,13909417040410885677094),(1025,139103657705574),(1026,1148557009912512744),(1031,106692389562949135944310825),(1032,314474552489441279634735104029),(1033,2292179711696774801765023678332960),(1034,3514721),(1035,80273342496864),(1038,2535581002713029497046704324870164),(1040,3449191),(1041,309520675531379683284700413984),(1043,140204713124072),(1044,131955825246391),(1046,61147003104704681136526135748672733228),(1050,299617157098853693286259228704),(1051,4361238061264168407081345621328004),(1052,13208422760010325221414),(1053,314473344264642967556124311583),(1056,13614165527149926465572),(1057,3481969),(1058,131948912320599),(1061,124826092412252981700476978),(1062,419247152002633912475140212974032112369668),(1063,419247152002633912475140212974033521770502),(1066,15089914069593136472110),(1067,16980295776),(1070,1117012568181407864),(1071,37782068102212808392048669),(1073,15790975927630359339028),(1074,132505111412872),(1075,108206203191132585085124646),(1078,3137845),(1085,702640713217089569),(1089,16913186940),(1096,2454463750047115234808000911056925),(1102,4464580473187998277652),(1107,111225861386506744732450857),(1112,309520675531379683284700364822),(1113,20771337609745775615891122542405337132),(1119,1035874097474904103),(1123,1080990918592037060),(1127,1396163716931960851),(1132,13245334269153927553118),(1134,631424382144263702471448166520),(1138,2576175535806817837663254319800352),(1139,299617157098853693286393544736),(1140,299617156655956188533887336477),(1141,135252682399796),(1142,2454463750953809599518973396066321),(1143,113945095885355379990126633),(1144,7647102322954005687761189808300073),(1145,77078356151939224357576866),(1149,2576175535806559587752570792615984),(1150,124826276857168573564903465),(1152,114361021636750),(1153,1441187618040832017),(1154,93998668456996079970009126),(1155,14020097521897922011165),(1157,37783433390982034291671069),(1159,9408924972109419520162),(1165,5192928284428498061084938158391454),(1176,16107708528),(1177,16107044928),(1178,314473344264642967556124303377),(1180,131951932637330),(1181,17114554583),(1184,9482761497898582409408),(1185,11806353092076256960529),(1186,1139532215585316948),(1189,134156593676493),(1191,1148557009912299708),(1192,11363757335096324431892),(1197,876598),(1198,51177732271744540592822693277680771078),(1203,292173496603562474858977927190),(1215,314474552710815711071929016361),(1220,287221736372624968617094840352),(1223,8892253978219175354504),(1226,2150190453584585897409895756611588),(1228,1116972980930379896),(1232,14093884494344469831742),(1237,138546787590241),(1245,16912449657),(1258,1148550411634393254),(1264,127557309087889),(1266,140200686051494),(1268,140200686051506),(1279,1753209),(1280,8782597821146193141130257970266142),(1281,1507473),(1283,3383607),(1284,14093884498192760234015),(1285,3416445),(1286,7564052382712138514580),(1287,421971238626495623837783361260723659489286),(1288,10920940888539839766533),(1292,1148557009912430812),(1293,140202632470738),(1294,3383679),(1295,2576175539736011340463570250334263),(1297,14430101663),(1298,10920940892388331790341),(1300,101712879157288),(1301,130300450308180),(1302,136902486327429),(1304,1000352269977598010409617891360),(1305,309519165960660268824102510624),(1308,11363716799951167463444),(1309,3121473),(1311,1157565308677881920),(1312,1157494381789249600),(1313,81919253839900),(1314,1139547611097530583),(1315,1148557009912398008),(1317,11363487112520941248532),(1319,968365188880334983),(1325,9887797135016103903245),(1327,89464347848994209547993124),(1328,15827743316089871400992),(1331,14899929223),(1332,14093884496543291547703),(1333,1148522370866495654),(1334,2629943),(1335,14056991010045139886135),(1336,140754200436920),(1337,981902929958592674),(1339,14130714927699797540944),(1340,3023207),(1342,140202162569375),(1343,1153060609002799292),(1344,262470492037476332793191841836),(1345,1153058410180829368),(1347,968383332164452484),(1349,1121523864993988743),(1350,11806353092076122742801),(1351,1148522370933645490),(1352,1441256888481480736),(1353,140202162667679),(1354,127557107761288),(1355,3416373),(1359,3449209),(1361,11806425149670160670752),(1362,4685968444011913281567),(1363,3383655),(1364,1144051206965936168),(1365,968371786755506323),(1368,855771350375227534),(1371,101712879419432),(1375,309520675531348156986790510623),(1376,134155989696645),(1377,2576175539735826751410799137669158),(1383,1212561),(1384,11806208974137992667153),(1386,136901613486132),(1387,136901613240372),(1389,11437553318590417354790),(1392,38385793119740276106379296),(1395,2531625),(1397,2629929),(1399,11806488217657465503775),(1401,38387896201690914952200230),(1402,7261870196599025378302320429162534),(1405,14093884496544365289527),(1406,11363716799950899028004),(1407,1108018014988288207),(1408,76473634987712128386293907),(1410,11437553318590417379366),(1411,14093884498194371297374),(1413,14020097521899197399100),(1414,38388006895662307465281567),(1416,11806353092076257116189),(1417,37783212016539602115731488),(1418,287221736446443471758726299680),(1419,287221736446443471758726266900),(1421,1693419988264484917),(1424,129757942939685),(1426,17181909176),(1429,139104395755684),(1432,633902378470275654318923940002),(1433,314474553264218049226603929629),(1434,1157565308677881968),(1436,76473782561672966346342588),(1438,1157562009875103927),(1439,1720444882952634419),(1440,93696104915636158239940630),(1442,77078245453459833969107103),(1447,136904834941012),(1448,93696104744499372399837215),(1451,135254628819103),(1452,7084252354570109820981),(1455,19647332212727234408218646),(1456,123314344747336099095494722),(1458,136905372655799),(1460,2576175540341064627155384631164976),(1464,118210789040275),(1466,626470506219363903182596628668),(1467,314470321470415540720478142508),(1469,14093884496545103724606),(1471,12349399175),(1472,67),(1473,14093884489946423107615),(1478,16912425077),(1479,1153060609606951100),(1484,96718751479049957876768785),(1487,11806208975238309740589),(1488,1080943081043664937),(1491,37781330218939061262123040),(1493,14093884498194169970750),(1495,9445872506202152796324),(1497,96718677764131257546350633),(1501,1148557007630377119),(1502,1212551),(1503,140202162667727),(1504,9150589481488032718968),(1505,11437553318590417379350),(1510,14020088509750529458235),(1511,9408965508355497582782),(1512,63473212919793457863606151971569352748),(1514,9408979020803647135934),(1517,14020088509750529499195),(1518,9408979006508989161634),(1519,9298163434072474353694),(1521,1720514703551979614),(1522,14093884495993535733819),(1523,11363433064927097757716),(1524,1148550411634622679),(1528,14430027871),(1536,257511175503540295367743766536),(1537,118211594346631),(1539,38387453479834795660148768),(1540,9335169515514481582200),(1541,139650191532151),(1542,9150553446643297149048),(1547,1085494518219407496),(1548,1117025213370474616),(1549,116009349562505),(1550,61147003104704681136571173945312116802),(1551,139652943683742),(1552,8707854109071897763973),(1553,122408425186410819356295234),(1554,968375087236694163),(1555,886430051949888690354485911593),(1556,1004420922860011550),(1557,68628656917386993693616709084740247593),(1559,923346788416626824),(1560,1085473625552068770),(1562,108202698242201285109932073),(1565,1044949476517675141),(1566,127557107327109),(1567,15503966423),(1568,1044948926292172936),(1571,1085495066833854599),(1572,8855482103757121126536),(1574,255035295425001063863829135382),(1584,11437445232199360462895),(1586,140202431144134),(1588,14020088513050138124341),(1589,106389051217826614702506001),(1592,77078356138405333248000157),(1594,7084369465202650300469),(1599,111225344855152483302244369),(1601,16712122552),(1605,968378385771675814),(1606,135805256892580),(1607,14905446628856175190060),(1609,1085495067438268552),(1610,1148550411634622662),(1612,2576128490155799620174094440783916),(1618,17114833145),(1619,140204713058524),(1621,135254830178519),(1626,1148545463832297679),(1629,1153060609606951132),(1631,1286277),(1636,1157562001754292308),(1639,135254360342735),(1641,1080990362929848399),(1644,9445818464107209818161),(1646,74355505694857298419654719),(1648,1116979029250982008),(1652,17181909238),(1653,11363757332347545362452),(1657,1507463),(1658,1035947774888738918),(1659,122060220784775),(1660,11806353092075787255839),(1661,136347495702615),(1663,1139543212446990500),(1669,1044953324808372359),(1670,9445881516150320914622),(1678,11806488200064943972400),(1681,15680241429891399680048),(1682,136905574121655),(1685,111225344864159681416273961),(1686,111229993457177055105392681),(1688,15503909011),(1692,2039991),(1693,16712007863),(1694,96718234970215894344867869),(1698,11806479192865823432736),(1699,119860593524820),(1702,14020088505352482988085),(1704,111225344855152483302383633),(1707,14905446628856040955950),(1710,1144036915731349662),(1714,106115624263846),(1715,7600927857562304512143),(1717,139104932995287),(1718,15385147558008279416877),(1719,131957436235919),(1721,1337635617702314088),(1722,11806208975238309601309),(1723,13872514559911377379369),(1725,139101979517073),(1726,9335178535360133824573),(1728,1130538761300140230),(1733,9003056067342384005256),(1734,86321663098976),(1737,1148557009173881015),(1739,15938558905564990767164),(1740,9371648620262064889941),(1747,3023169),(1748,11363739317949035880468),(1749,122610379227292),(1750,631424986976148929156377723039),(1752,135805256630405),(1754,126456051982423),(1755,111225344864159682556985361),(1756,11806425167262682431505),(1758,9408979022452780179613),(1760,21103786620225480697445307646606786604),(1761,1153060609606656157),(1764,124826276857169123925016614),(1766,9335151509363181977757),(1767,11363577191111229612061),(1770,14093884489946221633567),(1772,314470925933343354736255344681),(1774,75262347457872778935148598),(1778,132505782591621)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610518 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27140e3815d0751 0x1ac4027c9cb0af6 0x1a243e988531546 0x47e01e800b13a2) (w 0x11044e5813504a9 0xacc0c98a2302b6 0x2744344811f152e 0xcb406586730016)) (q (w 0x219c4e2411f807a 0x272c463840b026a 0x56c1ef84410902 0xacc32381931446) (w 0x2c4e88689075e 0x58601e832d0196 0x214c358857d009d 0x5dc4468161152e))) (q (q (w 0xc464581a7023e 0x2c4e8868906c6 0x19cc01e86ad16ae 0x6444e74031837e) (w 0x271411e878b03da 0x22344e585750af6 0x214c3e787330d62 0x27443448a970fa6)) (q (w 0xf419686730016 0x272c34c89c4809f 0x152c0ae85b70aea 0x199440b83e70066) (w 0x91c25686eb0ca6 0x1bfc27d85d90486 0xacc3228b3f0326 0xcb4018804f075e)))) (q (q (q (w 0x2c4e886890246 0x6fc3568b57154e 0xc6065803d022a 0x272c3ac8769139d) (w 0x2714102894b086e 0x19a4332840b09f6 0x299c11586610ca6 0x56c1ef8c0307ea)) (q (w 0xc44568d8d0102 0x2d5c00589d111f2 0x56a018c6ad022a 0x27142c28c1708fe) (w 0x13e2be857b1396 0x2061ef859b07a1 0xaf4176803101f5 0x272c2ff85b7138a))) (q (q (w 0x1a24511815b0102 0x6fc027800b13a2 0xc6356811516ae 0x36344e583f50a9d) (w 0x22b44e2857701fe 0x35d421186b105e6 0x1f4435686890276 0xc44d2867110a2)) (q (w 0x2c4e888c906ea 0x15ec35840ff807a 0x1a2405a8011138a 0x6fa008c00b13a2) (w 0x2d63568b57009e 0x19c400886b101fe 0x1a240188851134a 0x832018c00b13a2))))) (q (q (q (q (w 0x22b44e28d8d0af6 0xdd46ba842307ea 0x2d44e588c90116 0x19c400886b1026a) (w 0x21cc3ed8a9f134a 0xf4344803110f2 0x464ff800b13a2 0x134412f80b10135)) (q (w 0x33fc1968401005e 0x363427b88ad00be 0x1adc06484d30196 0xf447c8a87023a) (w 0x19c4008895713a2 0x124c53384ad0aea 0x2d5c32e86590cae 0x2042288a23040e))) (q (q (w 0x269400581351396 0x67c6d8402f93fe 0xfcc4e2857b005e 0x114410384ad16ae) (w 0x272c04085751446 0xbe00589ff026a 0x7ec363859705f9 0x16ec2e48091139e)) (q (w 0x15ec0cf85491656 0x131424289c50692 0x5741f184930822 0x2744008895706de) (w 0x272c2ba8671007a 0x2c4d289ff026a 0x165c35b4031805e 0x16ec4e784cf0d8e)))) (q (q (q (w 0x32342a48b2b095e 0x124c01e800b13a2 0x2d66e688ac8123 0xc7c19686810b8a) (w 0xa645d38b15139e 0xd240488193033a 0x10342088a87090a 0x444ab836f11f2)) (q (w 0x15d4338803d13a2 0xbc00581351396 0x13144e2857b0062 0x2464d289ff0926) (w 0x273c18f832d0169 0x22b205acba7162a 0x3260b6834908a6 0x150c14c808b016a))) (q (q (w 0x23e40c9819d0a82 0xf400589d106de 0x32205ac8c913fe 0xab2064c8c911f2) (w 0x33fc26489cf01de 0x1974333827b095e 0x363408c8837008e 0x124c01e800b13a2)) (q (w 0x27fc47c8a8707ea 0x3bc02288ac81df 0xdbc04584010192 0x27fc01e800b13a2) (w 0x269433880b51192 0x11417e8100808b 0x13144e2857b0122 0x15d400889570926)))))) (q (q (q (q (q (w 0x27fc09a89cb0102 0xbe018802f0016 0x56c539804f02bd 0x4d44e58081005e) (w 0xbe4ff800b11f2 0x23e40ad8a731925 0x6bc05a8cfe8063 0x114432c87ff139e)) (q (w 0x103425884fb006e 0xbc358836f095a 0x19c400889570d12 0x271400589d1007a) (w 0x2040188493098a 0xde4d289ff0b36 0x2d402282fd03f5 0xdbc1f388ef07c6))) (q (q (w 0xc424984c5138a 0x1a24358859b0102 0xdc064883b04be 0x2744008895713fe) (w 0x269433888c90016 0x14da022c02f007a 0xc42498c8d1656 0x444ff859b0102)) (q (w 0xbc464800b13a2 0x33c2c14045808a 0x1140c9819d0b5e 0x2324064883b0476) (w 0x1d4c3e2849f138e 0x23bc4288aa710b6 0x27141b7803707ce 0x2040188493098a)))) (q (q (q (w 0xbc35889ff0b36 0x27444d286710d12 0x444ab803d0016 0x64c500819c808b) (w 0x47463486b6809f 0x273c2dd8a870d8e 0x323467f854707c6 0x2d5c3268659009e)) (q (w 0xf9c4778045028e 0x124c26289c5006e 0x23e42cd80810062 0x216c4ff849f06de) (w 0xbc35888531416 0x19c400889570d12 0x2c4e8803d134a 0x16a42c389c48063))) (q (q (w 0x1ac442880311396 0x1a244d28671005e 0x2744008895706de 0x464ff803d0016) (w 0x2a5c07d80cb12a1 0xb2417f83bd0f7a 0xdbc02689c50202 0x27342ba8d3b12ae)) (q (w 0xf400589d10022 0x73c2bc89ca805f 0xbc4e788571ad6 0x444e6804d138a) (w 0xdbc0d884da805f 0x167469d895710ae 0x27444e585db007a 0x273402689c50016))))) (q (q (q (q (w 0xc64e7802f0022 0xc42d18a4510ad 0x73c00889cd139e 0x273c42b8011139a) (w 0xde18283068063 0x1160fd86250a8d 0x13e0088ab70201 0x22e0088d3b1399)) (q (w 0x2c04585990d79 0x444e6803d0756 0x402045c0310dba 0x24600889cd05fe) (w 0x31a41fe8431024d 0x21ac43c86db0fa2 0x7545798ac3140e 0xcbc33b8299077a))) (q (q (w 0x13742f385db0122 0x22c4ab836f035e 0xbc01886c7009e 0x1a3c01e89c7130e) (w 0x444e6804d138a 0x82008c00b13a2 0x272a010c1a70326 0x42017c9cf1ad6)) (q (w 0x3764017403180ca 0x12bc26d84fb11f6 0x26944c3869f049a 0x1d4038888d04de) (w 0x205c69889c5092a 0xdbc018801100da 0xbe01e800b13a2 0x19c42bd8d730ae1)))) (q (q (q (w 0x269402a802f139a 0x1d4038888d04de 0x34c44e2868f007a 0xc4008806d102e) (w 0x31a017c00b13a2 0x1c1c5bd82ed0656 0x69c66e8c25076a 0x11440ef8be50852)) (q (w 0x1f6c3cd8aa7143a 0x24d442d88511192 0x261c338857b0d62 0x223413789a500aa) (w 0x1a3c01e807500e2 0x2c4e88d31138a 0x90c27d82a70d5a 0x255c5b883e7092a))) (q (q (w 0x440368817005e 0x94c0e6404f8062 0xbdc61282e30117 0x1ab4153804f139a) (w 0x205c698802f12ae 0xc4008807500da 0x23ec05588ac805f 0x22344ab826f083a)) (q (w 0x261c0388d39134a 0x4401e800b13a2 0x27fc4e6804d138a 0x215c4e74031805e) (w 0x42018c02f0062 0x7da008c03100ea 0x28e2018c1fb03a2 0x524473403d864e))))))) (q (q (q (q (q (q (w 0x15e40d784d8809f 0x2ae22b81248123 0x164a002c6a50009 0x1ec377864f086e) (w 0x2d630f86d10b96 0x1d5448d811b1661 0x31e352851109e2 0x32603385ed021d)) (q (w 0x40c38b85ed0399 0xe3c6b289e90cc6 0x65400040ef8d4a 0x1f140d78af481ff) (w 0x40e4288aa710b6 0x240078013000d 0x3e13785708013 0xef2009c1890db1))) (q (q (w 0x258c46a810f8702 0x4f208ac9f913b6 0x146c5a241198676 0x174c0cd85468237) (w 0xd8c15d411f8d02 0x49e06d82ee824b 0xa8417e834d0889 0x146c1d084b4826b)) (q (w 0x230402e80528277 0x4d202ec8a3110a 0xbcc3538603024e 0x4d627f8250824f) (w 0x1f820a4c4950f61 0x172c004415b85fa 0x26604c800882bb 0x17cc06380b30011)))) (q (q (q (w 0x1aca059c6d10e46 0x4fc06c80df0306 0x106c23240c785e6 0x145c329812d046e) (w 0x2a1c18f84ad0962 0x36406f8da91276 0x1a9400686af0196 0x24ec20b812c82bf)) (q (w 0x3451184b30e9a 0x2ce35280b282c3 0x5de511893b0011 0x4a0c1c2751b6d) (w 0x31c4004851109e2 0x4e39185f30a2a 0x1d32005c4bd0015 0x49458841898196))) (q (q (w 0x22a4065832d075e 0x3417980c7027e 0x2272063c7530fb6 0x4964a986af0312) (w 0x254c357815f0e99 0x32c567888882bf 0x5ec47483af04ea 0x19cc358885b0ea6)) (q (w 0xcbc4d841898532 0x624454812502be 0x269403a80c712a6 0x1ac442d8753135a) (w 0x26b42bb896b0ce6 0x31e00589a70d16 0xcb44d880b31151 0x4964b5800d065e))))) (q (q (q (q (w 0x20449d81710011 0x27fc00680c700ea 0x57e03a81be818f 0xc60fb8b7f0061) (w 0xbf403a8347033a 0x31e0638127018e 0x1a04053807b0011 0x29e006872517ba)) (q (w 0x6e2063c28f018d 0x8e41db8061042e 0x2d440ba836d19f2 0xfec1f183a8824f) (w 0x7041f9834300ea 0x67c3ab41718eda 0x8442498b010522 0x15ac340811f0012))) (q (q (w 0x6f40e0853f0686 0x2a54096411f8eda 0x1d463280e50313 0x37920c8c3f30686) (w 0x1d40c683a918ca 0x17b42af80c90726 0x3265f4866507e6 0x1ec288823709e9)) (q (w 0x1f74340811311e6 0x2a639280a9001a 0x1bec29f8cb5023d 0x2208fc3430d46) (w 0x644063419b8dae 0x3244ff419f93fe 0x1c62063c0c7033e 0x23c41b183e71b02)))) (q (q (q (w 0x1a9442d87c5077a 0x364c22e89e48193 0x44e0068112833f 0x221a0d3c1e31059) (w 0xf9c05641b980e2 0x1a9425784ad0cc2 0xe5435282a2815b 0x5b447441bd8a36)) (q (w 0x29ac12b81cc82db 0x14633480510e3e 0x20bc695842b0c29 0xe8c42641c18bb2) (w 0x14fc2c4856a838f 0x545488a8e839b 0x36b200ac2a105da 0x2f3a0e8c73306c6))) (q (q (w 0xcc41b183f10382 0x27a0e0c2710772 0x38c1ec409f977a 0x90c09f824714ce) (w 0x6bc3c140e385da 0x2f3c6bd804883db 0x354430a88890bb2 0x2c4d682710afa)) (q (w 0x23120fbc6d1018e 0x12b208dc1750236 0x146352824300a2 0x14428b89450c51) (w 0xd8c45481f70b76 0x20d41dc88e9063e 0x21643ed88430236 0x269c34586b110b6)))))) (q (q (q (q (q (w 0x2c4d682710afa 0x46e33986d1018e 0x46c61f81cd0091 0x124387807a8237) (w 0x109407182cd06b2 0x26c408d868505da 0x26944a986a5001a 0x34b42db40e38016)) (q (w 0x210c37189a70a62 0x1f5c31d868b1416 0xcbc55188350fa6 0x46e33782710afa) (w 0x290c6bb863b1215 0xb3409f8a9f06c6 0x46c00a82ed0faa 0x1ce409d88c502ea))) (q (q (w 0x9c407186dd0cde 0x26b406386af0756 0x2c4d289530d4a 0x192c262819e81c7) (w 0xa2208dc38f0946 0xcec06589a70d16 0x22a4175813f098a 0x148417c82f10c96)) (q (w 0x25ac1c7811b1362 0x26b42be89a501c6 0x38e0058953018e 0x30a40568c3f134d) (w 0x216c42887db19f2 0x15f437d86730d62 0x26b413880e30d1a 0x82208dc0c70016)))) (q (q (q (w 0x199424a8a8707de 0x34257893b095a 0x22fc169413b8d4a 0x2a7c3588639039a) (w 0xdb43e887d5140e 0x4ec614804919f2 0x1a342be86fb0236 0x26b413889a501c6)) (q (w 0x46e00589b1018e 0x1b1429e80b71095 0x1d9c38c87a701ae 0xd941b58a2502f6) (w 0x3245518c8f06c6 0xa642038bb312a2 0x214413886a5065e 0x216c3a9879b0fb6))) (q (q (w 0x38406e8938816f 0x22a418b8d3c81af 0x2dc06b413b8756 0x2314337857d1352) (w 0x1bec1388cf91852 0x35dc42d87db0276 0x2c4d680e30d1a 0x46c36e8739018e)) (q (w 0x2c4d286af0756 0x2dc089896a816f 0x6407f411b8016 0x15c444e8afd01d2) (w 0x269c18f83bd1682 0x26a434080a900f6 0x1d4c3cd8725093e 0x1ac442d87c5035a))))) (q (q (q (q (w 0x1a344d6857d0ce6 0xa640638bbb118a 0x2c05b896b05f2 0x6608d804901c6) (w 0x1d4c14c81a912b9 0x1a3433986b110b6 0x35bc21b890080f7 0x1e5c377825f1742)) (q (w 0x2a42fd85d10032 0x3408d80490d02 0x1c9436880c70d4a 0x6600580b712d6) (w 0x83a053c0a9014d 0x269c1f9814502b2 0x28442d740a9815a 0x6bc0748001032e))) (q (q (w 0x1d4c3cd83bd1682 0x1f1414c868d035a 0x3142fc81c881ff 0x16dc3b685890a7e) (w 0x231a062c6a507be 0x3144d3411b87ba 0x26a4054804901fe 0x170442882cf093e)) (q (w 0x2dc4b582f90532 0x1ac442d87531362 0x26b42be8019171a 0x38c34680c70016) (w 0x2dc61480a8816f 0x2e3435888510df6 0x15f4071868d0032 0x66063800b135a)))) (q (q (q (w 0x27fa054c0250885 0xbe44a640198032 0x6b40e387a0816f 0xb3c1e7837d06ee) (w 0xa642e040e38532 0x4fe1938bcc8277 0x31940c6847f0011 0x19944a58a7282b3)) (q (w 0x3425784ad0ca6 0x67e49d86a50032 0x22a40b6825f0795 0x26c43918013016a) (w 0x1a94345800b001a 0x1c404040b58032 0x1f6c1978a8d1112 0x5b633786b110b6))) (q (q (w 0x1c4c38785cf19b1 0x5b44758425002a 0x19bc358885b0fb6 0x145c004847f016a) (w 0x254c49d819f1852 0x31c00c800d0df6 0x2c4d3868b134a 0xd8c08140158d4a)) (q (w 0x2d63f88bd50bb2 0x3405a8b1b036d 0x269c34580c70032 0x2b442840b58016) (w 0x1a2c05a8b8d0d62 0x2d6063800b134e 0x64339812511cd 0x27a081c3ab0016)))))))) (q (q (q (q (q (q (q (w 0xc5c5218071010a 0x23b447383511112 0x40c0db8b8d1362 0xdb40ba800908fe) (w 0x30a428d85170a22 0x1bec00a82cf016a 0x31c1d58019001a 0x2c4d3868b134a)) (q (w 0x19940ac401593fe 0x163c2af8be907e6 0x27e2f689ff01ca 0x75200ac019002a) (w 0x27c4d340b5865e 0x6406380150af6 0x30840d240158016 0x3fc61480c8813f))) (q (q (w 0x15ec39589a905f2 0xe64109849f10b6 0x544b580c70df6 0x32600c86070016) (w 0xe3c077864b1805 0x32435840ef8e56 0x1a3417c86730af6 0x25ac4ff80ef12a6)) (q (w 0x2c0638019002a 0xfe4487819a818f 0x27fc06389a70bda 0x544b5872b001a) (w 0x2d62005c0190016 0x36644d94015865e 0x263c04c80ae8033 0x26423e80088133)))) (q (q (q (w 0x2212057c28d131e 0x256a029c96300a6 0x31e2d885ad15f6 0x1414295836916c1) (w 0x2ddc6ea8a808193 0xadc18582b88207 0x56614d8258824b 0x1c843688dc30091)) (q (w 0xbd435f416d811e 0x66e35683050cf6 0x60e6dc8da70305 0x20120cdc19b09e5) (w 0x25844b2869f060a 0x69e3d181a6833f 0x14320d4c7a31059 0x1afa0dbc7ab10aa))) (q (q (w 0x19ec18288271552 0xe8c58b41c78d3e 0x2d4463081b510aa 0x1fa451887d1140e) (w 0x135c33c8b610f56 0xdb40ba829909be 0x194c37b41c98d2e 0x114c3b2841b0962)) (q (w 0x225458b831f0812 0x7242ee81830936 0x234c4ec817506da 0x1a9436880750322) (w 0x71c4fb89e302c2 0xeac26a819f0532 0x340cd83cf0cf2 0x19ec18283088307))))) (q (q (q (q (w 0x178453b419f8d3e 0x1bd43d585bb0622 0x149c1c3831f062a 0x19e426a849b0a62) (w 0xdbc4f184df09ae 0x7263cf8ce0838f 0x1d545118acf10ba 0x5f40ba889511a6)) (q (w 0x67c4b08737038e 0xf3c1d581830df6 0x67c4f741838336 0x29b414a41838306) (w 0xdbc01f83b7033f 0xc6c52241c78d26 0x21e411c83fe83ab 0x14142f48703180e))) (q (q (w 0x75a0fbc69306de 0x2ddc63081b30176 0x1d5405740bb8532 0x5d444a88d300de) (w 0x8415c406f82fa 0x97c3e28753160a 0x1c0c60388790043 0x2ddc05d8d571846)) (q (w 0x564195817113b2 0xa644cb89e3070e 0x126c03a806706de 0x60c0ea867900de) (w 0x27da057c4d709be 0x7544b080af194e 0x2252057c4d50306 0x97c13280730132)))) (q (q (q (w 0x2ba04cc7551832 0x215428540af8336 0x278c33c849b070e 0x71c1c340bb8c0e) (w 0x2641dc41598cf2 0x281c28487d111a6 0x20ac2c08c610942 0xdbc05d81f70f56)) (q (w 0x2584059829913ee 0x265c4f184df09ae 0xeac057806f0c0e 0x272037c19b001a) (w 0x16ec232831f0936 0x19e41d584d504da 0x26603789ef0d02 0x1b7404c838511a5))) (q (q (w 0x26408f89d88133 0x66c4b04099801a 0x2d8204cc0990177 0x137c26b8679036e) (w 0x126c010411f8532 0xc442f08879180e 0x19e46ab8a811846 0xdbc14c84df09ae)) (q (w 0x348a010c3210656 0xee460387d70a52 0x16ec01082670bc6 0x56418f86f500ea) (w 0x265c4f184d506de 0x2644fb87370176 0x2bc2ba83ab093e 0x622010c06f13de)))))) (q (q (q (q (q (w 0x234c22987551446 0x5f40ba8073112a 0x2bc2ba806f0042 0x340b64021801a) (w 0x860e7802080df 0x1ce2e8874f0ad5 0x122010c021135d 0x26650c808f0ba2)) (q (w 0x4b2010c1cf0041 0x2be0068a731882 0x2ee45b84e3135d 0x14440ae40218042) (w 0x342f98a19011e 0xc042ea874a825b 0x23c4a787210092 0x19ec34f804d1432))) (q (q (w 0x73c010408f801a 0x23e096808e8043 0xdb434b8745174d 0x19dc1978299013a) (w 0x57627089ae825b 0xaa2010c02113ea 0xb8a010c0210592 0x341cb8211054a)) (q (w 0x226044809e82db 0x2a1a04fc1750259 0x30a453e8233197e 0x25fc4d9809f118a) (w 0xe2c2e6846706e6 0x135436e84e109d2 0x2204fc00d0042 0x16240e6845518ca)))) (q (q (q (w 0x2ca096c3f30a7e 0x1102009c00d0026 0x98a044c3df0112 0x1f5c54b88431496) (w 0xa4a059c2710fa6 0x27d44ec8d31025a 0x126c4d7412d813e 0x13142c78b748307)) (q (w 0x305a0c4c03f063e 0x1d5460c84c51836 0x4c4fb818911a6 0xeac26a812d1a62) (w 0x138c45b809f13ea 0x4b600689d9135e 0x34aa0c4c00d0999 0x1f5c05988430bba))) (q (q (w 0xec437b40b38af2 0x2a8c1b1831f00a2 0x14c434080b30772 0x11844b089f70da2) (w 0x265c26a8175098e 0x137c26b809f13ea 0x9c40968551135e 0x60e0c1802113de)) (q (w 0x174410081a5175d 0x32fc00480a107be 0x1d541c28a230e6e 0xeac26a818311a6) (w 0x22dc04f89f50042 0x28600689af09c6 0x2584356845305a1 0x2a0444a83bd088e))))) (q (q (q (q (w 0x21e4130826f0f8a 0xc845bb8b83154a 0x51c01f83750656 0x344fb899713c6) (w 0x242e58088828f 0x234c3aa8a231832 0xeac26a8013028e 0x135c04f89f50042)) (q (w 0x26bc27188b709be 0x1462044c0a1025a 0x334c6e040a185ee 0xfc552832b0642) (w 0x4b64eb898b13a6 0x287404a8311023d 0x9c41dc87d1140e 0x1e7c20b411f86de))) (q (q (w 0x47c0be888f159e 0x288c0b1800912b2 0x277409688cb0eaa 0x137c457849b00de) (w 0x9c42e684d709c6 0x274c01084d513ae 0x1344c5809f13b6 0x276c6b5800d0112)) (q (w 0x47e044804d013e 0x254a096c06f1365 0x4b404881479a72 0x119c4a9412d935a) (w 0x4b404780190122 0xeac26a89b1135a 0x47c044809f0042 0x4b603789f28033)))) (q (q (q (w 0x1c0c5bb8269173d 0x1f4443c80c90ade 0xdbc5828a070f8a 0x14d46954163835e) (w 0xd8c19083b903c6 0x20f46d681d11496 0x2b433087d10f5e 0x131c46a8bdf1526)) (q (w 0x266c4fc8d3906e6 0x137c26b869f009a 0x60e2bc82710936 0x66e33d859d1a49) (w 0x152432f87c70349 0x241ef85d10ad6 0x1d542ce8a23197e 0x1bc4b284c711ae))) (q (q (w 0x13540c1867b0336 0x1bc09689f080df 0xbdc541406f89aa 0xeac39a89630cfa) (w 0x2a8a096c0910df6 0x15ac059865f1afa 0x240be84750ba2 0x2304511875500a6)) (q (w 0x118426a8d390b3a 0x137c24d809104e2 0x1bc096867b09ae 0x15bc5e840539702) (w 0x1f4443c8a4b0192 0x1ef450387c5152e 0x257c0d7836f160a 0x14c4c989df1a72))))))) (q (q (q (q (q (q (w 0x126c26f84d700de 0x24469c82d880a7 0xe2c45a808f1176 0x135400c84e300a6) (w 0x22404f80210756 0x6bc5824019823e 0x646b589b080a7 0x27e2037c09f0112)) (q (w 0x2d943e5837302c6 0x279c5c084df09ae 0x47c00c806f1ad6 0xbc010809f0112) (w 0x8637283b68033 0xbe6e7836f0915 0x25ac4b784e112f5 0x65442088a680df))) (q (q (w 0x6bc0d88c9904d6 0x69a044c5db0af2 0x2874421827d0406 0x1ebc3da8a07154e) (w 0xce407a408f8bb6 0x2660068098813f 0xb7c331845d0e2d 0x28a415440b3951e)) (q (w 0x19fa07ac0190193 0x1014016411f8a12 0x1bdc32f81870462 0x288c42e83df0ba2) (w 0x25e41aa84d50046 0x27d43aa86810032 0x3d44d784e3116e 0x161c4ec4023939a)))) (q (q (q (w 0x234c2908961023e 0x1a046de89f70046 0x22dc4fa89ef09aa 0x273407a89af09c6) (w 0x2ea011c01912f2 0x25e426a848306aa 0x12bc267885c805b 0xb401140bb999e)) (q (w 0x5744e6801913ea 0x138c4b54023939a 0x16c00c896f114a 0x14a46e4402d8046) (w 0x25aa047c7af011e 0x492096c05b0936 0x6c41bf812d011e 0x2844a68299035e))) (q (q (w 0x15e404c897d0bb6 0x25cc21a8b8112ee 0x135c33c86dd0246 0x16c26a896b09be) (w 0x3d4016806f1ad6 0x64011805b12de 0x10b403c84768033 0x4cc09b83030216)) (q (w 0x2ccc3bd8a1d0706 0x142443588611022 0xcec48386c70d1e 0xb65ab80088047) (w 0x3432037c3550105 0xb0c25540798a2e 0x302432b86610156 0x171413f8a7f171e))))) (q (q (q (q (w 0x842047c00d06aa 0x341a54099801a 0x2ae00683d88143 0xd1207ac00d1861) (w 0x34539410b801a 0x4b600687dc824b 0x12620aec00d0735 0x3460d4163801a)) (q (w 0x4a600681288307 0x114a0cdc00d04fd 0x341c841a7801a 0x71e0068416836f) (w 0x2a1a0e8c00d0811 0x3402541d5801a 0x75e006827a8097 0x1fa002c00d0009))) (q (q (w 0x4dc186801d085e 0x1f4c3a883b70266 0x1244431827504ce 0x27bc589885f043e) (w 0x27d4196867913c6 0x765018894801b 0x1fe352838f0165 0x4c460e84330c25)) (q (w 0x2094553877b107a 0x5941f381050aba 0x13ec27e8505095a 0x14e2059c5db0af2) (w 0x1bda059c0b3101e 0x594098c6d30996 0x14742148bc10012 0x2f9c309831f0b76)))) (q (q (q (w 0x23f43d7883d056e 0xde451180b30a5a 0x6c4469836306fe 0x25843408299023e) (w 0x1b744cb801905e2 0x15e445b80d30cf2 0x309c29c40b38bb6 0x2a9c15e881512c2)) (q (w 0x9cc30c883d108e 0x64501889502f2 0x2cc34785db0af2 0x6543bb40b3916e) (w 0xa640448c990446 0x2262ed85790362 0x21cc20588210fd5 0x1b3442e86fd07be))) (q (q (w 0x78e34784c109fa 0x2245f3852f09f1 0x234c51181e31932 0xbc44b0811f0362) (w 0x11d444a80711406 0x2cc235846d08e2 0x265c4f180190bb6 0x2262bc88b701a6)) (q (w 0x29c18f83a5056d 0x258414c81af0d2e 0x19e400c82f1014f 0x2eec469816f01a6) (w 0x1fc05340b3939a 0x234c28b816f0166 0x27dc5208bbb0226 0x27bc00c89d90112)))))) (q (q (q (q (q (w 0x26bc06986790dba 0x22dc4e689790192 0x33cc012800680ff 0xa422c88c68113) (w 0x1aa42e18c3f05a2 0x1fa014cd3107e6 0x10dc46e40a788b6 0x217422588c70872)) (q (w 0x2904072812d18ca 0x1fc1f980a713ee 0x258203fc9790dba 0xd8c1f385b50aba) (w 0x1da41e184fb17e2 0x176c4308aa7143a 0x7b2053c579120e 0x4fc37180f90852))) (q (q (w 0x2b44358765067a 0x4f440f87af0ea6 0xbc44b089af0922 0xcec33b89970032) (w 0x16f40f640b38af2 0x4fc371822501f2 0x1d4c40f886b067a 0x265c4b0813d0922)) (q (w 0x20a42bc833b0cee 0x29c4fb80b3135e 0x22dc00c89d90192 0x222053c9ef12f2) (w 0x1312059cd311452 0x2174062838f0c96 0x44e2c380e518ca 0x27d405383f30166)))) (q (q (q (w 0x1fe4e6897900fe 0x5ec24f8159135d 0x4140b440a7865a 0x146c38f81331ade) (w 0x1b441b186a50ea2 0x2c5c4fb87b711a6 0x5646e7809d001a 0xa644d7867901a6)) (q (w 0xcb40bd8019093e 0x2ce28b841e801b 0x344b082f31051 0x4b645b89cd00fe) (w 0x5ac4d786470edd 0x176c34785a906c6 0x19840284159954e 0x5ae28d83a11526))) (q (q (w 0x18fc3238139017d 0x26bc069876f1496 0x10a40b588d30a0e 0x27dc49d80b310ba) (w 0x1dd454b881502b2 0x1f443e987d9154e 0x4b413885790776 0x644ec800d12c2)) (q (w 0x5ec4f7899713c6 0x273403f88b7065a 0x1ba460688d2801b 0xd0c0c88a9513ee) (w 0x46a05fc3f300ea 0x34c29c849d08d6 0x12244d784fb0cf2 0x13143fa8815187e))))) (q (q (q (q (w 0x2fc55187d30fb2 0x1fc0bd832d001a 0x27bc45b8019139a 0x334068878e801b) (w 0x5a4469407f8532 0x132c6d583bd0702 0x1b4c3d78cbb140e 0x306412e825b027a)) (q (w 0x18ac0c283cb063e 0x66c2e280830c66 0x22dc39889af0b36 0x27644fb8979001a) (w 0x26ba05fc0c912c2 0x241c4358753027a 0x258405f89f50676 0x2fe4fb89cd116e))) (q (q (w 0x2fc00682f10215 0x30407e410b92f2 0x8c469830f0112 0x26bc069810b13ea) (w 0xbc4501889502f2 0x265c00c89f7017e 0x3430388b713c6 0x8e4e6897913b2)) (q (w 0x692002c0050105 0xa1c2208081004e 0xd8c03c893b10ba 0x4643d78a07077a) (w 0x26bc2cd800513ea 0x8c077872b12c2 0x3445b89790192 0x29c45b400593b2)))) (q (q (q (w 0xa0c316402393ee 0x6ec0b686050b9e 0x19c03a82f30096 0x24a013c6ad1446) (w 0x166c040844100da 0x306442e80270097 0x8c4b086ad16ae 0x27dc01f88d31446)) (q (w 0x8e45b832d001a 0x1eb43a0807704ed 0xecc10c87630f42 0xdb40848107036a) (w 0x318434b832d029a 0x30ec4cc40278532 0x12cc0bb835308fe 0x1d403386a50a36))) (q (q (w 0x4cc013813680ef 0x2a5c50387510fa6 0x34c6e787af0f6e 0x278c4cb8019135e) (w 0x5ec196800d0c0e 0x6fc4b04027916e 0x1d403b88d3004e 0x1401189d9001a)) (q (w 0x60c0404027939a 0x146c549817706a6 0x1ebc5038b5111a6 0x6bc34b89af1b9e) (w 0x1de352800d116e 0xf2c038822d03e9 0x1c8c04084410496 0x1b4439185cb0b26))))))))) (q (q (q (q (q (q (q (q (w 0x1d6c52d40798756 0x2b4419887a5026e 0x1f4c1b383710ea2 0x87c248845f10c6) (w 0x34c33c807913ea 0x306442e8429135e 0x5ac059893b11a6 0x1a94013807712c2)) (q (w 0x14196817b0046 0x22dc4f1801913b2 0x305a002c9cd001a 0x2d5c2628c190306) (w 0x2bfa011cd310d52 0x1aa426282d10cca 0x8e011802787e6 0x63203bc00d000a))) (q (q (w 0x275463286651832 0xfcc03b8079992a 0x1600680050b1e 0x360ba85090799) (w 0x40407e80d900c5 0x1de0028a2900c7 0x20e4fa8731011d 0x13ec5f8823303a9)) (q (w 0x1c404281628113 0x6a42358475112a 0x10a404488fd107a 0x27d43aa8c0910ba) (w 0x6c41bf8379197e 0x234c51185db0af2 0x14844b08077023e 0x308a044c00512f2)))) (q (q (q (w 0x9cc23a8b690972 0x23e2bc868f0bb6 0x74456781c91781 0xefc3d2808f112a) (w 0x26bc33c80890d8e 0x6c4469837906fe 0xa6403b8579023e 0x644bc852112c2)) (q (w 0x176c00289e3132e 0x53a044c9ef13ee 0x217406c81d50836 0x1d5407d8cbf1812) (w 0x1844136408f9446 0x23c469800d154a 0x25840f289f5135e 0x1400c807509e6))) (q (q (w 0x5244cc400d8bb6 0x2252049c06501ee 0xcbc3cf881d02fa 0x3ec4fa80cb19c2) (w 0x20a442e8093011e 0x1ab45118b57197e 0x244230896111a6 0xeac39b800d04e2)) (q (w 0x1400c89f70112 0xe9a006c9ef139a 0x2940518413002e 0x6d4074815309fe) (w 0x2d4416a85070a72 0x1f64503875f102a 0x36e423a87d10fae 0x5d434b829904ea))))) (q (q (q (q (w 0x7bc058401786da 0x120404282a900d6 0x10a400b8895034e 0x64059893b10ba) (w 0x1d435289e3132e 0x14279896100ee 0x1dc1d5816111a6 0x5e4f7800509e6)) (q (w 0x19940e581c5149d 0x299c20d84b10ca6 0x36467080f703aa 0x273400b86a5094e) (w 0x1465f81bd0a42 0x34059893b10ba 0x13ec530406b93b2 0x77c50d80858f32))) (q (q (w 0x3ec49c8055092a 0x5cc139847500d6 0x234c4f785790032 0x14844b081af037a) (w 0x27340068017000a 0x69c617406b93b2 0xf7c035889500e2 0x14059893b10ba)) (q (w 0x1082035c9d9001a 0x141c05c853909fe 0x5cc139847518fe 0x1ac4bc40898af2) (w 0x131c0b088d280d7 0x5c4f78005059e 0xd740a1408f8756 0x7541c48121010e)))) (q (q (q (w 0x12b4123805102ce 0x146368893b02d6 0x240c1b3832b0a39 0x20643ed89431546) (w 0x9c427d85391026 0x142043c47502ea 0x24ec42e8a6719c2 0x2252028c0b31812)) (q (w 0x27d402880870312 0x27bc2bc80050032 0x10a400b816b11a6 0x2584059893b10ba) (w 0x344e6806b011e 0x2f6c044405193b2 0x282c4218815112a 0x1f4c3eb87d9159e))) (q (q (w 0xcbc40e83bb0196 0x5ac469817500a2 0x26bc33c808f12c2 0x3400b806b04e2) (w 0x27644cb801913de 0x20c4bc400d939a 0x12c6064017800a 0x234c65f80d903aa)) (q (w 0x27340068017161a 0x25840d7829913ee 0x25e44ec80770a42 0x252c5e04051800a) (w 0x2aac04d86550cce 0x2b3c5de89990222 0x234c5118cbf00a2 0x27344fb8017161a)))))) (q (q (q (q (q (w 0x25840d78299001a 0x1dc00289790a42 0x3dc040401793b2 0x262028c005094e) (w 0x3d431882870bea 0x266424a8047049a 0x21740288bbd01f6 0x1a94059893b197e)) (q (w 0x1400b89790e56 0x2a546064017801a 0x1d3465f80d903aa 0x17146e64047800a) (w 0xa0460c80518d02 0x1ae06c80df03aa 0x1de23c83ef0501 0x20e07680e90e81))) (q (q (w 0x27d401f831f00a1 0x195c59c40878ee2 0x75c257862d0c9a 0x28344cc8117092a) (w 0x10442e58a6707c2 0x21c60c885d0a46 0x302401f831f00d6 0x234c3b889f500ee)) (q (w 0x1d400284f3008e 0x27344fb83ab00ce 0x282c6b6850e80d7 0x7c0d987d30106) (w 0x208c4588d45162e 0x27d41978677174e 0x5d4035836d0026 0xa6434b804711a6)))) (q (q (q (w 0x19c03a84f312c2 0x144f189970032 0x7200fc3ab139a 0x2b6c50387d11732) (w 0xb3c14c81af03a6 0x12c42e401d8756 0x25843568a2316ae 0x5c00f89f7003a)) (q (w 0x11e4ec89cd001a 0x1ae23c83ef10c9 0x20544d08c6b0205 0x1f443ec85e5143a) (w 0x1a3c1378563154a 0x20e1ba850902ea 0x1c40d3806b05a1 0xcac1908083112a))) (q (q (w 0x1ab402388d3007e 0x644fb801d12c2 0x273400289e3132e 0x5c4ec800d003e) (w 0x5ac670874c803b 0x7c1d580050966 0x744ec800d002e 0x1a5c0d78abe808f)) (q (w 0x654237818e80d7 0x205429c81351a9a 0x13ec0828a0b0c1a 0x91c30787d30fb2) (w 0x22544cc8ce115a2 0x204038806d00ca 0x144cb80190852 0x21e0ba832f0c0e))))) (q (q (q (q (w 0x23e059893b10b9 0x5d40358961010e 0x27d44d7804711a6 0xeac00f801d0026) (w 0x144e6800d002e 0x360b8800593b2 0x44a009c5870009 0x5e006800507e6)) (q (w 0xfcc63281cd10b9 0x76002801301ca 0x16241ef8b210c19 0x2a8c51987d30b76) (w 0x5d400e89f5065e 0x29f463288d310ba 0x5c4bc801301ca 0x141f98019139a))) (q (q (w 0x8c006c00d13de 0xfcc03c4013800a 0x1400680130b1e 0x362e9815c800b) (w 0x1a4c19780b51b2d 0xcb4224401386de 0x7633b8012802f 0x1aa00fcd391181)) (q (w 0x26543c1402382ea 0x282c5ed86e301f2 0x33c06a85bd154e 0xd02023c7d10fa6) (w 0x1540ed84110902 0x64c41281dd0f36 0x174429d85490ab2 0x176c34785790ad6)))) (q (q (q (w 0x62c004873507be 0x6c41c088c31446 0x33a42ce894d035e 0x176c2bc869f1a72) (w 0x10d4499805b12fa 0xf7c6c5406b839e 0x5dc33284950306 0x2a5402440799526)) (q (w 0x1ebc03483e7015a 0x38c1de404999d6 0x222043c6970cf2 0x282c4218815027e) (w 0x21c3de87c10f86 0x31241f380690276 0x24cc2bc8973110e 0x354567867912de))) (q (q (w 0x15e45c080490196 0x33a451f81cf1266 0x25344b586790d3e 0x1e446184351a72) (w 0x16c035859d0cfa 0x11d404281de80d3 0x1c444383411436 0x15e45df806900aa)) (q (w 0x6bc035896f1266 0x73c02d8d39129a 0x33dc1894085886a 0x1a41f78517145a) (w 0x21e03584950306 0x21403481730371 0x230c4b78087177e 0x1ac2ce867d00f2))))))) (q (q (q (q (q (q (w 0x2054044406980b6 0x2163e087c31086 0x14e402c87611031 0x3a40aa81510002) (w 0x2141de81ad1682 0x2e04443834108ea 0x634b829912e6 0x21634f81a70961)) (q (w 0x644381730001 0x2bc1ef8c3d07a9 0x167404286650926 0x54000808580e2) (w 0x230c03483270672 0x253451f896f00f2 0x34e4674859d0cfa 0x73c02d869f093e))) (q (q (w 0x603584351266 0xfc268819f0769 0x5633c836f0d26 0x10a42568cab0249) (w 0xc4429c8a8109f6 0x287440a80951342 0x11d43e887d9140e 0x214447817d1732)) (q (w 0xcac190832d115e 0x1a4c1b789c5002a 0x27744ac89a704e2 0x13424f89d313ae) (w 0x34e40e780011702 0x2b9c57e40158d3e 0x17442a481930792 0x288c0c5800907be)))) (q (q (q (w 0x131c4d988d70cf2 0x172034c59d0122 0x1f6c5518a8d02f6 0x12c41f38557104a) (w 0x242b586650a76 0x11844608a230316 0x1a44b28ddd0d1e 0x9c434f859d1a72)) (q (w 0x8dc039405d8af2 0x1a6511818b0012 0x24426388bb11ae 0xcb418f867d0b3a) (w 0x1a7c674873500ba 0x1a4460406b80b6 0x1ac4b28c7508c2 0x16c39a805d063e))) (q (q (w 0x167434f8ce91a72 0x255a02ec2710cfa 0x34e402e89d10122 0x2e64042889280bb) (w 0x272c56d8a070fa2 0xbc14c81af116a 0x1744f989ad12be 0x40e780151a72)) (q (w 0x140431d81c2802b 0x3545058bdb0dc6 0x27458987d3019e 0x19e4197817519f2) (w 0x269c4ed88cb04e2 0xbe4e989d712b2 0x151c021853b1869 0x65c0678a07154e))))) (q (q (q (q (w 0x2c4c3e885bb0326 0x2a345198989103a 0x15e4138887d0692 0x233434b81af0532) (w 0x10e1978679098e 0x1c402480cb159d 0x235433c832f0086 0x1e45c084c7118a)) (q (w 0x2c4c02340438af2 0xcbc519881d0776 0x7c4b1867902ea 0x15e4021895b12a6) (w 0x167403c802f04e2 0x33a400a87210cfa 0x73c0008d390d3e 0x234200fc04d1702))) (q (q (w 0x7c59a895f0046 0x1e403e81e9005e 0x167433e80150e42 0x13469c878919d2) (w 0x40e78b810d3e 0x25ea000c019000a 0xa640d78b0d1ad6 0x25ba00ac04d12e2)) (q (w 0x182c4ed401f80b6 0x22017c9dd134e 0x10e511818b0096 0x1340e780151186) (w 0xb9200ac05b12fa 0x2a2c32a8b3d0116 0x13417b8d2514e2 0x2532023c5a30d3e)))) (q (q (q (w 0x73c023805b002a 0x12140d389e0802b 0x2e6400b88971172 0x6bc5828a070fa2) (w 0x235a024c9db13f2 0x4c4ee80230086 0x35ac02680490cee 0x4e0e780150b46)) (q (w 0x258c3b880431181 0x11c00a801312ca 0x4e6b5804d039e 0x35ac4e7801d13a1) (w 0x255c0e78013003e 0x1f2c00981cf008e 0x600c80050002 0x160008cfb137d))) (q (q (w 0x1b1c50f85330041 0x3aa009c677065e 0x5619783bb1476 0x1fe46b38ab10151) (w 0x273200cc2f1071a 0xcdc15c4005800a 0x401d401d856a 0x86c28189b2803f)) (q (w 0x13400088028043 0x16c4b94023800a 0x11e02d897c8087 0x276a024c0911365) (w 0x8e002804d0046 0x28a4360872f0b19 0x17600283050002 0x176c1b787050891)))))) (q (q (q (q (q (w 0x17602e832d1366 0x742ae863511b1 0x3cc4678279094a 0x1ebc1bf837905ae) (w 0x176c47e8dd9120a 0x36d41e78043008e 0x6bc2bc8299009a 0x1cd4183401d8092)) (q (w 0x74182805d00b6 0x14010821b0046 0x7c10d8953003e 0x7600f821b135a) (w 0x40028ca51105 0x34e4002401d803a 0x25aa00ec01d0043 0x10e25b802380b6))) (q (q (w 0x241c4d94047800a 0xcec55187d31416 0x27cc472895e8093 0x217c024405b93ae) (w 0x1cd401b805b04e2 0x13a419d86dd009a 0xa1400240378756 0x254c09c81808093)) (q (w 0xca41578641134e 0x2a9c505860d0dc6 0x16ac3e887d3140e 0x2c4c42f80cd01a2) (w 0x9c440e86231546 0x36d41e7833b0cee 0xdc0248845009a 0x7c00e84e9008e)))) (q (q (q (w 0x5ec023401d800a 0x76010801f003a 0x445584b71151 0x8a00ec011003a) (w 0x400281f30436 0x861648062803f 0x23201bc005003a 0x1a6c39080f1001a)) (q (w 0x2442638221118a 0x269433d8147006e 0x7402689b11006 0x400281f30436) (w 0x86c4d6801f0756 0x36000800503e6 0x21ac3e280f30f71 0x1394459401f81d6))) (q (q (w 0x208c00a836506d6 0x54299801e802b 0x4ec4a88afd032e 0x19dc14c81af02fe) (w 0x5634a8271065e 0x1400080430075 0x29e42ae401f8022 0x11b42ee83e91a56)) (q (w 0x254c0108579002a 0x1344d389a91a72 0x2e04006801d000a 0xec25b80010076) (w 0x36000801f0022 0x344de88451395 0x82c427400d8002 0x22242ec85b8802b))))) (q (q (q (q (w 0x21e45cc87031456 0x332450387c50fa2 0x140c1b7897f15b6 0xec00686071366) (w 0x51c0d782990002 0x76002804d134e 0xc6c18386071991 0x340028011096e)) (q (w 0xdbc00980010076 0x1a440088503003e 0xd40a380010076 0x340028011096e) (w 0x72009c0010076 0x343038005169e 0x4e0088013003e 0xec00984b70021))) (q (q (w 0x1400687cb0002 0x1600589648003 0x25f2006c00b11ad 0x2c4e840138016) (w 0x29a40278294803b 0x216c3e2836f1786 0x19cc3588851143a 0x347200fc0010d12)) (q (w 0xcac0008673021a 0x18400f84be8043 0x2f0c095895115fa 0x1b1c000867306de) (w 0x1904226401f865e 0x31c57d81990e06 0x20e437e403786de 0x52021c5e70356)))) (q (q (q (w 0x43448673065e 0x1a240108036802b 0x1fc1d740378002 0xa643a98b81017a) (w 0x216c3e2836f00c2 0x11e00086730d62 0x434681270021 0xad425f82b68093)) (q (w 0x1fa026c0010ce6 0xe1c3e88041140e 0x1ba400b896715c2 0x2e04339817b065a) (w 0xdbc000868d0532 0x1064ff8000802f 0x288c016404f82e2 0x25145158628805b))) (q (q (w 0x22a44d6831f00ee 0x12411a803f1362 0x127c02380c7097a 0x216c3e286090fb6) (w 0x1ac44288a1d06de 0x13c00584730ce6 0x2024c0410002 0x10a45bb405b9356)) (q (w 0x1d541908a231a8e 0x2e04454804d118a 0x21641208037097a 0x127c0238299154e) (w 0x2f0c3a987db0042 0x268442d87c500c2 0x1ac44288a1d06de 0x10400584730ce6)))))))) (q (q (q (w 0x16c23d8001009e 0x125c000804f0092 0x12f400040218002 0x2c01089b3006f) (w 0x7c4a940218002 0x26ca00fc001097a 0x25c00f8047897a 0x1d4c3e2849f0042)) (q (w 0x1ac44298a0b10b6 0x13c00584730ce6 0x25aa00fc0010082 0x400f8021897a) (w 0x37346a3401f8022 0x26b4340808100ee 0x1d44d888a91456 0x269c00085770082))) (q (w 0x13c01f831f006e 0x288c0408d46807f 0x26c445489ad0eaa 0x15dc03a84bd118a) (w 0x127c00b803f0002 0x498082 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,983093),(2,100064014835766),(3,9798992004),(4,14631420108),(5,2089081),(6,86869875302430),(7,732897077063310508672084484104),(8,96),(9,105561572974656),(10,34896920129756052148408557316846387822767640838150),(11,38386973828460081723121693),(12,927847638392627344),(14,8456708192),(15,864791190993018920),(16,105561237233728),(17,16710795328),(18,1507461),(19,1144046812007162014),(20,628946084029514194540286951537),(21,66498447197157976588894352),(22,135254360293535),(23,42208100602878679869259147054854627381),(24,70126183868684796527968296),(26,139654150996065),(27,6510256181),(29,14362280022),(30,11363757363134139375636),(31,2576173060531386644146906907009052),(32,1753141),(33,7748766872050815107021541919285289),(34,5213183455723991503474885223579688),(35,139646433435745),(36,2576173060531608149197577574064168),(37,9372031483412243456041),(38,762596453855854163665596112902),(39,15502581800),(40,1139543211574263965),(41,93696436957034982704324649),(47,139104396001476),(48,11437526295343385714695),(51,16175145000),(55,139104395731101),(58,1122344),(60,1148552060969083039),(61,20106723629176317131498320186482860038),(64,16174915720),(65,1416241616946047114659289559685935325293830161),(68,4103816254873738940868619684906624216276918289),(71,1148554258851397752),(74,11437553313092724973609),(79,11363757328498583478292),(80,139100905914525),(85,116008275722372),(86,1022615549662047239505007009833),(91,100059853537332),(93,74962477582580656228229240),(94,38387859353240412939870237),(98,9408879927317052702761),(107,1080982118740500532),(109,10000425012),(110,968361341596360756),(112,10537312308),(114,140203236450511),(115,702643465285042229),(127,589389166230694606219403856973695744811039),(135,93696436957029485011869727),(138,6288175926842787762340842975961129),(146,119861197504711),(148,968354193227153462),(151,118204345876519),(152,9335151509363181977755),(162,127008492937348),(163,16710795318),(164,7932924197848627708051),(165,1032478867289171909012273487901),(171,38388006954214600514904086),(173,117653515960360),(175,1499176),(184,15503908904),(193,14161166473),(195,16846086342),(206,11073388584),(208,1139516820878729328),(209,11074052148),(214,93696104699460626541699079),(219,5192925804921125558675784078925983),(224,2256072911878318934955154245930838851914571131758160642077),(227,112710479159430),(233,9150449853405432553513),(234,118210855846020),(240,402935533451752783364038463569854342660104),(243,38388007003782237519675484),(245,1112492474402897972),(248,2576175538225075449395465035399212),(249,16711860310),(254,792325151158059392655660867625),(255,307041168638452088749129302044),(258,7932924208295196221575),(266,16711868468),(269,8322211925),(270,307041168638452088749129244700),(272,139654957023358),(275,945894393560867997995703713862),(276,115463853326531619520241686),(280,73753035303663857673084969),(289,122060220809399),(290,15237542063728671211558),(292,131949516423265),(295,134156593717453),(327,1581096),(334,314473948506191866878059012134),(341,981897982155620454),(344,127007351947400),(350,8377167536142372381234372583161959),(351,103916265316404),(352,101715899752500),(354,314473344338429959794820833318),(357,9002857882567748780084),(360,9372053993164111397022),(374,12416639028),(380,1581108),(382,12415565864),(383,16711622708),(398,16644751446),(445,14093884494344469569567),(462,1044962121572483205),(468,1040449720550473860),(478,11437445230550093045801),(484,89464680079549716725309476),(487,1491011),(489,139104396001444),(502,33550864654078496276004868),(525,130305886830728),(544,16174915748),(551,38387564200847577683779625),(564,136349374939152),(569,139653412757623),(573,126451958202465),(579,86869539561502),(584,1878069769794920477),(587,100063679094838),(598,14899929286),(609,136905708339252),(610,15503909074),(621,136904768675892),(622,314473646274736963220765335593),(629,1116993871516991540),(655,38388006895667805359087654),(656,118210453495965),(674,127556637491333),(689,11806208975237504294929),(690,5192928282312656551875744227770527),(694,140204444623032),(707,139654084747479),(710,139102583783488),(727,11363739315200122454036),(731,15973802199),(742,8053899348),(769,2007092),(773,2576175539736011313440872974442549),(795,2576165632589140860415081416417321),(858,139102583701558),(859,118207835955252),(869,945840594076459060),(874,7647018130938571280943393435738153),(885,85771907293237),(886,77682819061747089103364260),(902,140754200363060),(927,25994340227052891329839108),(932,127558516514868),(934,1116998272919175221),(937,3547445),(938,1139531116677685405),(953,4686036011203080994878),(958,16912449588),(963,17114800312),(966,299617157098853683939135225864),(970,3449129),(973,3547433),(991,16107634740),(994,3547447),(1005,3547457),(1008,117660092907572),(1009,2454463747325593096465756769722385),(1034,3514721),(1057,3481969),(1063,419247152002633912475140212974033521770502),(1078,3137845),(1085,702640713217089569),(1096,2454463750047115234808000911056925),(1102,4464580473187998277652),(1138,2576175535806817837663254319800352),(1150,124826276857168573564903465),(1155,14020097521897922011165),(1157,37783433390982034291671069),(1176,16107708528),(1184,9482761497898582409408),(1185,11806353092076256960529),(1186,1139532215585316948),(1197,876598),(1245,16912449657),(1279,1753209),(1281,1507473),(1283,3383607),(1284,14093884498192760234015),(1285,3416445),(1287,421971238626495623837783361260723659489286),(1294,3383679),(1297,14430101663),(1313,81919253839900),(1315,1148557009912398008),(1317,11363487112520941248532),(1327,89464347848994209547993124),(1331,14899929223),(1335,14056991010045139886135),(1354,127557107761288),(1363,3383655),(1376,134155989696645),(1383,1212561),(1386,136901613486132),(1387,136901613240372),(1389,11437553318590417354790),(1397,2629929),(1399,11806488217657465503775),(1406,11363716799950899028004),(1410,11437553318590417379366),(1411,14093884498194371297374),(1413,14020097521899197399100),(1414,38388006895662307465281567),(1426,17181909176),(1429,139104395755684),(1439,1720444882952634419),(1455,19647332212727234408218646),(1472,67),(1478,16912425077),(1484,96718751479049957876768785),(1493,14093884498194169970750),(1502,1212551),(1517,14020088509750529499195),(1521,1720514703551979614),(1528,14430027871),(1536,257511175503540295367743766536),(1537,118211594346631),(1541,139650191532151),(1551,139652943683742),(1557,68628656917386993693616709084740247593),(1567,15503966423),(1571,1085495066833854599),(1574,255035295425001063863829135382),(1586,140202431144134),(1601,16712122552),(1631,1286277),(1636,1157562001754292308),(1657,1507463),(1658,1035947774888738918),(1660,11806353092075787255839),(1661,136347495702615),(1669,1044953324808372359),(1688,15503909011),(1710,1144036915731349662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2610518 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x33d406c81d51529 0x1d45118cbf0e9a 0x276c46588af0eaa 0x1abc00b803f0092) (w 0x4020849f009e 0xfe008801f0aea 0x255c024c4970001 0x201fc03f00b7)) (q (w 0xfc02ec96f0042 0x2eac436804c807f 0xcbc0da855502ae 0x5c017836f0532) (w 0x127c339860b0a3e 0x13c020800b08e6 0xfc36e801f0002 0x12f44ab40178022))) (q (q (w 0x174000801712a6 0x26cc01b801c802f 0xa3c000800b002e 0x425e88a8802f) (w 0xbe05e8000803f 0x274200bc15f002d 0x7f44b54037808e 0x40201fc4bd12a6)) (q (w 0x5c00086af03a6 0x216c3ed803e8083 0x19cc0058c0b0d62 0x1040388001002e) (w 0x4c0078898807f 0x34c401f89dd000a 0x1c40368065000e 0x216c3cd804100aa)))) (q (q (q (w 0x19cc0058c0b0d62 0x4ba007c001002e 0x744b78b0500a6 0x216c3e2800f12ae) (w 0x19cc0058c0b0d62 0x922007c001002e 0x158c444401384e2 0x400b8375097a)) (q (w 0x7a01fc001090e 0xfa00fc487005e 0x1ac442d87db159e 0xbe00086730d12) (w 0x400b801315dd 0x1164207859b090e 0x4a425682d100ca 0x2c06c80df03aa))) (q (q (w 0x1ab4017801f0002 0x216c3ed800f059e 0x433986890d62 0x2ef40a481288027) (w 0x22a200fc2cf197e 0x5c00088890fc6 0x2b3c00f887b097a 0x1bda00fc0010d12)) (q (w 0x12f44d880a1128a 0x543298669040a 0x19460181870836 0x37c0e381d50072) (w 0x256c0008b8101b2 0x1ab40168a23059e 0x5600b80cb1496 0x269c113804b1359))))) (q (q (q (q (w 0x1ac44288a1d154e 0x400b86730d12 0x12c427d83e7097a 0x4356800b0486) (w 0x26c402f89ac805f 0x282c45489071122 0x19cc34486b110a6 0xcc25e8001002e)) (q (w 0x199406180ab0067 0x7c00a86eb005e 0x3c3568013005a 0x287442d87530fb6) (w 0x19cc34486b110a2 0x9c2c340138002 0x39a017c0010016 0xbc00f80150066))) (q (q (w 0x4c69884c50cca 0x216c3a987db001e 0x1a243588851143a 0x401080010ce6) (w 0x2c01b400f8022 0x52a007c00f0002 0x3a450786cf064a 0xe040d682d500f6)) (q (w 0x1f144298b810532 0x19cc34486b110b6 0x2712009c001002e 0xb44354801588f6) (w 0xfd4256840f08b2 0x42bd85750016 0x200fc065002e 0x15d41ce8033802a)))) (q (q (q (w 0x3c00b80010af6 0x1c6988032807f 0x5c000857b00da 0x1b469880068083) (w 0xcc01f83a8809b 0x74c679857b0082 0x3c00b80010d5e 0xce2bd8032807f)) (q (w 0xb42027c0170002 0xfcc61f840f08b2 0x2c00f8041009e 0x342a00fc5750002) (w 0x275a020c57500ca 0x42bd857d0096 0xfcc54a404f802e 0xb4020804f009a))) (q (q (w 0x15d4000800b003e 0x3e01f800f0d5a 0xac2dd822f0a8d 0x7c418f81e70282) (w 0x2c1c01e809f109e 0x400b8b810ce6 0x214450e885b0ea6 0x7c0378114803f)) (q (w 0x1f140078bbd0196 0x311c5f1803910b6 0x2a9c50e80430b36 0x5c33986b110a2) (w 0x12b427d800b1816 0x3ea00fc00107ea 0x2c01a402b8dd6 0x16bc504821c8073)))))) (q (q (q (q (q (w 0x25641bd889d012a 0x32c01c801f1196 0xeac0158123177a 0x216c3a987c5001e) (w 0x287427d8be3183e 0x5c33986b110a2 0x19643268d5d1816 0x116429184cf05a2)) (q (w 0x2c032859b081e 0x7e1fa84ad0002 0x27144ab810f1191 0x7600b8001003a) (w 0x12b427d88fd092d 0x19cc358885107ea 0x40058c0b002e 0x2c023800f1262))) (q (q (w 0x7400f847b0002 0x19cc358885b0f8a 0x7e000800b1816 0x1f141de8381090d) (w 0x2c60586b110b6 0x12400080170ce6 0x21445538c2a8057 0x400b86730d62)) (q (w 0x297c57e40398bb6 0x1407f81af032a 0x127c01589eb001a 0x1ac442d87530f36) (w 0x5c339800b1816 0x1543c640058002 0x3640ff80fb042e 0x32fc507800715fa)))) (q (q (q (w 0x8a4457806101d2 0x28240098381012a 0x25644e9850906f6 0x7c00288cb13ba) (w 0x3c1d58b81003a 0x287442d87530f8a 0x2c60586b110a2 0x1600080170ce6)) (q (w 0x51416884630b6d 0xe1f986a90006 0x22a2002c02f0009 0x3600084bd120e) (w 0x344d284911159 0x214c50580011376 0x68415e8014801b 0x3c1788521001a))) (q (q (w 0x11cc3588851000a 0xdc00086730016 0x24c2006c0010016 0xbc400680270052) (w 0x3c000800b000a 0x400b8033000b 0x1c0268544801b 0x3469883f30006)) (q (w 0x400285750016 0x4041e081b6800b 0x8c408e840302ca 0x2b0453384ad000e) (w 0x2432686590a26 0x5c025859b005a 0x288c00780010016 0xe400a4009800a))))) (q (q (q (q (w 0x16c00789310002 0x40058c0b0012 0x36000800b006e 0x34c426281830561) (w 0x14354802d07e6 0x24498400d801a 0x3c00080170afa 0xb40c18a948013)) (q (w 0x1aa469883f3098a 0x2600285750012 0x341788a030031 0x3c0028a230012) (w 0x1b52000c00113fe 0x40ad400589f6 0xcd40bd88e48013 0x3e2ed84dc801b))) (q (q (w 0x32009cb0d11a5 0x417e400d89d2 0x5c403a8030802b 0x540008067033a) (w 0x43df40098012 0x1dca004c009002a 0xdbc2bd86b1000a 0xb40018006800b)) (q (w 0x1aa41278d310e92 0x42cd86030a7e 0x254c00289a68007 0x2e346058035097a) (w 0xb400940058006 0x29ba009c65d052e 0x564728b0b0a5a 0x180c22080130595)))) (q (q (q (w 0x2ef400340138002 0x225404188d301ba 0xccc00981a3159e 0x6bc4f1831f0646) (w 0x22dc07089af09c2 0x11a2009c001001a 0x38400988e502fa 0x27dc00684e1116e)) (q (w 0x144ec89af12c2 0x1df400083cf0006 0xb12002c0010012 0x6bc31b83e717e2) (w 0x26cc4d3836f0af6 0x125c0018017897a 0x1adc0ea40199816 0x19941f180bb0962))) (q (q (w 0xf4c2208b2b0cb2 0x204092401d8002 0x76459f805517e2 0x281c50e879515b6) (w 0x2e6413787d10faa 0xdbc0288acf112a 0x1b2a00fc01d0326 0x75409284950262)) (q (w 0x1c42428081081e 0x42cd85c50c06 0x164284873e804f 0x76414f8b3f00ae) (w 0x281c50e879515b6 0x9bc3e887d516be 0x5ec01388951732 0xb0415f801f116e))))))) (q (q (q (q (q (w 0x6bc00e81930346 0x27dc1b7800313b2 0x1400c89610002 0x782002c009079e) (w 0x2254137894315d6 0xf7c0c9805500e2 0x23c2e384410102 0x166c03c88d306da)) (q (w 0x7e000800b0c06 0xedc3e886450489 0x9e0bd83351216 0x14005801f12c1) (w 0x2c00c40058012 0x276400980148033 0x19d427089f70006 0x11040474003935e))) (q (q (w 0x560d184ea8027 0xe00180010026 0xc3be80150039 0x641e789610002) (w 0xe18e8009000a 0x5a002c00101ad 0x302c004800b0b0e 0x125c4ff80030016)) (q (w 0x3e2bc800e8017 0x1bec363858713b2 0x224234401393de 0xaaa00ac00101c2) (w 0x39406283f318ca 0x9c45b401793b2 0x210c40a8bdb002a 0x1f4c3eb87d91416)))) (q (q (q (w 0x1a5c138836d19f2 0x288c2b24015835e 0x154400a88d30a36 0x4c4fb86a5002e) (w 0x1df439c867509c2 0x25844d783ab079e 0xa72009c00113de 0x176c00781af0af2)) (q (w 0x27bc37d858713b2 0x156c1f68558801f 0xb4c1e486470036 0x3a45038aa70f2a) (w 0x30043e887d501da 0x5d41b68cf9189a 0x15e40d7869704e2 0x20f40bd81c0802b))) (q (q (w 0x1405688b70fa2 0x15e400a88d30a36 0x3c4fb80170da2 0x241e780130dba) (w 0x27bc4df896113c6 0x82001c0030016 0x16000800305f2 0xc00282f912f1)) (q (w 0x33ec25d80038002 0x332438640038006 0x136c01d40058002 0x1abc2ce80050436) (w 0x112002c0030002 0x4301819d00ea 0x3452180fc8013 0x320c4d986590012))))) (q (q (q (w 0x26b456a870d0ada 0x1abc2e68023028e 0x1f82004c0010b3a 0x2417f8215096e) (w 0x160008003000a 0x113c0ce86ed03d5 0x7cc11086590a06 0x1c3410a8a470986)) (q (w 0x173400086030b3a 0x2b54011877d0d5e 0x1cd459240098002 0x2e1d586070df6) (w 0x8c00587871365 0x1400486dd15aa 0x320a004c0010006 0xea005cb251282))) (q (q (w 0x4357821b042a 0x417f800a801b 0x181c001800d0dba 0x261d58009000a) (w 0xbe410a858d0015 0x14303800105fe 0x2a004c0030012 0x1430382150d6a)) (q (w 0x2dc1d5800315ae 0x36a001c0010012 0x417640058002 0xe00180108003) (w 0x94003800501f9 0x1800119e6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h64 h75 h76 h80 h100 h106 h112 h114
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610518 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3726,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1060 85),(R u100 Z1845 100),Z2855⟩,⟨⟨Z284,Z3900,Z284,Z284⟩,Z1220,(R u100 Z2050 100),(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),Z4008,(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u80 80) u108 108)⟩,(R u76 Z1437 76),Z2387,(R Z3234 u64 64)⟩,⟨⟨Z830,(R Z4082 u106 106),Z830,Z830⟩,Z1572,(R Z2672 u36 36),Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3787,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1085 21),(R u101 Z1896 101),Z2894⟩,⟨⟨Z358,Z3944,Z358,Z358⟩,(R u121 Z1265 121),(R u44 Z2175 44),(R u121 Z3029 121)⟩,⟨⟨(R Z670 u69 69),(R Z4025 u112 112),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1501,(R Z2431 u112 112),Z3291⟩,⟨⟨(R u114 Z927 114),Z4102,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1598,(R u114 (R u100 Z2689 100) 114),Z3521⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3828,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1141 21),(R u101 Z1939 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z440 65),Z3965,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1328,Z2276,(R Z3103 u108 108)⟩,⟨⟨(R Z721 u80 80),Z4044,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1527,(R u114 Z2586 114),Z3321⟩,⟨⟨Z972,Z4131,Z972,Z972⟩,Z1639,(R Z2776 u50 50),Z3577⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3873,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1187,(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z497 76),Z3985,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1389,Z2341,(R Z3180 u64 64)⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z4062,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,Z1550,Z2627,Z3399⟩,⟨⟨(R Z1015 u28 28),Z4155,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u100 Z1751 100),Z2814,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3741,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1065 85),(R (R u100 Z1865 100) u108 108),Z2860⟩,⟨⟨Z293,(R Z3907 u106 106),Z293,Z293⟩,Z1224,Z2064,(R u57 Z3000 57)⟩,⟨⟨Z621,Z4012,Z621,Z621⟩,Z1442,Z2392,Z3239⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4086 u112 112),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1583,(R u114 (R u100 Z2676 100) 114),Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3797,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),Z1905,Z2906⟩,⟨⟨(R Z401 u80 80),(R Z3950 u106 106),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u121 Z1280 121),Z2207,(R u121 Z3039 121)⟩,⟨⟨Z678,Z4030,Z678,Z678⟩,Z1510,Z2437,Z3297⟩,⟨⟨Z941,(R Z4118 u106 106),Z941,Z941⟩,Z1603,(R u100 Z2693 100),Z3531⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1154,(R u37 Z1960 37),(R u57 Z2928 57)⟩,⟨⟨(R Z455 u75 75),(R Z3972 u112 112),(R Z455 u75 75),(R Z455 u75 75)⟩,Z1338,(R u101 Z2304 101),(R u57 Z3111 57)⟩,⟨⟨Z731,Z4048,Z731,Z731⟩,Z1533,(R u114 Z2590 114),Z3327⟩,⟨⟨Z983,(R Z4136 u112 112),Z983,Z983⟩,(R Z1655 u80 80),(R u114 Z2792 114),Z3591⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3878,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1193,Z2009,(R u121 Z2944 121)⟩,⟨⟨Z524,Z3990,Z524,Z524⟩,(R Z1393 u75 75),Z2345,Z3186⟩,⟨⟨(R Z776 u75 75),Z4066,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1557,Z2641,Z3424⟩,⟨⟨Z1024,Z4159,Z1024,Z1024⟩,Z1782,Z2826,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R Z1075 u69 69) 85),(R (R u100 Z1870 100) u108 108),Z2875⟩,⟨⟨(R Z322 u5 5),Z3913,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1229,(R u57 Z2080 57),(R u57 Z3011 57)⟩,⟨⟨Z645,Z4016,Z645,Z645⟩,Z1470,Z2420,Z3252⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4094,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1587,Z2680,Z3508⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1109 85),(R u37 Z1913 37),Z2910⟩,⟨⟨(R Z405 u80 80),Z3955,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1305,(R (R Z2220 u75 75) u108 108),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z693,Z4034,Z693,Z693⟩,Z1514,(R u44 Z2446 44),Z3305⟩,⟨⟨Z946,(R Z4122 u106 106),Z946,Z946⟩,Z1620,(R u37 (R u21 Z2720 21) 37),Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R u121 Z2932 121)⟩,⟨⟨Z476,Z3977,Z476,Z476⟩,(R Z1362 u28 28),(R u101 Z2320 101),(R u121 Z3132 121)⟩,⟨⟨Z741,Z4052,Z741,Z741⟩,Z1540,Z2594,Z3337⟩,⟨⟨Z988,(R Z4140 u112 112),Z988,Z988⟩,(R u37 (R u1 Z1677 1) 37),(R u114 Z2796 114),Z3614⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3882,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1200,Z2025,(R u57 Z2949 57)⟩,⟨⟨Z531,(R Z3996 u106 106),Z531,Z531⟩,(R u76 Z1426 76),Z2365,Z3206⟩,⟨⟨Z785,Z4072,Z785,Z785⟩,Z1561,Z2645,Z3447⟩,⟨⟨Z1034,Z4163,Z1034,Z1034⟩,(R u100 Z1797 100),Z2839,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1079 21),(R u101 Z1891 101),(R Z2884 u64 64)⟩,⟨⟨Z335,Z3917,Z335,Z335⟩,(R u57 Z1239 57),(R Z2112 u106 106),(R u57 Z3015 57)⟩,⟨⟨Z651,Z4020,Z651,Z651⟩,(R u85 Z1490 85),Z2426,Z3260⟩,⟨⟨(R Z906 u50 50),Z4098,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1592,(R u114 Z2684 114),Z3514⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,(R u21 Z1130 21),(R u101 Z1934 101),(R u57 Z2918 57)⟩,⟨⟨(R u1 Z417 1),Z3959,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1312 u28 28),(R u44 Z2226 44),(R Z3099 u108 108)⟩,⟨⟨Z702,(R Z4039 u106 106),Z702,Z702⟩,Z1518,(R Z2459 u64 64),(R Z3316 u112 112)⟩,⟨⟨Z959,Z4127,Z959,Z959⟩,(R (R Z1631 u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3570⟩⟩,⟨⟨⟨Z153,Z3862,Z153,Z153⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z486 76),Z3981,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1366 u28 28),Z2332,(R u121 Z3144 121)⟩,⟨⟨Z748,Z4058,Z748,Z748⟩,Z1544,Z2616,Z3352⟩,⟨⟨(R Z1010 u28 28),Z4151,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u101 (R u65 Z1703 65) 101),Z2806,Z3618⟩⟩,⟨⟨⟨Z261,Z3886,Z261,Z261⟩,Z1214,(R u100 Z2043 100),(R u57 Z2956 57)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u80 80),(R Z4000 u112 112),(R (R u76 (R Z612 u75 75) 76) u80 80),(R (R u76 (R Z612 u75 75) 76) u80 80)⟩,(R u76 Z1432 76),(R (R Z2381 u106 106) u112 112),Z3210⟩,⟨⟨Z792,Z4076,Z792,Z792⟩,Z1566,Z2654,Z3456⟩,⟨⟨Z1040,Z4167,Z1040,Z1040⟩,Z1808,Z2850,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3727,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1061 85),(R u100 Z1848 100),Z2856⟩,⟨⟨Z287,Z3901,Z287,Z287⟩,Z1221,Z2053,(R u121 Z2979 121)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z4009,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,Z1438,Z2388,(R Z3235 u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4083,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1573,(R (R Z2673 u36 36) u50 50),Z3489⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3789,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1086 21),(R u101 Z1898 101),Z2899⟩,⟨⟨Z377,Z3945,Z377,Z377⟩,(R u121 Z1271 121),(R u44 Z2177 44),(R u121 Z3036 121)⟩,⟨⟨Z671,Z4027,Z671,Z671⟩,Z1504,(R Z2432 u112 112),Z3292⟩,⟨⟨(R u114 Z929 114),(R Z4114 u106 106),(R u114 Z929 114),(R u114 Z929 114)⟩,Z1599,(R u100 Z2690 100),Z3522⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3829,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z441 65),Z3966,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1335,(R u37 Z2278 37),(R Z3104 u108 108)⟩,⟨⟨Z722,Z4045,Z722,Z722⟩,Z1529,(R u114 Z2587 114),Z3322⟩,⟨⟨Z979,Z4132,Z979,Z979⟩,Z1641,(R Z2778 u50 50),Z3578⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3874,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1189,(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨(R u76 Z499 76),Z3986,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1390 u75 75),Z2342,(R Z3181 u64 64)⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z4063,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,Z1553,Z2630,Z3408⟩,⟨⟨Z1020,Z4156,Z1020,Z1020⟩,(R u114 (R u100 Z1754 100) 114),Z2815,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),(R (R u100 Z1866 100) u108 108),Z2863⟩,⟨⟨(R Z296 u69 69),Z3908,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1226,(R u57 Z2067 57),(R u57 Z3001 57)⟩,⟨⟨Z622,Z4013,Z622,Z622⟩,(R u21 Z1449 21),Z2399,Z3245⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4089,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1584,(R u114 Z2677 114),Z3500⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1106 85),(R u37 Z1908 37),Z2907⟩,⟨⟨Z402,Z3951,Z402,Z402⟩,Z1282,(R Z2217 u108 108),(R u121 Z3040 121)⟩,⟨⟨Z684,Z4031,Z684,Z684⟩,Z1511,Z2439,Z3299⟩,⟨⟨Z943,(R Z4119 u106 106),Z943,Z943⟩,Z1606,(R u37 (R u21 Z2710 21) 37),Z3540⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u57 Z2929 57)⟩,⟨⟨Z459,Z3974,Z459,Z459⟩,Z1339,(R u101 Z2311 101),(R u57 Z3112 57)⟩,⟨⟨Z735,Z4049,Z735,Z735⟩,Z1536,(R u114 Z2591 114),Z3328⟩,⟨⟨Z984,(R Z4137 u112 112),Z984,Z984⟩,(R Z1657 u80 80),Z2793,Z3596⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3879,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1195,Z2011,(R u121 Z2945 121)⟩,⟨⟨Z528,Z3991,Z528,Z528⟩,Z1421,Z2346,Z3198⟩,⟨⟨Z779,(R Z4068 u106 106),Z779,Z779⟩,Z1558,Z2642,Z3427⟩,⟨⟨Z1026,Z4160,Z1026,Z1026⟩,Z1785,Z2829,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64)⟩,⟨⟨(R Z323 u5 5),Z3914,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1230,(R u121 Z2102 121),(R u57 Z3012 57)⟩,⟨⟨Z647,Z4017,Z647,Z647⟩,(R u85 Z1475 85),Z2421,Z3257⟩,⟨⟨Z883,Z4095,Z883,Z883⟩,Z1588,(R u100 Z2681 100),Z3509⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1110 85),(R u37 Z1915 37),Z2911⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1309 u28 28),(R (R Z2221 u75 75) u108 108),Z3085⟩,⟨⟨Z694,Z4035,Z694,Z694⟩,Z1515,(R u44 Z2448 44),Z3308⟩,⟨⟨Z954,(R Z4123 u106 106),Z954,Z954⟩,(R Z1627 u28 28),(R u101 (R u85 Z2736 85) 101),Z3566⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3859,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1166 85),(R u37 Z1974 37),(R u121 Z2933 121)⟩,⟨⟨Z478,Z3978,Z478,Z478⟩,(R Z1363 u28 28),Z2325,(R u121 Z3137 121)⟩,⟨⟨Z742,(R Z4054 u106 106),Z742,Z742⟩,Z1541,Z2598,Z3339⟩,⟨⟨Z989,Z4148,Z989,Z989⟩,(R u37 (R u1 Z1678 1) 37),(R u114 Z2797 114),Z3615⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3883,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1201,Z2026,(R u57 Z2950 57)⟩,⟨⟨Z532,Z3997,Z532,Z532⟩,(R u76 Z1428 76),Z2375,Z3207⟩,⟨⟨Z786,Z4073,Z786,Z786⟩,Z1562,Z2646,Z3449⟩,⟨⟨Z1037,Z4164,Z1037,Z1037⟩,(R u100 Z1799 100),Z2840,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1080 21),(R u101 Z1892 101),(R Z2885 u64 64)⟩,⟨⟨(R Z349 u69 69),Z3940,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),(R u44 Z2130 44),(R u121 Z3026 121)⟩,⟨⟨Z654,Z4021,Z654,Z654⟩,(R u85 Z1493 85),Z2427,Z3261⟩,⟨⟨(R u114 Z922 114),Z4099,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1595,(R u114 (R u100 Z2685 100) 114),Z3515⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1131 21),(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z421 1),Z3960,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1314 u28 28),(R u44 Z2229 44),Z3100⟩,⟨⟨Z703,Z4040,Z703,Z703⟩,Z1519,Z2488,Z3317⟩,⟨⟨Z967,Z4128,Z967,Z967⟩,(R (R Z1632 u28 28) u64 64),Z2753,Z3572⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3864,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z488 76),Z3982,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1369,Z2335,(R u121 Z3150 121)⟩,⟨⟨Z749,Z4059,Z749,Z749⟩,Z1545,Z2618,Z3378⟩,⟨⟨(R Z1011 u28 28),Z4152,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u101 (R u65 Z1704 65) 101),Z2811,Z3619⟩⟩,⟨⟨⟨Z262,Z3896,Z262,Z262⟩,Z1215,(R u100 Z2044 100),(R u121 Z2973 121)⟩,⟨⟨(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),Z4003,(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z613 u75 75) 76) u80 80) u108 108)⟩,Z1433,Z2382,Z3211⟩,⟨⟨Z793,Z4077,Z793,Z793⟩,Z1569,Z2656,Z3458⟩,⟨Z1041,Z1809,Z2851,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),(R u100 Z1850 100),Z2858⟩,⟨⟨Z288,Z3902,Z288,Z288⟩,Z1222,(R u100 Z2056 100),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z618,Z4010,Z618,Z618⟩,(R u76 Z1439 76),Z2390,(R Z3236 u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4084,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1580,(R u114 Z2674 114),Z3491⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3792,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1102,(R u101 Z1901 101),Z2900⟩,⟨⟨Z378,Z3946,Z378,Z378⟩,(R u121 Z1274 121),(R u44 Z2179 44),(R u121 Z3037 121)⟩,⟨⟨Z672,Z4028,Z672,Z672⟩,Z1506,(R Z2433 u112 112),Z3294⟩,⟨⟨Z930,(R (R Z4115 u106 106) u112 112),Z930,Z930⟩,Z1600,Z2691,Z3524⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1143 21),Z1957,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z449 65),(R Z3970 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1336,(R u37 Z2296 37),Z3105⟩,⟨⟨(R Z723 u80 80),Z4046,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1530,(R u114 Z2588 114),Z3323⟩,⟨⟨Z980,(R Z4134 u112 112),Z980,Z980⟩,Z1650,(R u114 Z2790 114),Z3579⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3875,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,Z1190,(R u101 Z1999 101),(R u121 Z2942 121)⟩,⟨⟨Z502,Z3987,Z502,Z502⟩,(R Z1391 u75 75),Z2343,(R Z3182 u64 64)⟩,⟨⟨(R (R Z773 u75 75) u80 80),Z4064,(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z1554,Z2636,Z3412⟩,⟨⟨Z1021,Z4157,Z1021,Z1021⟩,(R u114 Z1757 114),Z2823,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1068 85),(R (R u100 Z1868 100) u108 108),Z2866⟩,⟨⟨(R Z298 u69 69),(R Z3909 u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1227,(R u57 Z2070 57),(R u57 Z3003 57)⟩,⟨⟨(R Z643 u5 5),Z4014,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1461 21),Z2401,Z3246⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4090,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1585,Z2678,Z3501⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1107 85),(R u37 Z1909 37),Z2908⟩,⟨⟨(R Z403 u80 80),(R Z3952 u112 112),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1288,(R (R Z2218 u75 75) u108 108),(R u121 Z3041 121)⟩,⟨⟨Z686,Z4032,Z686,Z686⟩,Z1512,(R u44 Z2442 44),Z3301⟩,⟨⟨Z944,(R Z4120 u106 106),Z944,Z944⟩,Z1608,(R u37 (R u21 Z2716 21) 37),Z3546⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3835,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u121 Z2930 121)⟩,⟨⟨Z465,Z3975,Z465,Z465⟩,Z1340,(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨⟨Z736,Z4050,Z736,Z736⟩,Z1537,(R u114 Z2592 114),Z3331⟩,⟨⟨Z985,(R Z4138 u112 112),Z985,Z985⟩,(R Z1658 u80 80),Z2794,Z3602⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3880,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1197,Z2019,Z2946⟩,⟨⟨Z529,Z3992,Z529,Z529⟩,(R u76 Z1423 76),Z2348,Z3199⟩,⟨⟨Z780,Z4069,Z780,Z780⟩,Z1559,Z2643,Z3441⟩,⟨⟨Z1029,Z4161,Z1029,Z1029⟩,(R Z1787 u36 36),Z2837,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R Z2881 u64 64)⟩,⟨⟨Z331,Z3915,Z331,Z331⟩,Z1232,(R u121 Z2106 121),(R u57 Z3013 57)⟩,⟨⟨Z648,Z4018,Z648,Z648⟩,(R u85 Z1487 85),Z2424,Z3258⟩,⟨⟨Z894,Z4096,Z894,Z894⟩,Z1589,Z2682,Z3510⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u57 Z2915 57)⟩,⟨⟨(R u1 Z411 1),Z3957,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1310 u28 28),(R Z2222 u75 75),Z3091⟩,⟨⟨Z696,Z4036,Z696,Z696⟩,Z1516,Z2450,(R Z3314 u112 112)⟩,⟨⟨Z956,(R Z4124 u112 112),Z956,Z956⟩,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2742 85) 101),Z3568⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,(R u85 Z1167 85),Z1983,(R u121 Z2934 121)⟩,⟨⟨Z479,Z3979,Z479,Z479⟩,(R Z1364 u28 28),Z2329,(R u121 Z3138 121)⟩,⟨⟨Z743,Z4055,Z743,Z743⟩,Z1542,Z2601,Z3341⟩,⟨⟨Z990,Z4149,Z990,Z990⟩,(R u101 (R u65 Z1692 65) 101),Z2799,Z3616⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3884,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1202,Z2031,(R u57 Z2952 57)⟩,⟨⟨(R Z534 u12 12),Z3998,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1429,(R (R Z2377 u106 106) u112 112),Z3208⟩,⟨⟨Z787,Z4074,Z787,Z787⟩,Z1563,Z2647,Z3452⟩,⟨⟨Z1038,Z4165,Z1038,Z1038⟩,(R u100 Z1800 100),Z2841,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3784,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1081 21),(R u101 Z1894 101),Z2887⟩,⟨⟨(R Z350 u69 69),Z3942,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u57 Z1245 57),Z2142,(R u121 Z3027 121)⟩,⟨⟨Z657,(R Z4023 u106 106),Z657,Z657⟩,Z1496,Z2428,Z3262⟩,⟨⟨(R u114 Z924 114),Z4100,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1596,(R u114 (R u100 Z2687 100) 114),Z3517⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3826,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u57 Z2921 57)⟩,⟨⟨Z429,Z3963,Z429,Z429⟩,Z1316,(R u44 Z2235 44),(R Z3101 u108 108)⟩,⟨⟨(R Z719 u80 80),(R Z4041 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,Z1520,(R Z2511 u50 50),Z3318⟩,⟨⟨Z969,Z4129,Z969,Z969⟩,Z1634,Z2767,Z3574⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3866,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z2938 121)⟩,⟨⟨Z491,Z3983,Z491,Z491⟩,Z1372,Z2339,Z3158⟩,⟨⟨Z766,Z4060,Z766,Z766⟩,Z1546,Z2619,Z3385⟩,⟨⟨(R Z1013 u28 28),Z4153,(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1712,Z2812,Z3620⟩⟩,⟨⟨⟨Z264,Z3897,Z264,Z264⟩,Z1216,Z2047,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),Z4004,(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108),(R (R (R u76 (R Z614 u75 75) 76) u80 80) u108 108)⟩,(R u76 Z1434 76),Z2385,(R Z3232 u64 64)⟩,⟨⟨Z797,Z4078,Z797,Z797⟩,Z1570,Z2665,Z3460⟩,⟨(R u21 Z1044 21),Z1811,Z2852,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1064 85),(R u100 Z1854 100),Z2859⟩,⟨⟨Z291,Z3903,Z291,Z291⟩,Z1223,(R Z2061 u112 112),Z2999⟩,⟨⟨Z619,Z4011,Z619,Z619⟩,(R u76 Z1440 76),Z2391,Z3237⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4085 u112 112),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1582,(R u114 Z2675 114),Z3493⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3793,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u101 (R Z1904 u69 69) 101),Z2901⟩,⟨⟨(R Z400 u80 80),Z3948,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u121 Z1277 121),Z2196,(R u121 Z3038 121)⟩,⟨⟨Z675,Z4029,Z675,Z675⟩,Z1507,(R u44 Z2436 44),Z3295⟩,⟨⟨Z936,(R Z4117 u106 106),Z936,Z936⟩,Z1601,(R u100 Z2692 100),Z3525⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1145 21),Z1958,(R u57 Z2927 57)⟩,⟨⟨(R u65 Z450 65),Z3971,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1337,Z2299,(R u57 Z3106 57)⟩,⟨⟨Z724,Z4047,Z724,Z724⟩,Z1532,(R u114 Z2589 114),Z3325⟩,⟨⟨Z982,(R Z4135 u112 112),Z982,Z982⟩,(R Z1653 u80 80),(R u114 Z2791 114),Z3589⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3876,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1191,(R u101 Z2000 101),(R u121 Z2943 121)⟩,⟨⟨(R Z510 u106 106),Z3988,(R Z510 u106 106),(R Z510 u106 106)⟩,(R Z1392 u75 75),Z2344,(R Z3184 u64 64)⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z4065,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,Z1556,Z2639,Z3418⟩,⟨⟨Z1023,Z4158,Z1023,Z1023⟩,Z1765,Z2824,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1069 85),(R (R u100 Z1869 100) u108 108),Z2871⟩,⟨⟨Z320,Z3911,Z320,Z320⟩,Z1228,(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨⟨(R Z644 u5 5),Z4015,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1467 21),Z2405,Z3247⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4092,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1586,(R u100 Z2679 100),Z3505⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1108 85),(R u37 Z1912 37),Z2909⟩,⟨⟨(R Z404 u80 80),Z3954,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1296,(R (R Z2219 u75 75) u108 108),Z3052⟩,⟨⟨Z690,Z4033,Z690,Z690⟩,Z1513,Z2444,Z3303⟩,⟨⟨Z945,(R Z4121 u106 106),Z945,Z945⟩,Z1614,(R u37 (R u21 Z2719 21) 37),Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R u121 Z2931 121)⟩,⟨⟨Z469,Z3976,Z469,Z469⟩,Z1341,(R u101 Z2317 101),(R u57 Z3118 57)⟩,⟨⟨Z737,Z4051,Z737,Z737⟩,Z1539,(R u114 Z2593 114),Z3333⟩,⟨⟨Z986,(R Z4139 u112 112),Z986,Z986⟩,(R u37 (R u1 Z1672 1) 37),Z2795,Z3613⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3881,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1199,Z2020,(R u57 Z2947 57)⟩,⟨⟨Z530,(R Z3995 u106 106),Z530,Z530⟩,Z1424,Z2349,Z3205⟩,⟨⟨Z781,(R Z4070 u112 112),Z781,Z781⟩,Z1560,Z2644,Z3446⟩,⟨⟨Z1033,Z4162,Z1033,Z1033⟩,(R u100 Z1796 100),Z2838,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R Z2883 u64 64)⟩,⟨⟨Z334,Z3916,Z334,Z334⟩,Z1235,(R u121 Z2109 121),(R u57 Z3014 57)⟩,⟨⟨Z650,Z4019,Z650,Z650⟩,(R u85 Z1488 85),Z2425,Z3259⟩,⟨⟨Z897,Z4097,Z897,Z897⟩,Z1591,(R u100 Z2683 100),Z3512⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u57 Z2916 57)⟩,⟨⟨(R u1 Z415 1),Z3958,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1311 u28 28),(R u44 Z2224 44),Z3096⟩,⟨⟨Z697,Z4037,Z697,Z697⟩,Z1517,(R u44 Z2453 44),(R Z3315 u112 112)⟩,⟨⟨Z957,Z4126,Z957,Z957⟩,(R (R Z1629 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3569⟩⟩,⟨⟨⟨Z147,Z3861,Z147,Z147⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u121 Z2935 121)⟩,⟨⟨(R Z481 u12 12),Z3980,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1365 u28 28),Z2330,(R u121 Z3143 121)⟩,⟨⟨Z747,(R Z4056 u112 112),Z747,Z747⟩,Z1543,Z2615,Z3351⟩,⟨⟨Z993,Z4150,Z993,Z993⟩,(R u101 (R u65 Z1698 65) 101),Z2803,Z3617⟩⟩,⟨⟨⟨Z258,Z3885,Z258,Z258⟩,Z1205,(R Z2034 u36 36),(R u57 Z2953 57)⟩,⟨⟨(R u76 Z605 76),(R Z3999 u112 112),(R u76 Z605 76),(R u76 Z605 76)⟩,(R u76 Z1430 76),(R (R Z2378 u106 106) u112 112),Z3209⟩,⟨⟨Z791,Z4075,Z791,Z791⟩,Z1565,Z2652,Z3454⟩,⟨⟨Z1039,Z4166,Z1039,Z1039⟩,(R u100 Z1801 100),Z2849,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3786,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u101 Z1895 101),Z2893⟩,⟨⟨(R Z352 u69 69),Z3943,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),Z2170,(R u121 Z3028 121)⟩,⟨⟨(R Z669 u69 69),Z4024,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,(R Z2429 u112 112),Z3263⟩,⟨⟨(R u114 Z925 114),Z4101,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1597,(R u114 Z2688 114),Z3519⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3827,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1140 21),(R u101 Z1938 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z437 65),Z3964,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1325,(R u44 (R (R Z2247 u12 12) u36 36) 44),(R Z3102 u108 108)⟩,⟨⟨(R Z720 u80 80),Z4043,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1524,(R u121 (R u114 Z2516 114) 121),Z3319⟩,⟨⟨Z970,Z4130,Z970,Z970⟩,Z1637,Z2768,Z3575⟩⟩,⟨⟨⟨Z173,Z3868,Z173,Z173⟩,Z1182,(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z496 76),Z3984,(R u76 Z496 76),(R u76 Z496 76)⟩,(R Z1388 u75 75),Z2340,(R Z3179 u64 64)⟩,⟨⟨Z770,Z4061,Z770,Z770⟩,Z1547,Z2620,Z3395⟩,⟨⟨(R Z1014 u28 28),Z4154,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u114 (R u100 Z1750 100) 114),Z2813,Z3644⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3898,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1217,(R u100 Z2049 100),(R u121 Z2976 121)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u108 108),Z4006,(R (R u76 (R Z615 u75 75) 76) u108 108),(R (R u76 (R Z615 u75 75) 76) u108 108)⟩,(R u76 Z1436 76),Z2386,(R Z3233 u64 64)⟩,⟨⟨(R Z799 u12 12),(R Z4081 u106 106),(R Z799 u12 12),(R Z799 u12 12)⟩,Z1571,(R (R Z2668 u36 36) u50 50),Z3470⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1817,Z2853,Z3725⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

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
private def s2613037 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 128105521225897) (lf 138553498501216) (lf 128105521225897) (lf 128105521225897)) (lf 127008023044231) (lf 1007723)) (node (node (lf 9887797121271134789636) (lf 3219847) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416572945) (lf 12396644407632502292496) (lf 1007667)) (node (node (lf 12282224775) (lf 15771877406) (lf 12282224775) (lf 12282224775)) (lf 106115288719529) (lf 53332555767837) (lf 8389615675)) (node (node (lf 53328528777233) (lf 12214362166) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 123709958095056) (lf 3416479))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 1532067) (lf 136355548954736) (lf 1532067) (lf 1532067)) (lf 1794253) (lf 9298240007368015970476)) (node (node (lf 113811198713999) (lf 9663963152) (lf 113811198713999) (lf 113811198713999)) (lf 8855301943827497320616) (lf 132506252353681) (lf 1859795)) (node (node (lf 10404369013426501148690) (lf 688163) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228358203) (lf 1135030266232406172) (lf 114852565098911132447113276)) (node (node (lf 10773096719422698307588) (lf 123158187999296) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 140200551866551) (lf 61029942616103) (lf 3293467))) (node (node (node (lf 4765048839) (lf 3342691) (lf 4765048839) (lf 4765048839)) (lf 15906218149) (lf 14027432077) (lf 140203773452495)) (node (node (lf 1269907) (lf 139647641436176) (lf 1269907) (lf 1269907)) (lf 33538661720085) (lf 102762974726246480931749908) (lf 2007221)) (node (node (lf 51129505521685) (lf 17046683683) (lf 51129505521685) (lf 51129505521685)) (lf 33539064504349) (lf 69825364353055) (lf 9408965512754617893054)) (node (node (lf 56627600613383) (lf 1925187) (lf 56627600613383) (lf 56627600613383)) (lf 1441187618913386528) (lf 9076870067985174806694) (lf 3457321))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (lf 11879702671) (lf 14966989007) (lf 16175194349)) (node (node (lf 10537312389) (lf 131951865233436) (lf 10537312389) (lf 10537312389)) (lf 34638307680295) (lf 8255135771) (lf 17114783975)) (node (node (lf 52229017165851) (lf 139649252048936) (lf 52229017165851) (lf 52229017165851)) (lf 103916399665309) (lf 122609976598687) (lf 16980385985)) (node (node (lf 1384489) (lf 16643981396) (lf 1384489) (lf 1384489)) (lf 1679557) (lf 136904835915945) (lf 3522869)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 131956831289446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14027382921) (lf 2056427)) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (lf 91880723694654925561987088) (lf 132506252353743) (lf 2023669)) (node (node (lf 963870386419810438) (lf 139648580960286) (lf 963870386419810438) (lf 963870386419810438)) (lf 16711622839) (lf 68725718556701) (lf 16980599003)) (node (node (lf 1335331) (lf 123157516910646) (lf 1335331) (lf 1335331)) (lf 69823350956079) (lf 15906709701) (lf 3383707))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 4094042157) (lf 139654620758136) (lf 4094042157) (lf 4094042157)) (lf 1925327) (lf 62129856897071)) (node (node (lf 82209907429036952849055752) (lf 100065222246416) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959857203) (lf 6107603027) (lf 2007157)) (node (node (lf 102814874558611) (lf 15033172003) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550665754) (lf 53332690001999) (lf 16980484285)) (node (node (lf 99517145063557) (lf 131954281152576) (lf 99517145063557) (lf 99517145063557)) (lf 140200551768223) (lf 108203214782563847118798918) (lf 3359007))) (node (node (node (lf 1171591) (lf 3457383) (lf 1171591) (lf 1171591)) (lf 1433647) (lf 14832738445) (lf 8855513644349823500462)) (node (node (lf 14161240211) (lf 92369446043676) (lf 14161240211) (lf 14161240211)) (lf 11363716796102272647188) (lf 14967038163) (lf 8121147479)) (node (node (lf 85837127663781805736280084) (lf 105564391079976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 140202833862875) (lf 17114833089)) (node (node (lf 88859811120685952352403462) (lf 16643981379) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12953526449) (lf 66527500754985) (lf 3244331))) (node (node (node (lf 11342520453) (lf 3359091) (lf 11342520453) (lf 11342520453)) (lf 16040452263) (lf 16040714439) (lf 16175177905)) (node (node (lf 810733704834072708) (lf 10603487262) (lf 810733704834072708) (lf 810733704834072708)) (lf 1396180759362289702) (lf 16846151899) (lf 16577781943)) (node (node (lf 10551960982613844549646) (lf 13087703092) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 106115557138589) (lf 9371954918371161129118) (lf 16175079617)) (node (node (lf 57727649128487) (lf 126458199326806) (lf 57727649128487) (lf 57727649128487)) (lf 1630279) (lf 16175145129) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 1335431) (lf 1335431)) (node (lf 10994736881380318609442) (lf 16107044971) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 127557309087880) (lf 13429734148749316948012)) (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030849705) (lf 16174948557) (lf 2007219)) (node (node (lf 12349243528) (lf 12080930868) (lf 12349243528) (lf 12349243528)) (lf 12416622761) (lf 123709890977949) (lf 16846119099)) (node (node (lf 811043) (lf 131953610063926) (lf 811043) (lf 811043)) (lf 34638307647519) (lf 1099008067021586596) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3293535) (lf 11074183301) (lf 11074183301)) (lf 7315234853) (lf 1679437) (lf 69826438291503)) (node (node (lf 936845489248256136) (lf 9664364560) (lf 936845489248256136) (lf 936845489248256136)) (lf 12282405043) (lf 14698602707) (lf 8389566549)) (node (node (lf 981871590655615122) (lf 1335403) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819325083) (lf 53332689936415) (lf 14093884496544902529086)) (node (node (lf 11611185285) (lf 688195) (lf 11611185285) (lf 11611185285)) (lf 1581121) (lf 108203214782563297027211302) (lf 3211553))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (lf 4228243495) (lf 5436465223) (lf 62129856946225)) (node (node (lf 29139004465157) (lf 10469531676) (lf 29139004465157) (lf 29139004465157)) (lf 103915996881045) (lf 8120885333) (lf 8523800631)) (node (node (lf 103914386186381) (lf 117659019165736) (lf 103914386186381) (lf 103914386186381)) (lf 68723839311901) (lf 123710025162911) (lf 17114734817)) (node (node (lf 127005875314855) (lf 17046683715) (lf 127005875314855) (lf 127005875314855)) (lf 581699) (lf 16175145191) (lf 3457325))) (node (node (node (lf 1187977) (lf 3375481) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 16040714383) (lf 974965)) (node (node (lf 1302663) (lf 100066161770526) (lf 1302663) (lf 1302663)) (lf 12416639143) (lf 9224371956933029675162) (lf 16712130793)) (node (node (lf 999903581552459918) (lf 126455917625396) (lf 999903581552459918) (lf 999903581552459918)) (lf 139100905971869) (lf 53332690051105) (lf 1135043461647171776)) (node (node (lf 10920940892388331929636) (lf 136353804124246) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 12027736546106338197510) (lf 16712081641) (lf 3522875)))) (node (node (node (node (lf 873787397950718084) (lf 3391829) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1925293) (lf 16912449643) (lf 1925293) (lf 1925293)) (lf 745551) (lf 16175177901)) (node (node (lf 9961593097067841052678) (lf 3473791) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 106114751733905) (lf 132505178579089) (lf 2023603)) (node (node (lf 50029859676187) (lf 12886237248) (lf 50029859676187) (lf 50029859676187)) (lf 136902151184553) (lf 139103322218653) (lf 14020088513050675347548)) (node (node (lf 1859747) (lf 12885450816) (lf 1859747) (lf 1859747)) (lf 106115691405495) (lf 1099008067021340836) (lf 3178773))) (node (node (node (lf 1105927) (lf 3490145) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 7315628109) (lf 140203907735783)) (node (node (lf 5570256915) (lf 15771762704) (lf 5570256915) (lf 5570256915)) (lf 12550824083) (lf 6241820755) (lf 2040053)) (node (node (lf 18143888236565) (lf 16643981347) (lf 18143888236565) (lf 18143888236565)) (lf 1548349) (lf 69825364451359) (lf 115457101795695841518534718)) (node (node (lf 30239724216359) (lf 15033172035) (lf 30239724216359) (lf 30239724216359)) (lf 1441187619047702576) (lf 9076870068535266394278) (lf 3227943))) (node (node (node (lf 1188959098322862084) (lf 3285391) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449468943) (lf 7449731143) (lf 13577312605488510992432)) (node (node (lf 10182981059645553156100) (lf 123155772080156) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 9002839869819446395028) (lf 1794139) (lf 17114800375)) (node (node (lf 990895282651873428) (lf 15771959336) (lf 990895282651873428) (lf 990895282651873428)) (lf 68723570745373) (lf 140202699612375) (lf 16980582625)) (node (node (lf 127005875298439) (lf 15435874388) (lf 127005875298439) (lf 127005875298439)) (lf 1630403) (lf 136905372803303) (lf 3391797))) (node (node (node (lf 24740957921293) (lf 3473785) (lf 24740957921293) (lf 24740957921293)) (lf 62126769446959) (lf 53331750412305) (lf 974931)) (node (node (lf 1761415) (lf 10603888670) (lf 1761415) (lf 1761415)) (lf 106115288719541) (lf 68725718605909) (lf 1121531563521933496)) (node (node (lf 35736342749201) (lf 136351522422836) (lf 35736342749201) (lf 35736342749201)) (lf 1564735) (lf 12986944728738600452128) (lf 3252619)) (node (node (lf 101716705222823) (lf 15033262176) (lf 101716705222823) (lf 101716705222823)) (lf 15503909063) (lf 1925227) (lf 3408193))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 6789194545579406164104) (lf 139653010145376) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (lf 62126769446953) (lf 15101206735) (lf 811059)) (node (node (lf 14429708423) (lf 131951999451166) (lf 14429708423) (lf 14429708423)) (lf 12953526455) (lf 68725987057741) (lf 8523833435)) (node (node (lf 53330676293661) (lf 13087719478) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 1859683) (lf 3449251))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (node (lf 1925307) (lf 138554572243056) (lf 1925307) (lf 1925307)) (lf 1925325) (lf 1957999)) (node (node (lf 927837191354310790) (lf 10939924496) (lf 927837191354310790) (lf 927837191354310790)) (lf 8855301943827497320592) (lf 8855446076609906966672) (lf 1859763)) (node (node (lf 87421711769747) (lf 1335380) (lf 87421711769747) (lf 87421711769747)) (lf 4094124083) (lf 1826911) (lf 14020088509751603462204)) (node (node (lf 10773132750418740527108) (lf 126456722931776) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 140200551866527) (lf 57731273252903) (lf 3326235))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (lf 12684992653) (lf 15906480325) (lf 140203773452463)) (node (node (lf 1466515) (lf 86871887822876) (lf 1466515) (lf 1466515)) (lf 11363464594523139899412) (lf 1761367) (lf 2023543)) (node (node (lf 51129505521677) (lf 17046986878) (lf 51129505521677) (lf 51129505521677)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 17114833145)) (node (node (lf 56628540203047) (lf 1925315) (lf 56628540203047) (lf 56628540203047)) (lf 12953575601) (lf 1908841) (lf 3522857))) (node (node (node (lf 11342520455) (lf 3457393) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 16040730831) (lf 132507192107217)) (node (node (lf 12147990677) (lf 136349911810076) (lf 12147990677) (lf 12147990677)) (lf 1396149973036711974) (lf 104576584825608357357961242) (lf 17114783959)) (node (node (lf 52231030448159) (lf 100067638165556) (lf 52231030448159) (lf 52231030448159)) (lf 139100906021045) (lf 140202699579551) (lf 16712081633)) (node (node (lf 26940786663461) (lf 16912449620) (lf 26940786663461) (lf 26940786663461)) (lf 13758931077) (lf 15638257833) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 8560118009301034123400) (lf 136354877866086) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127557309087940) (lf 1941613)) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (lf 91882494582086001678942224) (lf 123709085573265) (lf 2056437)) (node (node (lf 1220745) (lf 11274616867) (lf 1220745) (lf 1220745)) (lf 106115288703145) (lf 105180088500219139439820828) (lf 16980598971)) (node (node (lf 303139) (lf 126456051843126) (lf 303139) (lf 303139)) (lf 69823350956063) (lf 15637979301) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3178845) (lf 10000375941) (lf 10000375941)) (node (lf 3288702989) (lf 139654889193596) (lf 3288702989) (lf 3288702989)) (lf 1794243) (lf 69826572574799)) (node (node (lf 792713258540826760) (lf 105562780467216) (lf 792713258540826760) (lf 792713258540826760)) (lf 3557187603) (lf 5704933395) (lf 8389599349)) (node (node (lf 120407060603027) (lf 15033720928) (lf 120407060603027) (lf 120407060603027)) (lf 12819341499) (lf 69825498701911) (lf 9335178535360133824700)) (node (node (lf 12148088997) (lf 136352327729216) (lf 12148088997) (lf 12148088997)) (lf 7084410014100092207262) (lf 108203214782563847118798886) (lf 3490079))) (node (node (node (lf 11208351879) (lf 3539303) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 15906480269) (lf 9372026984762365821102)) (node (node (lf 1220629) (lf 98966515908636) (lf 1220629) (lf 1220629)) (lf 93091568025196665124454420) (lf 14967038151) (lf 8121147447)) (node (node (lf 85837127663780156267462668) (lf 11274838056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723839311925) (lf 123710025195679) (lf 17114800369)) (node (node (lf 96218610196615) (lf 16644595832) (lf 96218610196615) (lf 96218610196615)) (lf 869299194305118384) (lf 66528037642281) (lf 3260715))) (node (node (node (lf 1122437) (lf 3391859) (lf 1122437) (lf 1122437)) (lf 12819226767) (lf 13893165199) (lf 132507057660081)) (node (node (lf 1302675) (lf 10940039198) (lf 1302675) (lf 1302675)) (lf 1396180759832092710) (lf 14967070875) (lf 16577650871)) (node (node (lf 10671579279) (lf 12080283700) (lf 10671579279) (lf 10671579279)) (lf 139101174472885) (lf 9371950412022486253726) (lf 1144052860462170304)) (node (node (lf 57727112241161) (lf 14362173526) (lf 57727112241161) (lf 57727112241161)) (lf 56630687948871) (lf 2040041) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 1433773) (lf 16108052592) (lf 1433773) (lf 1433773)) (lf 127557309071496) (lf 13429788191944845393964)) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751766697) (lf 14027432081) (lf 2056439)) (node (node (lf 1269787) (lf 12214255651) (lf 1269787) (lf 1269787)) (lf 136901614280873) (lf 139103053766813) (lf 9372081034554964132026)) (node (node (lf 1351843) (lf 136351656640566) (lf 1351843) (lf 1351843)) (lf 69823216672815) (lf 1062977070576468132) (lf 3457297))) (node (node (node (lf 13221666949) (lf 3318163) (lf 13221666949) (lf 13221666949)) (lf 7315365933) (lf 6241787981) (lf 69826438094895)) (node (node (lf 936845489248239752) (lf 117657408552976) (lf 936845489248239752) (lf 936845489248239752)) (lf 12550840499) (lf 14430134419) (lf 8389566517)) (node (node (lf 981886983818403986) (lf 1925283) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550824091) (lf 69825498701855) (lf 14093884496544902398014)) (node (node (lf 12148056197) (lf 1597524) (lf 12148056197) (lf 12148056197)) (lf 35738356260897) (lf 128108608413863) (lf 3178789))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (lf 3154436111) (lf 6376005711) (lf 62129856913457)) (node (node (lf 46732801187861) (lf 13087506460) (lf 46732801187861) (lf 46732801187861)) (lf 6936804533563976614036) (lf 8120967255) (lf 7986798679)) (node (node (lf 121506572181645) (lf 123156577386536) (lf 121506572181645) (lf 121506572181645)) (lf 33538661785629) (lf 140202833862863) (lf 17114734785)) (node (node (lf 127004935774343) (lf 17047249022) (lf 127004935774343) (lf 127004935774343)) (lf 680003) (lf 16712016103) (lf 3457327))) (node (node (node (lf 11342585993) (lf 3408249) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 8781650092566125265038) (lf 1007733)) (node (node (lf 1499295) (lf 105563719991326) (lf 1499295) (lf 1499295)) (lf 12282388647) (lf 1810525) (lf 16712130745)) (node (node (lf 18144022470673) (lf 12080472116) (lf 18144022470673) (lf 18144022470673)) (lf 139100905906333) (lf 6510338081) (lf 3162371)) (node (node (lf 10920940888539839889416) (lf 138552827412566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 14430101703) (lf 136905372803241) (lf 3277117)))) (node (node (node (node (lf 1089541) (lf 3424597) (lf 1089541) (lf 1089541)) (node (lf 1433763) (lf 16913358972) (lf 1433763) (lf 1433763)) (lf 12175328519692063703106) (lf 16980484301)) (node (node (lf 9961593105863934074886) (lf 3506559) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 132504104607913) (lf 16175079633) (lf 2056419)) (node (node (lf 10404224882845128286226) (lf 1597475) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711688377) (lf 139103053652125) (lf 14020088513050675347516)) (node (node (lf 1351717) (lf 13087801408) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 1892455) (lf 3227925))) (node (node (node (lf 4764803079) (lf 3514795) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 14027432133) (lf 132507192058063)) (node (node (lf 10109185075051814354963) (lf 131951059927056) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 6863008549520194945170) (lf 5704933397) (lf 16712114357)) (node (node (lf 51129505521691) (lf 16644333688) (lf 51129505521691) (lf 51129505521691)) (lf 35738222026805) (lf 69825364418639) (lf 17114816751)) (node (node (lf 56628003282983) (lf 15033983072) (lf 56628003282983) (lf 56628003282983)) (lf 1441187619047702560) (lf 8781695141208057757862) (lf 3375401))) (node (node (node (lf 9731907719) (lf 3342703) (lf 9731907719) (lf 9731907719)) (lf 91277957943850287122137102) (lf 7449862223) (lf 13577312605488510795824)) (node (node (lf 10537312403) (lf 126454307012636) (lf 10537312403) (lf 10537312403)) (lf 9002857884217955877012) (lf 6376104027) (lf 16712130791)) (node (node (lf 990895282651873420) (lf 131952670539816) (lf 990895282651873420) (lf 990895282651873420)) (lf 95509714830349899919622172) (lf 122610245099679) (lf 16980582593)) (node (node (lf 6715398561535624495238) (lf 876628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1728707) (lf 16175145191) (lf 3424565))) (node (node (node (lf 42333143965709) (lf 3506553) (lf 42333143965709) (lf 42333143965709)) (lf 35737416605737) (lf 62128917192781) (lf 974899)) (node (node (lf 1761463) (lf 117658348077086) (lf 1761463) (lf 1761463)) (lf 101717107974313) (lf 68725718605853) (lf 2056315)) (node (node (lf 53328528793617) (lf 138550545711156) (lf 53328528793617) (lf 53328528793617)) (lf 35738356244535) (lf 15101321437) (lf 3293443)) (node (node (lf 101716168335497) (lf 15772418144) (lf 101716168335497) (lf 101716168335497)) (lf 14430036103) (lf 893035) (lf 3440961))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211591) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118009301034123428) (lf 15435915366) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14027382981) (lf 1958123)) (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 62125695639569) (lf 16174948559) (lf 679987)) (node (node (lf 14429905055) (lf 136350046027806) (lf 14429905055) (lf 14429905055)) (lf 12416639145) (lf 68725987057693) (lf 8523833403)) (node (node (lf 53330676293649) (lf 12214501430) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956087) (lf 13060772241828601151522) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3539287) (lf 4630814725) (lf 4630814725)) (node (lf 1053944579064430754) (lf 139654083887216) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 1695939) (lf 69826572574823)) (node (node (lf 18143082831881) (lf 92368640737296) (lf 18143082831881) (lf 18143082831881)) (lf 1466419) (lf 1728595) (lf 1728691)) (node (node (lf 102815008792731) (lf 14362001443) (lf 102815008792731) (lf 102815008792731)) (lf 4228341787) (lf 69825498701915) (lf 16980599021)) (node (node (lf 99517413531813) (lf 12885778496) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 56631493189671) (lf 3490077))) (node (node (node (lf 11208302727) (lf 3408231) (lf 11208302727) (lf 11208302727)) (lf 15906349229) (lf 13758931085) (lf 140203773255855)) (node (node (lf 1728659) (lf 10469269532) (lf 1728659) (lf 1728659)) (lf 11363716799950764785700) (lf 6376054855) (lf 8523817079)) (node (node (lf 51131384602653) (lf 98967321215016) (lf 51131384602653) (lf 51131384602653)) (lf 68723570860061) (lf 105785658228184424664121374) (lf 17114833137)) (node (node (lf 56628540137479) (lf 16107044931) (lf 56628540137479) (lf 56628540137479)) (lf 12953559225) (lf 66528037642343) (lf 3162411))) (node (node (node (lf 9731907717) (lf 3482023) (lf 9731907717) (lf 9731907717)) (lf 12819226791) (lf 14027448463) (lf 16175194321)) (node (node (lf 12147925125) (lf 138548935098396) (lf 12147925125) (lf 12147925125)) (lf 11437512784544503578662) (lf 14832853147) (lf 17114783927)) (node (node (lf 10551816850933027127310) (lf 105565196386356) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 139100906021021) (lf 140202699514015) (lf 16712081601)) (node (node (lf 22542605918217) (lf 17046683732) (lf 22542605918217) (lf 22542605918217)) (lf 1613957) (lf 16712081641) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 8560118009301034107016) (lf 138553901154406) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 114362498449544) (lf 68727060930637)) (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783081) (lf 132505178595473) (lf 2007267)) (node (node (lf 1515669) (lf 11275624488) (lf 1515669) (lf 1515669)) (lf 12953526453) (lf 105181121531399715726917660) (lf 17114816731)) (node (node (lf 319523) (lf 12214689846) (lf 319523) (lf 319523)) (lf 69823216705591) (lf 15906414757) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3293533) (lf 11074117765) (lf 11074117765)) (lf 7315267629) (lf 1925339) (lf 69826572574767)) (node (node (lf 936828446616682632) (lf 9664225296) (lf 936828446616682632) (lf 936828446616682632)) (lf 3959873587) (lf 6107619411) (lf 8121131093)) (node (node (lf 120409073885339) (lf 15435874339) (lf 120409073885339) (lf 120409073885339)) (lf 12685107355) (lf 53332690001951) (lf 2089087)) (node (node (lf 11342749829) (lf 138551351017536) (lf 11342749829) (lf 11342749829)) (lf 9371810785588751483038) (lf 108203214755541699262988326) (lf 3522847))) (node (node (node (lf 1368199) (lf 3309929) (lf 1368199) (lf 1368199)) (lf 4228259887) (lf 8707854109071898083468) (lf 1974385)) (node (node (lf 29139004465171) (lf 100066027552796) (lf 29139004465171) (lf 29139004465171)) (lf 11363716799950764670996) (lf 1108007568553951430) (lf 8523800679)) (node (node (lf 85837127663781805736230924) (lf 13087604776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738221912093) (lf 123710025162959) (lf 17114800353)) (node (node (lf 127005338443943) (lf 16912449603) (lf 127005338443943) (lf 127005338443943)) (lf 1597507) (lf 13282196226605860044840) (lf 3309867))) (node (node (node (lf 11342520453) (lf 3539315) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 16040845519) (lf 16174948529)) (node (node (lf 1499283) (lf 92369580261406) (lf 1499283) (lf 1499283)) (lf 11437512784544503578662) (lf 14698569883) (lf 2039929)) (node (node (lf 12819095707) (lf 117659824472116) (lf 12819095707) (lf 12819095707)) (lf 103915996946589) (lf 1843297) (lf 1144052859925168320)) (node (node (lf 57727649128485) (lf 15772336214) (lf 57727649128485) (lf 57727649128485)) (lf 56630687883271) (lf 16712016041) (lf 3522871)))) (node (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (node (lf 1417379) (lf 16643981419) (lf 1417379) (lf 1417379)) (lf 647245) (lf 16980517101)) (node (node (lf 17043571204103) (lf 3408255) (lf 17043571204103) (lf 17043571204103)) (lf 97318390276241) (lf 132506252353741) (lf 2023651)) (node (node (lf 17044376608787) (lf 12215148598) (lf 17044376608787) (lf 17044376608787)) (lf 16711622837) (lf 139103322218701) (lf 2072701)) (node (node (lf 1368227) (lf 138550679928886) (lf 1368227) (lf 1368227)) (lf 69823216672799) (lf 1099005867595432100) (lf 3391763))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (lf 90673421238059478307602444) (lf 7315529805) (lf 110620845065368920025317422)) (node (node (lf 1204243) (lf 123154966773776) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 14698569875) (lf 7852433461)) (node (node (lf 981886983952621714) (lf 16107044899) (lf 981886983952621714) (lf 981886983952621714)) (lf 16845856923) (lf 69825364451415) (lf 14093884496544365527102)) (node (node (lf 6641602578041397330052) (lf 14362001475) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738221944865) (lf 127008828350631) (lf 3227941))) (node (node (node (lf 22541129293831) (lf 3342701) (lf 22541129293831) (lf 22541129293831)) (lf 7449468967) (lf 7449747535) (lf 62129722499121)) (node (node (lf 46732801122309) (lf 10469670940) (lf 46732801122309) (lf 46732801122309)) (lf 9002857885867424759972) (lf 8120967253) (lf 7986798647)) (node (node (lf 846763051944411276) (lf 126455112319016) (lf 846763051944411276) (lf 846763051944411276)) (lf 68723570810925) (lf 123710025097375) (lf 17114603713)) (node (node (lf 127005875364007) (lf 14362001492) (lf 127005875364007) (lf 127005875364007)) (lf 811075) (lf 1908967) (lf 3211569))) (node (node (node (lf 1384585) (lf 3424633) (lf 1384585) (lf 1384585)) (lf 62125695688745) (lf 1712209) (lf 958515)) (node (node (lf 1761439) (lf 10603749406) (lf 1761439) (lf 1761439)) (lf 12819292327) (lf 53332555817045) (lf 16712114361)) (node (node (lf 35736342749213) (lf 15772057652) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401697964) (lf 6510321697) (lf 3187075)) (node (node (lf 10920940892388331929608) (lf 139652339056726) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 15503843527) (lf 16175145129) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 1532079) (lf 17046683755) (lf 1532079) (lf 1532079)) (lf 1695949) (lf 16980484269)) (node (node (lf 96217938927759) (lf 3539327) (lf 96217938927759) (lf 96217938927759)) (lf 132503030800529) (lf 15101206673) (lf 2056403)) (node (node (lf 10404369013426501156891) (lf 1335363) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711622825) (lf 1135030266232520860) (lf 14020088513050675216444)) (node (node (lf 29140078370853) (lf 12885590080) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 61029942616163) (lf 3162395))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (lf 12684992677) (lf 14832771277) (lf 132507192058031)) (node (node (lf 1220755) (lf 136349106503696) (lf 1220755) (lf 1220755)) (lf 1482805) (lf 51132995624981) (lf 2072821)) (node (node (lf 51129237069845) (lf 16912449571) (lf 51129237069845) (lf 51129237069845)) (lf 35738222026781) (lf 52232641437727) (lf 17114816735)) (node (node (lf 30239321546759) (lf 15435874371) (lf 30239321546759) (lf 30239321546759)) (lf 11806208975238779502624) (lf 9076843046387410583718) (lf 3408169))) (node (node (node (lf 9731907719) (lf 3375473) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 7449731087) (lf 13577312605488242360368)) (node (node (lf 12147925139) (lf 10469859356) (lf 12147925139) (lf 12147925139)) (lf 9002857885867424645268) (lf 8255168603) (lf 16712130775)) (node (node (lf 990895282651824268) (lf 136350717116456) (lf 990895282651824268) (lf 990895282651824268)) (lf 95509714816837451367415836) (lf 140202699612319) (lf 16980517089)) (node (node (lf 8486285992611741450374) (lf 1925204) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1859779) (lf 132506789404841) (lf 3473717))) (node (node (node (lf 24740957888517) (lf 3539321) (lf 24740957888517) (lf 24740957888517)) (lf 62125695672361) (lf 53331750395921) (lf 1007715)) (node (node (lf 12282224787) (lf 123155906297886) (lf 12282224787) (lf 12282224787)) (lf 12416639157) (lf 53332555767885) (lf 8523849851)) (node (node (lf 53330676293663) (lf 139650057355316) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244511) (lf 15101321425) (lf 3326211)) (node (node (lf 101716705222821) (lf 131956428636256) (lf 101716705222821) (lf 101716705222821)) (lf 15503777927) (lf 909419) (lf 3473729))))) (node (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 15772467302) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277897) (lf 1925347)) (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 14027448465) (lf 111830139851395718072385586)) (node (node (lf 14429905031) (lf 138549069316126) (lf 14429905031) (lf 14429905031)) (lf 136901614297257) (lf 68725718556749) (lf 17114833147)) (node (node (lf 10625756950164884652048) (lf 117659958689846) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 35738356146207) (lf 1892579) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (node (lf 3288703013) (lf 138555109113976) (lf 3288703013) (lf 3288703013)) (lf 1794255) (lf 62129856897103)) (node (node (lf 82208726765350394861289480) (lf 98965710602256) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3691421747) (lf 5839167571) (lf 9224480056518695862450)) (node (node (lf 120407194837147) (lf 14362632278) (lf 120407194837147) (lf 120407194837147)) (lf 8254873627) (lf 53332690034719) (lf 16980484317)) (node (node (lf 11611218085) (lf 15772155968) (lf 11611218085) (lf 11611218085)) (lf 140200551833759) (lf 61029808136231) (lf 3522845))) (node (node (node (lf 13355786375) (lf 3424615) (lf 13355786375) (lf 13355786375)) (lf 15906218125) (lf 15906611405) (lf 9372026984762366017742)) (node (node (lf 12013756563) (lf 10940022812) (lf 12013756563) (lf 12013756563)) (lf 11363716799950764785684) (lf 12618104422856248672326) (lf 8121147495)) (node (node (lf 51131384569877) (lf 100066832859176) (lf 51131384569877) (lf 51131384569877)) (lf 35738221977645) (lf 123710025195735) (lf 17114833121)) (node (node (lf 88858040197222780681601030) (lf 16107724912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953559217) (lf 62129454243881) (lf 3195179))) (node (node (node (lf 9731907717) (lf 3539313) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 14966972615) (lf 16175177937)) (node (node (lf 99516339626117) (lf 139648446742556) (lf 99516339626117) (lf 99516339626117)) (lf 1396180759832092722) (lf 14967070931) (lf 16577781975)) (node (node (lf 10551960982613844549658) (lf 12080144436) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 106115557138605) (lf 8265145767599913156766) (lf 16711950529)) (node (node (lf 57727112241189) (lf 123159664394326) (lf 57727112241189) (lf 57727112241189)) (lf 13758931077) (lf 1974505) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 385069) (lf 139653412798566) (lf 385069) (lf 385069)) (lf 127556637982856) (lf 68727060930605)) (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318524493969) (lf 15101206733) (lf 2007251)) (node (node (lf 1515657) (lf 12080021539) (lf 1515657) (lf 1515657)) (lf 136902151184565) (lf 139103322218715) (lf 17114816699)) (node (node (lf 417827) (lf 15772074038) (lf 417827) (lf 417827)) (lf 69823216705567) (lf 1099008067021586628) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3211615) (lf 13221601413) (lf 13221601413)) (lf 4094009381) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 7674638247921714299016) (lf 13087408144) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3691405331) (lf 5839151123) (lf 8121131061)) (node (node (lf 120407194820755) (lf 15436374118) (lf 120407194820755) (lf 120407194820755)) (lf 16845873339) (lf 69825498701903) (lf 14093884496544902529118)) (node (node (lf 12148121765) (lf 139650862661696) (lf 12148121765) (lf 12148121765)) (lf 9371806279240076607646) (lf 108203214782563847118569510) (lf 3178785))) (node (node (node (lf 1630343) (lf 3342697) (lf 1630343) (lf 1630343)) (lf 7449485359) (lf 1695823) (lf 62129856946257)) (node (node (lf 46732801122323) (lf 105563585773596) (lf 46732801122323) (lf 46732801122323)) (lf 101716973740197) (lf 6510272597) (lf 8523800663)) (node (node (lf 121506572230805) (lf 11274977320) (lf 121506572230805) (lf 121506572230805)) (lf 68723839311917) (lf 140202833862871) (lf 17114800321)) (node (node (lf 100616656707719) (lf 16913031292) (lf 100616656707719) (lf 100616656707719)) (lf 565315) (lf 1621361844068098088) (lf 3326251))) (node (node (node (lf 11342585993) (lf 3252619) (lf 11342585993) (lf 11342585993)) (lf 16040452239) (lf 14966972559) (lf 8892402629997261095088)) (node (node (lf 1761427) (lf 98966650126366) (lf 1761427) (lf 1761427)) (lf 12819308727) (lf 16846119067) (lf 1693419988264583272)) (node (node (lf 14966579355) (lf 123157382692916) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 53332690051153) (lf 1144050660901912768)) (node (node (lf 10920688686960707141640) (lf 131955757547606) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 12027664488512300269574) (lf 1908905) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 1532077) (lf 16644923512) (lf 1532077) (lf 1532077)) (lf 745549) (lf 16175177933)) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (lf 132503030833321) (lf 123709085556881) (lf 2023635)) (node (node (lf 32437673631771) (lf 12885426211) (lf 32437673631771) (lf 32437673631771)) (lf 12953526441) (lf 123709890863261) (lf 68726792364093)) (node (node (lf 1466531) (lf 139650191573046) (lf 1466531) (lf 1466531)) (lf 69823216607263) (lf 1099008066618687652) (lf 3490067))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 5167947789) (lf 110621361574202983892762670)) (node (node (lf 1812111379) (lf 126453501706256) (lf 1812111379) (lf 1812111379)) (lf 12550856883) (lf 981902380672499858) (lf 16980582645)) (node (node (lf 1286173) (lf 16107462768) (lf 1286173) (lf 1286173)) (lf 9224227824150620029082) (lf 52232909938719) (lf 14093884494345342271550)) (node (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (lf 11806208975238779502624) (lf 9076870068535266394310) (lf 3309861))) (node (node (node (lf 22541129293829) (lf 3211631) (lf 22541129293829) (lf 22541129293829)) (lf 4228243471) (lf 6375989319) (lf 13577312605488510992464)) (node (node (lf 10182981046450943836164) (lf 117658213859356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 9002857885867424759956) (lf 189124053745748) (lf 7986667575)) (node (node (lf 990878240020267148) (lf 11275165736) (lf 990878240020267148) (lf 990878240020267148)) (lf 68723570810909) (lf 140202833862815) (lf 16980582641)) (node (node (lf 127005338427527) (lf 15033172052) (lf 127005338427527) (lf 127005338427527)) (lf 1614019) (lf 15638257833) (lf 3375413))) (node (node (node (lf 15944059559941) (lf 3449251) (lf 15944059559941) (lf 15944059559941)) (lf 35737416622097) (lf 62128917192783) (lf 1007735)) (node (node (lf 1499271) (lf 13087522846) (lf 1499271) (lf 1499271)) (lf 9076653869361651925158) (lf 68725987057755) (lf 16712016057)) (node (node (lf 53328528793629) (lf 131953475846196) (lf 53328528793629) (lf 53328528793629)) (lf 9298023808194401632412) (lf 6510223393) (lf 3227907)) (node (node (lf 10920940892388331913224) (lf 126458870415456) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 13893165191) (lf 16712016041) (lf 3375425)))) (node (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 1925295) (lf 17047576702) (lf 1925295) (lf 1925295)) (lf 1679555) (lf 15906480301)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (lf 7084346957107568115856) (lf 16174948497) (lf 2056371)) (node (node (lf 10404369013426366930962) (lf 1597603) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9150449853405433594024) (lf 1135028616763637916) (lf 14020088513050138345532)) (node (node (lf 29139809902597) (lf 117660629778496) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117039) (lf 57731273482279) (lf 3277083))) (node (node (node (lf 4764852231) (lf 3228003) (lf 4764852231) (lf 4764852231)) (lf 11611185293) (lf 15906513101) (lf 140203907735727)) (node (node (lf 10403094675) (lf 138548129792016) (lf 10403094675) (lf 10403094675)) (lf 29140480991253) (lf 6241820693) (lf 16980549813)) (node (node (lf 33537319477269) (lf 16912769148) (lf 33537319477269) (lf 33537319477269)) (lf 68723839311931) (lf 69825364418591) (lf 17114718431)) (node (node (lf 56628540153895) (lf 15436636262) (lf 56628540153895) (lf 56628540153895)) (lf 1441187619047604256) (lf 9076870068535266164902) (lf 3424553))) (node (node (node (lf 11342520455) (lf 3408241) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 14027448519) (lf 13577312604388730732592)) (node (node (lf 99516339626131) (lf 15771861020) (lf 99516339626131) (lf 99516339626131)) (lf 1499191) (lf 6376087579) (lf 16712130743)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 140202699579599) (lf 16980517057)) (node (node (lf 8486322024707295297670) (lf 16107044948) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 16712016103) (lf 3506485))) (node (node (node (lf 9887797121270329483268) (lf 3187075) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446957) (lf 62128917192721) (lf 1007699)) (node (node (lf 14429905043) (lf 126454441230366) (lf 14429905043) (lf 14429905043)) (lf 136901614297269) (lf 68725987057749) (lf 8389615707)) (node (node (lf 35736342732817) (lf 105565330604086) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956091) (lf 15101305041) (lf 3350935)) (node (node (lf 101716168319113) (lf 136354475212896) (lf 101716168319113) (lf 101716168319113)) (lf 127008023109831) (lf 876643) (lf 3506497))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28b60ba83830775 0x28be4c585c51321 0x2754518c4d313ad 0x135426889e69467) (w 0xb72519ca33146b 0x1cca169c2d30d22 0x1b441ca82dd8dfa 0x8f411f8154946f)) (q (w 0xe6c1cf82249473 0x19e433f87328737 0x1840358018873f 0x28ee222808e8cf3) (w 0x28f6371855f0999 0xba240fc893103d 0x1f8a51fc5ad0d06 0x14cc51b4a419126))) (q (q (w 0x291644388849487 0x1a342cc4a47906e 0x6e417245938b26 0x68410883930b33) (w 0x1dd43bc87b30f92 0x1b4400287730eee 0x1a6435185b89493 0x293631287309497)) (q (w 0x55c0ae832d0269 0x294634082e6949f 0x225c3f58a538e66 0x208441187830f0a) (w 0x295e15382e694ab 0x220c52cc8931121 0x297638e873314b7 0x297e37e86cf0a7e)))) (q (q (q (w 0x298607580f10031 0x217a531c0ad0106 0x217e32b8719148a 0x29964d5831d1291) (w 0x299e4ef861513c5 0x29a63ad87591341 0x29a450087671359 0x2244449887094d7)) (q (w 0x25bc3ac897a94db 0x221c3fc4a6f92f2 0x29ce18d8a6494e3 0x29d63a787431359) (w 0x29d4515875b135d 0x29e6440880c94ef 0x2994539831712b9 0x2244449883494cb))) (q (q (w 0x1e24434868694e7 0xc4418a895c90d3 0x1f6e43b87da94f7 0x27fa53ec5c50cb9) (w 0x280c5008a7f8e86 0x28a43a489aa9503 0x1f5a53bca77144e 0x2a161728a839482)) (q (w 0x2522543c8871031 0x18542c74a898bde 0x2a361fc85bc9517 0x1f6241cc83b1071) (w 0x20e42bc4a8f94e2 0xc9c0904a919136 0x21dc40d412189c2 0x251418e8978864f))))) (q (q (q (q (w 0xe1439944e194f6 0x29ee44987f69037 0x1302549c49b0821 0x29043fb4a958d5a) (w 0x2a661df82e5152f 0x2a6e471831d1191 0x89254ec69905ad 0xe6c4f242938526)) (q (w 0xb9254fc92313ba 0xb92129c25704a6 0xa9c16442578fc6 0xb3433a82c29543) (w 0x1b6436e89f48587 0x2a8e449885c859b 0x1adc4bd4aa59086 0x2a5c1df4aa78d76))) (q (q (w 0x1e963c287a49553 0x2042555c6b713c1 0x84420d87cd1066 0x2abe15a82d6955b) (w 0x62558c5f70df1 0x1dfc3e74ab387f6 0x2a1455047cf8422 0x1f644438872950b)) (q (w 0xa9c3658a84956b 0x2ade0288208950b 0x28da55cc6cf1451 0x25aa539c57914e6) (w 0x104255dc8d501c6 0x1f6255ec40f0876 0x272c00c4abf910e 0x1b342d849cb9276)))) (q (q (q (w 0xc1418e89929583 0x207441d87de9587 0x2b1e1b882d6958b 0x22421d0c3a10449) (w 0x2b261df8a7b94f6 0x2072565ca8f0781 0xf64559481d9076 0x64c0ca82089567)) (q (w 0x2b3e43b8874959b 0x2b4e3778ad18ff6 0x224c4214ad5877e 0x2b6618e896095af) (w 0x13c256dc7030e65 0x1f341084add8e12 0x254c18e89fe8f9b 0x2246551889095bf))) (q (q (w 0x2a8e25a812b09e1 0x1f6417387810fc9 0x1b2c3578aa1054e 0x2b8e071811095c3) (w 0x23de47588f70031 0x2b9607a80f901de 0x249c4db8a6111f5 0x298447c4ae795ca)) (q (w 0x2b1a530c9b31246 0x62563c2b10d7e 0x82a574c0f701da 0x265a575c5f50536) (w 0xeea574c9d315d2 0x1f6c4444aed952e 0x2bc643b888895df 0x1c72579caef0e39)))))) (q (q (q (q (q (w 0x1d6c4cf4af58a0a 0xd5c1a489f315ef 0xf0414088b295f3 0x101404987f9015e) (w 0x16541f08781080e 0xd2406982c70fb2 0x16d42d988d70306 0x23ea57dc6b507f2)) (q (w 0xa041c188b314c6 0x22ca531c3c10776 0x101453181850162 0x2b9a531c3d9080e) (w 0x1d2c4fa4afd82fa 0x165257fc38513de 0x1f643c087f914c6 0x2bfa531c2a7058e))) (q (q (w 0x2bfe1e083bb0506 0x27cc393872902b1 0x182c21787230256 0x22142ca859107c2) (w 0x12fc57f87f90f02 0x1ad44f683d914c6 0x2a62531c00915fa 0x27bc1c286d10506)) (q (w 0x2a663a1875713ea 0x2bf4531834b13e6 0x6dc00481b515f6 0x261c153899f12a2) (w 0x9744ea810d04ce 0xc7418481db0426 0x25b40ca83f50636 0xfe436d86f9062a)))) (q (q (q (w 0x298e02885b30b6a 0x2bee0cd860b0b21 0x1f6444282c50e46 0xd2c57f87f90f02) (w 0xa9c54c89f309fe 0x20c0554a998d6a 0x6140c188b311ae 0x298c33c80191532)) (q (w 0x25b4133825d13aa 0x25444c381db133e 0xc74184831b062a 0x65436d83d90df2) (w 0x16d42d98051036e 0x6042bc467987f2 0x19e635c86788303 0x874274873d0e25))) (q (q (w 0x296c40d4a63843e 0x220a54cc6fd0da2 0x15d438e4aff9482 0x224c3fb88830776) (w 0xe1436882e50fc6 0x2bfc1724b018dfa 0x1bf41c286d10e3a 0x2c0e21f858e95ff)) (q (w 0xc544b54b058876 0xc2418a8962960f 0x2c2e18489849613 0x1be2586c38505c9) (w 0x1d3c4f24b0f8d72 0x2bb41724b11933a 0x2212589c6d1070a 0x2c5e1dd8b1594e2))))) (q (q (q (q (w 0x26744f2834b1601 0x221c3de4b19854e 0x38408847bd8fb2 0x1efc43b87fa9637) (w 0x1e243f182e88f7f 0xa9c16287d7163b 0x2c862218620963f 0x2c7c0cd85910b2a)) (q (w 0x2c641a582130e96 0x1b5c359899d03b6 0x2c1c18d8309063a 0x278c35c86f91616) (w 0x27742da81b7032a 0x1442d98679099e 0xe7c2634b198db6 0x1e0c3c288971046))) (q (q (w 0xa9c17287e70fd6 0x2c1c36883850a56 0x1be44ce89e51616 0x2c6435b875b0e86) (w 0x16cc0db86db07d2 0x209233cc679099e 0x1e0e3f684c70f0e 0x1e161a586b31601)) (q (w 0xb12585c7110d4d 0xd5c2828b1995e6 0x1a141634b1f8d66 0x106c53c88569647) (w 0x1642593c635164b 0x21dc4104b298336 0x5f41c583be9043 0x225c43b87e69657)))) (q (q (q (w 0x2cb639982e50fcf 0x143e4886f0eed 0x16541208620965f 0x9041064b318b1e) (w 0x892599c6210476 0x1c721b7c36306de 0xb1259ac781110a 0x221438d4b37854e)) (q (w 0x2cee15882d89673 0x13c212bc78904ad 0x2c323c4c1270a26 0x186c2c74b0d8da2) (w 0xae438586a6967b 0x2d0615382e4967f 0xdcc1124b438da2 0x6ac2c84b4586ca))) (q (q (w 0x1df63bf877c968f 0x165411d86691641 0xc4c0d58591041a 0x2c8638686a68eff) (w 0x104a411c83b1045 0x37c5574b4980ce 0x2d2e37e8718955f 0x16525a1c3851685)) (q (w 0xe145964b4d8336 0x2d4638486a6969f 0x2cb25a9c6fd0e39 0x1bf43688533072a) (w 0x2d5e441871c96ab 0xeea5accb170e39 0x2d761638b5b951e 0x8925afc6d714ad))))))) (q (q (q (q (q (q (w 0x2c5438d4b618e1e 0xd2c35983c116c7 0x2d9e307871a96cb 0x1c6a59cc7811671) (w 0x1ddc0024b698ca2 0x1ae42c747778ef2 0x182c0cd85928ef3 0x2db62588b0a96d7)) (q (w 0x18425b7c0350369 0x106c405877510a2 0x2dce15882d496e3 0x1fb23e1c7870f85) (w 0x7341124b758f0e 0xf2c1bc873096ef 0x1e1e3c387e096f3 0x2cea3f0cb2f0421))) (q (q (w 0x1f241084b2f85fe 0x2cee34182e48f93 0x892407c80f0835 0xd841124b7b86be) (w 0x2c543914b7d86da 0x218e432886296ff 0x2e063a1874b1445 0x2e0451587571449)) (q (w 0x2e1614a82249707 0xaea5c3c4b3167d 0x18742c840c7818e 0x2e2e34087329713) (w 0x1dce3ba87730009 0x2d823bac8650f81 0xe0c17547c18c12 0x29c440c4b618dae)))) (q (q (q (w 0xbac33d82e29033 0xbae15382e885c7 0x297a538c3951205 0x19d45ac4b8d872a) (w 0x2e3e37e8b13070a 0x2e463c088850e31 0x2d025b2c28316c9 0x1a0438e4b9395da)) (q (w 0x22145cbc2c7172b 0x1e723c0c7810fb2 0x1a04163479d90fe 0x22343ef8b968fb3) (w 0x19405648858d66 0x2d3e3688b4e911b 0x1f8e3f188930f75 0x2d025ccc12702b1))) (q (q (w 0x2d6c1624b9b8706 0xcd419986a696b7 0x2e7e1538b54973b 0x2e8630783550e35) (w 0x20ba531ca630d4d 0x223253cc41b14f2 0xcb41ba488d8106 0x2e9603a81109747)) (q (w 0xa041e04ba7863a 0x2eae1ab88ce9753 0x2eb618a86bb0df1 0x2dea5d7c31b161d) (w 0x6cc16c4b7b86ce 0x2ece54182c69763 0x2ed61df8a9705c5 0x6d25dbc5510b01))))) (q (q (q (q (w 0x1de42ca80270c3e 0x1ae424783e10826 0x2ee637c831d057a 0x18845988b6f0b21) (w 0x76c1098bb916df 0x65437c8309063a 0x1d8c3ac8a1f00a2 0x16cc36d86b9057a)) (q (w 0x2ee633c8a030b6a 0x16cc5dc8bad12f9 0xc245874bb98db6 0x2ef62d986db1777) (w 0x6d421f806b0825 0x1ae41f085950ef2 0x27ec0ca86b916de 0x76c1098bad03c2))) (q (q (w 0x14436d8195177a 0x7843a185b50b66 0x2ee43a686790e96 0x1bb456f86f88b6b) (w 0x1d3433c85b30db6 0x16ce35c85b51772 0x16d629f838b0e65 0x1be25b7c2670145)) (q (w 0x19f439c4bb98bd6 0x1a8c2cb4bbd8b52 0x2f06312872e977f 0x46608b81191559) (w 0x1cbc448c8910cb9 0x2f1643b88969787 0x1b6c2e985870b79 0x2f263218224978f)))) (q (q (q (w 0x13325e5c54d0999 0x2dea5e6c4b10a8e 0x10425e7c36b1436 0x11a43254bd18bd6) (w 0x2f5611f815c97a7 0x2f5e31786311559 0x2f6632c8aa50b51 0x1be25edc5870b71)) (q (w 0x21dc4304bdd8bbe 0x2ab25efc8470cb2 0x183c1c683930a6a 0x1cc43978453086a) (w 0x217444b865d0cb2 0x210c423889310ee 0x1b3437e81bf0b5e 0x2f7c2d548438c4a))) (q (q (w 0x2f7e0728bb090bb 0x131a5f0c53f146d 0x1a041764be38d0a 0x219444b87e90e72) (w 0x1ce6423884910ee 0x16a25f2c6df161d 0x142438e4be78cfa 0x1a0c3f682ec97d3)) (q (w 0x1ce444e85ab1006 0xe5429f8be10e73 0x2f165e288468fdb 0x21225e1c6fd1785) (w 0x3dc0ee484990ca 0x77617b819504ba 0x241a5f5c06b1635 0x2fb64f98a2b0a7e)))))) (q (q (q (q (q (w 0x2c3a5f7cac50981 0xbda5f8c6db0ba6 0x2bc443a4bf383aa 0xcda578c71d10eb) (w 0xf7c2064125824a 0x1aac35689e297eb 0xbd402681da97ef 0x18944ec42f584ca)) (q (w 0x11c2de4bf993be 0x1a3435182d4808f 0x1a3435182d897f7 0x1df63be800497fb) (w 0x5240a680790231 0x1b842dc407982e6 0x3ec26889ec8233 0x2ec63608bb097ff))) (q (q (w 0x16d23f6c6250fd9 0xe2c52f4c018d9e 0xe861d283a094bf 0xbda1d2c21d06ed) (w 0x29ec39b4c0384d2 0x2fca602c625077a 0xff42084bf38dd2 0x240038108980f)) (q (w 0x14fc1c58c049813 0x303631286589817 0x303e1bc86230e81 0x304614182811175) (w 0xd4428486b114bd 0x2006401880094bf 0xef2609c89d077a 0x12840594c158716)))) (q (q (q (w 0x126c2ed8410982f 0x11402580aa9833 0x1fb636b87ec9837 0x211a60ec04d05ed) (w 0xf842c7484790ee 0x161c2db48778c2e 0x2a603d80a8983f 0x1cc23d6c8030f59)) (q (w 0x1b2455c4c218dfa 0x308e1fe8c189573 0x23322dac6fd0b69 0x2b22612c99506a2) (w 0x165a564c5b50716 0x14fc16e4c278d36 0x28ee0178a3a9853 0xbd2025c04b16dd))) (q (q (w 0x65c15d42f5832a 0x1c4e30487128577 0x100a323c6050c8d 0x1814324440387b2) (w 0x12de1ed84b68c93 0x77a0edc19503b5 0x181432541df832a 0x188630186208c97)) (q (w 0x2cba0dac1930369 0xccc0634b2f8d76 0x2dbe3028bd2818f 0x1842309c5fb0c25) (w 0x6340e346118bf6 0x7260c681c8838f 0xfc21f7c3d107dd 0x17f431b43f187a2))))) (q (q (q (q (w 0x18d62fe86348c6f 0x6822c2c5ff0b09 0x62c0d141a18316 0x2a863578aa08347) (w 0x2ba2571c30d15c5 0x1af45c44ae99286 0x2f4e36d8bdc9713 0x1cca5eec6cd1499)) (q (w 0x1b4440d4c2b8d8a 0x2a163578a849037 0x30a22dac6cf0b69 0x1b4452a4c298d9e) (w 0x2cce3018b3294ab 0x2ef2596c6d11659 0x1b4c6054bbd8d9a 0x30163668c049817))) (q (q (w 0x2f5a564c6cf1591 0x1aec3bf4bd78bfa 0x210e2e388428eff 0x12524c18b1491) (w 0x1e5405d40058ef6 0x2ee3cb80ba8ef7 0x8423cac7c50421 0x1f2c10847978f8e)) (q (w 0x8d63e882348423 0xca212dc7d304b5 0x1fc419447c58fde 0x1f1e405841a8653) (w 0x106a3e5c80d0835 0x204c20d47d19022 0x138e41484e28837 0x16123e9c83f0b09)))) (q (q (q (w 0x21ac34345859082 0x1a1e43686868fdf 0x1f123d4c8930f51 0x221c3bd47c59126) (w 0x138e44384e28ef7 0x1e4a3f7c8870fdd 0x219411a479390ca 0x96e432825a846b)) (q (w 0x2ea3d5c83b0f55 0x200c3d340bb9076 0xca640183288f4f 0x1f1a3cac87f0f29) (w 0x22043cb47c790fe 0x1f2e44087ca8f2f 0x1ed23cdc86f0f35 0x21bc3dc47b590de))) (q (q (w 0x1f4e43787d28f73 0x1e3a108c8590421 0x20cc3d0478f9066 0x1fc641988068f43) (w 0x20b2401c8331029 0x20cc41848079066 0x1641980049017 0x1e8a3e8c8330fa1)) (q (w 0x270c00c47a38fea 0x109621280188feb 0x621edc3db0031 0x246c00c43d787ae) (w 0xf361e68018901b 0x621ecc3d90031 0x107c00c43dd87ba 0x10ae2158018883f)))))))) (q (q (q (q (q (q (q (w 0x62408c94d0031 0x266c00c48139366 0x20a64e78018902b 0x62416c9d30031) (w 0x26dc00c4831938e 0x20ee4c180189067 0x6241fc9bf0031 0x25a400c48419376)) (q (w 0x2196457801890b3 0x10ba00cc8d30031 0x247c2174017802e 0x36006842e90d7) (w 0x21aa009c013085d 0x24cc3fa442f9266 0x31e0cb80c68feb 0xf320c4c1891019))) (q (q (w 0x6641ee43cd923a 0x16160c8858487bb 0x20423e9c1910fa5 0x248c409480d921a) (w 0x204e48c88149023 0x20b240ac93f1051 0x24dc41848299286 0x20c64938832905b)) (q (w 0x20fa419c9151075 0x24ac420483b925e 0x21064888858907f 0x6242cc8a310c9) (w 0x17b43bf4019918e 0x3dc07688128eff 0x21ae56983c090cb 0x308a436c38b15a9)))) (q (q (q (w 0xd2c472486f80c2 0xaa43f0487f8692 0xb0c163819f0556 0x4c00b89ca9103) (w 0x104a443ca17001a 0x179c24d889387ca 0x3dc07683d69147 0xf043c087f8915f)) (q (w 0x34c35a83490a12 0x3dc07689ca91a7 0x246e1c182e6922b 0xb9a48fc6e90b79) (w 0x25a644e894d96ea 0xa9c4c1c39517c2 0x2d7a4d9c6c91337 0x2ad416349b7872a))) (q (q (w 0xeea4ddc2a70dde 0xd2443549bf95a2 0x26fe4df86ee9387 0x17d420849c78716) (w 0x14dc3e849cf8936 0x18944b845378a7a 0xe0c4cb49d392ee 0xa1c56a4ab58716)) (q (w 0x2b4e5698a2c95ab 0x3dc45783d9081d 0x6a416c48af81da 0xd2c1a888ca8353) (w 0xa9c5d98b5e9847 0x2102616c3831767 0x28b2617c0f701da 0x9ac0554c318692))))) (q (q (q (q (w 0xc416a426b84be 0x6ec0e087e09867 0x2b6e2928ada8fc3 0x30d623b847b0835) (w 0xf02092c2b30249 0x17f432c4c378506 0x62c0f84c398bf6 0x12c43c44c3b831a)) (q (w 0x184a3c4c7090ab6 0xb9a61ec7d110a6 0x15644434c3f855e 0xd7410887f29883) (w 0x310e222809286bb 0x1cda622c1bf0b59 0x28f2623c3950a66 0x5c4094c4987e6))) (q (q (w 0xba2625c00d0026 0x19c0594c4d837a 0x18942d44c4f8106 0x314e24380b298a3) (w 0x31560418067001a 0x294a62bc38f0e65 0x20f441a8b7514b2 0x180438d8a18907b)) (q (w 0x1c0438e4c598bf6 0x1d021a2c34518b7 0x93c3984c5d8dc6 0xfe42664c5f849a) (w 0xdba631c6e718c3 0x31960ca860504d2 0x16b2633c7070e81 0x9341724c698d06)))) (q (q (q (w 0x31b619f8c5a98d7 0x1cba637c37905c9 0x16da638c6010bfa 0x18e42ed8c7387f2) (w 0x31de01a83d698eb 0x31e619f837d0775 0x1dc263dc02303e5 0x2f3a63ec7410c72)) (q (w 0x31da5e7c36b127e 0x269c6254c778326 0x31fe1c383be9897 0x21e2640c7050e61) (w 0x5c1ec4c839092 0x321e42d8634990b 0x5c00680131061 0x1efc0fa4c8993da))) (q (q (w 0x1a6c3a047bf877e 0x323624f88bc9917 0xeea647c8010775 0x19dc39a4c918ff6) (w 0x1cde53d87358e6e 0x144c4434c93877e 0x1c2c3954c958a36 0x325e5e287348e17)) (q (w 0x296417386811035 0x29643994c999482 0x176c1fc84109937 0x12142488886993b) (w 0x2c5e58b8b52993f 0x4c63b4ca1870a 0x32965ba884a9947 0x2d66282835116b1)))))) (q (q (q (q (q (w 0x1f425b1cb630775 0x1cc2653c52f0a4a 0x227439a4ca98da2 0x32b631187349957) (w 0x156e2ad85611895 0x32be0cb819305a9 0x265234fc69f05b1 0xda46574cb189fe)) (q (w 0xfec6424cb3918e 0x1b546224c8587e6 0x5c009882c996b 0x29041734cb79426) (w 0x1a0433b8cb98fee 0x32663688c989977 0x104a41ec6d11079 0xf0265ec49307c6))) (q (q (w 0x2dfe1a7860f16fe 0x15861f985610999 0x104265fc2b305b5 0x121c2084cc180ba) (w 0x32661c28c989987 0x331624f80670821 0x16f42db826903b5 0x32f60338cbc998f)) (q (w 0x17602e849f0821 0x33262088abd0945 0x332e66484610821 0xa620880290815) (w 0xe1464c87f7077d 0xf7439e86a6999b 0x2ed2667c0ff099a 0x30cc16b4cd1837e)))) (q (q (q (w 0x334e1c18bb49867 0x324a66ac6fd0e5d 0x192a66bc5330716 0x9dc63f4cd988c6) (w 0xfbe02083ee98ff 0x1b541c081c305c9 0x33760e282e899b7 0x31d266fc5590999)) (q (w 0x16cc2dc4c758dc6 0x1b6439685b38b6e 0x338e1a5871a99c3 0x1472672c0c10269) (w 0x217a28ec5210842 0x2252290c6250dfa 0x1c4088485f8fde 0x33a6233840299cf))) (q (q (w 0x1ac675c0e50221 0x3ac078880c99db 0x1a9a677c94519da 0x1140234cf1896e) (w 0x291e5238578808f 0xb7437e8b351129 0x44259ac50506ae 0x33d60708cf380ca)) (q (w 0x33de35e85e50df1 0xf6a67cc47f0cbd 0x17ac5874cfb80c2 0x33fe312873499fb) (w 0x340667680eb1019 0x442681c5eb1759 0x1a542ca4d058086 0x1c143994d078d12))))) (q (q (q (q (w 0x18640d785909a13 0x16dc33c85b89a17 0x34362c385908cf3 0x343e2e985870ef1) (w 0x2f1a601c26d1805 0x1b7c60e4d1183b2 0x161c33c4c1d8562 0x2f02689c6db0ba6)) (q (w 0xd5c52e4bc18d9a 0x297635a86fd0a12 0x34560c6818f05c9 0x273268bc6c105b5) (w 0x1d543b089d10dfa 0x346e52088709a33 0x347635c85870d4d 0x171c4e8874b1389))) (q (q (w 0x6fc0b385ad0a66 0x1fac4a588490f56 0xe0c173831d0fd2 0x1b541ea83d102fa) (w 0x3d447a4d1f9302 0xfe44de81131a3e 0x13ac27686dd099a 0x274268fc981054e)) (q (w 0x1bf43f74d21870a 0x27343f289b10d62 0x1d343ac82e713a2 0xfe44dc89bd0daa) (w 0x3d447a83831a3e 0x13b41ea83d3099a 0x260415386dd09d6 0x347c18d89989a3f)))) (q (q (q (w 0x347c18a89669a3f 0x1d3458b89d09a3f 0x14240ba838306a2 0x2342691c6b111ea) (w 0x1d9c4cc8d2317d6 0x348e4d88759139a 0xa0c4e885331999 0x5f467b89c50e86)) (q (w 0x2d6465d8a2c99ef 0x1ac45f588d106a2 0xe0c0be8cf7139a 0xe540b34cbb8dba) (w 0x290c299889d0f5a 0x19457189668f5b 0x1fbc45688d1054e 0x1eb444a817b02ee))) (q (q (w 0x27443688a430dfa 0x1d6c4e686b10e9e 0x348c4dc8cbb1332 0xf344d880f511ea) (w 0x26041ea83d30182 0x2c6a571cd1f0226 0x17dc5874cbb80d2 0x2b8c4a58d1f0dba)) (q (w 0x234409388f495c7 0x1d34690899899ef 0x29542634d1f8ece 0x348e26789b09a43) (w 0x349e5718d25936a 0x220c1dc8b690e61 0x1fbc43487f9112a 0xf541e982a70696))))))) (q (q (q (q (q (q (w 0x33b25b4c3850dfa 0x1ac45b48967062a 0x26644e889c5139a 0x1d9c3a687630eb2) (w 0x133c4dc4d298dae 0x2b8c4d889b51a52 0x188c6894d299302 0x234452f88f49a57)) (q (w 0x2a8c09789d1139a 0x34a41e6874d0eb2 0x26644d889b509de 0x2b8c69389b90ece) (w 0x26c2097c4eb09ca 0x6cc1e644ef89aa 0x2b8e16b82d3056a 0xf32693c0e50799))) (q (q (w 0x34a61868ced0182 0x1bbc2e28c631379 0x259c153886910e2 0xf4c26889b51a52) (w 0x1aac4d886cb07aa 0x1da43b089c5139a 0x13b427789b91a32 0x260409789c909d6)) (q (w 0x2efe5df82da9a33 0x572694c53302cd 0x1602696c08301c2 0x2b544568d2f893a) (w 0x13ac3a389d1070a 0x1d744e286cb09ca 0x34c64e684ef1372 0x26c42688c631369)))) (q (q (q (w 0x271469885c5137a 0x13bc4dc89cd0eba 0x26c2631c4ed09d6 0x33da631cc630d5a) (w 0x34ba67bc17902fe 0x22b4698c4e509d6 0x13bc4dc8c6319ee 0x266409789c91302)) (q (w 0x171456a4c639a32 0x126c45689c519ee 0xfe44de85811a62 0x26c426889b5099a) (w 0x1b2c27284eb09da 0x260447a83830d56 0x272468c899918c6 0x13444d84cf7825e))) (q (q (w 0x3d4699c9b51a63 0x33de09789c919ee 0x1b8c2c0849b0ed5 0x13ac4d884d1136a) (w 0x33dc4e4871509ca 0x318e0978d1918c6 0x318c277c4ef1371 0xb6a097c12f1392)) (q (w 0xfd42db4c638366 0x3466370864119ef 0x34d618881ab05a5 0x2cc04f84990019) (w 0x22b403280830156 0x27041418281138a 0x21a45ab4d3784e2 0xf541e982a70696))))) (q (q (q (q (w 0x34e623a858096af 0x3469dc08b149d 0x34f64e083cd0262 0x153469fc4830b01) (w 0x4c40708d3c9a83 0x34f66a083cd01ea 0x34f26a1c6e718e5 0x13bc0978d330182)) (q (w 0x5c00683cc9a7b 0x2a526a3c4891a8b 0x34c1a482c7158a 0x1ab41e783d3054e) (w 0x35261f2840c958b 0x145c006848307e6 0x26d403580f50262 0x3041e689c109a2))) (q (q (w 0x4bc2778d3d1362 0x352e26889b49a7b 0x31126a6c0d3058d 0x351a622c3d507a2) (w 0x2fc6934495892a 0x351e1fc840e9a4f 0x34826a7c7b50341 0x348636883d307a2)) (q (w 0x1ad426088190775 0xf3c1e980d30692 0x30ce18a8c329033 0x27441c2881912ce) (w 0x1d0c2808183065a 0x266435b88d10266 0xdc40738c629033 0xc745584c638d6e)))) (q (q (q (w 0x34dc69488f49aa3 0x29043d587f7077e 0xe1436882e70fd6 0x26d436e8d511296) (w 0xa9c35b8113099e 0x26d42958d209a53 0x34a40be88f501ea 0x26641c28c6312ce)) (q (w 0x1d0c4e848199032 0xfe42df48199032 0x26c440c83cc98c7 0x26040978d3d1392) (w 0x20643ac89b89033 0x2b8a40ccd3d1392 0xdc435b8ae3862a 0x31c199813301ce))) (q (q (w 0x34f44e4812f1032 0x34f44e4875b079a 0xcce69189b88267 0xb1a40cc31505ad) (w 0xb1a690c8690fae 0xf4c35a80d317de 0x30409943cf879e 0x2fbe1ff8a3c8267)) (q (w 0x1eb4446817b1159 0x4c44e8846f08c2 0x158462484cd11ea 0x4bc089898107e6) (w 0x272436e8133139a 0x26e406083cd1a7a 0x1fbc153896688df 0x384196889515c6)))))) (q (q (q (q (q (w 0x23d409881351486 0x1ac41ea83d301ea 0x247425983db0d1e 0xa22b0c6fd0da2) (w 0x32e41dd4ae38b86 0x5f41a586d51a53 0x266415389bd0706 0x1d043a789670c82)) (q (w 0x38419683311032 0x3d447a8131026a 0x2604264856113a2 0x26e409989cd025e) (w 0x34f44e486dd1362 0xf6c352868f0d3a 0x26d448e846f0966 0x11be07a89b48263))) (q (q (w 0x2af2264c281077d 0x27422b0c3f90bbe 0x5ec32487ad0e82 0x2af445684910996) (w 0x22b61f18cbd0826 0x22b240cc6bb1031 0x3403585610bd6 0xf3410e83350662)) (q (w 0x44c4e080c119ca 0x2e6a19ac8f50dba 0x15861c1834b15da 0x26d4098846f0669) (w 0x34f44e4812f1302 0x133c09989cd1372 0x1252098c9b91362 0x1bf440d43359382)))) (q (q (q (w 0x13cc19a858088df 0x1acc5b48b57138a 0x1b4418a8967066b 0x1b4419a44958dfa) (w 0x2e9c4a543358dfa 0x271436d89bd0b8e 0x259c3b18bad1a4e 0xcd62e189cd066a)) (q (w 0xcd4456c74d13a1 0x1e0a19ac7671332 0x26d41c18b5f0dae 0xf442ab854f11ea) (w 0x11ba3c1c52307a6 0x274436886fd10be 0xf541e985230f06 0x22b23c1c6b3054e))) (q (q (w 0xc544b38783092a 0x27243a68130892b 0x2f142d447839a7a 0xf443128bdd10bf) (w 0x2fc44de4aed87aa 0x1d8c4e28d2795da 0x274436886fd070a 0x4c424a83350f06)) (q (w 0x34f44e48133139a 0x349a19ac981025e 0x4223c1c9cd0dfa 0x2e9c36e80bf02de) (w 0x171c4a586b91772 0x12543c18bf1137a 0x4bc69e89c90262 0x273419a83850da2))))) (q (q (q (q (w 0x2712097c9810266 0x2724098812f0ec6 0x272409888ad1a7a 0x1d9c4cc412f9a7a) (w 0x4c469e89c9025e 0x11d42798580825f 0x4ce02784cc8263 0xcd61c1817d077d)) (q (w 0x1b7424ac31d0df1 0x22b62e38aec8f07 0x1642693c0f9025d 0x1342de4d378c2a) (w 0x13b627684b69a7b 0x1cec5d680c70d4e 0x4bc00785871a26 0x1d344dc86db1a4e))) (q (q (w 0x2da26a9c6b90ba6 0x33642084b698d66 0x2f1c02385b703ae 0x1b6c2ef83fd0b0e) (w 0x355e18a8bf09aab 0x27144cc8b6912ce 0x1d643b18767139a 0x274436b8d231372)) (q (w 0x349c4da89811aa6 0x1be434a877e9a47 0x252c2e180630626 0x259c4568aed0d76) (w 0x266437e8b69070a 0x1d9c4e889cd138a 0x27043a687590ec6 0x354e24d858080c7)))) (q (q (q (w 0x35664258b751619 0x189445685b10d02 0xe140df83d507a2 0x4bc03189b88b63) (w 0x260469389b50dae 0x2cb2031cd23137a 0x349c6924d23837e 0x14ac237406380c6)) (q (w 0xa9c35982c69a4b 0x17c18b820a9a4f 0x35761a482c69ab7 0x103a527c087149d) (w 0x34c44e44d5f87fa 0x1bba031c0631a63 0x1b2c1c28bdd0ce6 0x18c07c89b49ac3))) (q (q (w 0xa9c3f74063825e 0x358e07c8d32825f 0x16026b2c2a7058d 0xfec2084d67891e) (w 0x35126b4c3cd00c2 0x1bba6a2c9c10026 0x1ac4514d6b90e2 0x26d40778d691adb)) (q (w 0x126c2f389b109a2 0x35be12386209ad3 0x3114641cc830ddd 0x17542f789bd1296) (w 0x35bc2c98d718b86 0xfcc6a54d738d96 0x35c26bac483081a 0x26044d886ad0d96))))))))) (q (q (q (q (q (q (q (q (w 0x1a6c28784f09aef 0x6cc01b85951ae6 0x12c42a383cd01ca 0x1ab4360806301de) (w 0x358c4d88d751a8a 0x352c6bb89811ad2 0x35c42094d699362 0x1ab43658d69091e)) (q (w 0x352a6b4c9811362 0x35a41f283cd01de 0x34ca6a5cd631362 0x352c03583cd01de) (w 0x161c2ca4d4b9ac6 0x35a62aa85809ac7 0x35126b8c54715b9 0xee26b9c5470a9a))) (q (q (w 0x1c342784d75870a 0xd5c1e74d778a92 0x27346bcc8d1079f 0x35ee27985150a2e) (w 0xf346bec06b1a91 0x35141f980f901de 0x27341e788d10a22 0x35ec27984d1136a)) (q (w 0x26626bdc2a71362 0x14644688ac50ec2 0x2b1627989b11af6 0x143c6bdc4831a89) (w 0x14446a24d7f887a 0x13cc1e788d10906 0x26c46bf89cd087a 0x10421e7c2a7158a)))) (q (q (q (w 0xe5417348d180ea 0x1fbc47a87e5158b 0x13c44e886fb01ea 0xf541e984b11aee) (w 0x1abc15386cb00c6 0x26046a58967079e 0x35fe4d884d1136a 0xf3c6bf8d411a89)) (q (w 0x26d44c08d4b12ce 0x26d46b989b109a2 0x10326bfc9b109a2 0xf341f18d8180d6) (w 0xf3607c80ef0996 0x26d2631c6e718c5 0x35fc24784d1079a 0x35fc24785811362))) (q (q (w 0x26046a58967079e 0x1b740308402879b 0x17ac5d684130816 0xf8435d831517a6) (w 0x1b445b443cf883a 0x27444e689c51332 0x1d343ac87630ece 0xf3e1e7896716d3)) (q (w 0x2d9a6a5c2831999 0x145c2c04b67869e 0x27241e789809aff 0x1b5462243cf879a) (w 0xa9c1c282e6988b 0x13cc2888d789b07 0x361612286209af3 0x1a5434c859105aa))))) (q (q (q (q (w 0x252c18981ab0df2 0x271457688ad0b86 0x22b635d89cd0dfa 0xe144568d571379) (w 0x26645b489670da2 0x1d8c3a689d10ece 0x27243ac8981079e 0x12c463043cf879a)) (q (w 0x1b5436b89bd136a 0x35542028cc695db 0x26642d889bd1662 0x17ac3a6876713a2) (w 0x270424d89c515da 0xf3c1e689c91302 0xf3c6bd871503c2 0x2bb62bf84f08b63))) (q (q (w 0x18c2d8869b0d42 0x2bb22d8c3cf1af6 0xf3c03186930d2e 0x26c41538d7895db) (w 0x1a3c35d84f112ce 0x35ec57685b10d16 0xf344e480631302 0x1d644e64063879e)) (q (w 0x18e1e689c900c6 0x26f42d8c6db1a39 0xb8c17381bf054a 0xe54263882516ea) (w 0x13a42a589d111ea 0x351436b84e70a92 0x148c6b98461136a 0x26041e983d100c6)))) (q (q (q (w 0x18e1e783cd1392 0x11861e687631391 0x26f4273c5e10df1 0x1b4445686bb0626) (w 0x2da44e88d1f12ce 0x2604230874d0eb2 0x18c4a583cd1392 0x347c456896680c7)) (q (w 0x26043ac876316d2 0x26f436c89d10d86 0xf344e480630db6 0x1972031c3cf091e) (w 0x18c19943cd8506 0xf3e1a582c48667 0x11865e3804d198d 0x1182274cb751955))) (q (q (w 0x20962ef83f90dba 0x2dd417448ad8b0e 0x6fc2e38c451096 0x252c45689bd0daa) (w 0xa9c19989b5063a 0x1b742f58b0f1302 0x259a47ac333136a 0x26d436e88f51a06)) (q (w 0x17c45d648f58666 0x2bb636e88f5138a 0x1b4437e84ff16ad 0x1d5c4e88999139a) (w 0x26e44c0874b0eca 0x1ad447a89c500c6 0x23d64d88aed12ce 0xcce47a83331369)))))) (q (q (q (q (q (w 0x126624c80870165 0xeea47ac3f50821 0x18c27749818306 0x3ec031c3331392) (w 0x18c1848d308667 0x104a277c333136a 0x74410449998936 0xcce1998d3293a3)) (q (w 0x13bc1998be51391 0x2722277c5eb00c6 0x2dba199c4ef0666 0x17ac5dd44ef8e9e) (w 0x1b7c5dd4aed8dbe 0xac436082d896af 0x6ac06e82d896d3 0xf446284be58d82))) (q (q (w 0x8fc0da4c4587aa 0xbec0d58b6898a3 0x32ae2c38c7498c3 0x4c00680171021) (w 0xe8c0924d0393ba 0x3740728810824b 0x36c07088109a3b 0x1bac2f28bba9a3f)) (q (w 0x34c6131864a9777 0x34ce0d582b305a9 0xbda146c28d0525 0x1adc37c42938dd2) (w 0x1b842db4d458db6 0x10e426d841a9aab 0x18e437085be9ae7 0xe341c98aac9af3)))) (q (q (q (w 0x361e01a81b49af7 0x36260c2817d113d 0x19c633a867105cd 0x1c2e1128b450e15) (w 0x362e06780d50ef9 0x35c628784b11ae1 0x3636241848f0025 0x32de509800d196d)) (q (w 0x337e37184b119bd 0x2bd637e835715e9 0x6826c7c3550e39 0x1f2400287b5189a) (w 0x8c43914d918f9a 0x9bc23886489b27 0xd546c982c49b2b 0xdd26c9ca45157e))) (q (q (w 0xfc21bac213043a 0x1f8c61d445188a2 0x63c1e747e3961a 0x33d40c443cf8316) (w 0x244a6cbc0f101d6 0x3d407d88e916aa 0x6226ccc18f031a 0x2d5448980ed17d6)) (q (w 0x366e021818f031a 0x242c3ba828503dd 0xba403487e91b3b 0x3ac45089130312) (w 0x366c4748d9701e6 0x10c6cc89250d9e 0x63c0c6811100a6 0x36744504d978316))))) (q (q (q (q (w 0xba403280690fd2 0x444489818900a6 0x63407980eb01e2 0x6226cdc18b031e) (w 0x3dc07682b117be 0x366c4748b551226 0x6346cc89250d9e 0x365c4628b1f121e)) (q (w 0x1aec0c5818f0dfa 0x365c4628b1f121e 0x24a449e89350dfa 0x1d6c18d87651282) (w 0x62c0c7874f0ece 0x1f8e14187e2918b 0xa0c450806f1215 0x133c49048a1850e))) (q (q (w 0xf3a6cdc9251b2f 0x1aa4487834b1596 0xee2565c6f9175a 0x22745ee4d9d8fee) (w 0x244c586838516ea 0x6345f8892d15da 0x250437e810f031e 0x367e3b1874d126a)) (q (w 0x244a6d0c17d1591 0x368e47480f3169e 0x3664492852b1b42 0x36860c7818d0dfa) (w 0x1fa4485877503dd 0x62436b82e900d2 0x3d40758913124a 0x62c0c7818d01e6)))) (q (q (q (w 0x2aa26d2c04300a6 0x622554cb610706 0x2aa448980ed00d6 0x23a40be8043031a) (w 0x1efc4854aa99b4a 0x244c0c4838300d2 0x2aa449280fb01de 0x1b640be8acb0b86)) (q (w 0x367c4948da11282 0x10c0878053031a 0x244a3dfcda511d2 0x2aa4666892501f6) (w 0x2504494853302fa 0x1efc49e87430eb2 0x243a3dfcda511d2 0xeec013834b165e))) (q (q (w 0x227407688010312 0xe2c5aa8c011226 0x10c0c7818d02fa 0x368c6cc89250dfa) (w 0x1bf46cc89250a56 0x1d2c49e89291282 0x228449a87570ec6 0x245c0c7818d0f7e)) (q (w 0x1acc1e747bf918a 0xf3c18a890e879f 0x24a43ac893d0222 0xba43f28abf1b2e) (w 0x3d448989250dae 0x245c0c7818d01e6 0x352a450c7bf118a 0x24a449a853302fa))))))) (q (q (q (q (q (q (w 0x1d0c3ac87571282 0x1f9455f83cf127a 0x242c489838305c6 0x2aa60c6831d0612) (w 0x23a455487bf0221 0x228646289171142 0x228448783150221 0x24d23dfc0cb0f7e)) (q (w 0x135449048a18bca 0x2aa62688920918b 0x24e407d8acb924a 0x18942d54b2f95da) (w 0xd440ba89be999b 0x37407281889a97 0x36660ba83ba9b2f 0x2f6a6cfc49b0cdd))) (q (q (w 0x12840584bdb83aa 0x248426a89289b43 0x36963ac89389b47 0x369e2e582831875) (w 0x35aa6d4cd971749 0x31942db4dab9482 0xfe42c38d350b7a 0x242c2e185c5125a)) (q (w 0x1dd44388da70dde 0x250458687e91482 0x1b2c0c7818d0e8e 0x24843568b2f1226) (w 0x1fa442485aa98cb 0x24b458686250b8a 0x319437186e71282 0x634365875d126a)))) (q (q (q (w 0x2cbc4898191031e 0x3e46cb8761122e 0x18944504c659b4a 0x170c0c8818d0b56) (w 0x24e46328aca9143 0x346c1744c658eb2 0x36b655489389b4b 0x24e46d7cc651b45)) (q (w 0x36ce07781889b63 0x366a639c58718e5 0xc446d886f90dba 0x170c63289290d7e) (w 0x1b6c2e3892c9b37 0x170c3ab86f9126a 0x242c4628939062a 0x319449486bf1b36))) (q (q (w 0x25043f189349b37 0x1d6c3a18757122e 0x24e23f1c18f031a 0x244c3f188c5918a) (w 0x366c6328929165e 0x14ac64b85aa8fc7 0x1b7449689250c4a 0x6342fb8d511a8a)) (q (w 0xc446cd86bf0322 0x319449487e31216 0x245c1c28757126a 0x250459789130eb6) (w 0x1f8e6d789390e86 0x1b4449c87431281 0x2cbc48987e30d96 0x1b546ab892c8fc7))))) (q (q (q (q (w 0x2c72632cb2f1226 0x1cc264bc18f031a 0x1b745584d9b8fce 0x36c635d8ab09b5f) (w 0x16aa6dac3150dba 0x1aec5dc4db795ae 0x25025dcc3150dba 0x63c0c6874d161a)) (q (w 0x1d9c48b8b2f1226 0x22843a689409b73 0x1be2450c5d3125a 0x24d4312892d0db6) (w 0x1bf41c287310ec6 0x2274450874d1282 0x36e43f48b751092 0x2cbc4898767122e))) (q (q (w 0x319435d87e3127a 0x1ac425387ee9143 0x2282632c191031e 0x133c49248a1862a) (w 0x228645089291772 0x1cbc5e08d2b1259 0x228645089209773 0x34ae0c8818d1999)) (q (w 0x36e637e852b0e5d 0x24e26d6c8a11b59 0x1bf45a74dbb89a2 0x634291854f1282) (w 0x244c3f1893d031e 0x2d3e6d68925165e 0x1b2c3778c9710e1 0x24e43f1893d0d56)))) (q (q (q (w 0x325e59789131142 0x36b449280f91b51 0x325c2e4890b0622 0x325e49688a11272) (w 0x36a64508da31271 0x36f66d680f51249 0x331c0c483110351 0x1a3c35286a11b2e)) (q (w 0x1b9c26680f901de 0x2d3c6d68925192e 0x21c437785c31b52 0x23a41c18d151482) (w 0x24f435586cb1b7a 0x244c45089390fc6 0x249464b83f9165e 0x1a40c441a99b5a))) (q (q (w 0xd7c69947e381de 0x36ca1afc30b0d82 0x24e456580f919da 0x6a448b830d1142) (w 0x6a41e7890e8353 0x2b2e2958bb89143 0x104a5a7c5cb0ddd 0x1bf45654bb9887e)) (q (w 0x1d3c4a04acb912a 0x1d9c4948acb192f 0x133c3a689289597 0x243c0c68b431282) (w 0x325a68ac9210352 0x245c5658c650dfa 0x3382565c9211a2a 0x2d0c4a04c978c72)))))) (q (q (q (q (q (w 0x6343b2874b122e 0x2b2c49a81a9121e 0x245a565c9211b76 0x6a448783cf0e9e) (w 0x1bf44a087e5157e 0x1f9463284d11272 0x24e21e7c9211596 0xf3c4898aa915da)) (q (w 0x1b7c18386f8879f 0x63c3df82c89553 0x6a448786b50316 0x133c3ac89288f7f) (w 0x24841e7893d1b76 0x2b2e1c583ba879f 0x24e25edc6e917b5 0x31961e786c90d72))) (q (q (w 0x24b436485d31271 0x319437c83cf0da6 0xf3c36489390d86 0x24e436b89130612) (w 0x325a1e7c3cf0d92 0x223c38e4c658bb2 0xd2c27f8c978dfa 0x24f449489410f0e)) (q (w 0x1d5c3b1874b0f7e 0x24840d4890f0d6a 0x34543b289169a2b 0x24b43668ccc9a2b) (w 0x6343eb8ad70ba6 0x170c68a89350322 0x103c1f281888323 0xfe44568d1101fe)))) (q (q (q (w 0x170c2e38053125a 0x7841418c3b03de 0xf3c492818b031a 0x1f743ba8d15126a) (w 0xf3c3c189249877 0x17b461d890b0d72 0x2eba3c1cc3b1216 0x245c1e789250dba)) (q (w 0x6444a04baf8f06 0x1e0c48b8baf0e9e 0x6443df89208323 0x1bbc68d8b9a8323) (w 0x24e4357818d0d96 0x1e0e0d4890f0322 0xc5c3dfc0690221 0xf94035840e975f))) (q (q (w 0x3bc07c81889877 0xf3c49283f91876 0x1abc6418d2a8313 0x171436381a9121e) (w 0xba2641c1911272 0x63407d89130d96 0x24e41e78925031e 0x644462418d8322)) (q (w 0x23162e286ee831f 0x1a9a0c4c1891259 0x2e7406381270e26 0x245c450893c8e27) (w 0x44407c87e2925b 0x6323f1c3cf124a 0x2a845cec7d71482 0x24e459789130316))))) (q (q (q (q (w 0x62e0d4890f0322 0x62c06583170fc5 0x24d464181888317 0x24f40c789290eba) (w 0x2afc3c188a10b86 0x3ec47487e51226 0xf3c49280f5031a 0x22820c5c18b122e)) (q (w 0x1d5449e8917173a 0x250426a89290e8e 0x62e0c889390316 0x63e3a387551259) (w 0x313a0c5c18b1241 0x2dd40c643cf893a 0x24e435786ef10fa 0x6360d4890f0322))) (q (q (w 0x24e42e185c90311 0x6340c5890b0322 0x1f743ba8da68313 0x1d540c78935122e) (w 0x62436289410ea2 0x64449c818b1216 0x6260c889391b46 0x16120c5c3d50fa5)) (q (w 0x112c6b7418d87aa 0x64617f8c1c831f 0x35120d4c6db0cf1 0x1b34622444b8bbe) (w 0x19e62fd8d728b0b 0x2f923c1c6c11a65 0x1b4462347d38622 0x228636b891a8fc7)))) (q (q (q (w 0x2bd2474c17918fd 0x1b2c4dd490b8d66 0x244e2fd8c3c921f 0x335a48bc18316b1) (w 0x17146b0492182fa 0x24a635789c2924b 0x2b4a496c6c5138d 0x1b1443649358d96)) (q (w 0x24e613f8b7e90db 0x333a49ec6e118f9 0x1a542df49418dca 0xad43e945bb8b76) (w 0x1f4e3678db88b7f 0x2cd2487c6af121d 0x1cc45e49bb8d66 0x13f420d49c392ba))) (q (q (w 0x5c65149c789ea 0x200e401885295a7 0x824106825d1709 0x16aa429c1ab0f06) (w 0x93c1268af59676 0x2cbe1318cd8849b 0x2cd607c80ef1051 0x2cee007800701d1)) (q (w 0x33ca5acc2af05d1 0x14b44fa4b7f81ca 0x14ac484452d8a66 0x265a296c52d11f6) (w 0x261a5c2c6c50d96 0x27c25cec6c90d96 0x2f965ce89930dae 0x1e125e4c6051791)))))))) (q (q (q (q (q (q (q (w 0x5c42c4785854e 0x307645c8013001a 0x197261ec5190e55 0xee2622c24b04aa) (w 0x1b441538c479972 0x29b43774c7d870a 0x31fe3628a3714db 0x2f32448c8910e69)) (q (w 0xb8a641c6e707f2 0x14d43974ca3872a 0x14ec5564ccd8e06 0xee2667c1890a6a) (w 0x2d9c13f888f1002 0x1e60c4807899af 0x2f5a421c1891085 0x6244404bd78312))) (q (q (w 0x1f860c487e09103 0x1df23b9c1890ee5 0x6243bb477d8312 0x160c480048eef) (w 0x1f3a3e6c1890f99 0x6243e447cf8312 0x1e560c487948f93 0x8423cbc1890f2d)) (q (w 0x62455642118312 0xd760c4835c955b 0x362a679c1891af5 0x6246c84d118312) (w 0x2e2e33d8b8a8313 0x277a68ac5ed1551 0x282268dc9e30eae 0x282a695c62b0c5e)))) (q (q (q (w 0x2882699cc050bae 0x272a2f4cd330bd2 0x27c2699c0db01c2 0x133c4f04d4581f6) (w 0x2e2c0be8b5c9ac3 0xe2c29987330ce6 0x35166b08d449adf 0x82410182710bd1)) (q (w 0x35144c98b43036e 0x1fdc520819b0a66 0x17a60be838b0776 0x1d42f48c991585) (w 0xe2c1dd87f70a66 0x14cc64c45e982fa 0x35ce07d8a329a8b 0x351426a856d130a))) (q (q (w 0xe2c1dd87f70bd2 0x47c0b345e982fa 0x17a43ed82c49af7 0x14cc5c587330ce6) (w 0xe2c0be8c910716 0x1f6e26a894e8bd3 0x1ba46394c9192ba 0x13542b689d91466)) (q (w 0x17240f38b41130a 0x79e37784d50b86 0x264a639c5d518e5 0x35844f880fb1932) (w 0x1cd43118c9103ce 0xe2c29987330ce6 0x1fec56787f71482 0xeec3fc8abf058a))))) (q (q (q (q (w 0x19cc5c5817d0bd2 0x79e1c585330e66 0x26522f4c0050f99 0x256a6a2caed1a8a) (w 0x1b746a84d8b8eae 0x1d5c4f74d918d6e 0x362e6c58d911b2f 0x1e6205bc0b702cd)) (q (w 0x1e7606b811f0f3a 0x67401f84c71b15 0x1f1c3ca877308f6 0x1c1456d85fd073e) (w 0x96405b80230e66 0x1cd40be816908ba 0x135a6c8c5330716 0x11f404d44d78dda))) (q (q (w 0xfc3bb8791101e 0x364441384d7098e 0x11743ce813d0af2 0xe7c0b3816904b2) (w 0x2dc40f80230bfa 0x2b6c3d48d4502fa 0xb7439987050e6a 0x362a01fc38b0a66)) (q (w 0x9640b4409b833a 0x59c08f879f0422 0x14cc23d809b0bfa 0x106c3d18d7a8137) (w 0x34c2bc84550136 0x351401f84cf097e 0x2b6c39987050bfa 0x1ea405b873505ba)))) (q (q (q (w 0xccc1c5853302fa 0xeec3fb87ff1072 0x79c6b7838b02fa 0x19cc5c5817d16b6) (w 0xfe1c585330e66 0x161c0e885d70b71 0x27c46398a0a8137 0x344c576898a823f)) (q (w 0x1b3436286d1023e 0x188c01f86c30d9e 0xfe299838b0e6a 0xfc08fcc8f1139) (w 0x1e2a01fc17d0716 0x143db41678ee6 0x1ee40e341e78342 0x14ac39a41c78f92))) (q (q (w 0x1b6436d8a0e84b3 0x34009883e873f 0x106a22ac9fb002e 0x1a0c2d5445d8efa) (w 0xe4c6cd8b4089af 0x283a3cec1c30c62 0x5723cfc6c50d8e 0x2dda123c247048a)) (q (w 0x1ede2dd87a3832a 0x209e3e3882b0a15 0xb14163802303cd 0x6c60d8859283cf) (w 0x195a5bbc30d19d9 0x2964315872f08a6 0x323e43c886310e2 0x16f25b9c2fb16e5)))))) (q (q (q (q (q (w 0x351637381d30802 0x2e5a6b7c24f0c69 0x291455f850901a6 0x39417e8bb0972f) (w 0x111c21f85809af7 0xb9c54b8a2c9b17 0xd246a64d918706 0xa6c4ac4da38d6a)) (q (w 0x17546a14da79426 0x108c30284d11912 0x285c303842d0852 0x26e374809a9b53) (w 0x203a6d6c5d10b71 0x13444ee4db38316 0x36ee07c87f49b73 0xb9a6decdb913d9))) (q (q (w 0x37061538dbf9b56 0x4426e1c94d10f9 0x3dc3fa4dc5817a 0x36e450b4dc781da) (w 0x37260df8b409b73 0x369e2e285c91b4d 0x1bba526c6fd1499 0x135422a4dcb959e)) (q (w 0x373e26a89dc9b9b 0x2bc43774dd188aa 0x3fc3fa4af18dfa 0x6fc17b898e9ba7) (w 0x1da46e64dd5836e 0x108c3b28a1713ba 0x29326ebc42d0852 0x287c480898f072a)))) (q (q (q (w 0x32243aa80f503ba 0x296426a84d113f6 0x286c36386ef10e2 0x1ae435e89dd142e) (w 0x108c34486910d52 0x166c1e1842d0852 0x375c4ac8a130b8e 0x37146dd41dd8792)) (q (w 0x108c2688c890d23 0x2774029842d0852 0x17ac50b46a987ca 0x66c2c885970d52) (w 0x181c30181f103ea 0x1aa64ac8a130b8e 0x134464481071ba5 0x17ac1f28a1713ba))) (q (q (w 0x10b421484231b77 0x1b7c6dc89ec9ba7 0x361c1588dd50dd6 0x180c10c8dd30b22) (w 0x25640df898f0c0e 0x4440188dc69ba7 0x180c0298dd30b2e 0x25640df898f0c0e)) (q (w 0x16446dd85969b8f 0x263c6e381f70336 0x9c40ee86a9037e 0x180c21684290846) (w 0x284c2e383c30c0e 0x7761e489591bae 0x1aac50d87611ba1 0x10a421186c70dde))))) (q (q (q (q (w 0x1b7467e46a9885a 0x1f4c6e3cc891b77 0x286c22a8a1f0c4a 0x285c3ad87670e9e) (w 0x1dd452c88790d52 0x10a421181dd0f76 0x375c50985c7085a 0x27720eec3c912b2)) (q (w 0x183c5564dd1899e 0x263c0df8ca29ba7 0x375607a80fb1202 0x7726ebc1bf03e9) (w 0x224c3484dd9862e 0x27b26edc5ef00ea 0x285c6ed8ddd89a6 0x10a43aa84550e9e))) (q (q (w 0x1d542518423085a 0xa6c21184290532 0x27726edcdd903ba 0x2b3c3544bff97fe) (w 0x115423f8a7d10c2 0x30741388da70ec2 0x108c21684290532 0x284c6ed8a1f0c4a)) (q (w 0x1aa650d81dd0536 0x286c354875b142d 0x21866e588608d53 0x240466780f51911) (w 0xe341c9860d0c1e 0x2f043988c0d072a 0x21c443c8a5910c6 0x9c45ff898f0dde)))) (q (q (q (w 0x10b421489c10bf2 0x1bf431286cd0846 0x77414d8a130d52 0x371a5ffcddb143e) (w 0x115423f8bc30a56 0x9c45ff8a170ece 0x10b42148299183a 0x18943668dd90846)) (q (w 0xa6c5098ddb143e 0x27b25ffc6a903ba 0x36ec4ee8455099e 0x108c2e28a170ece) (w 0x2772211c42d0852 0x108c5ff4c1d8d62 0x30746ec829b1426 0x281a0eec1dd0d52))) (q (q (w 0x27ea211c1dd0ba6 0x181421181a90ece 0x108e0ee8a070c0e 0x1aa62c88d870b1d) (w 0x2ffe30386030432 0x1fd260ec4af0fdd 0x2fc26c3c0dd01ca 0x1bf45f44da78636)) (q (w 0x36a25e7c339179e 0x77450389dd0846 0x176c2f182a083bb 0x86426889ed1a86) (w 0x774303821f0c0a 0x36a60ba886c8847 0x108e50b842313b9 0x17842dc81f917e1))))))) (q (q (q (q (q (q (w 0x108c36d86070c0a 0x6a43b189fa83f3 0x108c0fc82a10bb2 0x181c10f86050432) (w 0x5f448041a983ba 0x180c5a341f9877e 0x2e2c17244238c0e 0x21f44388b7514b2)) (q (w 0x287c2b187408bc3 0x18242a78740968f 0x1b042114dc78c0a 0xe145a389008847) (w 0x181430483790706 0x37663718a1e968f 0x269c1388b471aea 0xe146ec4ddb83ba))) (q (q (w 0x3ec4c74b47968e 0x269c13883b91bb6 0x1af461e4dd983ba 0xd241a588df1436) (w 0x269c30186090672 0x3bc1ec4ddb83ba 0x284c4e788a307f6 0x1fec56786ef0b8a)) (q (w 0x27ec03a8ddb1bb2 0x1abc6de89dd09aa 0x1b1c499842312ea 0x2c3a6ecc1a9140e) (w 0x376450b86d9063a 0x377e36c8b0e9bb7 0x378619d83470f9d 0x378e0ad802b02b1)))) (q (q (q (w 0x19e2547ca8f0771 0x2d4c0e2862f1a22 0x1cc440d82c70e36 0x296455f8a451682) (w 0xee43fb87f91482 0x1ad43668385054e 0xdda33cc34b0dfa 0x379616a82d901c6)) (q (w 0x133c50d875913f5 0x1b744f689dd0cf2 0x2aa40fe898f0df2 0x108c4ba86b90b22) (w 0x376450b8ddb143e 0x9c44e086070c06 0x6a450381dd134e 0x37466e889ec9bb3))) (q (q (w 0x1be43b186dd13f6 0x77410f82190542 0x1ae45ff83150d72 0x379e03884109bb7) (w 0x37a615482ab0fc1 0x2c326edcdd91bb5 0x2dd436681bf18d2 0x31a64388ad710fa)) (q (w 0x2dd40df838505c5 0x1aac6f5c6ef10fa 0xf5a6f6c6cd0b92 0x102c66280ff00ba) (w 0xa8420388a280bb 0x1fd40ee821f0432 0x3fc3fa8b4907f6 0x263c499805d07f6))))) (q (q (q (q (w 0x12843ae8a1b1bda 0x87c10c82a1053e 0x25646ed8a1713f6 0x269c0d48a071bb2) (w 0x376c50b8dbd03ba 0x376c6ee8a1680bb 0x4144c7493380ba 0x281c4ac85c918d2)) (q (w 0x269c6ed8a170352 0x24ce49981dd1bb2 0x379a5a4c6ad13b9 0x24044998c6987d2) (w 0x1bbc43e88011656 0xa7c138849f1692 0x1b3410f82190542 0x281c6ec89590b92))) (q (q (w 0x269c6ed8a170352 0x7e202ec05d03ba 0x269c1388379074e 0x3ec2b341f983ba) (w 0xa7e216842901e6 0x7744d38b4705c5 0x59e0b38058874f 0x1d021d3c3a71bb9)) (q (w 0x263c37281f9053e 0x181430483a703f3 0x1bbc43e8b751002 0x1b1c4ac85c91692) (w 0x1d444fd81a9140e 0x3764150805d143e 0xa7e0ee821f0432 0x200414f81bf03f1)))) (q (q (q (w 0x17245a486ef10fa 0x281c30286090d8e 0x1d444fd89590352 0x3764150805d143e) (w 0x6a610f821903ba 0x287c0d4874b142d 0x8646ec82a100ba 0xa8202ec1dd043e)) (q (w 0x87c10c81e10bce 0x237a0d4c05d03ba 0x17bc4ac41dd81c6 0x1f2202ec05d0352) (w 0x1a6416a41a98f6a 0x19cc59641f98d12 0x8662f086ef0cea 0xb8a14fc7e103e1))) (q (q (w 0xb561c2887d16ea 0x2ab21d3c7cf10b5 0x1ae45ff44298c52 0x29041418d9c885b) (w 0xc3c18c842c8acf 0xc7418a8bfe885b 0x24ce37e871a8bc3 0x2d1e3b384cf13f5)) (q (w 0x27725a4c6dd0df1 0x1ae45a489ed168e 0x2d246e8442d885a 0x1d644fd86b7168f) (w 0x25625a4c6b70bc2 0x1aec5a34cc58506 0x133c07a89ec968f 0xd2c01f890113ba)))))) (q (q (q (q (q (w 0x10b44d38b491436 0x2d1c4ba8ddf143e 0x2d1c37a85e0968f 0x2d1e5ba8a568bc3) (w 0x36f61c28a4d113a 0x108e1dc84231989 0xce41a881dd1031 0x263c6de89750d32)) (q (w 0x1b0c36d8a070dbe 0x1d8c509874d143e 0x2d2450d85e113f6 0x25d4211842d134e) (w 0x293444e88011b7a 0x1b7c503898f070a 0x10b44d386c30db6 0x1d3450f87631426))) (q (q (w 0x2d2450d85e113f6 0x108e0db8b4283bb 0x2eb435c849517fd 0x36f20eec5eb03ba) (w 0x29ec1dc442d8d9a 0x17863668a4d092b 0x18be297862f0e5d 0x3202428c79510a1)) (q (w 0xdc461e4b4986fe 0x182630186090d7e 0x2ffe3e481bd0eed 0xee2639c6e718e5) (w 0x1b8c6e34cc58506 0x1bfc26d87189b7b 0x37460df82e29b8f 0x376638083430e35)))) (q (q (q (w 0x2f02114c2291559 0x29b416e4ddb8dfa 0xee26eec6ab0d8a 0x37be1a78ddf84fe) (w 0x37c632e822d0cad 0x183438c84330cad 0x21e44318873148a 0xe241bf87cc9be7)) (q (w 0x2f9e5f38bdc9beb 0x27b26dcc1dd1b71 0x286a6fbcdb901f6 0x2dfc3484df98ec2) (w 0x22e44ac806f0622 0x77450b8ad50506 0x1a443ae8a128d23 0x3d44808175077e))) (q (q (w 0x1ab4377887d1002 0xe146dc89ed13ba 0x285c3628df7131e 0x286c30488df03ba) (w 0x335a304cdf9134e 0x216c3e48635069e 0x37540de877d0eee 0x1bf435589c10bf2)) (q (w 0x1b1417382af055a 0xb8c12a81dd142e 0x3bc3fa801b070a 0xc443df425581f2) (w 0x361c3fa825512b2 0x21f45ba80f901de 0xe14398846f08b6 0x1bf44d38df7131e))))) (q (q (q (w 0x1aac377887114b2 0x77450b86c50c12 0x1fd212acdb913da 0x27b407780f916ee) (w 0x240212ac2551b72 0x1b1407a82e7072a 0x36e44f681dd142e 0x2dd46fb898f054e)) (q (w 0x25d435786ef10fa 0x285c36289fb04aa 0x3d41d5425583ba 0x88c10f80fb0757) (w 0x36e44f687551b7a 0x87e4fd8255143e 0x18142e28d9f1425 0x77450b805d0c06))) (q (w 0x17610f85c313f6 0x18146dc8d4313d9 0x170c02e8a070c0e 0x19f42d5405d843e) (w 0x88e3128bc1043f 0x1f2212ac4f71559 0x373c02e44f79a9e 0x2ec1dd142e))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1823994134176776196),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,127557309087877),(31,4685909879624235917343),(35,9076843046387410083975),(37,113260906135695),(46,235),(49,1491011),(60,3166850113202627131669033295454382120826470417),(77,130857387352233),(84,673463562728653939856134774792),(91,86441664369572614550757395),(93,15827675737901775355923),(99,100067639189659),(140,9408911461862038323366),(143,1724914395572043808),(144,1270082716897075218),(146,77078245219249011094184093),(151,1032478869355459468289500438581),(152,123709957054545),(153,1108007568553951367),(179,2435051291319650533380),(192,106389051217826614903808017),(196,3456776136663042996694436503304038080326025220),(197,26643054691),(198,27381252195),(199,138554573168781),(200,1121500773102297223),(208,1315075283132653572),(209,1315079681447600132),(212,1319612968828518444),(216,1062977068563013765),(218,810742502202318980),(227,262460819745340580137078677510),(228,10847144912193109417990),(237,819750800968704134),(239,1035927981531652230),(243,51177630760659505729110241412768743430),(252,1112492474403037348),(264,1806001728584532012),(268,314473344338429959794820833318),(271,108203399286036679835312166),(273,7748766872050815147554488925798438),(276,2150158270771006118243477641109550),(282,128452353101016640017170444),(291,1067474069576982676),(294,7261870196598804012843447135625254),(297,11437512780695877312527),(298,20771337609745775615891122542405337132),(299,15237542063728671211558),(300,14093884489946423287870),(301,128452426897000134244352014),(309,860283745827127432),(326,8633945523490613698722),(329,8523251547150365376678),(335,3300654586388159899674493626128887334977028100),(349,837769598330101906),(353,1387141674136010772),(358,136905774579798),(361,846777897163456660),(362,1697926882869567526),(366,14093884498194169839678),(369,170428463505446),(373,1396180759362314278),(378,12819169447),(403,3449173),(404,130870721258093759498174490),(409,67),(410,11806353092075787255839),(418,14020088509750529450013),(430,307041168527758110209454997532),(431,106115422920873),(439,9335106447525834768546),(442,1135012671898681519),(461,9408893426020367302818),(463,136905774579814),(464,9408893424920318804130),(466,9298023808193663434908),(467,1652879341253935148),(469,7932964747839406522542),(486,111225344864159681416273961),(487,1013406683718885509),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(503,1468220762757849127),(504,1468229558850871302),(513,1035945575865442438),(525,15053020595190753755202),(527,923326993851793540),(529,11437733496661043765301),(530,932334193106534532),(532,18777597050402363529304283675741339692),(533,986377388634980484),(534,38388006967746290789048373),(535,119860593524899),(549,139104932913336),(552,1468229559052197894),(554,1008926177124515936),(558,262470492037476332790507159556),(560,616568497062355382567265812648),(567,14093884498192558989367),(586,1724914395572043824),(588,8892253978219175354504),(603,119861130453138),(612,11806208975237504303121),(619,108203214782563847118413862),(624,101712879058984),(625,126035018123768025208995866),(627,9187586568371612090537),(628,1400689310483333182),(630,117661905412242),(631,9187559544022921388206),(635,32038674249289998237212676),(654,138553499295900),(656,2576175539736601708340871393149008),(662,1144031963700273247),(667,122407650373614628820762655),(685,8228216242957416915008),(688,309520675531348156986790510623),(691,11474383756343523115049),(706,13208440776058102145091),(713,129757942939812),(716,93696104730988573316472873),(728,1126036811544150194),(729,75264709141079201391853694),(730,14093884498192089227295),(733,1071984270166769830),(735,12148088979),(752,314474553079777614144354091056),(756,262463237744553761983627837444),(776,1639371844329504812),(777,1639378441399271468),(784,1135039063399170220),(791,115457101795695841048797263),(794,13503521126143398363182),(795,13503584176538181550126),(803,1144046262788341966),(804,1080995317645164718),(805,1144046262788145326),(824,170432154550327),(828,2576175535806559587752570792615984),(835,130568490055422470280331314),(847,9261364504478491115668),(852,73753182904654541010337960),(901,5132053815798301307210009802981533),(905,345768760463617649278324521429855204778139),(922,1720444884026638398),(923,1445725306757038142),(924,63639366456409609746189441264746160166),(953,1751936540138848260),(954,3481897),(955,1787965337157812228),(956,1121526065158439108),(957,15384953880132746117139),(959,76171514168236915129917576),(960,126035128903311657187844116),(961,846779546632364201),(962,38388006895667805359087654),(963,3547445),(964,1139531116677685405),(967,3318029),(969,3481873),(970,1751958533056086060),(971,1769972931565568044),(973,3252501),(974,38387896309799845997486127),(975,139653412757623),(976,3318043),(977,8634116660276118233255),(978,3514653),(979,3547421),(980,3383583),(981,3514655),(982,38388006895662306257264666),(986,3252517),(987,589330189420618157237992784041),(988,3252519),(990,2531625),(992,1148555905367113890),(993,3547433),(994,124826092160020613624643610),(995,14352044320389790793794),(996,1783483730447679532),(997,14499618272979467206722),(998,1819512527466643500),(999,1842030525603495980),(1000,14942340130748496445506),(1001,14093884498193632993367),(1004,11363748355934951743508),(1005,92367097700392),(1008,2150190453584585897409895756611588),(1009,14093884489946423025695),(1011,3137847),(1014,2576175538829575279709225532833823),(1015,126035018231867610875183154),(1016,3318087),(1024,3547457),(1025,2990417),(1027,3318109),(1029,3318111),(1030,756685010740740136),(1031,14610298737421724516418),(1032,80273342496852),(1033,864771401797632064),(1034,1134987379439861884),(1036,1121499673456427156),(1037,14093884496543291547703),(1038,3514709),(1039,3383639),(1040,3449175),(1041,3514711),(1042,9187519004480523124904),(1043,2150173130585465956269840052797468),(1044,1143994578694602878),(1046,1080944183911415920),(1048,963850593599782998),(1049,819735405523927094),(1052,3514721),(1053,1035908187637710950),(1054,1589840493758890039),(1055,1008886589873487968),(1056,810728206269186100),(1057,172884213875445638383925584918761343156265),(1059,3449191),(1060,3481959),(1064,1643872141999194156),(1065,4746658308259022034602358480183432),(1068,657604719426961424),(1070,2393604140929220610521119093817382),(1071,115759001155155279460712518),(1072,1661894790872989800),(1073,3481969),(1074,105565398270016),(1076,124826092412252981700476978),(1077,299617157098853693286259228704),(1078,314473344264642967556124311583),(1079,132506655137927),(1082,3121529),(1083,1099010815800656077),(1087,1134992872366907445),(1088,419247152002633912475140212974033521770502),(1090,15790975927630359339028),(1091,1117012568181407864),(1094,936835043887792261),(1096,314470926191642825358326612016),(1097,127557308579973),(1104,11437373174605322534943),(1105,132506251755653),(1110,1121523315238158504),(1111,1044935729736646788),(1122,13872496543863466238055),(1128,127557309087913),(1129,37782068102212808392048669),(1140,1441187618040832017),(1146,1044962121103302792),(1147,711649014467035166),(1157,14020097521897922011165),(1159,4464580473187998277652),(1161,37480722203628425615786028),(1162,136351723847800),(1163,37783433390982034291671069),(1165,11437512786193771020319),(1167,8560329705973257527462),(1168,4685968444011913281567),(1170,945899833727092297571810943031),(1172,299617156655956188533887336477),(1174,314473344264642967556929617951),(1177,14020097521899197530172),(1178,299616552193046385068060434461),(1180,37783212016539602115731488),(1182,5172638446277990141194655717916862),(1184,5172618628657858552291319482466436),(1190,1950123513998663730),(1204,1724943532630138930),(1216,11806353092076257116189),(1217,38388006990255492161749023),(1228,1085495068646211720),(1229,38388006990255492161773599),(1241,38388007003766291043885087),(1243,11437553330685045284895),(1245,314474553264218049226603929629),(1247,299617157098853693286393544736),(1249,1116968032187777040),(1251,123314344747336099095494722),(1253,1116972980930379896),(1255,1085491218543353992),(1256,70126220762173494038659208),(1257,8855473082259450224692),(1302,11806208974138932191261),(1303,8855473083358559150134),(1304,123153423196244),(1305,15034138745),(1306,123159664599125),(1307,14093884498192558907423),(1308,779213455781740692),(1309,108313439240333),(1310,1148536116574019782),(1311,886458764233252442975060287526),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,14056855885013754445856),(1316,3456788386828252150479121184780894575161032708),(1317,1071984270166614182),(1318,115457101809206640602046526),(1319,544759511306613043529272934545),(1320,1396183512369315895),(1321,115463853326544816277274679),(1322,1544804497485185079),(1323,1396180759832092725),(1324,3383679),(1325,3137917),(1326,314474553264204533479919493149),(1327,38388006850642804872568861),(1328,8859058206),(1329,623996137740767002339090776239),(1330,101712879157288),(1331,130300450308180),(1332,139104931807296),(1333,136897519943744),(1334,1724945185656176744),(1335,810716110701461556),(1336,8855148793948214386743),(1337,2576175533993503016825790451154975),(1338,140204443664448),(1339,69277555032128),(1340,12950091770787864870978),(1341,3137857),(1342,111225640025578959729721392),(1343,1148557008233758816),(1344,1008875594086023264),(1345,2548021),(1346,36572293687334791633207316),(1347,3416405),(1348,128105990062120),(1349,9335151512112833773764),(1350,9076843046387410722982),(1351,1391648023146627120),(1352,14130642861308592652320),(1353,1085495068646228104),(1354,102763159193687218027266068),(1355,2629943),(1356,14056991010045139886135),(1357,833251701023899676),(1358,9113790554088039424148),(1359,869299742986715220),(1360,11363739315200122454036),(1361,9224371956933029240979),(1362,3023207),(1363,136905640345652),(1364,1121530463204597929),(1365,139104663568468),(1366,262470492037476332793191841836),(1367,9002857885867424587923),(1368,1121531563521540265),(1369,968383332164452484),(1370,1144014365272825887),(1371,70125040170545079710187655),(1372,139654620700759),(1373,81919253839900),(1374,127557107761288),(1375,3416373),(1376,108203546823956623799140390),(1377,101716167950390),(1378,11437553347727475490847),(1379,9334881264245931221140),(1380,38388006850631808615448607),(1381,11806488200064943783967),(1382,1044936279962443912),(1383,3449209),(1384,3088705),(1385,8634058124478226407589),(1386,2454463750954141672437497559515153),(1387,3383655),(1388,1144051206965936168),(1389,14093884494344469831742),(1390,9335052421375286984858),(1391,1008908029410410536),(1392,4464391319254735290388),(1393,114362497933417),(1394,14429487134),(1395,8859074590),(1396,139646836129846),(1397,8892199939422498898056),(1398,2039991),(1399,3121461),(1400,314474553374993101358482817084),(1401,11400650854583918886972),(1402,7261870196599025378302320429162534),(1403,1139547609284395072),(1404,9187442366310708060189),(1405,1099005867594719269),(1406,594528482898747425),(1407,2576175539735826751410799137669158),(1408,2576175539736011218851536233185318),(1409,9003056067342652514500),(1410,1099005867595538637),(1411,136901613486132),(1412,136901613240372),(1413,74357940935341590908985522),(1414,11437553318590417354790),(1415,136905708339384),(1416,136897654063168),(1417,38385793119740276106379296),(1418,3121473),(1419,314474553190408538990710325280),(1420,309521886338902304169849667620),(1421,101165606961285),(1422,1860051520981450790),(1423,37783433305389451108974621),(1424,77078097897519443577815218),(1425,11363716812595618291732),(1426,13540387581146570522690),(1427,2271904730338006202848682145497134),(1428,1099008067021586469),(1429,11806488217657465503775),(1430,38387896201690914952200230),(1431,1144046262788169905),(1432,623995533130319276180722254020),(1433,623994324093810174514053849224),(1434,139652406214782),(1435,11363716799950899028004),(1436,15385147574505182167100),(1437,98966516703367),(1438,9335151507164628623556),(1439,76473634987712128386293907),(1440,11437512784544503603238),(1441,11437553318590417379366),(1442,9335106447525364908189),(1443,1950123513998663733),(1444,14093884494345342033979),(1445,14020097521899197530204),(1446,1099005867595431973),(1447,13872496543863466237993),(1448,76473634987712128990462130),(1449,14020097521899197399100),(1450,38388006895662307465281567),(1451,16712007863),(1452,1396180759362191379),(1453,287221736446443471758726299680),(1454,287221736446443471758726266900),(1455,1396163717401862197),(1456,11437373174605322436639),(1457,309521886338974364513270726688),(1458,309521886228293900070409281568),(1459,114852565098911132782436397),(1460,828762948898160788),(1461,127556503052325),(1462,74357940935341591244529842),(1463,1144046262788087982),(1464,277331515939624790701357154348),(1465,9002857885317668872356),(1466,3547447),(1467,12953493637),(1468,7748358370276404975144018973212782),(1469,8633945525140149616802),(1470,8633927506343123763357),(1471,101167217647749),(1472,140204443664496),(1473,136897654390896),(1474,139650191532151),(1475,76473634987712128721838227),(1476,1139538264241578148),(1477,1720444882952634419),(1478,314474553190408551085203972127),(1479,314474552304843223513463832608),(1480,15385147574505182167132),(1481,292173496603584993958035767328),(1482,14020088509750529458227),(1483,126035128903307808897146909),(1484,8117553784115361456276),(1485,93696104744499372399837215),(1486,117659958976631),(1487,38388006895662307666608159),(1488,114852565098911132782338093),(1489,9298023808193998979227),(1490,12349415572),(1491,16711491732),(1492,11806208974137992675345),(1493,7084252354570109820981),(1494,136905708339381),(1495,106114214690949),(1496,828761849185075333),(1497,35062058781549237465686036),(1498,2398355982998929981472),(1499,1013430876867526815),(1500,1067480668794552456),(1501,136905372655799),(1502,7748766872050519959116362566647870),(1503,73753182742504063771115668),(1504,14093884496544566927454),(1505,2576175540341064627155384631164976),(1506,3137895),(1507,136904701427878),(1508,9408915964908889538722),(1509,9076811512392852299974),(1510,1108009218089869510),(1511,7707793551371222399728139849343005),(1512,136903157923976),(1513,136905574113464),(1514,8117414164280978415764),(1515,314470321470415540720478142508),(1516,2393604140929220610521119093997616),(1517,1071984270166646959),(1518,14093884496544566927422),(1519,1098979476296319109),(1520,14093884498192089145375),(1521,12618104422856248574003),(1522,136353804632183),(1523,63477898215840277688793395428265082942),(1524,114852565098911130903347229),(1525,12349317253),(1526,9372081014208897974367),(1527,1148544913002610895),(1528,16711999672),(1529,8523251547150365376687),(1530,114362497957957),(1531,16912425077),(1532,1080990362929848404),(1533,1022420481855627428),(1534,1022418282630906004),(1535,17613609726801645310645872814238875652),(1536,14093884496542821785631),(1537,9076874545743393079471),(1538,2576145825245948775514051426254880),(1539,1044962121102721159),(1540,117659959279749),(1541,2576145825245690521095919175467039),(1542,111225861386506744800010288),(1543,9408965512753543241791),(1544,1080943079768596521),(1545,14130498728526183006240),(1546,96718751334932020552007711),(1547,8892344050210917417096),(1548,1085494518890414216),(1549,792725353370058887),(1550,1032478869355459468289835941907),(1551,1108016365787996358),(1552,14093884498194169970750),(1553,810733703222796349),(1554,9297978754048064987190),(1555,1130537662727880868),(1556,14093884498192089202719),(1557,14093884496545103724606),(1558,287228385649131817761157406740),(1559,100617394618420),(1560,11806208971390018904093),(1561,9187577530382676279429),(1562,123314603042287727034376258),(1563,11806425149670160670752),(1564,1657386792460812336),(1565,15570878597),(1566,76473782561670216627486877),(1567,1396180759832092691),(1568,77078171589914098054824056),(1569,887303695062114436),(1570,13577312602188096593959),(1571,35665710034617308832743472),(1572,140202162667727),(1573,981897982156210240),(1574,11437512780695877263367),(1575,936845490053587077),(1576,810740302977540228),(1577,932341889620869256),(1578,70730204146703035628920965),(1579,115457101795695840444506143),(1580,1711506404651393084),(1581,14020088509750529458235),(1582,9408965508355497582782),(1583,14093884496544902029359),(1584,100617462030484),(1585,1071984270166909094),(1586,1148554810352263394),(1587,9408979023553500004542),(1588,127557308653639),(1589,93696104699460627078701094),(1590,14020088509750529499195),(1591,11437841578103627202598),(1592,1720444884563615838),(1593,15973802199),(1594,1148550411634622679),(1595,108312969494662),(1596,11806479192865621934111),(1597,89464347758918367367462917),(1598,4685765761687045447728),(1599,314474553374984087561486917663),(1600,14093884494345342009403),(1601,127008694296791),(1602,70730204196258027511496836),(1603,15053047628335000698926),(1604,981902380337037398),(1605,9408947493957323702462),(1606,1117025212765765648),(1607,933445177517486532621052477519),(1608,136350716928040),(1609,38387453479834795660148768),(1610,9335169515514481582200),(1611,15938558905564990767164),(1612,1860056471401144375),(1613,15237582629114894598206),(1614,1085494518219407496),(1615,1117025213370474616),(1616,314474553190408538990576066592),(1617,1396185707164516383),(1618,2941239),(1619,122408425186410819356295234),(1620,14093884496544365264951),(1621,140203907670231),(1622,1720506457818644542),(1623,1098981675520925859),(1624,9297978721614351212598),(1625,9002880403865561489436),(1626,108202698242201285109932073),(1627,1080983771162443888),(1628,1445720355733168178),(1629,101166412439685),(1630,127557107327109),(1631,9002857887516692086932),(1632,1044949476047986823),(1633,1044948926292172936),(1634,11806425149670295044137),(1635,609136625549358428175966994566),(1636,72544109475047531231707272),(1637,72544109475056877080543368),(1638,14093884494345342246999),(1639,2576128491667288936085707345477676),(1640,31132238211059700178690080),(1641,2398324453952576552991),(1642,14093884498194169970782),(1644,1144046262788169902),(1645,11437445232199360462895),(1646,11437512807084491948039),(1647,140202431144134),(1648,9408961004756541432034),(1649,114852565098911132446892085),(1650,119859250970779),(1651,12349243537),(1652,1035950524204638342),(1653,101167217574021),(1654,12349513861),(1655,828754701083639848),(1656,619044377583625478490983645330),(1657,2576128490155799620174094440783916),(1658,101165607035013),(1659,9076870068535266394319),(1660,111225344855152483302244369),(1661,950348591616041092),(1662,16712122552),(1663,14093884491596093440062),(1664,6789217063027317194792),(1665,119860593524820),(1666,12349243527),(1667,135805256892580),(1668,14093884494344268267579),(1669,9003096603038974386349),(1670,1099008067021627556),(1671,136905037242564),(1672,15089819494550180372486),(1673,136905171460193),(1674,136905573720233),(1675,846776247694688404),(1676,1148545463832297679),(1677,136897520074836),(1678,99515802632276),(1679,86321663098964),(1680,2474746160557239841457292339200020),(1681,314473646016437487651898409001),(1682,115457101809195093984813111),(1683,11363757332347545362452),(1684,35665710034617308832743456),(1685,1080990362929848399),(1686,990895282651799685),(1687,123709958094993),(1688,1144046262788145329),(1689,1116979029250982008),(1690,103366241099924),(1691,9335151512112833773732),(1692,123709958094929),(1693,544759511306613043529272934533),(1694,9076843046387410583687),(1695,123709958095055),(1696,123709823836367),(1698,8560329705974398263431),(1699,1044962121572974728),(1700,114362497958021),(1701,2535600817613557656686692804059165),(1702,93091568137790504300855325),(1704,136905708437673),(1705,132506252460252),(1706,9408911461862038323398),(1707,16711999669),(1708,13245334237813953413158),(1709,8560158541697680457863),(1710,93091568047714663261249556),(1711,1044962120297414791),(1712,136347495702615),(1713,1099005867930976420),(1714,11363716799950899027988),(1715,123709958095053),(1716,1013430876397756575),(1717,1855549574849921128),(1718,16175079557),(1719,13503521126143398363185),(1720,1139534415481462938),(1721,15033884793),(1722,11806488200064943972400),(1723,9408852908469007302810),(1724,9408924972660920205478),(1725,100617462104197),(1726,13960265861),(1727,1013431975909367965),(1728,114362498449541),(1729,11437553347728146620469),(1730,1135039063399170237),(1732,711647912471830561),(1733,130307229204685),(1734,1053966022494265479),(1735,114852565098911131373051949),(1736,35665710025607360463233053),(1737,126035128903311656718057517),(1738,131957436235919),(1739,1139547609284608086),(1740,11806208975238779363357),(1741,11474446838078146199614),(1742,1855518784765788208),(1744,8892344050210917433480),(1745,11363577191111095369757),(1746,1697921934396112934),(1747,16711999681),(1748,314473344264642967556124303389),(1749,1400686012485501032),(1750,9076883582632683389094),(1751,1121530462063755433),(1752,1121531559494983849),(1753,32040297801484556246286402),(1754,136903627546793),(1755,124825944802264998271008806),(1757,16711868600),(1759,36574359997418663529865266),(1760,36574359997418663529865269),(1761,1697921934865915954),(1762,12349235336),(1763,14020088509751603486811),(1764,93696104915640006664953897),(1765,1896081971496255592),(1766,8265123243004034752597),(1768,1396172513494884393),(1769,20771479616327491572077834781940203566),(1771,89464348038150891925479432),(1772,14020088509751603191861),(1773,14093884498193834369118),(1774,4686036011203080994878),(1775,11806425149670295044141),(1776,15089914069593136472110),(1777,990895282651873413),(1778,5111771392894694571468327621066916),(1779,127557309087889),(1780,2150190453584401461496005454520324),(1781,2576165636820860997555478229082153),(1782,38388007003775087808012329),(1783,11806479219254303899693),(1784,13577312605488242360365),(1785,933444573054567718107344601165),(1786,14905541226988472623148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613037,get4 s2613037 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613037 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee45a081e30589 0x7764008b750f0e 0x78e47484791559 0x164223cc1850991) (w 0x3543bb45f98d7a 0xec02081f48c07 0x114c32e460587e2 0x4fc1dc460788b6)) (q (w 0x143620c850c827f 0x182628885171895 0x8461ad82110fe5 0xd6e2ed849b0815) (w 0x1a4607182fd158d 0x30e23bec5d51af1 0x7642de47bf8506 0x1fd600e8c7a8fe7))) (q (q (w 0x7600e802303ed 0x17fe30085ff10d1 0x216e0ce83470585 0x106a382c70518ad) (w 0x1cd439984590e06 0x237e1c68d089173 0x2406153819d1491 0x174431c85871aa9)) (q (w 0x25d621c861292b3 0x263e30a85e70b25 0xa7e1a3833b053d 0x269e1be83870f91) (w 0x1c62286c4150a19 0xc3416949c18d02 0x1d1c3a289fc93bb 0x1d743af89a093db)))) (q (q (q (w 0x281e0168c5093f7 0xd1c1dc4a138b2e 0x65c0ca82f6942f 0x1d243a389a09437) (w 0x6741a982c2943f 0x2b1e15488689493 0x36b261cc23b0795 0x314637085870c72)) (q (w 0x205262bc1bf0b5d 0x1d744c84c7b81ee 0x17442c74cd79312 0x350e30e81b49a13) (w 0xeea6a7c2830cbd 0x34220a3c1470282 0x1741cd4d098b0e 0x89602e82248737))) (q (q (w 0x2d123bfc05d0efd 0x1745be4b4580ba 0x2cc602e8b3096fb 0xe825bdc05d16f5) (w 0x1741b743a180ba 0x3602e800c86df 0x5a009c05d0025 0x17462a401780ba)) (q (w 0x321602e8c8498ab 0x3632146c05d0519 0x1743854d7980ba 0x214e02e88528e17) (w 0x1eda569c05d15a5 0x1743d147b780ba 0x1e8e11881a280bb 0x1f326c3c00d1081))))) (q (q (q (q (w 0x5c4194d8d8702 0x5c40a4d9f801a 0x5c009883a9b5b 0x1cc2064db9801a) (w 0x1d543a989fc80e7 0x5c0098d869b7b 0x3400b880c9b0f 0x37561d482249b9f)) (q (w 0xda54ec6891539 0xd2c3914df78106 0x37ee34082c49bf3 0x36b26b1c5d71ac5) (w 0xee26d6c00d0026 0x37f616281e7044e 0x37fe19d83470f99 0x1c72700c3511191))) (q (q (w 0x1d44e74dfb9bf6 0x65c0c982d8939f 0x2dce0d58b729c07 0x367e419808b1b3d) (w 0x2aa702c0c102b1 0x5740b58b45051e 0x20fa0b5c08302ae 0x682147c0db01c2)) (q (w 0x1b045b941a18f66 0x5c0098018968b 0x1bfc2714b73801a 0x31ee63d899489c7) (w 0x381e0f3833b0f99 0x8926e7c0131b9d 0x18a432e4e098732 0x17bc146820c9c17)))) (q (q (q (w 0x3822706c1ab06be 0x34146804e09873a 0x383e31687309a03 0x35be3988d6f0771) (w 0x1962708cc5f0771 0x2f5c39a4e138c5a 0x385e0718ba49c2b 0x3f608080fd1395)) (q (w 0x30ba080cb6f0b71 0x63c01b4c2f9976 0x1d6440a4cbb8b26 0x103270cc0f701da) (w 0x245270dc48f07c6 0x36540b84e1d81ca 0x388604481549c3f 0x38762688e1d18c1))) (q (q (w 0x36c670e86df1b61 0x259452f8c2f1195 0x1d34477876712fa 0x25e44b78a6f01e6) (w 0x30be26884cf1b62 0x25e26d8c1a71711 0x1344617830705f6 0x30be07889ca860f)) (q (w 0x18f42dc4e1d81d6 0x388e28888868c7b 0x49611287c10249 0x221a712cced1c39) (w 0x3946174e278aaa 0x2e241124c2f81ba 0x273c2fa8ab69c53 0x2e541764ab780ea)))))) (q (q (q (q (q (w 0x1fdc3fc8a41148a 0xd441c18175077a 0x8344d581b704e2 0x6ac2f78e0d0412) (w 0x130c5f2893b0a12 0x241470b88e300ea 0xa8a1dec9931c4a 0x2adc5fd88531712)) (q (w 0x39412e89cb06de 0x17bc5d28209041a 0x289c3b081ab0b7e 0x133c4ff8075077a) (w 0xef6268893b060e 0xdbc3c18bfb1c51 0x1e0e104820d04ba 0x214e0d580750bde))) (q (q (w 0x24ec1de86b1144e 0x3ac41943bd89a2 0x16442218620956f 0x2df41694b958b2a) (w 0x1a543bf4e2581c6 0x38ae40088669c53 0x38b639886230b71 0x1e0a717c7290b21)) (q (w 0x1d43c1c1ab159a 0x1d47144e318bee 0xef471886bb1aa2 0x139e36d84e6877b) (w 0x892714cd790b01 0xb5c16982b3034a 0x141c6674e3396fa 0x16441f08d849c6b)))) (q (q (q (w 0x1a540fc85951c6f 0x17dc35d8ab10ec6 0x18346e94ab18356 0x2ac63ac8ab09ba7) (w 0x38e62888517002d 0x38ee5f58dc51081 0x9c429f84751121 0x13c10588ef0822)) (q (w 0x1d471d804d01e2 0x232c6118be89c7b 0x293444a8a451c7a 0xe145f8897113a6) (w 0x1d9c4be89650dfa 0x17dc3a686b112ee 0x133c4b78a6f0ec6 0xef44bc89630dae))) (q (q (w 0xda183c30709a2 0x19143a040898112 0x13442708306877b 0x145c711430783c2) (w 0x185c1f085928c8b 0x15242a988869c47 0x38fe3a68a249c7b 0x14546c34e4193fa)) (q (w 0xe247084e438a1e 0x384e13c8e129c23 0x103c209845f0805 0x6b41f2859288bf) (w 0xc745f84e458bde 0x34440c686869c8f 0xf944e8845e8d0f 0xc1448a80f7035a))))) (q (q (q (q (w 0x272a4e8c0750bde 0x3840a781271c52 0xf9468340bf817e 0x3c455b414f835a) (w 0x3c40758828956f 0x38a612e81de9a23 0x1032724c20d0412 0x13e45564e4b88d6)) (q (w 0x21443084e4d8a0e 0x2d4c52d8d248c23 0x296e55f8da290a3 0x262a727c2a71141) (w 0x1172728c6d30dae 0x17a222ec3ed07d6 0x296c3f24e53838a 0x82c520842294b7))) (q (q (w 0x395e23f865c9cab 0xa4c15b8bc91495 0xa1c62788bc9793 0x144c62a4e5984e2) (w 0x396445e849302d6 0x5ae49d8271050e 0x61462ac287077d 0x396e04f80b09cb3)) (q (w 0x123c19c8b990019 0x5ac2c08c7d0906 0x34c4718e1d0a32 0x17a20b5c0750196) (w 0x33e22f4c37b0702 0xdec6c64b99850e 0x39761c58cfe9b1b 0x53a602c2871809)))) (q (q (q (w 0x8bc108414f8bde 0x2f5c5de42118642 0x3ac0788812977b 0x39863ac89f69cbf) (w 0x33c6063812319e1 0x397a480c19f1201 0x12744544e6399da 0x292652488809ccb)) (q (w 0x16ea097c6b5025d 0x1c9c0ae4e678c76 0x39a62ca858f005a 0x39a2735c62d1559) (w 0x39a635e83e501c2 0x1af42c78d430b29 0x39b603089ca9a87 0x39be1f281b30b29))) (q (q (w 0xa4a69bc6bd1a6d 0xa341054293856e 0x1d456642b7959a 0x25dc2e58944959b) (w 0x39ce18b8acc9ce3 0x39d64aa85cb1411 0x358e1f281ad1ac5 0xc5c03a805d056d)) (q (w 0x2b5c52c82229cef 0x6dc0cd8a849cf3 0x1ec03c4e7b81a6 0x120c4434079829a) (w 0x39f6029840c80f7 0x2cf2733c3f51ccd 0x1ac7364b3d87c2 0x33de31d8cf69cdb))))))) (q (q (q (q (q (q (w 0x16422d6c3ed0b59 0x1caa73fc6a9046e 0x2f5a740c7090a26 0x1cce399872f06fe) (w 0x16ea1d1c3a31ba9 0x17446864dd5836e 0x2b413082a09a1b 0x2fac5744e838166)) (q (w 0x37243f38cfe95d3 0x3a1e48082c49d0b 0xefa744c4351225 0x1fdc0f78099014a) (w 0x1fa4520877504b6 0x1e4431681b91686 0xa0c00287771bfe 0xa9c6d14099870a))) (q (q (w 0x1e4613c8dfe814b 0x1aa25edc64317b5 0x10a21b9c72906e6 0x21c22644298c4e) (w 0x186c1f0851b0926 0x3a360ce82c49d17 0x264a14fc2c1053d 0xf32747c97918fa)) (q (w 0x39e443385231a72 0xa7c3f087bb0f86 0x171c14183470676 0x13ac09a4d398c4a) (w 0x32606484ec9d23 0x296455f8b8b058d 0x13b61dc87f70ff2 0xa9c1c28a8f058d)))) (q (q (q (w 0x310e0178c42951f 0x2ada6bdc2b11af5 0x179c7114ab781e6 0x399e2ed8e669c47) (w 0x2d62666c6cf1999 0x1b1466a4b598dae 0x2d2e3558b4a9d27 0x1efa61fc6d7187d)) (q (w 0xc4470b47bf8b96 0x360e3688d829c2f 0x3592737c6c11cdd 0x176c67b4e958d5e) (w 0x363e3598d8e99ef 0x30325a7c6ab169d 0x17246eb4e978b8a 0x29363668a4c9baf))) (q (q (w 0x59a6e4c6d51b91 0x1b5462b41678666 0x2e863598ba098af 0x18ba74cc2af0175) (w 0xc2c706462f8d9a 0x4965be81249c1b 0x37e2671c6b319c5 0xc444294df98d66)) (q (w 0x380e7018e3290a7 0x364a719c5e31ced 0x1acc5cb4d938d66 0x1e76368879c972f) (w 0x11726e9c5fb1ba5 0x1b3473c445d87a2 0x10a62fe84289cef 0x93263fc6af18fd))))) (q (q (q (q (w 0x1b34111424d8386 0xf461e888b88447 0x1cca45cc6d11d09 0x1b5417447338d9a) (w 0xa7e00e829e9cf3 0x3a620c4c6d70311 0xc4c5584e85895e 0x2e5e1ab8b969563)) (q (w 0xf42126c6d50499 0x1b3469c43d198e2 0x112e18a844a98e3 0x177c36d83f508c1) (w 0x1345e344618b0e 0x144c551842b07fa 0x3a2c23084550e12 0x33fa230c7591256))) (q (q (w 0x262239cc6250e72 0x1d0c5014d399552 0x1be274cc4cf0eb2 0x397274dc6df0612) (w 0xfa42634e9d8a7e 0x1cd43118e9f8b6e 0x22743f588230d9e 0x49c6784ea196ea)) (q (w 0x2e2451d815a99e3 0x1304230819b09e6 0x2afc54385230592 0x1ad425387e51d42) (w 0x1b6c5768989054e 0xf7c2c385eb1cd2 0xb243928b289713 0x1f945c48abf19e2)))) (q (q (q (w 0x23f47348d431b06 0x1b6c15383850986 0xd2446c83390b0e 0x1d5c4fe8283151e) (w 0x2bb44c486b512a6 0x1c964b785eb0d6e 0xfa444e8cad0b6d 0x2d7c52a84c716ea)) (q (w 0x1b6c2c387250a7e 0x17ac4b786cf094e 0x1c965768989070a 0x189445c84c518ad) (w 0x21243ab89fd0b8e 0x1c944fb8dc90fd2 0x25bc5768989070a 0x3a72392c4cf12a6))) (q (q (w 0x37225c4cb5f0fce 0xd245474a839506 0x3a643ac8724995b 0xba2392c4cf14d2) (w 0xeda678c1bf0fca 0x329462b4d438fee 0xe1439c84c505c6 0x1b3c5768989037e)) (q (w 0x1d5c4fe86250b8e 0x1d0c501844b13ee 0x1c544a98a6b099e 0x14fc64c444b899e) (w 0x1c943ac844a994b 0x2e9c078828e8e4b 0x2e261c28b889d33 0x3952211c4230415)))))) (q (q (q (q (q (w 0x368c54787d704e2 0x23f474c88d90692 0x34e453482a71712 0x27dc4fe85f700ea) (w 0x1d5c35b84e71502 0x1c9453786b5063a 0x29be3ac8715099e 0x1c9453783131c61)) (q (w 0x29be2a58e268e4b 0x2a2a047c08f02b5 0x1842084a818bce 0x123c241800c9517) (w 0x22c69f800c9a73 0x56470e816f024e 0x38c28c837102ba 0x34fe2e381f082df))) (q (q (w 0x27fa1d3c3a70c6d 0x18de39284cf0eba 0x1304038849d17e9 0x2fd60bf8145117a) (w 0x10d430988030901 0x218c263865907d6 0x225c44c81791042 0x171c72e8c931122)) (q (w 0x12061c582830c4a 0x161c2ea8e691229 0x238c2408a0b1007 0x13b419c83470692) (w 0x1c5407989050716 0x28a455c84cf094e 0x257431b8a210506 0x120639289790d6a)))) (q (q (q (w 0x14fc448c0f31209 0x12063928a290902 0x1346998e051395 0xfa431185d50b76) (w 0x22e426387351416 0x25e455c8a2912ba 0x38744824e2797d6 0x2fac713853f1c63)) (q (w 0x238c411889d0a32 0xce41a487eb16ea 0xc7c1c28a8f1b06 0x25e435a84811326) (w 0xec426789ff094e 0x18dc51082831452 0x206a240c72512ba 0x2fd433986710fce))) (q (q (w 0x131c1dc83bf07d2 0x326452a87f7102e 0x5bc4c988e3070a 0x133c4ff84a701e6) (w 0x205e3928ab91452 0x1ba42c385d51d3d 0x18943fb8a0b103e 0x5d464983bf0c46)) (q (w 0xe2c55c869111c6 0x8743854bf59452 0x30474880850b12 0x5640ae840d0822) (w 0x38c038849d1a5e 0x5e447188bd0a32 0xefc1f4833902ea 0x29543fb84c70772))))) (q (q (q (q (w 0xe2c5fa89931932 0x24ec2538817120a 0x28a455c84cf13fe 0x2efa2c4c6bd0e4a) (w 0x30bc70e83e50366 0x14fc48286bd0e4e 0x333a385c3390e4a 0x353c0dc81eb0152)) (q (w 0x1e4c431860b05c6 0x1fdc3fe872b1482 0x5fc44383bf0e12 0x22f423a848f0906) (w 0xcf43858d2f0b02 0x272450a8339069a 0x1af44ae8a210506 0xe140b788e30a46))) (q (q (w 0x14fc48280f31326 0x2a639284cf13fe 0x161c2ea8e6f1c39 0xb8c0df8a0b03d7) (w 0x2a41dc87f71482 0x24140798993070a 0xa0c24085890a7e 0x28a44ae86371442)) (q (w 0x1d844d540a98e4a 0x133c4ff80a90903 0x1d1c4ff40a98e4a 0x1c9426780a90b13) (w 0x22c03d84128153 0x56470e802f024e 0x10aa03dc07502ba 0x16ec44381d31546)))) (q (q (q (w 0x1bec31184830afa 0xfa460087350822 0x29545ba84c7113a 0x3874482853f1142) (w 0x24ec6b18587167a 0x17bc35e8ab900ea 0x130c4e88993070a 0x2ab231bc5191452)) (q (w 0x167c219812f0e06 0x25d428686590cb6 0x9442a82710982 0x1f3c0cd8207100e) (w 0xb240db8e07000a 0x218c5a18c3f19b6 0x22645ba8787150e 0x784253889d112a))) (q (q (w 0x18941c282a70d6a 0x186c30e808e804b 0x148c61e8d2f017e 0x945ee8cff0df6) (w 0x1ec69980e10072 0x18dc5058b89120a 0xd1c1a488e30a32 0x129c38a83390676)) (q (w 0x2ae403a89c9142a 0x28a41c282a70bde 0x27444c9875d1442 0x25e435e84c30152) (w 0x9639284cf13fe 0x1f5c01cca411b05 0x28a401282c700f7 0x27444c982a70d6a)))))))) (q (q (q (q (q (q (q (w 0x1c944bc84c30152 0x1c9426789ff0902 0x2a4392893b10a6 0x9639284cf0b12) (w 0x23e1fe81d7178d 0x2a61f285eb081d 0x6f445a805503dd 0x14fc29d809908c2)) (q (w 0x161c7348ea10a46 0x1dd419c89f90666 0x26241c2896f0fd2 0x27f44a982831406) (w 0xa7a04cc6db0bbe 0x1dd404c89f70b8e 0x360c63e87e90582 0x254c4fc83330506))) (q (q (w 0x2364501896f1312 0x3543ab8a6b13fa 0x112c4b780d3019e 0x129c38a8aed099e) (w 0x4fc1df4099804a 0x4fe26789fe817f 0xea41de40998132 0x35ec48a41d78aca)) (q (w 0x174c3208ce083df 0x133c53f429f8b0e 0x1f9c17140998132 0x258c06988cc8583) (w 0x112e06988da877b 0x262230c3e91cf9 0x2fac70e44818eb2 0x264a2b2c31f0a1b)))) (q (q (q (w 0x2e2c73788a1122a 0x290452c85870baa 0x18de31287f71416 0x15963b080f30ac9) (w 0x161c2ea83731005 0x31c424a43738d7a 0x12561c582831d3a 0xce452a87e71c4d)) (q (w 0x264c18f8e8f16be 0xe2c24a8a0b06e6 0x14642b289050a7e 0x34c06780d511c6) (w 0x285401284a712f2 0xa0c3a38a291392 0x28844ae87611356 0xdce24080990eba))) (q (q (w 0x6fc24ac21f17b9 0x7ac50586250b8e 0x2fc3fb8ad714b2 0xa0c0798993070a) (w 0x5bc471895d1356 0x33942c58cbe82df 0x1c42758411081a 0x5e445e849d1a5e)) (q (w 0x1fdc26383bf07d2 0x264c0ac8c9914aa 0x1af428c869106e2 0x7ae482838b0a7e) (w 0x5d405f86371925 0x14fc1c581eb11c6 0xa0c1b9816f120a 0x28a455c8a211356))))) (q (q (q (q (w 0x25743a3875d0ec2 0x32c25380990902 0x13a466d4099804a 0x2e9a05fc3850c62) (w 0x5be04c80250196 0x5aa0f5c84f0b9d 0x2e2467f89050a46 0x22741c2875d1442)) (q (w 0x16245148d8316ea 0x9426789ff1586 0x7840b784e114ca 0x28ec0ae416b8132) (w 0x10443db849d06ca 0x1cd41f48623081e 0x36c4482853f098e 0x1af46b185871c3a))) (q (q (w 0x22740b58a0b0bc6 0xe143f58b751046 0x14642c48a291b06 0x29945f280d311c6) (w 0x130c1828ac309c2 0x78401280cb094e 0x5bc03a84cf13fe 0x32c04c8ba50132)) (q (w 0x17244ad4025804a 0xecc3ec40998b8a 0x5be2418d6882d7 0x380a1b2c4d10049) (w 0x18e408c437381c6 0x4660ca81991286 0x12064bb85c512e1 0x1f32274c48b0b01)))) (q (q (q (w 0x1d1450144eb8f1e 0x1e441df45658eba 0x97c112458b8776 0x173e247841284bf) (w 0x1f3231bc51911a9 0xb1a1a0c34106a6 0x127420943538552 0x1a6c37d8e2c8d23)) (q (w 0x3044476469b8d26 0xa9c0ce81888df7 0x5a385c2df00c6 0x1e6406b47259546) (w 0x2d02393c3330ee6 0x22923b9c3930372 0x4a3c7c283050e 0xb9a3c8c43b08c6))) (q (q (w 0x313448087b7871a 0x1f3c64347d9854e 0x33406880049007 0x139e18e84e6900f) (w 0x34321a0c8070681 0xc544b248078d7a 0x39cc48648178636 0xc5c03a8aea909f)) (q (w 0x84c10b83ae93a3 0x25fc1a488cc875f 0x29fe24284109477 0x2a8e52083391a85) (w 0xefa561c29d0415 0x39da575c38904e6 0x32bc4884b8b837e 0x2fd600f81a2977f)))))) (q (q (q (q (q (w 0x375c3e481f10f6a 0x36323dac629037e 0x30be1e083bb04fe 0xf023dfc7bf1421) (w 0x104a1a6c34d04f6 0x121c6e74c718baa 0x1a842cb4c878926 0x27460ca89d0995f)) (q (w 0x5160a28141121d 0x23ba65fc6251999 0x121c47a4ce181e2 0x1f446ff8c2e91eb) (w 0x33962438e5a985f 0x23823c1c5ef0f05 0x268a6a1c8db0b8a 0xa4a6a7c9a90b8a))) (q (q (w 0x23b2149c2b70732 0xe664a288c91862 0x30c61c486310e61 0x326b4c3491b31) (w 0x27126ccc4850922 0x1d7c4d545858b0a 0xe144a34e038eae 0x153c2664e0792c2)) (q (w 0xfe42f185bc9c4f 0x28645b28a109c5b 0x18042fd87430e96 0x39561848bf096cb) (w 0x396e4f580fb1319 0x2692734c8750ddd 0x307a73ec97319c6 0x1a3c2664c1f8c76)))) (q (q (q (w 0x3a4601483d69d1f 0x2f6614185c717b1 0x2e0c483887f007d 0xa0c4a34b83935a) (w 0x5f41dd83c10706 0xab46e9871a9d33 0x16e40db82e50cea 0x14e44b886230b0e)) (q (w 0x2f743988e0f0a82 0x25dc37e846f0da2 0xe0c3a6876312fa 0x14c629885789d3f) (w 0x6e43e78dd3186a 0x1a0433b86ff05ca 0x245c3918c6d1272 0x1fdc520838302ea))) (q (q (w 0x1ffc41c87f9148a 0x3a862828351145a 0x3a84751c6b112d5 0x290c4be874b12ee) (w 0x29645228e9f12de 0x28b43fb87f91482 0x3a8a74fc35112e6 0x3d44b64ea3862a)) (q (w 0x30d42bc85291d4b 0x25cc19987cf1ba6 0x14a41c085988a53 0x31b434086770dfe) (w 0x291441c871d0e46 0x1fdc3fc87ff1482 0x25dc14189390782 0x3a8c650897d0e96))))) (q (q (q (q (w 0x23bc1a881830a0a 0xc744a28b091d3e 0x1bcc37b831b12ca 0xb8a294c3150666) (w 0x188c2c385b9036e 0x1fdc5208a590e62 0xa0c2f083b912e2 0x25dc37e83850da2)) (q (w 0x25bc3a6876312fa 0x251458483510a52 0x1bcc465896512f6 0xc5437b831d0636) (w 0x16660dc8bfe8a53 0x1c7409e87c505c6 0x1fdc52083330de7 0xb140cf819d148a))) (q (q (w 0xa9c35982c7019a 0xa0c1dc87f9157e 0x1c042cc8b408fff 0x3343ff8bff8cee) (w 0xb1c3fb8a410666 0x1acc162819f033a 0xee43fc8abf054e 0x182c67147ff8506)) (q (w 0x239c2c886fd186b 0x236446d874d0b0e 0xb1462c819b0ffe 0xa9c37b86f50d66) (w 0x37243fc8a45157e 0xa0c1dc87f71482 0x360c51547ff90fe 0x29043ff8a010e9a)))) (q (q (q (w 0x21fc14183b90fee 0x1d3447347ff8a52 0x2382751c8d91d3f 0x1bca753c8d90ec6) (w 0x290406680d117fe 0x2d6c0ce8d690fee 0x316415386b302ea 0x5d415386b316ba)) (q (w 0x1bce6b487f9148a 0x3aa650087631445 0x2c4c3e2819d0b31 0x51c0a087f716b6) (w 0x34406682a7027a 0x1e1c1948e86827b 0x223c09c81bd16ea 0x4f45a98ca115fe))) (q (q (w 0x1bf435982a7019a 0x4ec3e28aac8273 0x338c26d845b0872 0x223c237873116a6) (w 0x1e1c139827b14b2 0x2d741638a8f0fae 0x4e637e86d10272 0x1d343b18a11144a)) (q (w 0x280a09ec6b3054e 0x27e44fe874b0272 0x3a9c75486b3027a 0xa9c43f83330ffe) (w 0x194467141398a52 0x1e1c52c888f0e62 0xa9c1638a8f0fae 0x4f636886fd0d66))))))) (q (q (q (q (q (q (w 0x182c5ad85871651 0x1acc5a98ce30282 0x2dd46c141478dfa 0x51c3ffc88f0f8b) (w 0x256c2168955027a 0x254c3a6876312c2 0xc7409c895f1192 0xa9c43f86f70dea)) (q (w 0x1d344a941398a52 0xb12589ce07028f 0xa9c5ba87870e16 0xd340a087229653) (w 0x2afc6c687f90c1e 0x1c2c62682c5000a 0x2ca444786d7054e 0xdec35980cd01a2))) (q (q (w 0x34c4eb4b298702 0x62407a89e69d0f 0x27e41538333033a 0x8d40a18722833b) (w 0x6740028d8d0c1e 0x27e41bd83810666 0x29043ee838311fa 0xf043c3888f0fae)) (q (w 0x3a1c1638abf0ff2 0x50e14186b3054e 0x1f6307807d0469 0x275a0cec50913ad) (w 0x4840a580210982 0x1e840ce871d0cfe 0x50c0cf807d1b1a 0x1e943ee838313f2)))) (q (q (q (w 0x1e1c44787df103a 0x1acc1538e87058e 0x31da03ec74d0506 0x161c687859101e2) (w 0x6fc39189f70c16 0x2d47428b590276 0x279c36b8c4d00fa 0x1fe444783c101ea)) (q (w 0x1f7c55f87871482 0xa0c74382c70fae 0x280447e89fd0d66 0xa9c43f874b0e9a) (w 0xe1475183830a52 0x1bdc18481391626 0x279203ec31d0dea 0x1acc442881d0982))) (q (q (w 0x34c4f240b587be 0x1f5a05ac67f016a 0x6fc2e384291b6e 0x343c0cd8a0f058a) (w 0x2792090c2a70b26 0x48209dc17f11a6 0x19dc33e86ff016a 0x182c35983330e3a)) (q (w 0x2d6512860d0c1e 0x27d2090c50913c9 0x1e1c1638b2901ea 0x48405a888f16ea) (w 0x28741bd82a70666 0x289435983831212 0x368c4f240b5870a 0x50e1c282a70f0e))))) (q (q (q (q (w 0x1c8a0a5c55509d1 0x2d40a1888f0242 0x280c51587630d66 0xe147518b1300fa) (w 0xc2437b831d0272 0x16b203ec52910fe 0x262c4c38de90b8e 0xf7c2ca858701ea)) (q (w 0x1a140cd819f0982 0x292442d867b0d06 0x1e1c1c48da30586 0x221444783b9103a) (w 0xef45a987f9108a 0x26341998509172e 0x261414186b3119a 0x251c4ca899110fe))) (q (q (w 0x4864698984816b 0xa0c05a88f102ea 0x1d343b189971322 0x251c46689951312) (w 0x1bdc37a831d00fa 0x1f629483150612 0x1d2c4c882830241 0x23c40c1803f132e)) (q (w 0x21fc4a388cd132a 0x4861c186f2816b 0x21fc4ad890311c2 0x234c75088f88273) (w 0x60c359828316ca 0x253c5cb87f88287 0x1c720a1c1430732 0x3545208a4517fe)))) (q (q (q (w 0x24e43fb87f9019e 0x5f474c84ff16ba 0x230c54d88d50706 0x1acc09c814311ba) (w 0xa9c43f83150dda 0xccc18e8309016a 0x1f42b6876d0a52 0x34c5ae41398636)) (q (w 0x278c0c183830d6a 0x21fc09c88e5120e 0xc2403e80b5054e 0x258209cc529063a) (w 0x141465089090242 0x239a090c6b30306 0x2e0c09088c3007e 0x2d409c864d0e96))) (q (q (w 0xc2418e831b0666 0x2d603e852910fe 0x16ac0cd85830b21 0x4863ba884903e2) (w 0x76a09cc6b91a29 0x50e2dc85b700a2 0x14241638aef0e41 0x6761ab86b301a6)) (q (w 0x8d61538a5b1b05 0xd2449643999326 0x1fe275807e877b 0x13a64b5836512d9) (w 0x964f880251555 0x1cc2275c3f30999 0x8fc3544555843e 0x1b144fa423f8b22)))))) (q (q (q (q (q (w 0x13ae2a684ea8b5b 0x383a379c02907b5 0x32141ad46f5872e 0x3465b8db907ae) (w 0x249a390c013002e 0xd9468148dd81f6 0x1a842e04a5b9912 0x13322e0c6e7099a)) (q (w 0x16546838a9b8d42 0x340a555c0270d7a 0x34c4874b13892e 0x2d963448e8e9653) (w 0xba25c1c6e31c4d 0x1abc4b54bff837e 0x19d44e04d158d5a 0x1c7c33987229383))) (q (q (w 0x19041ff8d548e3f 0x79e30781e69aab 0x2c5c1dd8a970ce1 0x36346234db7870a) (w 0x1cac383876e988f 0x37a603888a68e57 0x1ac44f80eb10b1 0x389e0888d0500e2)) (q (w 0x3a1e4ac805118a1 0x7c2746c3551d19 0xf6c266422f845e 0xce468b4e8f87b2) (w 0x204c49a88f69a2f 0x13544084e999066 0x261c1b289849d43 0x3a9e268899e9d47)))) (q (q (q (w 0x290456786710ddd 0x184a338c7f70ff6 0xb5a309c7cf10aa 0xaf419c83511576) (w 0x326e64d87f69d57 0x1652756c349007d 0xd2c01f4eaf8ba6 0x1c0437f8dd29d63)) (q (w 0x3ace1a583b88e03 0x275a75ac2830bc1 0x6642de4eb786ca 0x1b9c1fc8eb9832a) (w 0x1347484ebb924e 0x3a461fc80ef0816 0x20ea75ec511085d 0x274471989370c4a))) (q (q (w 0x440058015042a 0x1e1449549d18442 0x210407d87631066 0x2c00886dd175a) (w 0x17c43ab893f002a 0x2c00a8625105a 0x1ae45ca4e338022 0x6640c982150e86)) (q (w 0x379275fc74b0bd6 0x64c0cb82150d76 0x6fc7194de58442 0x203441288331076) (w 0x2c00a831d0612 0x250c6dd81990022 0x2c00a88131d7e 0x366c6e44e338022))))) (q (q (q (q (w 0x20cc41d86d1070a 0xc2440688251082 0x1bf46dd831d062a 0x2c00a88130332) (w 0x87a6cdce330022 0x1d5c49b8bdd0b8e 0x1fa45ba8849113a 0xe1441d81bf1b92)) (q (w 0x210441988250da2 0x20340cc83150612 0x2c36e86b71aa2 0x24fc6dd80150022) (w 0x5440989431b36 0x3afc71980110016 0x392403782a29b37 0x64c0088215040a))) (q (q (w 0xa8e2f6821b032a 0x1c5435c85d31729 0x8560cc8193042a 0xc2450d8ab70759) (w 0x2c00a88330dbe 0xeb6110821b0022 0xb646f283651a39 0x440cb86bb062a)) (q (w 0x286e6cd89270326 0x65436d86610b71 0x1ae40c985e50b22 0x2c044954b958332) (w 0x1d8c4a182a7037e 0x35443a58833101a 0x44005801515da 0x185449f834b0d66)))) (q (q (q (w 0x1ae40c985e50b22 0x7146fe4b018332 0x1e1c5a18c3f1b92 0x1c6c447880116ea) (w 0xeb41c286fd054e 0x20ec58086d91286 0x24fc359834b172a 0x17942c8860b0c2a)) (q (w 0x24740cc81930d72 0x21046cd89271026 0x2c008893b1436 0xc741514b01802a) (w 0x1cb41d682df0b36 0x1252151cb011276 0x1fa45ba8849113a 0x20340df8dc90b8e))) (q (q (w 0x18941d683850546 0x286c42088130e5a 0x24dc00a800b0022 0x366c49386d31602) (w 0x3afc41442a39276 0x2c00a893b0546 0x2bb441942a38022 0x2f1c3a18100875b)) (q (w 0x1b6c10a893f0ba6 0x24ec58082a3125e 0x40610d8199032a 0x3af210ac615100d) (w 0x29b439842a38a2e 0x125635586fd0d8a 0x4400580151021 0x286e53c8542900f))))))))) (q (q (q (q (q (q (q (q (w 0xe1453cc0fb1065 0x2e5626888109603 0x2c00a85d51d76 0x37964978d9b8022) (w 0x20cc719c38315cd 0x54005883101f6 0x13444914ebd8022 0x3d474c4ebf8202)) (q (w 0x4400c8de50b92 0x24aa74cc00b002a 0x1ab474c4ec189aa 0xdec1dc4e998672) (w 0x2d9c14183cd0f6a 0x16043a88475126e 0x2004498871d09e6 0x21cc522887d0f86))) (q (q (w 0x1724377887910c6 0x3af417247b58d8e 0x6fc2a787b50d02 0x1724377887d16ea) (w 0x5400588310d8e 0xab455647b58022 0x136c283827304f6 0x35d4586849508b6)) (q (w 0x250c1c2846f16a6 0x296426a892b0f6a 0x21c44008b75148a 0x24fc377887d10e6) (w 0x17240df8e9906e2 0xb6419c8311101a 0x24740c9819705b6 0x20c46f286c71262)))) (q (q (q (w 0x3afc40386ad1026 0x2c41989110202 0x2efa0cbc0150022 0x201c4188e99021a) (w 0x38c00a80110016 0x24d457347b59222 0x20cc40386ad1026 0xce400a80110016)) (q (w 0x1ed44868311177e 0x4448880e30032 0x2b3200cc00b002a 0x170c2e4890d0622) (w 0x1ed436080188f6b 0x65a00ccde51222 0x244475f80190d82 0x3afc41880fb0202))) (q (q (w 0x6600880150016 0x2b9a0cbc61b0b2d 0x1bbc43e8b751736 0x1724356800b0d8e) (w 0x204c6f2880d037e 0x2c46e8833100e 0x359a566c0150022 0x8841d54d678a2e)) (q (w 0x3afc418821b11ba 0xeae008800b002a 0x542e28e231059 0x388e0c980110016) (w 0x329c1e88adb1779 0x1d744a1892b070a 0x10c4498891d0e8a 0x16a422b8aac87a3))))) (q (q (q (q (w 0x189467f867d0e06 0x24c448e838517ba 0x396404388588e07 0x23dc09a838302b6) (w 0x1d1c3a0892b0ac6 0x1c0c41486e30e0e 0x1f3c1e889370c92 0x24fc463851b1bfe)) (q (w 0xd2c1a4833b068e 0x88410d890f0672 0x10c420e859b1262 0x296456b88010842) (w 0x21f45ba8cdb10e2 0x1ab43638e230dde 0x440058833054e 0x1b8c6334221802a))) (q (q (w 0x2d0c47588290ac6 0xf440e286491736 0x37fc49f87cf000a 0x541a5833b068e) (w 0x247410d80110016 0xf4620e859b1262 0xee227bc93109ed 0x295a381c00b1c66)) (q (w 0x78411384f706f6 0x3541e88b37159a 0xa9c66d8221019e 0x2dd44388ad714b2) (w 0x388c377887d0f0e 0x20c46f286c70756 0x20cc40386ad1026 0x40475f801911ba)))) (q (q (q (w 0x1c0c00a80110016 0x33c06a83d11002 0x29641538cdb0442 0x21f45ba887115ae) (w 0x388c40386ad0dde 0x6446e88330756 0x37943638ebf1062 0x2c00a88130202)) (q (w 0x1f1443e42218022 0x3afc57343ab8dde 0x17bc18f43d18016 0x35046f381530222) (w 0x2cc05880a308d6 0x86c008849d00e2 0x5e4495815390b2 0x28b41dd88c702fa))) (q (q (w 0x9c41e8815f0706 0x204c41886ed0e06 0x3afc46e8833057a 0x54008800b0202) (w 0x246c57343d18032 0x1b1c1e887f71482 0x20cc15388131bca 0x2c0808ebf11ba)) (q (w 0xf4600c80150022 0x29f4138828702a5 0x1714377887910c6 0x11d44a189370c4a) (w 0x151c2c087470eba 0x1b1c376842f0f12 0x4400588131bca 0x14646a08519002a)))))) (q (q (q (q (q (w 0x180a0a9c2bd0d5a 0x54c76044f7819e 0xd2c1a4893f118e 0x6446e822107a2) (w 0x40475f8831100e 0x4400580151026 0x4066e4880c8033 0x24aa0a9c5c9109d)) (q (w 0x2c00a87611d42 0x3a82110c0190022 0xf46008800b002a 0x180e261800b15cd) (w 0x54e00c85c302a5 0x21f44e88b750201 0x540a986ef092a 0x1b5400c80110016))) (q (q (w 0x24fc30183950d5e 0x1d5400c41018442 0x54c1e8892a82a7 0x2c00a81011052) (w 0x2e5449341018022 0x2c00a810102a7 0x1d9c00c41018022 0x180e06581108443)) (q (w 0x36ec49384cf1021 0x24ac00a80110016 0x88600c831b0442 0xeb2080c1011276) (w 0xeb600a80110016 0x272c41980fb02a5 0x4400a800b075a 0x1da441641018202)))) (q (q (q (w 0xe545218a4d1256 0x20c407d883315ce 0x2c00c892309a2 0x29b20a9c0150022) (w 0x1ed40a989230d5a 0x24aa0a9c9110d8e 0x54c41483d10eaa 0x2c0808019127e)) (q (w 0x2efa0a9c011002a 0xeb6488836b0d7e 0xeb40a987671275 0x640808911061a) (w 0x1f4c6dd883087a3 0x18945e7888314b2 0x1d943a789371286 0x32cc5df83d11256))) (q (q (w 0x54c358893b0d76 0xc3449183ad127e 0x2c00a81011222 0x40600c821b0022) (w 0x21020a9c38d1901 0x13bc2dc43ad94ae 0x24bc2ef86db0b7a 0x6640ca80190202)) (q (w 0x3a844e5421b8436 0x2c00a864d0436 0x1894490421b8022 0x16ac1f785a887a3) (w 0x13be080883a87df 0x1afe00a80110016 0x24aa381c3951171 0x2dba10dc21b0ece))))) (q (q (q (q (w 0x174c5e385b90e9a 0x86c00c47078db6 0x1ed635688108437 0x2c10d8d9b1395) (w 0x442778011002a 0x36fa10dc0150016 0x1b7426644ef872a 0x204e28c8d2e900f)) (q (w 0x1bbc2e1849d0815 0x1b443568c9910e2 0x213c3ac8886909f 0xf6421580fb1066) (w 0xf5c408841f084a 0x397245cc5230436 0x22e440948c794da 0x5d40bc8b7310b2))) (q (q (w 0x109421580f511ee 0x3a3a409c21b083e 0x20a437188b98a9e 0x20ea409c21b1026) (w 0x189424a48dd8dce 0x20ec41488eb8b8a 0x272c26686e70dc6 0x86c1ed83d9100e)) (q (w 0x372a403c813102a 0x20ec44b86ab0b8a 0x1b7437382dd1396 0x66c68b491d8d86) (w 0xb9c1dc81f7054a 0x14c037880d0506 0x2eb418a85c30222 0x38c408884f110e)))) (q (q (q (w 0x2dd43e18d831082 0x1b44237889d1002 0x216448e80fb1066 0x23dc0ba817916e6) (w 0x148c2a785511052 0x10ac4098815100e 0x107c21283d907ae 0x2bf422a40538436)) (q (w 0x107c212842b00a6 0x20a2029c4c30436 0x1bac3718833070a 0x14c5808828900f) (w 0x24762618afc9027 0x1152498c4f90e39 0x201c409891d1172 0x107c212842b00a6))) (q (q (w 0x86c45c40538436 0x13544e548078dc6 0x109440384550e86 0x204410d842b083e) (w 0xa9c1a58d289027 0x201c75084549173 0x86c215841f084a 0x1c7427f8726923b)) (q (w 0x8c33b80b7122e 0x2cdc1738b5d007a 0x1acc41982a705c6 0x1fe45228abf1482) (w 0xeec3fb87a902d2 0x8e07d88f70696 0xf635d82b11281 0xa0c36a8cb9077d))))))) (q (q (q (q (q (q (w 0x35442ef880d1076 0x2eb439e86a7054a 0x210435d803d1066 0x133429185630046) (w 0x14c1ed83d907ba 0x205440384550dc6 0x109448e88871026 0x8e10d841f0856)) (q (w 0xe0c47b85631d1d 0x86c37180fb1066 0x15a474740238046 0x2de2918e8e807b) (w 0x2042039c49d00e5 0xefc1438859109e 0xf641eb8c990fee 0x8c41480530436))) (q (q (w 0x21040718b7282d3 0x44440a834b06a2 0x2034037831d0eb2 0xefc143828310b2) (w 0x10ac64c87f70776 0x221c10d841f084a 0x3ec2b4883302d2 0x8c414805301ea)) (q (w 0x86c2158425083e 0x1ed437740538a46 0x158e44b8acf02d3 0x2f7443e86811299) (w 0x1b142e28563124a 0x221a2b1c0231052 0x20cc41d85630dba 0x14c74786eb0dce)))) (q (q (q (w 0x86c2158425083e 0x14c1c58ae680a7 0x8e26180231052 0x3ec57383951065) (w 0x9a432540538986 0x2e2a2b1c5bd0b6e 0x227411145698b8e 0x88e3f48b751092)) (q (w 0x109421581050079 0x15b436e872d0436 0xf43b38454807b 0x10ac21280231896) (w 0x205201ec21b083e 0xeb2393c2dd0eb6 0x3744406430f861e 0x1be45f885ed1076))) (q (q (w 0xc3c52b88410d76 0x312c393889d16ea 0x1b4436e80530046 0x107c212803d1066) (w 0x1b7405b821b0856 0x158c41d403d8436 0xf7432685c30b8a 0x237410d842507b2)) (q (w 0xf44e5872d0b8a 0x29645288730816f 0x5a443e887116ea 0x1b9c419883b0c4a) (w 0x272c36280530dd6 0x13320b4c0b7007a 0x1d8440a8ddd0a46 0x8c62583db07b2))))) (q (q (q (q (w 0x86c20f842b084a 0x272c05b816900a6 0x107c2128dcd007a 0xf44e5821b0856) (w 0x1d3c625403d9022 0x107c21584250046 0x14e01e88290436 0xf4414854f1b99)) (q (w 0x86c215841f084a 0x133440880531396 0x1b8c10d83db07b2 0x331a01ec03d1052) (w 0x2e5464440538bbe 0x10ac20f8425007a 0x1ae459840b78436 0x193405b88870bd6))) (q (q (w 0x10941eb842b07ba 0x2de38a821b083e 0xf405b8a5b1029 0x86c215841f084a) (w 0x14e36d8052816f 0x91c2cb823d17a9 0xc3e0bc8ac882d3 0xeb61b286b1144d)) (q (w 0x102c375cb031661 0x181c3158e928e4f 0x37407288308e7b 0x3b407b88308f53) (w 0x19402d88308f6b 0x17c034883080b7 0x32dc00680b6900f 0x123c6bc80171027)))) (q (q (q (w 0x1c7c58a8c369067 0x213e6dd89f49077 0x37ea42cc1851751 0xf0246ecabf148a) (w 0x307a48ec28102f2 0x6fc175492587fe 0x119623280aa927f 0x2d6a4a0c2831a7d)) (q (w 0x3aca4a1c6b30696 0x170c37749d18506 0x16dc23684cc959b 0x34f46634afd8dce) (w 0x1b9c1ff8bca9603 0x2c0e2c3891e87ff 0x2dce05e80c102a9 0x1c7a5c5c4e50269))) (q (q (w 0x2ca1acc3590c1e 0x2e8c0ae4b9580e2 0xc45d7415782ae 0x7960f282e89747) (w 0x2ea61a8817f0781 0x2ebe35c85871d5d 0x1da451484d51405 0xfe41ad4bbd8eca)) (q (w 0x2ef65de89ae86b7 0x1354267884f1451 0x2dac6fc484f93ca 0x21643fc8a4511ba) (w 0xd2c209849f1182 0x28ac35a84ff021e 0x258418a897d0eae 0x135451485f1063a)))))) (q (q (q (q (q (w 0x2cd2427c84f177a 0x133c4fa884f07ca 0x123c599484f93ca 0x2dae1f28e450826) (w 0xe7e2c3839f0b65 0x1c0358c710805 0x1b441538d288b67 0x6d25dec351070a)) (q (w 0x2f4c5064a399472 0x21fc06984ec977f 0x1322276c6b511ca 0x1c44cc44c982f2) (w 0x2f3e611883a9797 0x325eacca70f99 0x17260fcc8507e6 0x36c47168841170e))) (q (q (w 0x161c6b18d450dce 0x170c73884810d7a 0x13406286f280bb 0x2f1c2b18afd08c6) (w 0xfe436e8d130b0e 0x2bf61c285e08de7 0x2c325c3c7e71945 0x1b340df85c709ae)) (q (w 0xc1c4b544d78c4a 0x138437c86dd12da 0x135c4a285ed0dda 0x22745ba8897108e) (w 0x1d644bd8385149a 0x1d344be876712ca 0x319e35c876312ee 0x308c29f8ce11c75)))) (q (q (q (w 0x82c13885e1098e 0x138441086cd036e 0x135c4a280750dda 0x22745ba8897108e) (w 0x1d644bd8385149a 0x1d344be876712ca 0x374a638c76312ee 0x69c32d82250492)) (q (w 0x16440748287025a 0x371445384d909e2 0x12746c38b33174a 0x11d42be857f0906) (w 0xfa41f58411157a 0xbb434182ad1582 0x189436689671222 0x251403a889910c6))) (q (q (w 0x2dd444b884709ae 0x25ec1c28a4d113a 0x168c638496792ee 0x53c4b584a712ce) (w 0x1a5c36e896d18ce 0x17b437c86930d2a 0x211c26b894509c2 0x293444e889716ea)) (q (w 0x25dc35c86ed070a 0x25943a6897d0ec6 0x135e3ac897b0ece 0x135e26b8aed12c5) (w 0x22c1f3816902ad 0x108428b8d3a82d3 0x161c273882492cf 0x2b0635c85d31d36))))) (q (q (q (q (w 0x2cce2c383e51661 0x161c599851702d1 0x63c6c28b7282d3 0x28e45d785910886) (w 0x13c0b488410182 0x1d9c3b18b01021a 0x3a6c2c384e70db6 0x2fc429486b90ba6)) (q (w 0x5a63ac84d712e2 0x206a26bc26f0145 0xe2c58b44e794f6 0x206e140830e8a53) (w 0x28e607c80ef1081 0x223253dc83d0af1 0x121e03584871c96 0x25ba58bc74312f5))) (q (q (w 0x35444a24c6782d2 0x274c64982830dba 0x24441c585eb0de6 0x13a43ab8977154e) (w 0x2c5c4be853312f6 0x2c5e3ad897a8de7 0x2c5c4b2817d0de5 0x25ec07a84e88de7)) (q (w 0x25ba379c6f311de 0x1bce4bd86f30eb2 0x1b341c281bf0e71 0x211c57a4b178b8e) (w 0x3d4477484796ea 0x3216267896a98e3 0x1662659cdbb12da 0xc6c4bc4cb7855a)))) (q (q (q (w 0x227442388969973 0x25e2423c6d10e62 0x25e46338cb91966 0x1c4e064871298cf) (w 0x21b2659c4d512dd 0x304c16e4cb982f2 0x249637389249827 0x2d2a670c6171a11)) (q (w 0x11c426b4d179cd2 0x25bc26a896a88e3 0x34ee1f2845e89af 0x25ac69ec4d112d9) (w 0x120c6418d869a7f 0x1aac61189349ac7 0x29ce2998a729b37 0x32a26d8ce1f0e81))) (q (q (w 0xa0c2704ca9870a 0x36fe6338965077e 0x25e46df83831611 0x37426dfcc6712ca) (w 0x290458484e10706 0x319c4b28dbf0fee 0x29645f34dbf92f2 0x2bc25f3c62515ae)) (q (w 0x258a578c6ab0d8a 0x25b409b8d9b01f6 0x13444b68c7109a2 0x372e2998c709b37) (w 0x32ca0c0c47f0301 0x1744b58cb38eba 0x1c54379897909d2 0x1bcc26a897880bb)))))))) (q (q (q (q (q (q (q (w 0x25e26f2c96b0e2a 0x25ac38a86f31966 0x188c63989d29967 0x37943b0896e9bf7) (w 0x1d1c26b4de592ca 0x13a46fd897d1c3f 0x32cc38a86f312f2 0x1bcc70f89789c47)) (q (w 0x32e46384e1f8e2a 0x1bcc4bc84e90d5a 0x387c4be805d0e2a 0x32cc4bb828712d6) (w 0x9a42de4e2d9bca 0x1b9c1fc85870baa 0x3522323c6470c96 0x120c7168a391bd2))) (q (q (w 0x23ba6f4c4e907e6 0x34bc2918551118e 0x25dc6f2805d114e 0x390c68a897d0d8a) (w 0x387c3238c7312e2 0x1bcc4bc84e91966 0x32e447748c78e2a 0x387c4be805d176e)) (q (w 0x1bcc4bc84e91a2a 0x231c1438e430e2a 0x13a66f28cb312ee 0x13a423a88610cb9) (w 0x34546f488c7050e 0x32cc4bb8de500ba 0x387c4be86c51c46 0x135c38a86f312f2)))) (q (q (q (w 0x17638a86f312f2 0x33ea274ca511951 0x1744492486180d6 0x249660f840c918f) (w 0x29462a3854d1b0d 0x1602499c6ab1265 0x11e2220c4410892 0x19f442e4449870a)) (q (w 0x1b541c28625108e 0x9b6136864a88f3 0x192e00480e112cd 0x2eba42ec31d12bd) (w 0x7ec0ff85bd080e 0x7ee36d85870bd6 0x14ec6fa84390fa1 0x3354398871b0e3a))) (q (q (w 0x1e1c52c888f199a 0x7fe37e86cf0fae 0x29143918cdd03cd 0x21cc0668b750f0e) (w 0x1714377890f10fa 0xd5c15386cb0d56 0x3dc076881083cf 0xcac11c825e8e47)) (q (w 0x2d9c3408e8c8473 0x291443e87870d66 0x284c226425f90e6 0x16b655c85ac8657) (w 0x284e037831d1585 0x2b0e1c3837d0f29 0x2d9e37483fd0fe5 0xb5a585c4b51615))))) (q (q (q (q (w 0x5a178c2b105e2 0x16e42348b6f10ee 0x1a9c3e08711123e 0x1ba42c382b1018a) (w 0x85c10e80150d82 0x1c4405e82f08e23 0x1ba406286a7065e 0xbc636082b10b0e)) (q (w 0xcbe4ce835111a9 0x164412280dd05b5 0x161c0ea8225035e 0xbc400a86c10562) (w 0x164412282da8e23 0x5a122c6c1035e 0x1a9c3b58b3d0e12 0x300c17c82ff018a))) (q (q (w 0x9141128bdb0c7a 0x247c2dc8469017a 0x1ba400a82f10e22 0xbc636082b10b0e) (w 0x20c217cc58716cd 0xbc417c881106ca 0x1c4651989f085ff 0xbfe2c38e6f05fd)) (q (w 0x76443bce6f07b1 0x1ba42dc85b7032a 0x31da0ecc2f10b0e 0x1884598859116ce) (w 0x1f0435384b70842 0x1b0415885870dd2 0x76431c82ff05e2 0xcc5b383d685ff)))) (q (q (q (w 0x161c0d782450b2a 0x91617886c10562 0xf5c2b186610b1d 0x1ba417c83d9084a) (w 0x76417886c10b0e 0x161c737824505fe 0x247c027887685f3 0xbc42c382f903aa)) (q (w 0x24dc330859085f3 0x76417c81930436 0x342a0ecc6c10b0e 0x2dc41642f98d82) (w 0x1ba420087f285ff 0xd8c31d86208803 0xf9c16d8591001a 0x161c1eb803318ee))) (q (q (w 0x198c20543638d82 0x163c0d9803d105a 0x8945b683630b2a 0x16dc75c81d5048a) (w 0x1b0415886e90b7a 0x161c0ec840105e2 0x24da01ec1d907f2 0x12c45a841d58436)) (q (w 0x341f3819683b3 0xda0cbc6c10366 0x5d461b424581ce 0xd8e29f8c9285e3) (w 0xbfa01ec5d50079 0x254206fc0df01ce 0x23f21f3c94f06ca 0x25e2200c8b502f2)))))) (q (q (q (q (q (w 0x27c225bc96b1a7a 0x138a331c9e106ca 0x2b1a271c4a909f2 0x1f2c3cb83d307aa) (w 0x10e4116863510ae 0x116c26d824f0ca6 0x1bbc5a98ce318b2 0x223c61587310772)) (q (w 0x1e1c52c87f910e6 0x1c5436287d7157e 0xf4e1a586fd0d56 0x194422d84db164d) (w 0xee46158731049e 0x296443e88010d8a 0x10e438a8c5910e2 0xd2c5a986fd19c6))) (q (q (w 0x93e4398a450d56 0x103a1eac5b30369 0xf641eb82ff0bb6 0x1ba624884128c6b) (w 0x1a043398dab1619 0x10e459247c18d8a 0x1aac578871b1ade 0x1c7426d86fd0d8a)) (q (w 0x291443e88010dfa 0x1bbc4388a5910e6 0x377422d86ab0d8a 0x174c1cf47cb892a) (w 0xb5c15a80b6873f 0x1fce16986c10366 0x6640808c75125d 0x2a7a416c21b126e)))) (q (q (q (w 0xe6c416892709a2 0x179c2fc439b8e5a 0x24dc0cc81930c2a 0x12cc42041938436) (w 0xee4116871a8333 0x2c545a9421b869e 0x18561c283510772 0x9208cc11903a9)) (q (w 0x1ab41d640258d6e 0x16b637685ac875b 0x6204cc0991ce9 0x1b745d6482d9ce6) (w 0x1ed607d87b490af 0x214a1cfc59b073d 0x1af459e41938326 0x21de3598dd890a7))) (q (q (w 0x54a46fc6d111bd 0x17cc50941538da2 0x24be36b8c4c923f 0x184a49bc48b1625) (w 0x1acc74646138bf6 0x2600489669427 0x200a4b3c48f1ac5 0x1b2c33848038bfa)) (q (w 0x1c1e2c387068ce3 0x3a42217c42f0e41 0x1acc46e4721832a 0x2a7e3668be691bb) (w 0x33c239cc6d50e71 0x1b45b54ac78da6 0x1e60b980789627 0x28a0b9c6d10fb1))))) (q (q (q (q (w 0x28e05980ad04c2 0x27d44c38d75133d 0x257c2e58a228fb3 0x2cf603a8e0c964b) (w 0x240a5a8c5c51419 0x5725b5c8ff0b8a 0x2db65038157047a 0x91e0c7824702ad)) (q (w 0x39f25a8cb511445 0xf846704bdb8bf6 0x16e412e814297cf 0x641d0425d8cde) (w 0x1224239439b8736 0x49c09188128743 0x17fc6d987ee8247 0x320c1f0842e88e7))) (q (q (w 0x19342cd835b118e 0x10be5a7895086b7 0x1c721d2c2130749 0xda244c6ff09b6) (w 0x10ec0ab815d047a 0x3a9c4ce423d887a 0x7c2601c9ab0877 0xf942ca4c4d98d6)) (q (w 0x3e441f4c6b8baa 0xc841734c7581de 0x175454643238646 0x972546c6e70b0e) (w 0x1b9c2db81ab080a 0x17446848d0d0b0e 0x86c2cc425d8d82 0xabc156868105c2)))) (q (q (q (w 0x125e24b8db885c3 0x34ba666c36513b1 0xd944f485190a8e 0x122e245849699bb) (w 0x16042a68e8b1b71 0x27a428c8cdd0916 0x184c32b448b86ca 0x122e24589d8892f)) (q (w 0x25c2666cccd13d1 0x1fdc0c98a4114ae 0x1ab443683bf0132 0x1e7c07d89d91316) (w 0x282414387591416 0x1d1c507838b0eba 0x22dc3b089a302f2 0x23fa245cccd0916))) (q (q (w 0x3334245886d81ea 0xb9c17082e28917 0xb8616f8063070a 0x337610b821d0541) (w 0x20521b1c38b06c5 0x2e244838dc501e2 0x17dc5588b1312f6 0x2aa44ca8a0d00ea)) (q (w 0x1d8c51585f717a6 0x27cc3a68a6b1d52 0x2aa635c895f0ada 0x2aa25c4c2a716b9) (w 0x217435c895f1b5e 0x1fdc26488be9553 0x290419c887f1a5a 0x3bc6c18c7d102a))))))) (q (q (w 0x3aa41418ce181f2 0x29ac3a68a2b0afe 0x2652678caa90ada 0x3d44838cf101f6) (w 0xc245f58e1899e3 0x13243fb8ca5132a 0x14fc276849d117e 0x15b45358ea90506)) (q (w 0x28ac67889f31552 0x48c0ac4cf18e9a 0x21fc241848f01c2 0x265440a8c7d0672) (w 0x1d8c07980f101d6 0x3aa4141874d1456 0x15fc554856d14d6 0x91ccf1120e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1823994134176776196),(4,8301958157964865077381),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,1573027),(14,10920940892388331790341),(17,7932757550916841644097),(18,139104664338552),(20,127557309087877),(28,1860056469454905397),(30,15503646901),(31,4685909879624235917343),(35,9076843046387410083975),(37,113260906135695),(41,75264155684695099590377606),(45,963850594338021462),(46,16980017204),(49,1491011),(57,1013418780964233361),(60,386578382959305066761281567924922548912145),(61,1391682108208373813),(62,9298280511172124606529),(63,262466260059102798556430442500),(68,59243748473242993550229637),(71,136904701239431),(76,1080990365681393769),(77,130857387352233),(81,62871743390167550533894278),(82,11363577191111229612061),(84,136902486327429),(90,9298280511172259315777),(91,80273342496881),(93,15827675737901775355923),(95,38387195225417763256680495),(99,100067639189659),(100,14363025563),(111,1080963426908545158),(126,1116993323573215352),(128,1335399),(140,127558852305022),(143,1724914395572043808),(144,578520570006689934129253466007215079235622),(145,623997043734078822882128412725),(146,77075699505508196780597405),(151,1032478869355378396349382189109),(152,123709957054545),(153,1108007568553951367),(156,16711606441),(157,628911625732269822011204935697),(158,2576175538828136249009048058765332),(159,1117015860943970389),(161,609138438975003871658447847592),(162,36573843384974869593858077),(163,1148554805452210216),(165,1013430876330254481),(167,16577273989),(169,1720444884026351671),(171,623988277804270929959699251340),(179,81073589989720068),(180,136904298627124),(181,762608242948684792899551109140),(183,123709823770783),(185,6287861445940965755745994382024722),(192,106389641527148872808505361),(196,3456759799952514301659015063176339587286056964),(197,26643054691),(198,27381252195),(199,138554573168781),(200,1121500773102297223),(201,16980025513),(203,9335070434673412186245),(204,7933050310181522538548),(206,37783433354946639397535773),(208,1747420847360221188),(209,1315079681447600132),(212,1319612968828518444),(216,1062977068563013765),(218,810742502202318980),(227,262460819745340580137078677510),(228,10847144912193109417990),(234,1966243),(235,9408965512752537133215),(236,76473634987712128990503090),(237,819750800968704134),(238,71946858883413538964472055771764768809),(239,1035927981531652230),(241,3568263527607189246879915393821370851401130001),(242,93696104699460626541748233),(243,20771641885506934479092479140827562013),(245,1837534626181881896),(247,136351724249208),(252,1112492474403037348),(253,1121523313224786057),(255,420610109544301462175157514935315024281644),(264,307041168638461097597651427356),(266,139104396042404),(268,314473344338429959794820833318),(269,940931148534693700615275003949),(271,108203399286036679835312166),(272,2039971),(273,93998668456996079970009126),(274,102266259734690),(276,2150158270771006118243477641109550),(279,89464347848995859083894822),(282,4685855836428371927069),(284,105016045478050),(286,41874921398445464383470955333569020037),(287,73753182904654541010305165),(290,59244043621148172366184581),(291,623994324093756124721187102868),(294,108210298305266000844955695),(295,7646782895130054670844387771531317),(297,11437512780695877312527),(298,20771337609745775615891122542405337132),(299,15237542063728671211558),(300,14093884489946423287870),(301,128452426897000134244352014),(302,72846562344937013604958389),(303,113945870693639722681868329),(309,860283745827127432),(310,1144046262788145343),(326,869296994543542434),(327,1008892638194090080),(329,574474000815771167788012716168),(335,140204444541135),(337,1013431426018992285),(347,70124818818631641123307656),(349,837769598330101906),(352,210560637919270),(353,1387141674136010772),(358,136905774579798),(361,846777897163456660),(362,1697926882869567526),(366,14093884498194169839678),(368,4237577200660638210330850841612808920594980868),(369,170428463505446),(373,1396180759362314278),(376,96718234826097956214792221),(378,12819169447),(380,1085495068713197741),(383,131951194325124),(387,761165517469425716),(391,38388006850631808615440401),(401,1396180759765016631),(403,3449173),(404,130870721258093759498174490),(405,4949492319301976595413297863753896),(407,864776898751397949),(409,67),(410,11806353092075787255839),(416,262463237855265752723526688774),(418,14020088509750529450013),(422,11806208965891655467037),(425,11363716799951167463444),(428,14020088508101261893661),(429,132506655138007),(430,307041168527758110209454997532),(431,106115422920873),(433,38387453448309597328900127),(434,16979255381),(439,1139514621721690274),(441,9002839869819178000541),(442,1135012671898681519),(460,614073270296354555388532006941),(461,1148522920622260345),(463,136905171460222),(464,72846562295392469364818062),(465,1148522919883980959),(466,1135012671898640540),(467,311994441502579288907440308268),(469,314473344338484008488108744757),(470,136347294294101),(471,1144019320927789214),(478,2576165636215955190222519139557405),(486,111225344864159681416273961),(487,1013406683718885509),(488,38387564200849226951163935),(489,765085332285368784425711026229),(490,4340950700504822586018303265013925),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(499,139102583586856),(503,7261909810680282510471119617310798),(504,1468229558850871302),(511,1040455223410835663),(512,8264852992934283845665),(513,1035945575865442438),(525,15053020595190753755202),(527,923326993851793540),(529,51512290811308670691255920481228218421),(530,932334193106534532),(532,279808000370424893023302664236),(533,986377388634980484),(534,38388006967746290789048373),(535,930995593272624374633192104022),(541,117660630065216),(544,123709957972109),(548,96718751479049957876768785),(549,8486204891529061244949),(552,1468229559052197894),(554,1008926177124515936),(558,262474421489161483201370275844),(559,8560325195776425787526),(560,114362363207689),(562,7711671364700213444744),(567,14093884498192558989367),(568,131402243891334),(569,4650267540636908862637956756983412243779043378),(572,2576145826757475156052246857646118),(576,8855473082259047522356),(579,932352885542494341),(580,14020088509750731038780),(581,1139537164662710374),(586,4686036011203483729982),(587,61147003104704681136526135748672733228),(588,8892253978219175354504),(603,136353804615732),(612,11806208975237504294929),(619,123157382897716),(624,101712879058984),(625,15385147559110341468186),(627,11843381719550726250551),(628,945879886451055143739728576567),(629,1108009217821393103),(630,41873846237597269804321429062836199472),(631,314473344338484008487437615135),(635,14647097636781151133702),(646,1116993873329234040),(654,138553499295900),(656,2576175539736601708340871393149008),(660,314474553190408538990575878175),(662,1144031963700273247),(664,106389051208812818512216095),(667,122407650373614628820762655),(682,7748766872050815134043690043424806),(685,8228216242957416915008),(688,309520675531348156986790510623),(689,628947897750361596845895565510),(690,139104395182176),(691,11474383756343523115049),(692,124826276857168573564903465),(706,13208949690512576405571),(708,1148557009844371552),(709,1000352269977598010409617891360),(713,129757942939812),(716,2150098843603716459575852614696964),(726,139652339015799),(728,1126036811544150194),(729,7896143325533235085445),(730,14093884498192089227295),(733,1071984270166769830),(735,12148088979),(736,8781690632659889864870),(743,1044958822367002760),(752,314474553079777614144354091056),(756,2150098845719631841347876782391300),(764,1139540463667921060),(767,15237542093418975084594),(769,12349145109),(770,807226369962101599172454383657),(771,13577312602189103489072),(772,8302030241949530955840),(776,33853944816841031409844268),(777,4575283464424686731308),(778,314474553190408538990240464925),(784,1135039063399170220),(791,14093884496543895789647),(794,8523125425466923597956),(795,1139534415614607388),(798,74357830281905344559308966),(802,9150598491985956544632),(803,1144046262788219086),(804,1080995317645164718),(805,1013422626704695429),(817,139104865665144),(824,1445722007819239479),(828,2576175535806559587752570792615984),(835,4817127040286137966448878706248486562033737734),(840,1044958821762605192),(845,945862058669541020986787151934),(847,9261364504478491115668),(852,73753182904654541010337960),(863,1884323),(884,1085495067304034440),(885,76171329727821077353734340),(889,136901278269492),(890,115457101795695841719476255),(893,72541747994534427215929374),(896,37783470270965980770877486),(897,314470925933343350887830331423),(898,14093884494344268242975),(899,9187559539626619551910),(901,421967749017621098016838501415330152333316),(904,136354475982934),(905,345768760463617649278472095382444881191067),(911,1711436585126035516),(912,1044962121573073063),(913,12282003540),(914,75566055071188231870718099),(915,76171329727821077353644228),(917,5132063721736688662495436910100668),(921,63473212966837899587181743815665393708),(922,1720444884026638398),(923,1445725306757038142),(924,314470925970277392872976605222),(926,7748791630851859145610763730280496),(953,93696437024583479422476329),(954,3481897),(955,1787965337157812228),(956,1121526065158439108),(957,15384953880132746117139),(958,1148550411634393254),(959,9298280533713791295624),(960,126035128903311657187844116),(961,1139511872942579848),(962,38388006895667805359087654),(963,3547445),(964,1139531116677685405),(967,756683909819277361),(968,1076480171736342663),(969,3481873),(970,1751958533056086060),(971,1769972931565568044),(973,3252501),(974,4686022490505305563183),(975,139653412757623),(976,3318043),(977,1315111018065862660),(978,3514653),(979,3547421),(980,963869836059918422),(981,3514655),(982,38388006895662306257264666),(986,12282003542),(987,11437553347727743967282),(988,3252519),(990,2531625),(991,13577884568688433569833),(992,38387933216799342725619750),(993,3547433),(994,1950128462002315317),(995,14352044320389790793794),(996,1783483730447679532),(997,172884214037719771400932070998304895778876),(998,1819512527466643500),(999,1842030525603495980),(1000,14942340130748496445506),(1001,14093884498193632993367),(1004,792358399828260159625506553904),(1005,92367097700392),(1008,2150190453584585897409895756611588),(1009,14093884489946423025695),(1011,3137847),(1014,2576175538829575279709225532833823),(1015,126035018231867610875183154),(1016,3318087),(1017,6936804533561963102321),(1018,10920940888539839766533),(1023,1715941281379049525),(1024,3547457),(1025,33854018585804027250196524),(1027,963863238788849750),(1029,3318111),(1030,756685010740740136),(1031,14610298737421724516418),(1032,80273342496852),(1033,8855419053362740609158),(1034,1134987379439861884),(1035,136901613322292),(1036,1121499673456427156),(1037,38388006850631808145678353),(1038,3514709),(1039,3383639),(1040,3449175),(1041,3514711),(1042,9187519004480523124904),(1043,2150173130585465956269840052797468),(1044,1143994578694602878),(1046,15570641059),(1048,963850593599782998),(1049,1080987620258488526),(1052,3514721),(1053,309519165960660268824102510624),(1054,1589840493758890039),(1055,1008886589873487968),(1056,810728206269186100),(1057,172884213875445638383925584918761343156265),(1059,314473646274736963220564008998),(1060,3481959),(1063,139654150996065),(1064,2576175539736011340463570250334263),(1065,139103792021709),(1067,136904768676021),(1068,11806353092076122742801),(1069,11363487112520941248532),(1070,1135044007711178792),(1071,115759001155155279460712518),(1072,116009349562505),(1073,3481969),(1074,105565398270016),(1076,124826092412252981700476978),(1077,299617157098853693286259228704),(1078,126458266435614),(1079,132506655137927),(1082,3121529),(1083,1711436585125765173),(1087,1134992872366907445),(1088,419247152002633912475140212974033521770502),(1090,15790975927630359339028),(1091,1117012568181407864),(1094,936835043887792261),(1096,136351723749406),(1097,127557308579973),(1104,11437373174605322534943),(1105,132506251755653),(1110,1121523315238158504),(1111,1044935729736646788),(1116,37783285587326621494714400),(1122,13872496543863466238055),(1123,132506655056079),(1128,127557309087913),(1129,37782068102212808392048669),(1134,15385147558008749203492),(1135,1720444882952609847),(1140,1441187618040832017),(1141,4686036011203685048382),(1146,1044962121035686024),(1147,711649014467035166),(1152,421971238626495623837783361260723659489286),(1157,14020097521897922011165),(1159,4464580473187998277652),(1161,37480722203628425615786028),(1162,136351723847800),(1163,37783433390982034291671069),(1165,11437512786193771020319),(1166,11806208974137992667153),(1167,1121528809709158545),(1168,4685968444011913281567),(1170,65894390205809870962442376),(1172,299617156655956188533887336477),(1174,314473344264642967556929617951),(1175,11437373169107428777991),(1176,114852565098911131306205244),(1177,14020097521899533074492),(1178,299616552193046385068060434461),(1179,1013429776952729684),(1180,37783212016539602115731488),(1182,5172638446277990141194655717916862),(1183,11437512807084491972649),(1184,89464680079549715785760804),(1185,37781330218939061262123040),(1190,1950123513998663730),(1196,140203907670214),(1203,8523409190181498421300),(1204,1724943532630138930),(1210,1639378441399410732),(1216,11806353092076257116189),(1217,38388006990255492161749023),(1223,139104395755684),(1228,1085495068646211720),(1229,38388006990255492161773599),(1235,14610298723676822274079),(1241,38388007003766291043885087),(1243,11437553330685045284895),(1245,314474553264218049226603929629),(1247,299617157098853693286393544736),(1248,1711436585126035507),(1249,1116968032187777040),(1251,123314344747336099095494722),(1253,1116972980930379896),(1255,132506252263593),(1256,96718677764131257546350633),(1257,8855473082259450224692),(1262,869298094323564692),(1270,140204712001632),(1277,139104394936384),(1283,98967322140813),(1289,11363757328498919055401),(1291,11806208975238309740589),(1293,2150173131189928875084353894891550),(1295,140204711870528),(1302,11806208974138932191261),(1303,8855473083358559150134),(1304,123153423196244),(1305,15034138745),(1306,123159664599125),(1307,14093884498192558907423),(1308,118209580662836),(1309,7084369465202650300469),(1310,1148536116574019782),(1311,886458764233252442975060287526),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,14056855885013754445856),(1316,419247152002633912475140212972383449022470),(1317,1071984270166614182),(1318,14093884498193834369086),(1319,544759511306613043529272934545),(1320,8302039254097393516596),(1321,115463853326544816277274679),(1322,1544804497485185079),(1323,1396180759832092725),(1324,3383679),(1325,1139530566855147724),(1326,314474553264204533479919493149),(1327,38388006850642804872568861),(1328,8859058206),(1329,623996137740767002339090776239),(1330,101712879157288),(1331,130300450308180),(1332,139104931807296),(1333,136897519943744),(1334,1724945185656176744),(1335,9150598493085333971064),(1336,8855148793948214386743),(1337,314474552489432272435614580767),(1338,140204443664448),(1339,69277555032128),(1340,968354193227153462),(1341,314466089898014505589604278304),(1342,111225640025578959729721392),(1343,1085495067438268552),(1344,1139544862318411972),(1345,11400551742402673942569),(1346,36572293687334791633207316),(1347,3416405),(1348,128105990062120),(1349,127557309087879),(1350,15503909030),(1351,314471831225602389870454898708),(1352,14130642861308592652320),(1353,1085495068646228104),(1354,102763159193687218027266068),(1355,2629943),(1356,14056991010045139886135),(1357,1108010317802823878),(1358,1112492474403037332),(1359,124826276857169123924820030),(1360,11363739315200122454036),(1361,11474726029915203174432),(1362,3023207),(1363,136905640345652),(1364,1135044010395533352),(1365,626467785767262819102820999301),(1366,262470492037476332793191841836),(1367,9002857885867424587923),(1368,136904298635433),(1369,968383332164452484),(1370,1144014365272825887),(1371,10671390774),(1372,139654620700759),(1373,81919253839900),(1374,127557107761288),(1375,3416373),(1376,16711999703),(1377,14352044306644888551455),(1378,11437553347727475490847),(1379,15348154987920413311017),(1380,38388006850631808615448607),(1381,11806488200064943783967),(1382,1693481561117081716),(1383,3449209),(1384,3088705),(1385,981897982156251301),(1386,2454463750954141672437497559515153),(1387,3383655),(1388,1144051206965936168),(1389,14093884494344469831742),(1390,9335052421375286984858),(1391,1008908029410410536),(1392,4464391319254735290388),(1393,114362497933417),(1394,14429487134),(1395,8859074590),(1396,1144015470958985270),(1397,11806488200064071442464),(1398,2039991),(1399,3121461),(1400,4686036011203080978492),(1401,11400650854583918886972),(1402,7261870196599025378302320429162534),(1403,1139547609284395072),(1404,9187442366310708060189),(1405,1099005867594719269),(1406,314474553079777614144219832368),(1407,2576175539735826751410799137669158),(1408,74357498236005667501949096),(1409,1044962120432017574),(1410,1099005867595538637),(1411,136901613486132),(1412,136901613240372),(1413,74357940935341589365407891),(1414,11437553318590417354790),(1415,136905708339384),(1416,136897654063168),(1417,76171182117835839548760197),(1418,3121473),(1419,38387564200847577683779625),(1420,309521886338902304169849667620),(1421,101165606961285),(1422,1860051520981450790),(1423,37783433305389451108974621),(1424,77078097897519443577815218),(1425,11363716812595618291732),(1426,9298239969427482157161),(1427,2271904730338006202848682145497134),(1428,36573843348948821488345117),(1429,11806488217657465503775),(1430,38387896201690914952200230),(1431,1144046262788169905),(1432,76171329727821077353693380),(1433,76171329727821077689237637),(1434,139652406214782),(1435,11363716799950899028004),(1436,15385147574505182167100),(1437,98966516703367),(1438,106115020169378),(1439,76473634987712128386293907),(1440,11437512784544503603238),(1441,11437553318590417379366),(1442,103366375415977),(1443,1950123513998663733),(1444,14093884494345342033979),(1445,14020097521899533074524),(1446,1099005867595431973),(1447,13872514559911377379369),(1448,9298240003512342618217),(1449,14020097521899197399100),(1450,38388006895662307465281567),(1451,16712007863),(1452,1396163716931960851),(1453,287221736446443471758726299680),(1454,287221736446443471758726266900),(1455,1396163717401862197),(1456,11437373174605322436639),(1457,309521886338974364513270726688),(1458,134705074331846),(1459,1044962122311065735),(1460,828762948898160788),(1461,8855473070164419616798),(1462,623988277804270927761212940436),(1463,1144046262788087982),(1464,277331515939624790701357154348),(1465,103364630306956),(1466,3547447),(1467,12953493637),(1468,7748358370276404975144018973212782),(1469,869298644079460514),(1470,851279847053607069),(1471,101167217647749),(1472,140204443664496),(1473,1148541614467727558),(1474,139650191532151),(1475,1724948479962562591),(1476,287221736446443472858439221268),(1477,995397782834733202),(1478,314474553190408551085203972127),(1479,314474552304843223513463832608),(1480,15385147574505182167132),(1481,292173496603584993958035767328),(1482,114361021636748),(1483,1878069769794920477),(1484,111225344855152483302383633),(1485,93696104744499372399837215),(1486,117659958976631),(1487,38388006895662307666608159),(1488,14020088513050473570349),(1489,106114214830213),(1490,12349415572),(1491,16711491732),(1492,11806479192864883712017),(1493,7084252354570109820981),(1494,136905708339381),(1495,136904701411492),(1496,828761849185075333),(1497,35062058781549237465686036),(1498,2398355982998929981472),(1499,1013430876867526815),(1500,1067480668794552456),(1501,136905372655799),(1502,38388006751547119590703133),(1503,9298280543609596903526),(1504,14093884496544566927454),(1505,2576175540341064627155384631164976),(1506,3137895),(1507,136904701427878),(1508,5172588922931881048809895034667170),(1509,1085495068646211729),(1510,1108009218089869510),(1511,3651220003732659028513435479777312),(1512,136903157923976),(1513,136905574113464),(1514,2576128492272046993798201285656620),(1515,314470321470415540720478142508),(1516,2393604140929220606014768808468521),(1517,14020390286112150470763),(1518,14093884496544566927422),(1519,1098979476296319109),(1520,14093884498192089145375),(1521,12618104422856248574003),(1522,136353804632183),(1523,134156593717453),(1524,114852565098911130903347229),(1525,12349317253),(1526,9372081014208897974367),(1527,1148544913002610895),(1528,16711999672),(1529,8523251547150365376687),(1530,1315079681447600137),(1531,16912425077),(1532,1080990362929848404),(1533,1022420481855627428),(1534,1022418282630906004),(1535,11437512807084491948073),(1536,14093884496542821785631),(1537,136353804714048),(1538,2576145825245948775514051426123793),(1539,1044962121102721159),(1540,117659959279749),(1541,2576145825245690521095919175467039),(1542,111225861386506744800010288),(1543,9408965512753543241791),(1544,1080943079768596521),(1545,2576175540340363448195508410384416),(1546,96718751334932020552007711),(1547,8892344050210917417096),(1548,1085494518890414216),(1549,792725353370058887),(1550,1032478869355459468289835941907),(1551,981902929958592674),(1552,14093884498194169970750),(1553,810733703222796349),(1554,9297978754048064987190),(1555,1130537662727880868),(1556,14093884498192089202719),(1557,14093884496545103724606),(1558,287228385649131817761157406740),(1559,3568273057008844520987282489614878585668354080),(1560,115457101795695841048535087),(1561,9187577530382676279429),(1562,14020592917858610585653),(1563,11806425149670160670752),(1564,8744625990132632584365),(1565,15570878597),(1566,76473782561670216627486877),(1567,1396163717401862163),(1568,77078171589914098054824056),(1569,108313439338637),(1570,13577312602188096593959),(1571,8194385665763478767783038652121132),(1572,140202162667727),(1573,981897982156210240),(1574,51513588722093454341494791137673920548),(1575,936845490053587077),(1576,140203907670182),(1577,932341889620869256),(1578,11806425149670294814737),(1579,108202919607636518030991401),(1580,1711506404651393084),(1581,14020088509750529458235),(1582,9408965508355497582782),(1583,14093884496544902029359),(1584,100617462030484),(1585,1071984270166909094),(1586,1148554810352263394),(1587,106114952658996),(1588,127557308653639),(1589,1099005317839356037),(1590,14020088509750529499195),(1591,11437841578103627202598),(1592,118209580007454),(1593,15973802199),(1594,123159731798112),(1595,108312969494662),(1596,11806479192865621934111),(1597,1134987379305578550),(1598,4685765761687045447728),(1599,314474553374930038865783070751),(1600,14093884494345342009403),(1601,127008694296791),(1602,98962556772404),(1603,981899629007347752),(1604,981902380337037398),(1605,9408947493957323702462),(1606,1117025212765765648),(1607,933445177517486532621052477519),(1608,136350716928040),(1609,38387453479834795660148768),(1610,9335169515514481582200),(1611,15938558905564990767164),(1612,1860056471401144375),(1613,11843381719552337100862),(1614,1085494518219407496),(1615,1117025213370474616),(1616,314474553190408538990576066592),(1617,1396185707164516383),(1618,15237582609869884022815),(1619,122408425186410819356295234),(1620,14093884496544365289527),(1621,140203907670231),(1622,314471831225579870772470718484),(1623,1099008065612054692),(1624,9297978721614351212598),(1625,139104395624500),(1626,108202698242201285109932073),(1627,2150098842696874520912291057254404),(1628,314473344264642967556124303377),(1629,623994323909180582197724250245),(1630,127557107327109),(1631,14093884491596093415511),(1632,1044949476047986823),(1633,1044948926292172936),(1634,11806425149670295044137),(1635,609136625549358428175966994566),(1636,72544109475047531231707272),(1637,72544109475056877080543368),(1638,139103657705574),(1639,2576128491667288936085707345477676),(1640,31132238211059700178690080),(1641,2398324453952576552991),(1642,14093884498194169970782),(1643,1139510768799842358),(1644,1144046262788169902),(1645,11437445232199360462895),(1646,1080969476235993256),(1647,140202431144134),(1648,2810193379223327501449403193428927710568456223),(1649,14020088513050138124341),(1650,932341890560434312),(1651,12349243537),(1652,1035950524204638342),(1653,101167217574021),(1654,12349513861),(1655,828754701083639848),(1657,2576128490155799620174094440783916),(1658,101165607035013),(1659,1108018014988288207),(1660,111225344855152483302244369),(1662,16712122552),(1663,14093884491596093440062),(1664,6789217063027317309480),(1665,119860593524820),(1666,12349243527),(1667,135805256892580),(1670,1099010816069132452),(1671,136905037242564),(1672,139648648118398),(1673,136905171460193),(1674,12080586869),(1675,314474553374993101358751350876),(1676,1148545463832297679),(1677,136897520074836),(1678,99515802632276),(1679,86321663098964),(1680,2474746160557239841457292339200020),(1681,314473646016437487651898409001),(1682,115457101809195093984813111),(1683,11363757332347545362452),(1684,35665710034617308832743456),(1685,1080990362929848399),(1686,990895282651799685),(1687,123709958094993),(1688,1144046262788145329),(1689,1116979029250982008),(1690,103366241099924),(1691,1139543212446990500),(1692,123709689569413),(1693,8560325195772399239301),(1695,117659824758836),(1696,123709823836367),(1697,8855473069064907989020),(1698,8560329705974398263431),(1699,1044962121572974728),(1700,114362497958021),(1701,2535600817613557656686692804059165),(1702,93091568137790504300855325),(1703,8855473088856117289024),(1704,136905708437673),(1705,132506252460252),(1706,9408884439714182652111),(1707,16711999669),(1708,13245334237813953413158),(1709,8560158541697680457863),(1710,93091568047714663261249556),(1711,1044962120297414791),(1712,136347495702615),(1714,11363716799950899027988),(1715,123709957972125),(1716,11806208975238309601309),(1717,1855549574849921128),(1718,16175079557),(1720,1139534415481462938),(1721,15033884793),(1722,11806488200064943972400),(1723,9408852908469007302810),(1724,123709689569415),(1725,12282404997),(1726,13960265861),(1727,1013431975909367965),(1728,114362498449541),(1729,1396185707835744309),(1730,1135039063399170237),(1731,981897982156111924),(1732,711647912471830561),(1733,130307229204685),(1734,14905446628856175190060),(1735,14020088513049064284205),(1736,35665710025607360463233053),(1737,15385147558008279416877),(1738,131957436235919),(1739,1139547609284608086),(1740,132505782591621),(1741,445696197539180343057958993949),(1742,1855518784765788208),(1743,539804123523457941504101761078),(1744,8892344050210917433480),(1745,11363577191111095369757),(1746,1697921934396112934),(1747,16711999681),(1748,314473344264642967556124303389),(1749,1400686012485501032),(1750,1135026966690889852),(1752,5172633493308612027649046307135642),(1754,136903627546793),(1755,38388006873149807557795872),(1756,1035947774888738918),(1757,16711868600),(1758,140200685469792),(1759,458092220625200901102061748255),(1760,36574359997418663529865269),(1761,1697921934865915954),(1762,12349235336),(1763,14020088509751603486811),(1764,11437445230550093045801),(1765,7932910669453532586036),(1766,8265123243004034752597),(1767,981897982156013608),(1768,1396172513494884393),(1769,309519165997544756919495245870),(1770,1071984270166769703),(1771,89464975227449398050234376),(1773,14093884498193834369118),(1774,4686036011203080994878),(1775,11806425149670295044141),(1776,15089914069593136472110),(1777,990895282651873413),(1779,127557309087889),(1781,2576165636820860997555478229082153),(1782,38388007003775087808012329),(1783,11806479219254303899693),(1784,13577312605488242360365),(1785,933444573054567718107344601165),(1786,14905541226988472623148),(1787,59243416400319521383055493),(1788,14020088505352482988085),(1789,8855405528265039667252),(1790,3568538478916091037698768639644746277009375238),(1791,14905446628856040955950),(1792,6198808639032118452264),(1793,139104395132992),(1794,990895282651824275),(1795,9371765736939972976680),(1796,869299743725289634),(1797,111225344837137533896097839),(1798,869294245227544712),(1799,115457101795695841719599151),(1800,945882908765622199109221318703),(1801,111225861386506744799698991),(1802,63473212919793457863606151971569352748),(1803,12148088989),(1804,1121520014555381884),(1805,1013422629388877957),(1806,136350113235064),(1808,6936754980772325261445),(1810,6789217066326187851933),(1811,101165002113040),(1812,1035927981732978822),(1813,3023169),(1815,9335151507164628492452),(1816,136348301197342),(1818,172884213733441533455185132102504478523436),(1819,623995533130310265680986349732),(1820,1013431426018943123),(1822,9408956494009484279928),(1823,1121528263711113328),(1824,1121528257067221088),(1827,16711999657),(1828,574473698252265855907775185030),(1830,2535563671855448907461402672087084),(1831,11437373174605322559519),(1832,126456051982423),(1833,17614360195764928077432756408097587204),(1834,16711999671),(1835,111225344864159682556985361),(1836,11806425167262682431505),(1837,7181353014),(1838,115457101755155197461012511),(1839,105563787657280),(1840,1139547610358268000),(1841,864792295672897600),(1842,1013424827337719824),(1843,132506654990502),(1844,1715937986401435752),(1845,21103786620225480697445307646606786604),(1846,136349240860792),(1847,127558516908165),(1848,8855247895680609230900),(1851,124826276857169123925016614),(1852,1396172513025081382),(1853,413521845775871021164353986589),(1855,73753182904654541010378920),(1856,9335151509363181977757),(1857,594274090083926928477748560008),(1858,15827698258648691277843),(1859,140203907670151),(1860,37480722203630075017445420),(1861,139101979517073),(1863,74357129229031411410845828),(1865,14093884498194371297374),(1866,11363739317949035880468),(1867,111225861422538290866479152),(1869,136905574121655),(1870,115457101755155196991250463),(1871,1121520012743393308),(1872,657599221734514785),(1873,139102583701558),(1874,98966717513780),(1876,1135044003617439840),(1877,604170356437490911234453151805),(1878,4685909879623765975069),(1880,4686035998006323879967),(1881,11806479192865823432752),(1882,314474553079777614144354091049),(1883,139103254085719),(1885,127558852304982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613037 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33c64ca80f3120d 0x15b453583850716 0x2efa67dc74d1456 0x3e463d8bed162e) (w 0x2aa4007800701e2 0x28ac2b68ea914d6 0x2fb458b400f8e9a 0x205450680eb01de)) (q (w 0x29ac5548ced17a6 0x1d34515856d1d52 0x2f7a007c315001e 0x3c4ca8e190562) (w 0x3e3798aa7062a 0x13b2091ccfb0246 0x241c5f6838b17d6 0x3cc18480fb1c32))) (q (q (w 0x3aa4141874d1456 0x3c554856d14d6 0x131c63488be89db 0x27cc4838bed0992) (w 0x20540358892954f 0x17ac55380f101d6 0x1b4409189f3094e 0x1fac4118aa9070a)) (q (w 0x26546c18a410fee 0x1d34515800f09da 0x4d2411c56d14d6 0x20c7418155042e) (w 0x38445f851100ca 0x241c40a84c919c2 0x208c07a80f901de 0x290419c887f0fee)))) (q (q (q (w 0x26541c28d8318fa 0x1d8c0f0800f09da 0xa0c3a68a2b0ece 0x2aa42b68a6b1d52) (w 0x182c090400f8246 0x6fc368828308f2 0x562090c5c70c4a 0x1a842c8412381b6)) (q (w 0x3e00789e2826b 0x28fa23cc5c71819 0x21f44388b7515ae 0x208e6b38c1e89db) (w 0x21fe093851109e1 0x6ac1af828d0409 0x1344513428d8616 0x133c500430b801e))) (q (q (w 0xa140b3430b8616 0x36c20b3c1f303e2 0x1db20f9c70d024e 0x176c201435f8db2) (w 0x2cdc1a08aa09127 0xc2c4f143418d5e 0x280426a89e2947f 0x283451f89f306b6)) (q (w 0x2a9e4af8b250b92 0x205607c80ef1029 0x15341f984710b81 0x6fc051888d141a) (w 0xb8c24e8083036e 0x21f42648b75117e 0x257c55386ef0ce2 0x1ab426a8a011c2e))))) (q (q (q (q (w 0x205403580f90d96 0x27cc07a89070706 0x1662554c9e30616 0x2dd417182e7055e) (w 0x24d443e834d067a 0x257c55386ef0ce2 0xe0c36589cd1432 0xc44675433d82ea)) (q (w 0x1ac55488e5067a 0x3d440a89070036 0x278c356830b13e6 0xd36345869e867b) (w 0x205234fc39514a5 0x278c18589f316ee 0x3ec19e8994939b 0xc2c4f989cd135a))) (q (q (w 0x33b440a433d93c6 0x27cc19e8a27062a 0x132219ec9e30616 0xe0c36586ef15a2) (w 0xfde1fb8410939b 0x1254439864f1721 0x1bf42d68951169e 0xe544938e0d13ea)) (q (w 0x179c4f74a5393ea 0x1d844f9850914a6 0x13c4c384110b86 0x11d44f380f715ce) (w 0x1ab407188d7133e 0x394418806113aa 0x33cc1734a5381ba 0x27a2553c6850952)))) (q (q (q (w 0x7441494aa9807a 0x25bc3aa89648527 0x2c961438ba895a3 0x2d2a5c8c3fd1981) (w 0x13c17f4ba989e6 0x16aa5dfcbeb1b8a 0x34a25f6c6290376 0x1852606c33f055a)) (q (w 0x328230ac6b10a12 0x1b42094c698a12 0x1ae46a8406d87ca 0x1122660c6dd18f7) (w 0x11ba670c89d1002 0x319c4b283850582 0x25c40df86f30dda 0x36ec5848aed115a))) (q (q (w 0x36fa379ccc1128a 0x259407a88ef02fa 0x5a44b786ed18ce 0x2bb445689711b76) (w 0x319e3a589771982 0x319c4be8dcb0de5 0x334a379c16912de 0xf52633c1bf02fa)) (q (w 0x2cc43938241087e 0x34921eacbaf1a1e 0x32144b74b3199c2 0x5a6379896d02d2) (w 0x1a9a379c3851301 0x34fa353c0c9018e 0x25be0b4897901f6 0x25ea642c169096d)))))) (q (q (q (q (q (w 0x3d425b4cc180ba 0x5a426b897899a7 0x33861c0879489af 0x135a675c1b71519) (w 0x308c6344cf38ea2 0x25f44b7896312d6 0x25e435588cb19e6 0x13447524c2382d2)) (q (w 0x308c0ba88ef12d6 0x308e465816912f2 0x14445288823139d 0x308c26b89110a2e) (w 0x1602528ccb312f6 0x126c4e784cb8996 0x25e469f84d714a2 0xb824e7c96502d2))) (q (q (w 0x1b2c4b98a390036 0x5a44bc896f12c6 0x291443e8b751002 0xb8602e897b10e6) (w 0x1bbc2e4835b12e1 0x3454268896d05c2 0x135c4b186cb12d6 0x25e4679897d12de)) (q (w 0x25944e7894502d2 0x2b52170c4d70ed2 0x2516365838302f2 0x25c6642896709ad) (w 0x31c24b9c49d09ad 0x2b444b988a7128a 0x25f464284d70ada 0x25bc4b189710902)))) (q (q (q (w 0x25e417089770d56 0x1b4738497182d2 0x3e46cd88410b86 0xb840b489791196) (w 0x232e642896b01de 0x28f45b286210269 0xc7c14a81fd0402 0x223408880b308d6)) (q (w 0x210403280e10106 0x145c28880f91b0e 0x5a407785811196 0x135c2a782e112de) (w 0x259438a897d190a 0x25c426b897d0eaa 0x153c4b88580826b 0x7f626b897d190a))) (q (q (w 0x2512100c9711195 0x3d401488ef0b86 0x144407c8c1f1082 0x244407782010a2e) (w 0xb844bb896f12c6 0x25c40b489790d56 0x135c0fe8135114e 0x135c2b68ad1190a)) (q (w 0x37ea09accc112fa 0x25e469f813505c2 0x66427541fd82d2 0x35144b3856300da) (w 0x25ac268896d0dce 0x25e42e18e710b0e 0x1cb417084d702d2 0x334c477406d826a))))) (q (q (q (q (w 0x1b40ccc495072a 0x258c0fe8cc1026a 0x1b60b4897912de 0x1b44e984810331) (w 0x25e4170896f12c6 0x1b609a8cc102d2 0x11d43278ba90b01 0x1b41fc84b683fb)) (q (w 0x6644bd406d82d2 0x274c4b7896300ba 0xb840368481026a 0x2b9a02ec16912f2) (w 0x1b6186815f16fe 0x11d40568c430819 0x33fc44d88390af2 0x2f4c1d789ef13d2))) (q (q (w 0x3dc024804f0eca 0x5dc3a789f50a5a 0x279c036850111f6 0x38c46b86bb061a) (w 0x16c072883113aa 0x4d63b3837901ba 0x5dc539847517a1 0x141403688fb009e)) (q (w 0x261c4fa833d13ce 0x6443a7875b0ece 0x38c46b805b026a 0x16e06e80e51062) (w 0x1b144ea86ad0ddd 0x1846bc841080db 0x27a426c83fd0baa 0x18ac31686251ba6)))) (q (q (q (w 0x294c32e4135936a 0x39441883b1026a 0x9c42b6872d01ba 0x29145a5887910c6) (w 0x2754284806d10e6 0xd144f780e311ae 0x1b44398a450ed2 0x235c4ea85090d5a)) (q (w 0xce45bc416981c6 0x29145a5871d026a 0x142436286ad10e6 0xd1209ac6fd13aa) (w 0x1b44398135148a 0x394418830d02d2 0x275428486ad01ba 0xa32036c0e311ae))) (q (q (w 0x17144a889e903a6 0x4d649385c30b96 0x27543568a6d00d9 0x39441881350d8a) (w 0x1d8419e406d81ba 0x1da44f7406d80da 0x35ec3da406d80da 0x2f943638aa8826b)) (q (w 0x1bf458f416993e2 0x2dd43e18c4c8333 0xd5c74a42018372 0x17214ac0d3051b) (w 0x115c2d442e196f6 0xdae1b5805c875f 0x115e2a485531911 0xe140df87c1108d))))))) (q (q (q (q (q (q (w 0x161c2e882f888d7 0x120628089e285f3 0x12de2b6807d17a5 0x116c5568e0f16e1) (w 0x310226bc2dd0e62 0xf402e464f8abe 0x1aee1578cb6807b 0x27bc3e0c4cf13bd)) (q (w 0xc6c3b389fd1b76 0x3ac17f48418eca 0x28fc4f948a781e2 0x284c5778d8e9197) (w 0x244613281de91df 0x277a346c68d1049 0x152c43f496386ca 0x70c126825a90ff))) (q (q (w 0x9361c982530c62 0x210451084d513bd 0x96e553886884a7 0x295c17482511ca5) (w 0x295a128c2a70d96 0x259636580f514e2 0x2bca4b3c75513f9 0x277c470829506ae)) (q (w 0x25ae35784f30a22 0xa541ab850915e5 0x13b4377496d8d5e 0x256c04c896f837e) (w 0xfa43658bbf062e 0x25b44ef49719412 0x10244b888e112e7 0x1abc2a3896b0b02)))) (q (q (q (w 0x10263b08a2307f2 0x31fa4b5c6fd12e5 0x154403a89030132 0x23846b389710a46) (w 0x1bf42048c1f12d6 0xfe45118967144a 0x27f435781d50ec2 0x27bc26889de8813)) (q (w 0x1bba204c4090aa3 0x2fac43883170132 0x25ac17f8a4111c2 0x3bc512839505ce) (w 0x337c511890301f2 0x27bc3b080f51906 0x1abc36589df09a2 0x2b8c3774967854e))) (q (q (w 0x192c00688710906 0x3bc4b282ff1482 0x3d435786cb01f2 0x289437e896d11c2) (w 0x27bc3b08dbd1446 0x27f4204896709a2 0x2104510825313be 0x3bc07c82fe8813)) (q (w 0xbfa4b3cced12cb 0x259c2a8496b9a0a 0x2884204805d061a 0xc344b344099082) (w 0x94e12989fc92e3 0x28a4b9c2ab1839 0x3fc17f49778106 0x17bc5894107820e))))) (q (q (q (q (w 0xc042f1829292f3 0x264407d85508527 0xc064208a210812 0xa2204ce691265) (w 0x10222a8c5db07f2 0x27a2499c6af06ae 0x386a4bdc6c90d8e 0x1c03589991126)) (q (w 0x27d2449c3e3083a 0x25f62d689f31a2e 0x27d44e7c4d113c9 0x28e63b4830093a7) (w 0x28fe46b84d111a9 0x294664484d11a05 0x2762529c5db1d75 0x2ab2536c9e909a2))) (q (q (w 0xb0a43bcb7110ee 0xe5c55642318462 0x141446a4a71871e 0x13444eb4a7389fe) (w 0x2aa675b89e6954f 0x261c568c4cf1309 0x2a2c0ed4ae39312 0x50c3838b6f19b2)) (q (w 0x1d8c2e985870db6 0x1c4c0ad47078e9a 0x10842238d8b0ad6 0x1aa40c78621083a) (w 0x1f4383821306ea 0x1d8c3b3874d12fe 0x1ae436d8ae30ada 0x391c5f885d30b0e)))) (q (q (q (w 0x56c15e8b0882b7 0x2c54671415b97e2 0x22b40ad43759d66 0x22b4751415b9c8e) (w 0x5a0adc15b1c8e 0xf94393456b9616 0x1aa2389c58707f2 0x39540ad4a8b8c42)) (q (w 0x2b8e3408ce282b7 0x332a579c00f1401 0xfe435084cd021e 0x2f4a585c6db104a) (w 0xd3c3e7468d8d1a 0x2de60ba88d2963f 0x235a571cae3058d 0x2fca5bdc8d506ca))) (q (q (w 0x19405b439d873a 0x2ea60888d0501da 0x325e8cb8b02a9 0x280a5f9c5170a22) (w 0x199466c4c1d899e 0x9a40228c238822 0x56c16f8bc700a6 0x43412342698b0e)) (q (w 0x84c54586a90a2e 0x161c67e8707096e 0x1d9c4d787630d72 0x1b6c2ef84cf1406) (w 0x391c6ab89f506ca 0x280a25bc15b05be 0x355c02e4c418ec6 0x7ec0e68c229887)))))) (q (q (q (q (q (w 0xe7c67e88ad151a 0x1b6c25b85df07f2 0x7ee4f2815b05be 0x30321cfc34b1a4d) (w 0x1e4420844b786f6 0x279a3c8c40f0b76 0xe1409e4c0d8ece 0x1ad43ff8b529847)) (q (w 0x2dbc1344c4d8696 0x56c16f86db0286 0x2dc20a1c5d30b0e 0xb8a107cb27041e) (w 0xb7c03182e70d76 0x14c20e85b28d77 0x123c1f08baf036a 0x1c1c109808f1516))) (q (q (w 0x177c5d686b90b0e 0x1d8c0ad82df0db6 0x26844798a6901ea 0x56c0fd8385072a) (w 0x22c11e85b2811f 0x3ac31a83e51666 0x2fc4029828f021e 0xb7c35c85870ba6)) (q (w 0x1f407a80f102b6 0x268415e8bf1053e 0x8f63a5874311fa 0x1d344d083831886) (w 0x64723815b011e 0x22b44f3408f9b4e 0x3acc3fb8a411c9e 0x1743a18af3047a)))) (q (q (q (w 0x27f41418bf1062a 0x254c4d082df0e96 0x369c047801902b6 0x19343b6423d9c8e) (w 0x8f46d38a698e2a 0x77615381dc9667 0x136c21c845b041d 0x1c6c107c46f0e62)) (q (w 0x774447889d16a6 0x166c5d6805d0d66 0x23c16f80630db6 0x1b44723895313f2) (w 0x369c4d086fd02b6 0x27f42ec823d03f6 0x2eb402e4b6f9666 0x17645b7834b18d3))) (q (q (w 0x268436d8b3313fa 0x11947414b339b4e 0x11545c5821719ba 0x20c289851b02aa) (w 0x23f426488b51a5a 0x43c07a8c7501de 0x23644a989a1021a 0x2eb437c805d0692)) (q (w 0x279c19c86b70db6 0x1d5c52087f71d6e 0x30ca232c5d31342 0x360c173805d054a) (w 0x279c23286d118ea 0x56c0fd83391d6e 0x172232c9a10d6e 0x56c36d8bad18fa))))) (q (q (q (q (w 0x27f414185d303f6 0x254c4d084650eae 0x391c11e8b3315e6 0x338a11ec08f1b4e) (w 0x22745a98c59041e 0x1b4437e81dd111e 0x1acc1a582df00c6 0x11963a681fa841f)) (q (w 0x2bcc0ad859b041e 0x2cce047823d0eb2 0x2ccc5b7c76312b5 0x2cce6218e47047a) (w 0x174c2c88b6d00f9 0x182c27986b90b0e 0xd2c37e8ce30e3a 0x2bcc18a805d0d66))) (q (q (w 0xd2c09e80cb0ffe 0x56c5f8831500ba 0x8f43ac8af31666 0x23e7238da7011e) (w 0x4f6153867705cd 0x23e11e808f08c9 0x233c0da803116d9 0x110c223819d175e)) (q (w 0x84c3548a8b0c16 0xaf438a82df0e0e 0x161c35c815b054e 0x23c4ce87630ba6) (w 0x6766d3823d1c8e 0x8f40ce86fd08c9 0x67440b8bf0833b 0x23e0478a6b011e)))) (q (q (q (w 0x6764cf83651339 0x56c16f89ad115a 0x1cb43b642139c8e 0x84c38a823d8ada) (w 0x2eb41ea4213811e 0x161c35c86db0bbe 0x111e267899c87ab 0x312a232c99f011e)) (q (w 0x28f466f8de70926 0x20941fc8b0b0d42 0x7ec23285df0d1a 0x391c0ad82df0426) (w 0x2f9a109c08f0ada 0x267a249c2130d72 0x19946ea4447888e 0x43c4798c9d16aa))) (q (q (w 0x1a3435084cd0ab6 0xb7c36d882507f2 0x1d5c4d68493011e 0x174153874b03f6) (w 0x84c2ec846510ae 0x84e6d3815b1c8e 0x39fa232c6b31885 0xe1410744938476)) (q (w 0x8fc330818e8ab7 0x161c35c86db175a 0x11c603423f8ba6 0x331c07583d88bb3) (w 0x56c16f86db0bb2 0x84c1d880191c8e 0x16ca330c5d30b0e 0x331c1fa868d87ca)))))))) (q (q (q (q (q (q (q (w 0x161c2e98661000e 0x391c0ad82df0db6 0x1aa640c805c8cc3 0x2dd40ee892f0bd1) (w 0xa9c36b82df00c6 0x23c3328d128bd3 0xf542028b008ccb 0x174c68984630cca)) (q (w 0xb7c36d86610b0e 0x1c540478e4702b6 0x2f1c60d8cc88cc3 0x161c36d804707fa) (w 0x393c37d46658ba6 0x1bee4008b750782 0x1fe44818c3711d9 0x66c5ad88dd0706))) (q (q (w 0x223c6fc860b0b22 0x2bc2798d890df6 0x11c420284070e4a 0x124c332805305fe) (w 0xf541f083e51516 0x1cfc39d82a70696 0x1db405a805d053e 0x1b6c5e9823f175a)) (q (w 0x15b4723815b05be 0x1ae410987150762 0x23c68985d30b0e 0x3ac410788ec80a7) (w 0x7ec1c28d5700ba 0x161c029864d18ca 0x23c723815b0b36 0x119433087150426)))) (q (q (q (w 0xf541f28ae680a7 0xec42b6876d053e 0x23c1098e470e2a 0x156c0fd40af80a6) (w 0x56c2cd864d18ca 0x182c1ba41fb8e2a 0x66c5208591027a 0x5f44e889430fee)) (q (w 0x27bc05782830706 0x355c02e82a703f6 0x254435c85870ba6 0x23c723815b00a6) (w 0x341401140538426 0xc5407780e316fe 0x14e56080528047 0x232a057c7150ab5))) (q (q (w 0x2b04029813d8e86 0x83e52d8dac83f7 0x83c4298be70ed9 0x344c456826908d2) (w 0x56c16f86b90b0e 0xec4047856d1c8e 0x7ec2ef80530426 0x16c406182ba841f)) (q (w 0x8740ad82df0e12 0x2eb446587570286 0x14c36d820f0ba6 0x128a061ce4703f6) (w 0xf942d98a070156 0x12d443083db18d6 0x50c698826f0186 0x2eb41fe88cb0eae))))) (q (q (q (q (w 0x642b686db04d2 0x7ec0298e470762 0x83c21084270426 0x344c2e985870d72) (w 0x56c16f88ad011e 0x8c02e40539c8e 0x2741d481708047 0x5540428124811f)) (q (w 0x38e41ec409d811e 0x34e401440ab97e6 0xff4023840e8187 0x50e700895e808f) (w 0x56e021804d0f21 0x32a421c8dd3164d 0x291462c8b630912 0x1fe433a8a591932))) (q (q (w 0x36dc25b8d290fee 0x1b4416f80630776 0x25220fdc3850dfa 0xd4446b41438286) (w 0x4c409420f933e 0x145c71c85110427 0x84e00b8212843b 0x32a211fca9b1601)) (q (w 0x18ac6e942698fce 0x144c28d821284df 0xaee19d8b5c853f 0x360a15cc2b90ad5) (w 0x1c72134c6fd04d2 0x9c405943758686 0xf561a58c228753 0x1acc5b18afb1285)))) (q (q (q (w 0xe0c45c44058696 0x1c742848984880f 0x1bf45e08895148a 0x233451d89970d66) (w 0x4e402e898b1322 0x1d343b380531562 0x2762210c00f0a46 0x10b41c288db14ba)) (q (w 0x119602e86d100a6 0x291438e85091339 0x233c6ed8357112a 0x17435984651346) (w 0x3c37e876700a6 0x119621085231562 0x1fe42a58a2d1211 0x2304143813a88e3))) (q (q (w 0x2e5c238413b893a 0xf8423389e50426 0x1d409d84130822 0x239c1a88ab100ba) (w 0x17dc3a68465135e 0x4ee210800f0ece 0x2ef45a98141058d 0x11961a886b3054e)) (q (w 0x1194233cab100b9 0x227444a8787148a 0x26a451288e108de 0x1d343b384210276) (w 0x234209dc00f0a46 0x1d418e8bbf0afa 0x234209dc13b0bee 0x172210c075177e)))))) (q (q (q (q (q (w 0x10cc21444659c2e 0x4ea219c6590cbe 0x119a09dc7630eb2 0x5e4602446f885a) (w 0x12741c5853f1152 0x3a455b842111e2 0x19342fb8ba71b8a 0x36ec4c38075063a)) (q (w 0xaf41a581391626 0xc74007864d0bee 0x11be007846f08ce 0x297c47f8ced114d) (w 0x11946da88db13d2 0x11c618e805300ba 0x27a2249c0cb1749 0x36ec47f898b185a))) (q (q (w 0x17dc5f588a7115e 0x14c18e849300ea 0x262c07d845e8927 0x2cec0748d830066) (w 0x17dc0298ba71b8a 0x128e15e8075063a 0x128a25bc2871829 0x14245a9888f16ea)) (q (w 0x11c41a5849311b6 0x3c23789d90d62 0x17dc41680530eb2 0x25e4074446f8c9a) (w 0x1d43268ba71b8a 0xbb2238c2bd0eb2 0x2dd4431865d0b3e 0x225444c82710fde)))) (q (q (q (w 0xe5410584a7113a 0x1344cf82a717c2 0xbfc6dd897f11e6 0x371423a8865114e) (w 0x1934238842117d6 0x14c4d186250d9a 0x267435886fd00ea 0x15b42fb8a6b0ece)) (q (w 0x1bb42378a6508ce 0x1d8c4d4442183c2 0x39240188e8e88cf 0x14c36e80fb01f2) (w 0x1d46e28ba70bee 0x393c4c8446f863a 0x11945f58b75115e 0x297c2da88e1113a))) (q (q (w 0x1d6400780750bee 0x11bc4f789df063a 0x3922232c7630276 0x3cc07888a70062) (w 0x1d45d384651206 0x17dc029831d0ec6 0x20b43b3842108ce 0xcc22f44218bee)) (q (w 0x14c07b88af08bf 0x2e22232c0750bee 0x230402e81790696 0x234455a849d1562) (w 0x20a4688804f1212 0x1ac43b389af0bee 0x37143ac800f13ca 0x2e9c065831d00ea))))) (q (q (q (q (w 0x1c22f400f932e 0x2e9c2378465001e 0x14c416842100ea 0x3e2fb813b0e9a) (w 0x22e209dc3df0981 0xe145ae4421870a 0x35e41fb445f854e 0x5ec2bc43f78426)) (q (w 0x20e414c84751166 0x13c44d8d5b0822 0xbfc2968a43009a 0x17dc6e288a715ce) (w 0x119603a87650e5a 0x22745ba8ac514c1 0x27544eb87d3054e 0x1192233cbf9130a))) (q (q (w 0x33f40a78dbb099e 0x261a232c4ff0632 0x36ec09c8465099e 0x260c47e44658632) (w 0x26244f382a7114e 0x53c465846708ca 0x36ec67e875b0d86 0x3c02983190eca)) (q (w 0x36ea18cc05d0272 0x1bb4267899f14ca 0xc644ce89a103c2 0x111c4d04319801e) (w 0x16443948d850eca 0x341c0fc869507c2 0xc4c6da81ab19fa 0x17dc00786b90632)))) (q (q (q (w 0xc4e0df8940801f 0xc664a9874d12c1 0x256a223c37b19c1 0x127424d88a5164a) (w 0x119e11d81b088cb 0x17415280e51031 0xeec6c182e70672 0x5f444e880116ea)) (q (w 0x381c476880d0fc6 0x3ec07a80ef128e 0x256c4a986cd0c4a 0x1d5c3ac894912c2) (w 0x25544af875b0e86 0x254a237c04f00a6 0xda402e447189aa 0x124e5ba8b4086d3))) (q (q (w 0x128e4a884cf129d 0x29943b389531b76 0x25722adc3b10dda 0x15f62ad856b89aa) (w 0x253a2d8c55b1921 0x254a2d9c95109a2 0x16c64b085b10eaa 0x25743b487db12a5)) (q (w 0x1da423845d38ab6 0x318a2efc55b12ba 0x170c11f46618bb6 0x191c23686e707f2) (w 0x156c4ae809918e6 0x8fe2d8872d0ba6 0x118c11f8029020d 0x2641fc8c730c8e))))))) (q (q (q (q (q (q (w 0x16c42e9872d0b86 0x30a083c55b12ba 0x13444a8423f9906 0x1516244854488db) (w 0x21c45ba8a5909d1 0x13a6368838510fa 0x2032332cbb711d9 0x3e46b686c381de)) (q (w 0x1354268895312a2 0x253c35686ef0132 0x24d236dc6d112ba 0x257c35589490286) (w 0x3d447646fb9192 0x22e42708dba8e0f 0x23b436a817d0706 0x257c07d80f5128e))) (q (q (w 0x252402989550dda 0x1acc3c0473b8ab6 0x38e071805c8e7f 0x101a251c73b0945) (w 0xad402e47818daa 0x1e463458c26856b 0x1f4e3168c5f0cb9 0x84a186c30d00b9)) (q (w 0x4dc31b814b1d16 0x18dc697854b0eba 0xdb402e414b826e 0x6960d2805c86db) (w 0x17218ac31500b9 0xb5c02e42d985b2 0xd9e1b3805c85af 0x17216dc2db00b9)))) (q (q (q (w 0x1b0402e42d385a6 0x39e073805c8d83 0x172074c2bd01d1 0x39402e40dd81ba) (w 0xc46188805c81cb 0x17217dc2fb00b9 0xac402e42fd85fa 0xb3e167805c8563)) (q (w 0x172159c2b300b9 0x6ac02e436186c2 0x6be0d7805c8357 0xc7a0d9c1b300b9) (w 0xaf40da431f857a 0xb46168805c836b 0x1721b8c37100b9 0x2df402e477f8efe))) (q (q (w 0x31e15e80c68fff 0x1721b7c36f00b9 0x2ec402e481397be 0x20665fd805c902f) (w 0x172412cbfd00b9 0x33b402e41918322 0x219669a805c905b 0x172456cd1d00b9)) (q (w 0x2da402e48af98c2 0x16fe2df805c9183 0x2cea468cb7f00b9 0x2ddc02e4941857a) (w 0x7e60fc805c9287 0x1724bccd7b00b9 0x49402e49839c1a 0x281e5a2805c824b))))) (q (q (q (q (w 0x17251dca9d00b9 0x389402e41938326 0x296e557805c947b 0x172535ce6300b9) (w 0x39bc02e41ef83de 0x1e0e3c1805c9517 0x17254dceab00b9 0x215c02e49dd93ba)) (q (w 0x55e15e815690af 0x2f6a54ec2bd179d 0x91402e4aaf857a 0x65e0cb805c848b) (w 0x172195c2bd0655 0x1fcc02e40df81be 0x91e15e82468fe7 0x17212ec25d00b9))) (q (q (w 0xd3402e433d867a 0xaf615e86a6869b 0x17209ac13500b9 0x1b402e46a792e2) (w 0x5a60b4805c80db 0x1724b3c96700b9 0x16c02e47a98f52 0xdce1b9805c80b7)) (q (w 0x1724b8cb3d00b9 0x27402e42f985f2 0x176680805c813b 0x2ac64f0805313b1) (w 0x135a55ac2a71a99 0x197c156860f0c1a 0x148c29c81fd05ce 0x2dd45228a5910c6)))) (q (q (q (w 0x21e41428ddd092a 0x172c43e887310e2 0x254421786fd1166 0x4445d288cb00e2) (w 0x27ac03683950ec2 0x261c5ce8ae7136a 0x1b6186882d0f6a 0x1b40fec75513a5)) (q (w 0x1e4459406d93de 0x29340398541072e 0x27a420180331782 0x3cc14987b511f6) (w 0x2b3c2178075174a 0x222407b87a714b2 0x1c744c3888f1106 0x14241ab80d312da))) (q (q (w 0x1bf435689b513d6 0xa4e5f587b480e7 0x172c15384ef13a5 0x1ab44f7806d0eaa) (w 0x2b9c1498987173a 0xab64a889d517d6 0x20c406d8ba50ed2 0x179c208440397d6)) (q (w 0x82226bc49b085f 0x29040cd8871159a 0x274c1ca8a5715c2 0x38c26b8755055a) (w 0x134021804f0196 0x261c57384031a0a 0x1ab45f58293173a 0x2504682404f93aa)))))) (q (q (q (q (q (w 0xe542e58dc08527 0x1ed45738951130e 0xab60888ba500d6 0x33a2201c76113e5) (w 0x147c206858107ea 0x1cc20e84270906 0x20c401987611196 0xa4c51f810b017a)) (q (w 0x16b44e982ad009e 0x1ab44f7806d0eaa 0x62a027c76913aa 0x2ab4254886917fe) (w 0x183438e83430f92 0x274c4be86fd0ee6 0x13cc10e844f0eaa 0x29145ba89b513d6))) (q (q (w 0x232c509887110e6 0x172c377887d0f0e 0x1ab45ce876913de 0x25441818987054e) (w 0x2754027830d062e 0x16042918c7e80db 0x1ce0b7848311f6 0x3224218818d04b5)) (q (w 0x1f3c47d862b0a96 0x15a446f8a3719aa 0x29644da89eb0a46 0x12e41ba410b8dfa) (w 0x189430684731ba6 0xa1432e865f0c56 0x84c23a88b309b2 0x42c6b385811a5e)))) (q (q (q (w 0x26d437e877300e6 0x21cc5228b7510e2 0x1e1c509887910c6 0x27bc2e586ef10fa) (w 0x1b40fe82a70d5a 0xc5c4a8830d1196 0x13c1818987173a 0x1b63b0876913aa)) (q (w 0x100a039c39514ad 0x21cc0368a3f172e 0x1da44f785cb0dde 0xc0c1868951173a) (w 0x2754356804f062e 0x1b62c38c6a809f 0x42e2a0853914e1 0x1cc416e845b1435))) (q (q (w 0x296439e418d8dfa 0x96e43c886310e2 0x286a149c0e11bed 0x2402156ce4d071e) (w 0x30e43104375871a 0x341c2c884431b0a 0x54c5ea44038d2a 0x275220ec6251bb6)) (q (w 0x109e06582c70d6a 0x371c1908c5f0451 0x29142048c8f0cb2 0x125443c886310e6) (w 0x37cc4388a5919aa 0x1bf435586c50dde 0x110e02789e68453 0x110c239c76713e1))))) (q (q (q (q (w 0x1abc1de444393ce 0x23e41b288fa877b 0x30dc39f87f88953 0x13be241883289af) (w 0xd86159836105b5 0x147e1c582871825 0x16522b4c50913c1 0x19dc10f473d904a)) (q (w 0x1e9e2958e76843f 0x1d02419c33f163d 0x19042f185c105ea 0x1334350869d1a32) (w 0xdda17ac3f90dce 0x36540b8832d02a2 0xb6c12183a30e82 0x1e442cb86950d46))) (q (q (w 0x6cc0368037031e 0x1ffa0b8c3e50d82 0x1e8a047c09d011e 0x242a04ec60f0352) (w 0x2c020d4c505148e 0x2e3a196c5870dc2 0x1ac438e4377837e 0x291457145c186a2)) (q (w 0x24d22f1c6b3157e 0x1cfc43947a386a2 0xc044d448698dde 0x143c28a8c1e9203) (w 0xb943418cb49283 0x21f44388b7515ae 0x139e2738d7492fb 0x229a51bc92312e1)))) (q (q (q (w 0x29c61868a47905a 0x275c560c7611339 0xd941854ac593c6 0x23f407989888617) (w 0x672566ccf10ec2 0x2b34479897f020a 0xe241cb839319e2 0x2b8e3238c72959b)) (q (w 0x1a26344869905b1 0x2bee358835717d1 0x312a37ac6c50de9 0x246648c8c1f14fe) (w 0x25f60df86d512f9 0x572580ca3f11c5 0x13c5194b0b97a2 0x360c191835c9627))) (q (q (w 0x1b444008b750776 0xd246944b1f870a 0x6fc3c24b27854e 0x2ccc5ab89869667) (w 0x1d8c4fa89f313ce 0x14c4f4874b0eae 0x254437c831b133e 0x2cf607988fa9677)) (q (w 0x254459989871d62 0x27c426a89d49667 0x2cce59989e900a6 0x2d062f38d990825) (w 0x1be25a2c767133d 0xcc35c85ed1a0e 0xc74088831d0062 0xce18a81108063))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c4fa812113dd 0x14c4f486f70e9a 0xbac3f481110d72 0x27a44c386d5037e) (w 0xcc018895100a6 0xc240884033968a 0x2de447d40338066 0x261c3ac80f313e6)) (q (w 0x27bc4fa8283151e 0x1ad41a487630e9a 0x1ea44ea88d70196 0xc44a8803301c2) (w 0xc60358007168a 0xce3408d59043d 0x87a090c385108e 0x1fa442386f79092))) (q (q (w 0xe145a186251093 0x28b454b8b9a96b7 0x6fc1c2884696d3 0x2db43da898696db) (w 0x27bc37e85c70c4a 0x1d343b189f313ea 0x2544239899f0eb2 0x27c4018805313d2)) (q (w 0x16fc403877e8063 0x1a544f9842d08e7 0x1be44c3899f0eb2 0x4e44f789f5181a) (w 0x1d8c18e874d0bda 0x27a42b686b90062 0x22ca018c9f100a6 0x10140db8185123e)))) (q (q (q (w 0xc44f382a70f0a 0x1ae42f986fd070a 0x1c544f8847313e2 0x101434a86f8880b) (w 0x27c42f9831d0d72 0x11ce27f8c4c880b 0x267c01884050ed9 0x682202c72d0e2a)) (q (w 0x1e1c5a38b37088e 0xb3463d41a181aa 0x27c2202c40513e2 0x2dd4211477f8eae) (w 0x1f8c490889d04e2 0xb34312814f15ce 0x27a42fb8d5100ea 0x279c4f8831d00a6))) (q (q (w 0x27bc01281930062 0x10144f9899f0efe 0x53e63c8428804b 0x944c3813913e1) (w 0x4e663d89f0804b 0x64e4f8875b0049 0x3c44038ba31c91 0x14c0af80eb15ce)) (q (w 0x1bc436f8025063a 0x1eb2202c13913e2 0xcdc459811302f6 0xadc1e183c70532) (w 0x3714418804d0416 0x101447d8c0900ea 0x279c0c989f30de2 0x1a4c012831d0062))))) (q (q (q (q (w 0x1b7c4c382cd0d32 0x27c2012c9f10272 0x1d2c4f8413995da 0xade214821e8327) (w 0x2e4a19bc6d919f9 0x1d0c4fa43c38696 0x2d6c6cb43c793e2 0x4e44c381bf078e)) (q (w 0x25444f8805313d2 0x179459d43c7804a 0xf1c4f98b33059a 0x9435c803113ce) (w 0x189c38042cd93e2 0x15dc6fc871d079a 0x274461b83810aea 0x290452288630fee))) (q (q (w 0xd2c35987e50fd2 0xa9c16689ef05d2 0x27a44da86d5037e 0x944a889f100a6) (w 0xf1c4f9803113ce 0xf1e5768986859b 0x27ca166c9f1059a 0x64c4fa87571666)) (q (w 0x27a416685c713de 0xc44f389f100a6 0x27ca166c02512a2 0x10164f789f10eae) (w 0xc44f384ff13a9 0x290c0df82c08847 0x1ed457389870716 0x10140c9882d13ea)))) (q (q (q (w 0x279c02989e913de 0xc5401289510062 0x261a0c9c9f1059a 0x20b43da8ae718ce) (w 0xb3418a805313d2 0xa0c01889e713e2 0x64e01289510326 0x14b2160c9f115ee)) (q (w 0xa1423f8bc301e2 0x27bc36686250b8e 0x22cc3a7876513ea 0x14c4f487a900b6) (w 0x944a8803113ce 0x27cc4f88193133e 0x34143f9405b8582 0x27bc02d831b059b))) (q (q (w 0x64c4cf89f10eca 0x11ec13e841c80b7 0x54c6e985210cb2 0x14b429280f3130e) (w 0x29644318ddb0c5e 0x27ac38e88831116 0x108c01889e7136a 0x189416089f30dfa)) (q (w 0x944a885c713ea 0x9f64f8805313d2 0x27bc13e86b113a9 0xb84124874f0eca) (w 0xb044f9805b0672 0x64c4cf89f1124e 0x9f637b87e880b7 0xb060df88491b91)))))) (q (q (q (q (q (w 0x100c4f9819b0331 0xc6c2f58cfd0eb6 0xc44f38193133e 0x16c35c82a70c9a) (w 0x1d3c4fa419993e2 0x27c40c9899f0332 0x2afc57c82c68333 0x6641bc8dc90fca)) (q (w 0x275406986b5054e 0x27a4012895100b6 0x27c41e389f100a6 0x27c40c9899f1082) (w 0x235c5f58ae68333 0xc6c0df8b9f0332 0x27cc4a8803113ce 0x9402989e90eb6))) (q (q (w 0x267c4f8874f13ea 0x4e44c3805b0326 0xc63ae8a32804b 0x313c05880491061) (w 0xc44f9820f14b6 0x27bc459849f00e2 0x9413882830502 0xc619c83b10d82)) (q (w 0x1ea441882b505ad 0x27bc4f48d6d10de 0x2b3c37785cb0b92 0x5a41df8a330ff6) (w 0x275435686c10dda 0x38c088405b804a 0x22cc46b80710273 0x261a0c9c17902ea)))) (q (q (q (w 0xce409a805b0706 0x83c4f9405b8326 0x16fc403878301c6 0x16a0ccc33910ca) (w 0xec40cc89510062 0x16e0728ae68063 0x6cc57341998062 0xc419c819905a6)) (q (w 0x16e0af805a8063 0x6dc2e18da50ddd 0x5a41388203041a 0x944ea86ad0dda) (w 0x23044c385bf100e 0x1b0402d82d9054a 0x98c3a041998356 0x279c10183730aae))) (q (q (w 0x6141bc81b711ae 0xee43ec82e902fe 0xec44008b750782 0x170c5454263930e) (w 0x22cc131887d0dde 0x1bb40b48ae711a2 0xc401289d50d5a 0xd340af85bf100e)) (q (w 0xa9446088250d12 0x6ac360805b05b2 0x2304084405b8332 0x19c41dc41098f52) (w 0x261c13885c30706 0x13407b82030412 0x201c02d88fb0212 0xc401281ab0b7e))))) (q (q (q (q (w 0x4264378a3280b7 0x172c2e489ef13d2 0x279a0ccc0250ce2 0x9c40be89ef1b42) (w 0xee41dd8cc51166 0x2b9c1c18199123a 0x12600380490086 0x261c024882d1061)) (q (w 0xad4018805b12a2 0x261c02487a905b2 0x16c4a880310d82 0x6660c983ba8093) (w 0x1240d98ae70706 0x98e09a89870062 0x15043ae81fb13e5 0x28cc62889f509ce))) (q (q (w 0x172c0f489ef0326 0x6fc4f482630ce2 0xb8c34081b70372 0x94376816905ce) (w 0xe0c02d89510062 0x261c02481b315ce 0x1fdc0cc405b826a 0x2b9c1c1805b1482)) (q (w 0x4d44c380490366 0x2c4c4cf40318062 0x16e01280310093 0x1a0438d4135861a) (w 0x64e21f862082d3 0xb020ccc2751c15 0x17546af41fb872a 0xfec021840e84c7)))) (q (q (q (w 0xd3634a8c8a84eb 0x2922196c5d50659 0x16bc3c381c10376 0x1cfc38e8845111e) (w 0xd5c35986250dfa 0xdce6e982288383 0x35720d7c1af05b5 0x2a4472e43c78d5e)) (q (w 0x7fc4478ba087f7 0x7fe35986fd0f0e 0x47a202c383164d 0x1e3a08fc5b50716) (w 0x2bf427080e319ce 0x1bb45768947085a 0x29145a985091192 0x253c3588ddb112a))) (q (q (w 0x108e36688c4883b 0xd2c27080e30599 0x1074166c3390286 0x1c544a4842312ba) (w 0x225c567894f0d62 0x23144ae441d9bb6 0x225c567841d0ab6 0x1b344a786b11bb6)) (q (w 0x25743b08470883b 0x381a21fc94f0ab6 0x1cd447684e7820a 0x21c452c85219cba) (w 0x1cb44a786ad0846 0x1cb429044238c4a 0x253c18589510c4a 0x71e02081c68a43))))))) (q (q (q (q (q (q (w 0x25442118aed12b9 0x10fc4a4894f0616 0xee2292c41d12be 0x9fe13f86590466) (w 0x8a296cb2b0e0d 0x140442a88c91bc2 0xed432a857912ea 0x254c72c88a50a5a)) (q (w 0xc2c4a889570eb2 0x14b613f895f129e 0xfcc1f084d91b9d 0x215c6f38413185e) (w 0x11ec23b85eb00e2 0x11ee23a894b12ae 0xed423d875912a5 0x14b432b86590f1e))) (q (q (w 0x253c185895112be 0x1ad40d08d64876b 0x254c4c088c90046 0xed41dc878f0eb2) (w 0xc2c4a8895f12ae 0x200413f8787129e 0x251c70387390386 0x226c43188390a4a)) (q (w 0x1cb4290889d1132 0x108c4ae86250d9a 0x25444af843f1292 0x8e4a7841d0616) (w 0x381c67f87c51139 0x36ec1848857128e 0x108c4ae80230b86 0x257c4a8843f1292)))) (q (q (q (w 0x1cb44a7841d0616 0x128c3b189528047 0x686011895b0eae 0x1b6c1dac0fb128d) (w 0x254416e8897159e 0xb764ae894f09a2 0x254416e80fb1c0d 0x2574396894f09a2)) (q (w 0x1f6c3ae895285bb 0x6844ae82dd12be 0x8c4ad86cd0b36 0x1d8c39d89528343) (w 0x6842ef894885bb 0x8e4a7802312b6 0x1f6c4ae87430945 0x107601181a192c2))) (q (q (w 0x34ba211c5090b81 0x2c94452843f8a9e 0x11ee4af89491192 0x23b426c8179029d) (w 0x256c4a580f509de 0x29f432f860f0c1a 0x1604452878f08ea 0x21e44008863087e)) (q (w 0x26436386ef10fa 0x1d343a8895d12b6 0x1ac42d889490b36 0x153c4a7874712be) (w 0x10744a9802312c2 0x13443a6895c829f 0x10744a9814f12a2 0x8e4a7802312c2))))) (q (q (q (q (w 0x53e04180e702b9 0x2572113c227166d 0x10764a7805308da 0x3bc64180c31019) (w 0x253c26a895301f2 0xfe42ea805312ba 0x203407f8cc6887f 0xd6c27780c30bb2)) (q (w 0x1b9c2ea85871906 0x10fc20e40ff87f2 0x87a011c02312aa 0x189436687d3188a) (w 0x218c4388a5915ae 0x1d5c16e441d90f2 0x184422d8b4885bb 0x148c6a9446d96e2))) (q (q (w 0x13664a784ff12a6 0x148601185410e0d 0x148450d86f50559 0x18941148a4d0c1e) (w 0x141c26d84d912b6 0x8c4a5895709fe 0x1bbc4388a590986 0x2554366894f0d5a)) (q (w 0x251a114c6fd087e 0xe5c1c988ed020a 0x14e42a0841a820b 0x4143e78707055b) (w 0x18946f98a4d0642 0x21c452c894b12ae 0x2d2c37e871d0466 0x1ab43778873148a)))) (q (q (q (w 0x32e2082c6cd129e 0x34bc33788a504e2 0x254c24a849b0c46 0x1ab429185330716) (w 0xc862e98949129e 0x105c41784d50a85 0x18443cb8415082f 0x252463684c312ae)) (q (w 0x21cc522895b0ba6 0xc84618894f0d5a 0x256c2f385d31292 0x2d2c119860b020a) (w 0x8c37e82290e3a 0x21c452c8873148a 0x1b344a786ad0dde 0xfba082c43f12aa))) (q (q (w 0x1cc43cb867d100a 0x87a114c6cd1902 0x8ce3668c5f0496 0xc863cb84170c25) (w 0x21c452c81530769 0xfbe5db8952876b 0x195c144847508fe 0x1e5c19087d51d2e)) (q (w 0x23b443c8863076a 0x253c35686ef0c4a 0x139c4ab84c30d9a 0x1cb426189570452) (w 0x1bbc4388a5915ae 0x23b4366894f0d5a 0xed430942898c4a 0xa2420a84530cae)))))) (q (q (q (q (q (w 0x1ab4377887910c6 0xa2631286cd129e 0x29f423a84d507dd 0x218c31288ed045a) (w 0x253c35686ef10f2 0x1994238422d8d9a 0x218c116865708ea 0x253c35686ef10f2)) (q (w 0x1cc2116c6250d9a 0x244c26a84dd159a 0x8cc2298e97086a 0x18941168289083a) (w 0x21c452c8ad71296 0x1ab4377887910c6 0x11c2116c6cd129e 0x8c116895b0eba))) (q (q (w 0x257c4a7843f12aa 0x3a24709422d820a 0xe2c13f8229083a 0x296456b887d1002) (w 0x189443c886310e2 0x8cc3b089488467 0x15044a9875d12b6 0x257c11685330a72)) (q (w 0x252c4ab86ef020a 0x255436684c30046 0x4164a786ad087e 0x148c2998d5312a5) (w 0x41421f80990046 0x11c424d8bb6845b 0x41404c822d11da 0x1332082c43f129e)))) (q (q (q (w 0x251a116c6dd08de 0x156c4a4842d15da 0x1a84116c22d09c2 0x10fc4aa80230a46) (w 0x257416e895b1b76 0x148c1164233820a 0x36ec21f89550046 0x4144ae82dd12b6)) (q (w 0xfdc2998952845b 0x40c02183e111da 0x2aac393410384ea 0xf942f586b90152) (w 0x307c0138bb884eb 0xf943bc82750b2a 0x12cc258810307b6 0xb742f58233045a))) (q (q (w 0x2434082895d0d72 0xc62081c0230a46 0x4164b087430946 0x103c2098b05183d) (w 0x1a843478595004e 0xefa013c3e50962 0x254c0c28a7d181e 0x321c27788a50f1e)) (q (w 0x65a116c95b08ea 0x11ea0cbc61b0656 0x307c0cb87711afe 0x256c1f286a107e6) (w 0x200443c8863045a 0x1ab42e186ef10fa 0x9c2f386c7129e 0x1a3c082895d121a))))) (q (q (q (q (w 0x16c44a4869d0962 0x255408189610dc6 0x36040118523087e 0x21e44008863045a) (w 0x170c2f386ef10fa 0x148c48683e5004e 0x25244b086e30046 0x1ab4258869d0b62)) (q (w 0x4144ae86c7129e 0x9e21f89550206 0x12cc01380f907b5 0x170c6b54027921a) (w 0x1a8c1738a8b1482 0x13c40a882db054a 0x9140458dcf0e1a 0x8c29186c10366))) (q (q (w 0x22e1f2894f0d5a 0x384045831f17d5 0x203403586ed1892 0x10fc4aa86c701de) (w 0x251c1c186e30266 0x2524011852301f6 0x258407a88ed0b62 0x254a045c0270206)) (q (w 0x1bbc3ed80991146 0x2034035894f0d5a 0x10fc4aa86c701de 0x8c29180270266) (w 0x54608189610dc6 0xb9c19c82a505b5 0x21f44008b750776 0x1b040d980e502a2)))) (q (q (q (w 0x22c4648175164e 0x3ec47689470706 0x1b1c077880d01ea 0x16c44a4843f12aa) (w 0x258401386e30266 0x9e01185230206 0x40c013810512b9 0x51a045c5b3004f)) (q (w 0xf9c045895d0946 0x38c02e4103804e 0x256c4a3842d09c2 0x253c185876315da) (w 0x156c4a4805312aa 0x22c4ae84a312a6 0x258429f88ed07ce 0x8c01389510206))) (q (q (w 0x2004232858080bb 0x50c284871d111e 0x258437e805d1192 0x128c4a489530206) (w 0x1ac4045895d0ab6 0x9c4a883e70616 0x8e4a780230a46 0x117a013ca5f0615)) (q (w 0x15aa02ec0d30692 0xc7a045c94f15da 0x1b0c0358beb0152 0x17ac42b40a981f2) (w 0x146c60f80a88207 0x257425181030a26 0x22c267895109aa 0xec4011894f121a)))))))) (q (q (q (q (q (q (w 0x251c35a805c8117 0x15ac4a78aed0206 0x232428e818307ce 0x15b4011894f0116) (w 0x15f44a4405d8342 0x2d4a02ec94f00ba 0x2f0444a8a45059a 0x1ac41b2802309e6)) (q (w 0x14c4aa855b1292 0x13444ae83190dfa 0x22e4a7830b00ba 0x251c21684e119dd) (w 0x22c29f88ed15da 0x252402989550616 0x13444ae83190ab6 0x25745b7805d129e))) (q (q (w 0x1744a9894f09a2 0x145c2888dce8117 0x2a602e89530046 0x36ec3ac807d1291) (w 0x254c04589510ab6 0x21d436d410580ba 0x3fc01184f316a6 0x1744a9808b12a2)) (q (w 0x4ce4a7895d0d5a 0x39437d817111d9 0x1d44406809900d6 0xc7c099896101de) (w 0x3e407f890d128e 0x4144ae808b12a2 0x254c2bd814312be 0x254407d802300ba)))) (q (q (q (w 0x3ec4a841478116 0x26459441518116 0x4cc4b0875112ce 0x50c0a38151128e) (w 0x254407f894f12be 0x232402e89530116 0x203204cc10512ba 0x4ce24180ef1afa)) (q (w 0x145428789411b9e 0x254c07c8023121a 0x50e045895100ba 0x1a9c3778b9710e5) (w 0x1b1c04c85df020e 0x2324082895d0d5a 0x254407f8955129e 0x257c02e89530116))) (q (q (w 0x307c09940998286 0x26428b85110152 0x254c045895101f2 0x8e486802300ba) (w 0x19fc6d18aef15f5 0x221440e84c10d0a 0x27d41b289e480bb 0x26618b80228117)) (q (w 0x2a644380531b71 0x37f207fc547110d 0xb7c03182a70d5e 0x1b5c0ba8404820b) (w 0x4ce07a8662820f 0x2f720a1c3df1529 0x189456b8a59043e 0x5465a78022828f))))) (q (q (q (q (w 0x8a04dc09b0045 0x1bfc4984171940e 0x6863558d4a832f 0x261210fc385049d) (w 0x1204472422d9962 0xf946a3423394e6 0x26142688986849f 0xa261fc8b8284eb)) (q (w 0x22ca166cb251161 0x8a16ec8b106ca 0x1bb401241ab8356 0x176069805c862f) (w 0xc6602d82fd130d 0x2772106c20d0045 0xbfa190c0e50366 0xb5a195c0ef0ed2))) (q (q (w 0x3bc41f43b58d82 0xcae09a89430656 0x4d21f3c30d1b75 0x2762195c32b01f2) (w 0x135447c43ef89aa 0x37415a82d887ef 0x101626a898485b3 0x3bc19589431d41)) (q (w 0xbfa195c13501f2 0x272a20bc63514a6 0x250c20dc0f901de 0x4d41f3832b026a) (w 0xcae305844c826b 0x1fe433a86811671 0x4d21f3c3bb1a52 0x358409a441d899e)))) (q (q (q (w 0xed618683b4886b 0x27fa21ac43513fd 0x2a9c09a443f9ac2 0xc844b5445389a6) (w 0x11960df87ec8643 0x10fc1868a3b19f9 0x30744f2446f826a 0x4d4229846e88e3)) (q (w 0xed415a832088a7 0x28cc4ff4321861a 0xc843b48452876b 0x29645f081fc8643) (w 0x9d45a788f910e2 0x114e01184c309a2 0x2e34237c7551451 0x264c4f083ad0a12))) (q (q (w 0x2f945808453120a 0xda419c81350986 0xec4480836b067a 0x250c1908769114e) (w 0xeb63b3830d174a 0x4fa229c4d10269 0x1aac558447b89a2 0x291452c871d1782)) (q (w 0x14ac0c08837106a 0x27944588a730dfa 0x14245c6418191aa 0x280c4c488d911fa) (w 0x1192240c6b1099e 0x134c09a44658b8e 0xce424089d68947 0x1cb41b5833d06d2)))))) (q (q (q (w 0x12061d68321026a 0x280c3a78aa713fd 0x12061d681350902 0x1d3c21f813509a6) (w 0x60221fc3ad026a 0xce418684cf19ce 0xc841b5833d06d2 0x60609a8481087e)) (q (w 0x60412987651ac1 0x134c24083ad026a 0x29c20c0c1350902 0x128c21a82538eca) (w 0x6021b4c3ad0302 0xeb41b483b504a6 0x20fa0c0c1350986 0x27fc0c880ed12f2))) (q (q (w 0x24ac4eb8e0909a2 0x6041908367026a 0x2782129c41d0323 0x604129836795da) (w 0x7ba0c8c1910946 0x94e0c081910ece 0x14fc1b4c0f311f1 0x5444388a591782)) (q (w 0x4d426886c9115e 0xcf437e82530302 0x277c4f2832106d6 0x1da41ce875513b2) (w 0x94c268892305c2 0xc840c082b10322 0xc0c30d026a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1823994134176776196),(4,8301958157964865077381),(6,119860593524869),(7,136900540096576),(9,119860593524871),(11,119860593524883),(12,1573027),(14,10920940892388331790341),(17,1376296),(18,14362280022),(19,4685864854623413854237),(20,127557309087877),(24,963871481098936372),(25,314473948506191866878059012134),(28,1860056469454905397),(30,15503646772),(31,4685909879624235917343),(35,9076843046387410567303),(36,117655865049152),(37,113260906135695),(39,1013427576855535702),(41,2040039),(45,117660092907572),(46,2535588430354003115126697465651229),(49,1491011),(54,134155922079877),(57,11437553347727475515423),(60,386578382959305066761281567924922548912145),(61,1391682108208373813),(62,9298280511172124606529),(63,262466260059102798556430442500),(68,59243748473242993550229637),(69,139654957023358),(71,5172564143275981133106339327909940),(76,12953526312),(77,130857387352104),(78,2535581007852476854415173825634308),(81,62871743390167550533894278),(82,11363577191111229612061),(84,981897982155620454),(85,68010231742054406217244806),(87,314474553042879622396837797929),(90,9298280511172259315777),(91,80273342496881),(93,15827675737901775355923),(95,38387195225417763256680495),(97,1044958823239434373),(99,100067571884085),(100,14363025563),(110,10000425012),(111,1080950232232017972),(113,10537312308),(114,10000310324),(115,86321663090740),(116,702643465285042229),(126,1116993323573215352),(127,74961702855361106359713912),(128,1335399),(129,16711868468),(130,435612607390971465481749575860554997841926),(131,3210026233041367851037),(132,1085494518151700601),(133,314468810017930061362114166815),(140,127558852305022),(143,38388006850631809420754975),(144,38387453524891682856165414),(145,990895282651873427),(146,77075441242078467832651828),(151,1032478869355378396349382189109),(152,123709957054545),(153,139104865214584),(154,12952715316),(156,101165606961204),(157,102765963206876661428142100),(158,140204444401788),(159,1117015860943970389),(161,102765963229394659564994580),(162,36573843384974869593858077),(163,124826276857169123924754470),(165,9335065898634903167060),(167,8117414155483543019572),(168,13872708216894578933873),(169,1720444884026351671),(171,623988277804234892915739033653),(173,1044962121774317703),(179,6003873048563357055581494565715972),(180,14020088509751603200051),(181,762608242948684792899551109140),(183,123709823770783),(184,103366374359080),(185,6287861445940965755745994382024722),(192,12953223220),(196,3456759799952514301659015063176339587286056964),(197,26643054691),(198,4259615217133325877717608864581077478777798686),(199,138554573168781),(201,1135039063399211180),(203,14020088509750462554172),(204,111225344837137533896089641),(206,139102583783488),(208,309521584181288422752305537053),(209,1315079681447600132),(210,95119098552372),(212,314474552489441279634735104029),(213,11073388584),(215,9002857882568352759860),(216,1062977068563013765),(217,11074052148),(218,774711505958502453),(224,95044101763244070989860468178763065620455105371545620),(227,262464748901864310168371920935),(228,10847144912193109417990),(234,1966243),(235,9408965512752537133215),(236,76473634987712128990503090),(237,819750800968704134),(238,8782575547291691768124030245576745),(239,1035927981531652230),(241,3568263527607189246879915393821370851401130001),(242,93696104699460626541748233),(243,20771641885506934479092479140827562013),(245,1837534626181881896),(247,136351723749428),(249,5172623587974540044272982874644637),(252,1112492474402897972),(253,314470019275912660460014739487),(254,1013427576855576697),(255,420610109544294034534921802653665629536309),(256,1072091741169988442425332670500),(262,8560118009300698333224),(263,7896071240446439505981),(264,307041168638461097597651427356),(265,131956026753228),(266,139104396042404),(268,314473344338429959794820833318),(269,940931148534693700615275003949),(270,1080987620459790493),(271,7646782895130054670844387771473973),(272,2039971),(273,93998668456996079970009126),(274,102266259734690),(275,93091568025197764837515309),(276,4259929638372505564529667108835480893705797676),(278,1135007168165814326),(279,89464347848995859083894822),(280,11363685274753373151252),(281,138548934877277),(282,4685855836428371927069),(284,105016045478050),(286,1135039060378640481),(287,8560329705424642687109),(290,59243416400315122732539956),(291,623994324093756124719643525173),(294,70622499146272975151635090492348579887),(295,1044962121572483205),(296,421970241705590395131748130253268385415172),(298,20771337609745775615891122542405337132),(299,15237542063728671211558),(300,14093884489946423287870),(301,933445177628180507861923258416),(302,72846562344937013604958260),(303,113945870693639722681868329),(305,127006747459719),(308,4686036005153149476917),(309,860283745827127432),(310,1144046262788145343),(311,2576175538829833561149505236582446),(314,117659958976566),(318,11474428817081627369510),(319,911220587149068666456068571181),(324,1148544913673740498),(326,93091900341310668878880788),(327,1008892638194090080),(329,7231862353554427674757),(330,93091900341327161687711773),(335,1139542661952815261),(337,1013431426018992285),(342,123315119551120690450546719),(344,12282388532),(345,12550823988),(346,12013690932),(347,487304788603388880635069062198890726785062),(348,74357940935334443680751763),(349,287221736446438968159098896404),(350,619044377583625476289812717621),(352,314470019275912664308439752745),(353,1387141674136010772),(358,96719378794475643793317917),(359,101716839407668),(360,103914923008052),(361,846777896022474804),(362,1697926882869567526),(363,9002857885867223187508),(364,1098979475155214388),(365,9002857882567748780084),(366,139102583390224),(369,170428463505446),(373,1396180759362314278),(376,96718234826097956214792221),(378,1148544913472413903),(380,132506654711860),(381,101717107875892),(382,12416639028),(383,131951194325124),(384,16107708528),(387,761165517469425716),(389,8322211925),(390,12953526324),(391,38388006850631808615440401),(392,12416524340),(393,89464680079549716725309476),(394,16711622708),(395,16711860310),(396,117653515976756),(399,9150449853405433495605),(401,1396180759765016631),(403,3449173),(404,130870721258093759498174490),(405,8117504253867792105581),(406,1148544911861530792),(407,864776898751397949),(409,67),(410,11806353092075787255839),(411,17114800312),(414,16912449588),(416,51177732271744540592822693277680771078),(418,14020088509750529450013),(422,1148548762098712766),(425,11363716799951167463444),(428,14020088508101261893661),(429,132506655138007),(430,307041168527758110209454997532),(431,9298280545262623260864),(432,9002853371271070253108),(433,38387453448309597328900127),(434,16979255381),(435,12281905236),(436,12281610270),(438,103915459944500),(439,1139514621251829812),(440,139100905775156),(441,1416267481397020659630164028376457000241283118),(442,421971238626495625348940635779010127872006),(443,2576175535806817837663254319800352),(460,614073270296354555388532006941),(461,1148522920622260345),(463,11363757335096324431892),(464,72846562295392469364818062),(465,1148522919883980959),(466,1135012671898640540),(467,311994441502579288907440308268),(468,936828446482432049),(469,314473344338484008488108744757),(471,886400735498763035597200941135),(474,136354475982944),(478,314473343821745462803484106781),(481,309520675531379683284700413984),(483,93091752515155400356765716),(486,111225344864159681416273961),(487,1013406683718885509),(488,38387564200849226951163935),(489,765085332285368784425711026229),(490,38388006967725399397015572),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(499,309520677117813188271364562976),(503,126451958202465),(504,1468229558850871302),(507,86869539561502),(509,21103786600415720133422095515993243679),(511,1040455223410835663),(512,8264852992934283845665),(513,5111778836252958403279496907522212),(514,100063679094838),(515,37783285587322773069627423),(516,314474553374993101358751350844),(523,8523053362375193296982),(525,136353871331448),(526,106109382336564),(527,923326993851793540),(528,38388006990243397533868064),(529,14020088513048594620445),(530,932334193106534532),(531,93095183987873621645631538),(532,279808000370424893023302664236),(533,986377388634980484),(534,38388006967746290789048373),(535,132505111412872),(537,500914421643819640010615308132436888911916),(541,117660630065216),(544,123709957972109),(545,117660696969302),(547,14352044306644888641580),(548,96718751479049957876768785),(549,8486204891529061244949),(552,1468229559052197894),(553,106110992949300),(554,1008926177124515936),(555,9408852910117939150934),(558,262474421489161483201370275844),(559,314471831225602389870454767636),(560,114362363207689),(562,314474553079777626238512078879),(563,1044942877569163397),(565,314473344043282059563471659049),(566,34894767849227302456351525277814587190979089252396),(567,1117016415599050872),(568,139653010145367),(569,38388006895678801146470453),(572,111225861386506744732450857),(573,136354474942549),(579,932352885542494341),(580,14020088509750731038780),(581,1139537164662710374),(585,15975411826677053300774),(586,4686036011203483729982),(587,61147003104704681136526135748672733228),(588,8892253978219175354504),(596,139102583504926),(603,792320012706673068033370742801),(612,11806208975237504294929),(613,1013430876867526855),(619,2535581002713029497046704324870164),(625,15385147559110341468186),(628,1697926885889548343),(629,1108009217821393103),(630,113945612398711185963671590),(631,131956496613585),(635,14647097636781151133702),(646,1116993873329234040),(655,21104030026474000835185441459411345425),(660,314474553190408538990575878175),(664,106389051208812818512216095),(667,122407650373614628820762655),(674,63145428955143455159435026234436190238),(680,1085494518219407493),(682,7748766872050815134043690043424806),(688,309520675531348156986790510623),(689,628947897750361596845895565510),(690,139104395182176),(691,11474383756343523115049),(692,1116961435118444573),(706,13208949690512576405571),(708,1148557009844371552),(709,1000352269977598010409617891360),(713,129757942939812),(716,2150098843603716459575852614696964),(726,139652339015799),(730,14093884498192089227295),(733,1071984270166769830),(743,1044958822367002760),(748,9076843046387410665607),(752,314474553079777614144354091056),(753,126035128867268016761905172),(756,4828269244114166900325524046922763820886802436),(764,1139540463667921060),(767,15237542093418975084594),(769,12349145109),(770,807226369962101599172454383657),(771,13577312602189103489072),(772,8302030241949530955840),(776,33853944816841031409844268),(778,38388006841624609830600733),(784,1135039063399170220),(795,1139534415614607388),(798,74357830281905344559308966),(802,9150598491985956544632),(803,1144046262788219086),(804,1080995317645164718),(805,1013422626704695429),(807,9408956492909435781240),(816,1085498367583903910),(817,139104865665144),(824,1445722007819239479),(828,2576175535806559587752570792615984),(835,4817127040286137966448878706248486562033737734),(838,963884683292631173),(840,1044958821762605192),(845,945862058669541020986787151934),(847,115463853326544816277217311),(852,1121499673254854708),(861,767558491579603399040955654148),(863,1884323),(864,2007092),(884,1085495067304034440),(885,76171329727821077353734340),(889,96718751479049958212427805),(896,37783470270965980770877486),(897,314470925933343350887830331423),(898,14093884494344268242975),(901,421967749017621098016838501415330152333316),(904,136354475982934),(905,76171329727821077689327749),(911,1711436585126035516),(912,1044962121573073063),(913,12282003540),(914,75566055071188231870718099),(917,5132063721736688662495436910100668),(921,63473212966837899587181743815665393708),(922,1720444884026638398),(923,1445725306757038142),(926,73753035168549273930465332),(927,15385147558008749203476),(953,93696437024583479422476329),(954,3481897),(955,1787965337157812228),(956,1121526065158439108),(957,15384953880132746117139),(958,1148550411634393254),(960,37782732185000561783078943),(962,38388006895667805359087654),(963,3547445),(964,1139531116677685405),(968,138004548583588),(969,3481873),(970,1751958533056086060),(971,1769972931565568044),(973,3252501),(974,4686022490505305563183),(975,139653412757623),(976,3318043),(977,309521584107501446456997568541),(978,3514653),(979,1022576860013929463193937829926),(980,963852242866847796),(981,3514655),(986,12282003542),(987,11437553347727743967282),(988,3252519),(990,2531625),(991,13577884568688433569833),(992,131948912320599),(993,3547433),(995,14352044320389790793794),(996,1783483730447679532),(997,172884214037719771400932070998304895778876),(998,1819512527466643500),(999,1842030525603495980),(1000,14942340130748496445506),(1004,792358399828260159625506553904),(1008,2150190453584585897409895756611588),(1009,14093884489946423025695),(1011,3137847),(1015,126035018231867610875183154),(1016,3318087),(1017,6936804515419081547828),(1018,10920940888539839766533),(1023,851275997957562420),(1024,3547457),(1025,33854018585804027250196524),(1029,3318111),(1031,14610298737421724516418),(1032,80273342496852),(1033,1098979476094623796),(1034,138552894587004),(1035,828760197904244788),(1036,1022420481855488052),(1037,38388006850631808145678353),(1038,3514709),(1039,3383639),(1040,3449175),(1041,68010268689594547740885149),(1043,2150173130585465956269840052797468),(1044,1143994578694602878),(1046,12349120564),(1048,963850593599782998),(1049,15089999660526313381934),(1052,3514721),(1053,309519165960660268824102510624),(1054,1589840493758890039),(1055,1008886589873487968),(1056,16711688304),(1057,172884213875445638383925584918761343156265),(1059,314473646274736963220564008998),(1063,139654150996065),(1064,2576175539736011340463570250334263),(1065,139103792021709),(1067,136904768675892),(1068,11806353092076122742801),(1069,11363487112520941248532),(1070,1135044007711178792),(1071,115759001155155279460712518),(1072,116009349562505),(1073,3481969),(1076,2535600817613557656701536076996628),(1077,299617157098853693286259228704),(1078,126458266435614),(1079,132506655137927),(1083,517249969179152949875868089096489562128428),(1087,9224385467181551575197),(1088,419247152002633912475140212974033521770502),(1090,15790975927630359339028),(1091,1117012568181407864),(1094,936835043887792261),(1096,136351723749406),(1097,1085491219617390725),(1104,11437373174605322534943),(1107,16107430020),(1110,81922609545268),(1116,37783285587326621494714400),(1120,828762947757178932),(1123,132506655056079),(1125,16913186940),(1128,101164801630260),(1129,37782068102212808392048669),(1134,15385147558008749203492),(1135,1720444882952609847),(1140,1441187618040832017),(1141,4686036011203685048382),(1143,37783433282871452972195881),(1146,1044962121035686024),(1147,711649014467035166),(1152,16107044928),(1157,14020097521897922011165),(1159,4464580473187998277652),(1160,1035932929870848134),(1162,136351723847800),(1163,37783433390982034291671069),(1164,596757224676839743213832044608),(1165,11437512786193771020319),(1166,11806208974137992667153),(1168,4685968444011913281567),(1170,65894390205809870962442376),(1172,299617156655956188533887336477),(1174,314473344264642967556929617951),(1175,11437373169107428777991),(1177,314474553374993096960435986461),(1178,299616552193046385068060434461),(1179,1013429776952729684),(1180,37783212016539602115731488),(1182,5172638446277990141194655717916862),(1183,11437512807084491972649),(1186,299616552525263421529078882321),(1190,1950123513998663730),(1196,140203907670214),(1201,139104327958615),(1202,16107888772),(1203,131955825246260),(1204,1724943532630138930),(1206,37783433413493434687594525),(1207,299617157098853714177651302441),(1208,106114214805556),(1209,1032478869355459468289835966483),(1211,515045321852306619917969440901),(1212,12282011700),(1213,126458199482487),(1214,113945095885355379990126633),(1217,869287647687802932),(1223,139104395755684),(1228,1085495068646211720),(1229,38388006990255492161773599),(1235,14610298723676822274079),(1241,38388007003766291043885087),(1243,11437553330685045284895),(1245,314474553264218049226603929629),(1247,299617157098853693286393544736),(1248,1711436585126035507),(1249,1116968032187777040),(1251,123314344747336099095494722),(1253,1116972980930379896),(1254,299616552193046382318341840913),(1255,139646433435735),(1256,96718677764131257546350633),(1257,139652339056761),(1270,140204712001632),(1277,139104394936384),(1289,11363757328498919055401),(1291,11806208975238309740589),(1295,140204711870528),(1302,11806208974138932191261),(1303,8855473083358559150134),(1304,123153423196244),(1305,15034138745),(1306,123159664599125),(1307,106114214166580),(1308,15101075568),(1310,6789185535631103860788),(1311,117658214146076),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,131953744666676),(1317,1071984270166614182),(1318,14093884498193834369086),(1319,544759511306613043529272934545),(1320,981902380337037433),(1322,1544804497485185079),(1323,1396180759832092725),(1324,3383679),(1325,9002857885865813893172),(1326,314474553264204533479919493149),(1328,8859058206),(1329,623996137740767002339090776239),(1330,101712879157288),(1331,130300450308180),(1332,1144037463540342897),(1333,864792294195724340),(1334,126458199482470),(1335,9150598493085333971064),(1338,140204443664448),(1339,69277555032128),(1340,968354193227153462),(1341,314466089898014505589604278304),(1343,1085495067438268552),(1344,1139544862318411972),(1345,11400551742402673942569),(1346,36572293687334791633207316),(1347,3416405),(1348,128105990062120),(1349,127558516514868),(1350,15503909030),(1351,314471831225602389870454898708),(1353,1085495068646228104),(1355,2629943),(1356,14056991010045139886135),(1357,604170356326571733470681735220),(1358,3164365417335621246404594833367072),(1359,124826276857169123924820030),(1360,11363739315200122454036),(1361,11474726029915203174432),(1362,3023207),(1364,139103255052384),(1366,262470492037476332793191841836),(1367,14020390255875379257397),(1368,8053899348),(1369,968383332164452484),(1370,93091568137790504435097629),(1371,10671390774),(1372,139654620700759),(1373,81919253839900),(1374,127557107761288),(1375,3416373),(1376,139103321096256),(1377,14352044306644888551455),(1378,68176164061248),(1379,15348154987920413311017),(1380,38388006850631808615448607),(1381,11806488200064943783967),(1382,572025328839942191),(1384,100062068400182),(1385,981897982156251301),(1386,2454463750954141672437497559515153),(1387,3383655),(1388,1144051206965936168),(1389,14093884494344469831742),(1390,9335052421375286984858),(1391,1008908029410410536),(1392,4464391319254735290388),(1393,1144046262251348174),(1394,14429487134),(1395,8859074590),(1396,1144015470958985270),(1397,11806488200064071442464),(1398,2039991),(1399,3121461),(1400,4686036011203080978492),(1401,138555176222816),(1402,7261870196599025378302320429162534),(1405,14020088513048594522141),(1406,314474553079777614144219832368),(1407,2576175539735826751410799137669158),(1408,136353804419100),(1409,1044962120432017574),(1411,136901613486132),(1412,136901613240372),(1413,56826376422338053885018252),(1414,11437553318590417354790),(1415,136905708339384),(1416,136897654063168),(1418,3121473),(1419,38387564200847577683779625),(1420,309521886338902304169849667620),(1421,101165606961285),(1422,1860051520981450790),(1423,71947041444919404058380947140167073820),(1424,77078097897519443577815218),(1425,11363716812595618291732),(1426,11806479219254303629329),(1427,35665710034614559919308829),(1430,38387896201690914952200230),(1431,1144046262788169905),(1432,314474552489409746191140593681),(1434,139652406214782),(1435,11363716799950899028004),(1438,117660025798686),(1439,76473634987712128386293907),(1440,1085487370118168709),(1441,11437553318590417379366),(1442,1121520016635379776),(1444,14093884494345342033979),(1446,1099005867595431973),(1447,13872514559911377379369),(1448,9298240003512342618217),(1449,14020097521899197399100),(1450,38388006895662307465281567),(1451,16712007863),(1452,1396163716931960851),(1453,314470925970277376929588224038),(1454,287221736446443471758726266900),(1455,1396163717401862197),(1456,11437373174605322436639),(1457,309521886338974364513270726688),(1458,134705074331846),(1459,1044962122311065735),(1460,292173496529775498564542390301),(1461,8855473070164419616798),(1462,314473646274736963220765335593),(1465,103364630306956),(1466,3547447),(1469,139102583488540),(1472,140204443664496),(1473,1148541614467727558),(1474,139650191532151),(1475,1724948479962562591),(1476,287221736446443472858439221268),(1477,995397782834733202),(1478,314474553190408551085203972127),(1480,1044962121102794887),(1482,114361021636748),(1483,1878069769794920477),(1484,111225344855152483302383633),(1485,93696104744499372399837215),(1488,14020088513050473570349),(1492,828762946683412593),(1493,7084252354570109820981),(1497,35062058781549237465686036),(1498,2398355982998929981472),(1501,136905372655799),(1502,38388006751547119590703133),(1503,1080973324325200008),(1504,14093884496544566927454),(1505,2576175540341064627155384631164976),(1506,3137895),(1508,5172588922931881048809895034667170),(1509,1085495068646211729),(1510,1108009218089869510),(1515,314470321470415540720478142508),(1516,2393604140929220606014768808468521),(1520,14093884498192089145375),(1521,12618104422856248574003),(1522,136353804632183),(1523,134156593717453),(1525,12349317253),(1526,886400735609443500039457857577),(1527,1148544913002610895),(1529,1013431426018943109),(1530,1315079681447600137),(1531,16912425077),(1532,1080990362929848404),(1536,14093884496542821785631),(1537,136353804714048),(1541,2576145825245690521095919175467039),(1544,1080943079768596521),(1547,8892344050210917417096),(1548,1085494518890414216),(1551,981902929958592674),(1552,14093884498194169970750),(1554,9297978754048064987190),(1556,14093884498192089202719),(1557,14093884496545103724606),(1558,287228385649131817761157406740),(1562,14020592917858610585653),(1563,11806425149670160670752),(1565,15570878597),(1566,76473782561670216627486877),(1567,1396163717401862163),(1568,1144051210724032608),(1571,8194385665763478767783038652121132),(1572,140202162667727),(1575,936845490053587077),(1576,140203907670182),(1577,932341889620869256),(1578,11806425149670294814737),(1579,108202919607636518030991401),(1581,14020088509750529458235),(1582,9408965508355497582782),(1588,136905708339252),(1590,14020088509750529499195),(1591,11437841578103627202598),(1593,15973802199),(1594,123159731798112),(1595,108312969494662),(1598,4685765761687045447728),(1601,127008694296791),(1606,1117025212765765648),(1609,38387453479834795660148768),(1610,9335169515514481582200),(1611,15938558905564990767164),(1612,1860056471401144375),(1613,11843381719552337100862),(1615,1117025213370474616),(1616,314474553190408538990576066592),(1617,1396185707164516383),(1618,15237582609869884022815),(1619,122408425186410819356295234),(1620,14093884496544365289527),(1621,140203907670231),(1622,314471831225579870772470718484),(1623,1099008065612054692),(1626,108202698242201285109932073),(1628,314473344264642967556124303377),(1629,623994323909180582197724250245),(1630,127557107327109),(1631,14093884491596093415511),(1633,1044948926292172936),(1634,11806425149670295044137),(1638,139103657705574),(1639,2576128491667288936085707345477676),(1640,31132238211059700178690080),(1642,14093884498194169970782),(1643,1139510768799842358),(1645,11437445232199360462895),(1647,140202431144134),(1649,14020088513050138124341),(1650,932341890560434312),(1653,15503908903),(1658,101165607035013),(1659,1108018014988288207),(1660,111225344855152483302244369),(1662,16712122552),(1665,119860593524820),(1666,12349243527),(1667,135805256892580),(1670,1099010816069132452),(1672,139648648118398),(1676,1148545463832297679),(1677,136897520074836),(1679,86321663098964),(1680,2474746160557239841457292339200020),(1681,314473646016437487651898409001),(1682,115457101809195093984813111),(1683,11363757332347545362452),(1684,35665710034617308832743456),(1685,1080990362929848399),(1686,990895282651799685),(1687,123709958094993),(1688,1144046262788145329),(1689,1116979029250982008),(1691,1139543212446990500),(1693,8560325195772399239301),(1696,123709823836367),(1697,8855473069064907989020),(1700,114362497958021),(1703,8855473088856117289024),(1706,9408884439714182652111),(1712,136347495702615),(1715,123709957972125),(1716,11806208975238309601309),(1718,16175079557),(1720,1139534415481462938),(1721,15033884793),(1722,11806488200064943972400),(1723,9408852908469007302810),(1729,1396185707835744309),(1732,711647912471830561),(1734,14905446628856175190060),(1736,35665710025607360463233053),(1737,15385147558008279416877),(1740,132505782591621),(1742,1855518784765788208),(1743,539804123523457941504101761078),(1745,11363577191111095369757),(1748,314473344264642967556124303389),(1749,1400686012485501032),(1757,16711868600),(1761,1697921934865915954),(1762,12349235336),(1764,11437445230550093045801),(1766,8265123243004034752597),(1768,1396172513494884393),(1769,309519165997544756919495245870),(1771,89464975227449398050234376),(1773,14093884498193834369118),(1774,4686036011203080994878),(1775,11806425149670295044141),(1776,15089914069593136472110),(1777,990895282651873413),(1781,2576165636820860997555478229082153),(1782,38388007003775087808012329),(1783,11806479219254303899693),(1784,13577312605488242360365),(1785,933444573054567718107344601165),(1786,14905541226988472623148),(1788,14020088505352482988085),(1791,14905446628856040955950),(1793,139104395132992),(1794,990895282651824275),(1799,115457101795695841719599151),(1800,945882908765622199109221318703),(1802,63473212919793457863606151971569352748),(1805,1013422629388877957),(1806,136350113235064),(1808,6936754980772325261445),(1811,101165002113040),(1812,1035927981732978822),(1813,3023169),(1815,9335151507164628492452),(1816,136348301197342),(1818,172884213733441533455185132102504478523436),(1819,623995533130310265680986349732),(1820,1013431426018943123),(1822,9408956494009484279928),(1823,1121528263711113328),(1824,1121528257067221088),(1831,11437373174605322559519),(1832,126456051982423),(1835,111225344864159682556985361),(1836,11806425167262682431505),(1837,7181353014),(1838,115457101755155197461012511),(1839,105563787657280),(1840,1139547610358268000),(1842,1013424827337719824),(1843,132506654990502),(1845,21103786620225480697445307646606786604),(1846,136349240860792),(1851,124826276857169123925016614),(1852,1396172513025081382),(1853,413521845775871021164353986589),(1856,9335151509363181977757),(1858,15827698258648691277843),(1859,140203907670151),(1865,14093884498194371297374),(1869,136905574121655),(1870,115457101755155196991250463),(1871,1121520012743393308),(1872,657599221734514785),(1873,139102583701558),(1878,4685909879623765975069),(1880,4686035998006323879967),(1881,11806479192865823432752),(1882,314474553079777614144354091049)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613037 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d426880f71159 0xe4c1b941918302 0x32fc52681530a76 0x276c1998a591782) (w 0x18942e286fd09a2 0x54402f898284a7 0x1b4c080825310e2 0x26143b0833d115a)) (q (w 0x60409a84d10322 0x6443b489de8323 0x130c0fe813509a2 0x1d344f24191826a) (w 0x1d543b38a2883fb 0x1da451042538322 0x8a170c1911082 0x22745ba89831ba2))) (q (q (w 0x2414030839517c2 0xb8405b82530202 0x198c19e80e501ba 0x264c0c081350986) (w 0x37405b80f10322 0x3dc170818101ca 0x39406e82e1016e 0x26220c8c7670302)) (q (w 0x23e2129c46515a2 0x11c412988fd099e 0x1d6c19e80f701e2 0x2dc0c881350e9e) (w 0x2de0c080e501ba 0x11ec129ca3113c1 0x64423d813485c3 0x28cc4f04321816e)))) (q (q (q (w 0x64409a84c30642 0x4fa05bc023016e 0x134409a81911082 0x210412980b7026a) (w 0x25c40c88135016e 0x17c01140b78202 0x40649d897080bf 0x34c420182d10795)) (q (w 0x16ec19685bd04da 0x13436085870906 0x27fc43780f70822 0x1841fe8101083a) (w 0x170c09a8365061a 0x60406e80e51396 0x40605b84531416 0xff407b83070659))) (q (q (w 0x60406e80e51396 0x4d408084d11416 0x2a1c09d4101816e 0x24145f0889504c6) (w 0x1840808a2901e2 0x282c28480f71326 0x1ac426889cb11c6 0x32c09a830b094e)) (q (w 0x60406e80e301ca 0xcb44f240dd816e 0x5444388a5917c2 0xcf407888f9146e) (w 0x4d455886c90ec2 0x22b41fe80f7130a 0x40605b818113b2 0x37408082e10269))))) (q (q (q (q (w 0x40408489de8203 0x3744568ab113b2 0x2dc0c081350986 0x4063b389f681bb) (w 0x14c4ec8135099e 0x33f205bc0b701ba 0x1d9c26789890dbe 0x1d9c50140dd8636)) (q (w 0x229a084c4cf0e9e 0x4d618d876517d6 0x40626780530201 0x23f45cb813511b1) (w 0x3c0118465158e 0x37415383b10ece 0x42408080b7099e 0xc6c6dd40dd9082))) (q (q (w 0x37637680dd004a 0x171c6ed8bc518ad 0x1bf457d41018c4a 0x4d629981a88213) (w 0xc2c09dcdbb0049 0x37606e831b0dda 0x4fe06e875b13c5 0x3741d8800f1621)) (q (w 0x59c3fa82c8801f 0x1f5c1f68b5906ea 0x1e9c08082230f76 0xa9c35983330a56) (w 0x18940df86fd108e 0x275c09d80230b8e 0xc6c1d887671622 0x210405b89db027e)))) (q (q (q (w 0x26143768ab1001e 0x266a007c0dd15da 0x17b401140dd8da2 0x4fe10480228277) (w 0x54626180ef082d 0x17140b3ca8d13ed 0x2af422a418193fa 0xdfc13d87ce8323)) (q (w 0x2bac6f083bb0782 0x139421e800c8353 0x5740aa8c530166 0x82604183c50792) (w 0x27a2129c45b1005 0x1b545f2826d80a6 0x2dcc58542d185be 0x21610b836d010a))) (q (q (w 0x37e0ae875101bd 0x22cc45e84d11161 0x13443b18886842f 0x107c17f84250856) (w 0xbf44bc80310e46 0x3dc07d83b10032 0x129c4eb403181da 0x20fc0be88f685c3)) (q (w 0xc366c48400860f 0x3dc0768979060d 0x84a018c03101e6 0x3a8a183c5590abe) (w 0xf94243431b81ea 0xcb635e8a808643 0x621b5c6c10b21 0x661eb82ff0ed2)))))) (q (q (q (q (q (w 0x20fa110c22107ad 0x8844e580191d42 0x8862fa80228033 0x13ba168c6d705a1) (w 0x153c22b43738936 0xe760298e6086eb 0x2aba1d6c6d10ee5 0x1b2c52b43c98c02)) (q (w 0x2ae15180aa8797 0xa4a151c55f05e9 0x1b2c175429380ca 0x65e358819685eb) (w 0x2ad21ebc5c717d9 0x17f41d344018d6a 0x100e1f28b40874f 0x66220bc5fb0c21))) (q (q (w 0x1b0439e41998b8e 0x10d6029893c883b 0x2a6a21ec0b714d5 0x1b54276443f8696) (w 0x115e362893288a7 0xef2204c6c50811 0x18b413743bd82ea 0x116e1a585e284df)) (q (w 0x272238c179096d 0x15740f9409d8bf6 0x11ae2e4846a83e7 0x1c4a23dc6fd1c21) (w 0x1b5c20344818baa 0x121e368869e880f 0x1c2a251c1790a3d 0x1b3412644b7833e)))) (q (q (q (w 0x1761ab805c849b 0x8a266c2a7188d 0x17cc011431d863a 0xa5e14b802289b3) (w 0x8a0d2c1a50045 0xa6c01142998532 0x136e2eb80228537 0x8a26ec5ef0045)) (q (w 0xa7401144e18bba 0xa461488022853b 0x8a037c06f0045 0x1a4011407580ea) (w 0xc16182802280d3 0x8a17dc2fb0045 0x73401141cb8396 0x74e0e98022839b))) (q (q (w 0x8a0e8c1d10045 0x6b401141a7834e 0x73e0e78022835b 0x8a188c3110045) (w 0x80c0114205840a 0x82e10580228407 0x76a011c2070045 0x7840da41db83c2)) (q (w 0x81e0f082a0836b 0x7020f0c1e1063d 0x179c17f41c18b8e 0x37341b9840a8543) (w 0x9040da431f9022 0x6d635c87790b2a 0x1b74205c31d0df1 0x215c0da84e78d72))))) (q (q (q (q (w 0xa8400c83dd1396 0xf6400c831e89db 0xa84212842b083e 0x103a18fc4ed0543) (w 0x884207441f80ea 0x9940ed442580ea 0x65454686be84cb 0x20442688831063e)) (q (w 0x10ae1ca83ca832b 0x1afc00c83d90849 0xbfc0ca89cb00a6 0x10941ee81b4884b) (w 0x660ca89cb0032 0x6442b84cf1061 0xbfc3b1883f1022 0x272c2f281951396))) (q (q (w 0x16da00cc2ff032a 0xbfc31c811907b2 0xbfc270882907ba 0x305a08cc8290dc2) (w 0x82a0cac083053a 0x1d409f41b580ea 0x19ac0c943d9860a 0x5b41b68e208327)) (q (w 0x268a073c0e70746 0x8920b6c053001e 0x219a14bc2970522 0xe0c15386d5129a) (w 0x6b41f2829287bb 0x2a5c19a44258836 0x13b61c182831b92 0x1fdc2d08a411735)))) (q (q (q (w 0xa1c5cc8e590cb6 0x13b421288bd08fe 0xf7636a838307ba 0x289a212c4770a61) (w 0xf9465d44ef8266 0x88420844f1835a 0x153407f450f80ea 0xe1436882e681ff)) (q (w 0x28a460589048a27 0x80c37280fd04e2 0x3f60e7804305ee 0xbde4f9840913e9) (w 0x14566e280f70031 0x145428dc05f0031 0x21f45ba842a8a3b 0x1b1428fc6af0dde))) (q (q (w 0x14961a38dde8a43 0xfe432384630051 0x27dc63981d302a2 0x172c2e2818100ea) (w 0x62296c64d0b86 0x191c23185d90052 0x1b9c63985d50b0e 0x10ac4c4402987f2)) (q (w 0x1abc3628dab01f6 0x3bc396802888c7 0x14e61f2840e8a63 0x14c42ed83f91875) (w 0x264088454398ea 0x3ac00c455b9342 0x293c45a455f81e2 0x337c47e8455128a))))))) (q (q (q (q (q (q (w 0x3bc1fc82a301ea 0x21f43e1831313ee 0x26242e586cb0dde 0xb6c17e83110336) (w 0x15ae05b89a105ae 0x27f416780f90fe5 0x22d46968c748aef 0xb4c18885cb139a)) (q (w 0x3d44c488fd0aee 0x26844fe856b0562 0x370c5a7456b816e 0xe0c2bb82d30622) (w 0xa7c47e86cb1402 0xac462480f51312 0x26844fe82a50d4a 0x33ac4fb429f816e))) (q (q (w 0x21f43e1831303e2 0x172c14186cb0dde 0xbf4188819b1312 0x15ac14f82d705b6) (w 0xa7e05b89a113fa 0xe0c169c0f511f9 0x2d3c43e8801198a 0x259a16bc6cb13fa)) (q (w 0x3ec4c482d70622 0x268419c83711402 0x1b0414f42d7816e 0xf2a14fc6ad05ae) (w 0xdc65ba82d78706 0x1bbc07a887d11fa 0x59a2b5c9890d96 0x21f45ba82e9037e)))) (q (q (q (w 0x156c37782a70d96 0x15ac3658c7500d6 0xa7c07d81811312 0x59e51989d70d5a) (w 0x26243658dab05e9 0x6420c0c1b701f6 0xfe4151856b99be 0x172c2e2807513ee)) (q (w 0x6040b345778b86 0x15dc4eb86ad053e 0xa3a0b3ca3313fa 0x59e519816701f2) (w 0x124420983e318e9 0x143a0c0c22100ea 0x55214fcc1f1b32 0xc3409683cb1546))) (q (q (w 0x9c414e82970622 0xbc01a8023027e 0x19b40d68022806b 0x26241c180350826) (w 0xa7c07a80fb11fa 0x24ac147855b18ea 0x59c0c0822100ea 0xd651980f91466)) (q (w 0x12140778861085d 0x24ac22a8c1f1892 0x1b1c2e4896e825b 0xfe407d89f71312) (w 0x100a147ccdf07d2 0xa3e1478c7500d6 0x275c3568a33006a 0xa3c0c0403582ce))))) (q (q (q (q (w 0x244431f8c5c8303 0x1341fc80fb03be 0x4b466f85590e1a 0x1ab40b380350302) (w 0xc4201aca3313ae 0x25f4377412d9172 0x6061c18b8882cf 0xe0c5cd8a9713a1)) (q (w 0xe0c3fb89d083bf 0x3d417488fd1482 0x4ec273428f854e 0x1b540df828e852f) (w 0x1d0c4c489fd1402 0x27dc0818aed0e96 0x27fc00789a100a6 0xc745f58c74851f))) (q (q (w 0xa7e01a89ff051e 0x2bca1f1c0690a35 0x1540c344038e86 0x1e5c3e487b109ee) (w 0x284c693838106f6 0x1f5c61b8cc503ea 0x27e44dc87f70f76 0x10be141834b054e)) (q (w 0x12dc16287bd0625 0x2d641728cdb06f6 0x171c0ef842f1482 0x1ac415381bf0696) (w 0x262463489fd063a 0x17ac3a58cfd13ae 0x1b6409b89f915da 0x27dc14f89e70da6)))) (q (q (q (w 0x27fc00789a100a6 0xd44ff8403006a 0xa7e3e884cc806b 0x1c7438f86ff0c1a) (w 0x12da201c34b0d66 0x159c5b0442f86f6 0x21a225bc1bf0706 0x10bc18944cd8d5e)) (q (w 0x1dd41728b5919b6 0x1b543eb87dd1482 0x27f2172c1bf054e 0x14c4ff85cb12b2) (w 0x2dc3d189a0885f 0x1b2c3778873172e 0x3ec4c444e78d5a 0x14c4ff84e70a37))) (q (q (w 0x27b2273c3f9085e 0x21f440083bf0506 0xe0c0ba86cb0dde 0x262450f805313fe) (w 0x10bc2738a0101f6 0x1ab41fc80f511fa 0x236402989ff1466 0xa52217c9d7006a)) (q (w 0xbd450087e5157e 0x6fc4d080b70e92 0xa0c5da429593ee 0x684500874513fa) (w 0x3d447e81750706 0x172436381bf052a 0x1424266429593ee 0x146a266c34901a6)))))) (q (q (q (q (q (w 0xd446c8a33052a 0x1f214ac42f13ae 0x1f636c8cfd0e86 0x188c3418c6f18b9) (w 0x290456b8c57196a 0x2682217c1bf0daa 0xa544ff800f00fa 0x3d45194295806a)) (q (w 0xc7458744e793fe 0x139c2adc13b0db2 0x27fa273c8fd052a 0x74c2dd45678ab6) (w 0x14c4fb457787fa 0xf2c17389ff0daa 0xe0c15387d71482 0x275c07d8989014a))) (q (q (w 0x139e01a88d909ce 0xa54188882d18e9 0x165609d8c688afb 0x159a273c4e70af9) (w 0x139e14a84e71466 0x139c4d0800f0769 0x139c3a989a0876b 0x15f614a80748acf)) (q (w 0x2fbc26d83f90ad5 0x15ae2be83b5052a 0x136c1fc82a30321 0xed414a856b0962) (w 0x243c28d41918afa 0x27fc2e28a0106ae 0x23644eb80d3001e 0x6444fb8a1f016e)))) (q (q (q (w 0x26841da856713fa 0x121a01ac4e7006a 0x3bc014419194b2 0x2dc29082d2852b) (w 0x27fc4fe852d1406 0x146c01a89a1001e 0xd42a18a02876b 0x150e61d8c7489cf)) (q (w 0x31d22b3c5e70769 0x26414d820d035a 0x59e2e481668ad7 0x280c36286af0ad6) (w 0x3ec4c483b5006a 0x268400789ff016e 0x150c1f484e713ee 0x59c03a43b58ace))) (q (q (w 0x280c36286af076a 0x2dc07d8989006a 0x27dc4d0800f13fe 0x159c2a183e909ce) (w 0xb4e1ca82d282cf 0x262401a8a0302ce 0x3c4ff8a3301f6 0x179c37441679342)) (q (w 0x307c53f43b587c2 0x205a22ac92b08aa 0xb8c15281bf0622 0x1b45ba89f70a26) (w 0x275c35686ef10fa 0x118c36080e50366 0xd450183850d8a 0x3d447e8c7502ce))))) (q (q (q (q (w 0x4b410644639466 0x263c30c81931402 0xc342e481ad0b26 0x27f41fc849f13ee) (w 0xf94296840f0826 0xd450183850d8a 0x28cc07a8c7502ce 0x35cc4c484630b86)) (q (w 0x2afc0f68b36825b 0xd2c35987e518fa 0xe1418e83151b92 0x167417087ee83db) (w 0x1acc6c182690fca 0x1bf40b386cd054e 0x205a170c0351406 0x9c47e430d81ca))) (q (q (w 0x6446c89d701e2 0xc3408880bd01c6 0x1a6436e89e705c2 0xd450181ed0df2) (w 0x1ae402989f702ce 0x27fc2e18b571312 0x171c4fe40bd825a 0x28045548757052e)) (q (w 0x27fc02989f7017a 0xb0442b40bd825a 0x2d5c4c48aa9070a 0x27f431281670bd6) (w 0x14c4fb80351406 0x280405e812d13fe 0x4b44ff8a010eae 0x7b63dd81f481e3)))) (q (q (q (w 0x4b44ff80f1052d 0x29a2078ca011552 0xb860b383b1006a 0x371402681ad0031) (w 0x19e4138820b041a 0x8343348590861b 0x275c18681ab081f 0x280c02989f71372)) (q (w 0x3a6c4c48167006a 0x136456f86f90d2a 0x27fc07882e113fa 0x4b44ff86b9025a) (w 0x4b45ab89fe85c3 0xc342f2876c861b 0x27fc0b383b1006a 0xc360788715025a))) (q (q (w 0x1424231c13911b1 0xb8c3f28a4516a6 0x59c01a8a03070a 0x27dc1868989037e) (w 0x27fc18a82e100a6 0x136607886b1025a 0x4b44ff831508c5 0xd4426c89d688c7)) (q (w 0x118e0b380f108c6 0x338c10d843908d9 0x223c44e84890fee 0x7745968aff1482) (w 0xd2c35982a71b92 0x2db4318862508c6 0xc344c48385037e 0x2f407886fd05c2)))))))) (q (q (q (q (q (q (q (w 0x1b340b389f91372 0x4b44ff805313ee 0x2d5a05ec0351406 0x66c01140f18276) (w 0x1ac63a412d836e 0x39dc0f642e1817a 0x3ac47e41ed8b8e 0x20fc45a8281061e)) (q (w 0x280c030807100d6 0x279c05e8167006a 0x2aa4500406185c2 0x2f2030c2e100c2) (w 0x18603080bd80ea 0x59e1068e29027d 0xc3607b80ed0031 0x23020ffc62503fd))) (q (q (w 0xd0c1a9430f8356 0xe9e1d38df286a7 0x118e0e884db1605 0x11b61c486311841) (w 0x12262e381bf16b5 0x15da196c5870659 0x83226cc2210c72 0x72c0228225034a)) (q (w 0x13840e6863c808b 0x2dd40df8af4834b 0x72e4388ad710fa 0x3400980170031) (w 0x5e07c80188027 0x14b607784e79ada 0x150e43e8b751ba1 0x62022c0450409)))) (q (q (q (w 0x2e00a800b0022 0x241c008c3951b91 0x565158a0d132a 0x1642102c3570801) (w 0x69e35e861d034e 0x8322b3c0690031 0x147211dc23b0482 0x90615883111026)) (q (w 0x147614e806f0419 0x90636080ed0481 0xa4402285670419 0x8840718a3d06c2) (w 0x6ac18886c105b2 0xe0c0e28104808b 0x236a082c6c71736 0xc4402d45678916))) (q (q (w 0x15f61c188f88ad7 0x26142cec0f50796 0x1bbc43e8b7501f6 0x1d7446545b18d5e) (w 0x16de04f80128b67 0x79a2dfc62318b9 0x278c4d888d50466 0x371407c82a08467)) (q (w 0xa1c72b42a197d6 0xd626a80348b83 0x137453c80e109e1 0xb5c48345d381f2) (w 0xc7a16bc74701ea 0x12ac3bd45d789e2 0x2acc089801b04a2 0x84c2588bcd1aee))))) (q (q (q (q (w 0xa9c371800b1a82 0x3ec16b89948bbb 0x1b1c377887d16ea 0xb5e3a386af141a) (w 0x13322e9c0750ba5 0x177e4c588cd0d8e 0xe0c47f45d38ba6 0x31b407a83cb04a2)) (q (w 0x17fc6c98b75148a 0x12fc43e887310e2 0x1bbc06780d50976 0x174c36582a7121e) (w 0x1abc16b834b01f6 0xb5e3a380ef0666 0x123c310810d0475 0xf940d684130b26))) (q (q (w 0x170c07c831f09e2 0x1d4077874705ae 0x8ee01a852d0016 0x2a2406580f90bad) (w 0x3ec4bf800b121e 0x50c20642d780ea 0x182427583f3094a 0x1b8c2ee84f30afe)) (q (w 0x153c6b38a87134a 0x33c06a82508287 0xb5c1aa83430286 0x2e5c46780fb12fe) (w 0x1bbc43e887316ea 0x14b46a78747135a 0x268c363807501de 0xd4199823b134a)))) (q (q (q (w 0x16c44ce41438d5e 0x276436389df0b8a 0x1d144f1423b8286 0x116a128c99d0696) (w 0x261216bc353082e 0xe0c694431f81f6 0x94407a88f902fa 0x275c11d831f054e)) (q (w 0x50c4ec86c7133a 0x50c296823a8287 0x145211dca330287 0x1d4182825197d6) (w 0x13c40828ae686a7 0xa9c4878427019e 0x28fc1a984dd04ea 0x1d1c465834b099a))) (q (q (w 0x20042688a6d00ea 0x1bbc43e878716ea 0x105e3a8897b0d5e 0x105c2e2875113dd) (w 0x50c11d8a6d09a2 0xea220bc1430876 0x5d428a89290056 0x22c447c849d1752)) (q (w 0x21f44008b2501e6 0xc1403a86af0dde 0xea43a889de8753 0x278c37683531602) (w 0x13c21d4c97b0e8e 0x1d44530845b89ba 0x26141cf8e4f0196 0x1d43a383a913c6)))))) (q (q (q (q (q (w 0x21f45ba87870476 0x27544bd86af0dde 0x8ee20b899d0286 0x277c1d4c7511465) (w 0x105c4ec823b0b8a 0x13442b541438286 0x105e284871e8477 0x34bc20885111045)) (q (w 0x1296005849d00de 0x10ce27c87170865 0x1bb4580820f082d 0x33342e289ee882f) (w 0xa4410644bb86ca 0x1d418881388523 0x4fc02681668b63 0x1d426e81ab0ba7))) (q (q (w 0x50c12081430622 0x4fc02881668287 0x26403a82a080a3 0xa863aa80348483) (w 0x134402745d78286 0x1b1c365898a8bbb 0x1d2412082328bc7 0x27644c289d703aa)) (q (w 0x28cc0a183010bae 0x3ec69d801883ab 0x137403a80ed01ee 0x50a0eac1d501db) (w 0x50c05b81d50eaa 0x240a0a1c1430ea6 0xf940a841d58706 0xfe426d8075083e)))) (q (q (q (w 0x1b2119ca8d03a6 0x2cfc08c8241835a 0x69c00982250962 0x161c26d88530d7a) (w 0x69e54681cd03a6 0x337c1518abd0425 0x7361fc84db00ea 0x82c11b839b1791)) (q (w 0x136c03a830507b2 0x56c1ed423783a2 0xfe414480c30966 0x35dc528415b9906) (w 0x164c06280c107c2 0x87427882470232 0xb1451f80cb0336 0x1ab43968da3073e))) (q (q (w 0x8dc13a82a700ea 0x34643a388cb0696 0x136c01a815b0b0e 0x4fa060c00b0286) (w 0xf940d68cbb021a 0x29041e5838315ce 0x16f41fe80c10fae 0x9d403a84d10dc2)) (q (w 0x56c2c38747046e 0x50c26d80350016 0x1f5c52082f4818b 0x3140db81d30182) (w 0xd40ad823704ea 0x300c005814309b6 0x1bb426d803502b6 0x3662060c1430016))))) (q (q (q (q (w 0x1d4390815119be 0x18e433084d909c2 0x1d4401a40c587f2 0x3ac1f140c18182) (w 0x136c0ad41518222 0x30615080c08513 0x1cb42c38d19034d 0x4620d3c4db0dc2)) (q (w 0x69468c82250572 0x6ac3608be700da 0x1b84396858705f2 0xa22036c4d909c2) (w 0x6960a181198016 0x30411d42a1806a 0x2c03640c18542 0x8ee0e6814280db))) (q (q (w 0x31451942a19466 0x694062c1430542 0xe6e2788a60834b 0x8de0a1800b046d) (w 0x29421ecc7470189 0x87404385810a92 0x127447a8b910146 0x41c0bc88d51162)) (q (w 0x8dc4c2815f080e 0x50c26d89d5018a 0xf644f181a500ea 0x32c1cd43db8182) (w 0xe6e4f18075073e 0x1bac20fc3e514c1 0x1604386887f0d1e 0x155c6b3821d14a2)))) (q (q (q (w 0x1a3453044d991f2 0x2c94458849d0822 0x161c68c84d91602 0xf6c1cd8abf0ff2) (w 0x8dc4c289df0dda 0x1d40a184db018a 0x3041ec89e3034a 0xf663aa899c834b)) (q (w 0x1d4406280c1034a 0x1d1c15040c5818a 0x161c0d5836a834b 0x278c19783e70c16) (w 0x23e40ba8383034a 0xc442d88a471602 0x1bb41d8823b09b6 0x261436580c50286))) (q (q (w 0x26720d2c0c1046e 0x31406081a5016e 0x1b60a180c500da 0x30643e8b75127d) (w 0x24a2062c429092d 0xe0c43641a582ea 0x236c2458a0d13a2 0x1d544c589a3014a)) (q (w 0x265211bca0901f6 0x6211dc0fb0e8e 0x7842ef80f917d6 0x3bc2e580fb0dda) (w 0xa8407d897e8543 0xa8601a806d0476 0xa821b5c0fb1315 0x8da150c0350eaa))))))) (q (q (q (q (q (q (w 0x20045ba8787127e 0xa8436586ef10fa 0xd403686ad0b96 0x24fc07d8990846f) (w 0x1724377887d16ea 0x1ab411b8a090d8e 0x113c6e9423780da 0x34bc279821d1bf2)) (q (w 0xe1c1be891d042e 0x2cf44e8834b0dda 0x21f44008873148a 0xa864f785c90dde) (w 0x85c32c80870655 0xf841be891d0852 0x87447d83730862 0x154c2ab854906ea))) (q (q (w 0x274451f81970542 0x232c5cb834b04be 0xccc37682750e8e 0x27bc2ee899f0506) (w 0x291443e880109a2 0x1bbc43c886310e6 0x25ec01a8a6d0b92 0x24fc356806d046e)) (q (w 0x1724377887d16ea 0x1ab411b897b14da 0x33d4454423780da 0x56a150c1e1119a) (w 0xd411b800b0baa 0x2c2e1815a8657 0x161c2ea885282b7 0xdd404380a286fb)))) (q (q (q (w 0x1c9400c43db80e2 0x1a2c1f083e506ea 0x87412385910b26 0xb1451f80cb0336) (w 0xd2c3568da3058e 0x175468c899f1196 0xd42ee87470b0e 0xdd611b832b09a2)) (q (w 0xf6e24e83db1a5d 0x1c7410b8a3f09e6 0x1fe4447891d15f6 0x19dc1ba8abf0f0e) (w 0xd2c35686ed0cf6 0x34640af899f1196 0x17743a385870baa 0xcac03684d1006a))) (q (q (w 0xf6c10b4375846e 0x21ac51f8179043a 0x34645b38375099a 0x1ab4376815f0baa) (w 0x232c1a582830b96 0x17743a38587133e 0xcac03684d1006a 0xcac2688b3d046e)) (q (w 0xdec2cc82f4846f 0x21f412f8b7503ba 0x243c5a780cf01aa 0xd2c11b827517ca) (w 0x1ab437687471196 0x267c4f589b50b96 0xcac26880350bba 0x13444f7423780da))))) (q (q (q (q (w 0x8de195823705eb 0x81a033c0670411 0xf3c04280a30142 0x22a424e888d0106) (w 0x309417888cc8143 0x103463b82da8413 0x2e2c60f82b316ca 0x5740aa85110afe)) (q (w 0x1c342df83cc8567 0x35042c08d9f08ea 0x15fc49242f18a9e 0xacc01782f10a22) (w 0x2b5448e83790672 0x1b42e5800b02f2 0x3ec05b897f01de 0x192c2a780e301f2))) (q (q (w 0x1ac050806b02be 0x3bc35680f905fe 0x38c43c886302be 0x2d3c43e88010412) (w 0x25fc11d87150bc6 0x1b401a80fb016e 0xcc462e402f846e 0x2fcc5c586410e1e)) (q (w 0x1c2a780df02aa 0xffc00940078106 0x3172050c69d0e1a 0x1c3ff864304d6) (w 0x3bc2a780650106 0x1e32580a101ca 0x19664182a30025 0xbc4b2815f0c96)))) (q (q (q (w 0x19dc211402f806a 0x5d43fc886b148a 0x1ab461288cd0412 0xbc38a82830b96) (w 0x3ec05b897f0476 0xbe11b803500da 0xbc050c0f511e1 0x984103402f81f6)) (q (w 0x1efc6f786ba81bf 0x16fa104c6cb0706 0x1a0c5c185ab0d3a 0xb8c17483e906f2) (w 0x8244d181bf08a6 0x2dd440086cb0b96 0x218c4388ad710fa 0x3e417f801b10f2))) (q (q (w 0x192c03280ef0a9e 0x3bc05b80f905fe 0x172c01786cb0dde 0xcf40af86ad00da) (w 0x19611b80350e8e 0xa8c0358e1b0425 0x8ee4b283f91906 0xe0c0d08dd111b5)) (q (w 0xec6eb41a18d96 0x1f242d587770ca2 0x1a0c15789c10036 0x114c17482ff0722) (w 0xd141ac80f905c6 0x269446781bf0a12 0x2dd419981a11346 0x21cc522887d0f86)))))) (q (q (q (q (q (w 0x1b2c377887115ae 0x19411d86ad0b96 0x2dc0368747067a 0xbc01a80ef046e) (w 0x63c6578b8280cb 0x6cc229803707d2 0x23fc0df86c107ca 0x1ab42e586cb0dde)) (q (w 0x98607a88f28343 0x2b94087810d0341 0x1d1c4b3823b01ea 0xbc01a823700da) (w 0xdb40d7402f80ca 0x37c05640658d82 0x37e4e688ba815b 0x6fc07a81d505c5))) (q (q (w 0x1724377887d16ea 0x68636586ad1412 0x3d4481800701bd 0x25940ad86ad0016) (w 0xd407d89910342 0x1e0368237005e 0xd4407a89351205 0x1d1c511800711c2)) (q (w 0x3ec4c881a102b6 0x1ab40368035005e 0x8dc05b802f1352 0x134411b8318800f) (w 0x2fd40f8402f800e 0x2a2c57340df83ea 0xe0c0adc5870baa 0x1bbc43e8801198a)))) (q (q (q (w 0x267c35685cb0d96 0x68603684d10bba 0xb3c1f08b2115a5 0x63c06485910b1e) (w 0x346410e815d02b2 0x1b0402d85870baa 0x32637080e30e8e 0x7c0f2809d1381)) (q (w 0xa0c1898dd70866 0x291443e87c316ea 0x1bbc43c886310e6 0xd3c35685cb0d96) (w 0x56c4f4415d867e 0xe041c1815d02b7 0x232c4da886b077e 0x1bbc43e88010e8e))) (q (q (w 0xa0c35685cb0d96 0x1b426885dd133e 0x79404e8168835f 0x29b41898dd7003e) (w 0x33140d0837b0702 0x21cc52287c316ea 0x21f440087471196 0x1ab42e586cb0dde)) (q (w 0x13442ee899f0506 0x18a40ae409d80da 0x172c36586ef0396 0x3244f4415d8d5a) (w 0x27419c83b302ba 0x267c3a388cb136a 0x1b426881af0bba 0x8dc0038035005e))))) (q (q (q (q (w 0x3260df82b6813b 0x1834307834502b6 0x14242118175032e 0x27446b820f082e) (w 0x8dc3a388cb035e 0x13442ee899f136a 0x2b5c4398a45000e 0xbc36586ef10e2)) (q (w 0x1ab403680350b96 0x27622c83cc805f 0x1e003802f05e9 0x2dd42ce402f863e) (w 0xcd41c1867082b7 0xbc2e580f511f2 0x1b44ef828313ae 0x1d244ce415d800e))) (q (q (w 0xd020d0c00702ba 0x21f43c382a70402 0x6be36586af0dde 0xfe44b28b650901) (w 0x24fa0e5c93f13b2 0x76a0eacb750d96 0x17542c380470c86 0x1b8c1f08c73151a)) (q (w 0xc1c0ea89d9008f 0x2dc5ba82df0396 0x1bbc43e815d133a 0x277c2e581a117ee) (w 0xbc365806d000e 0x1d540ad899c82bb 0x1abc377887d02ba 0x1b400389df0b96)))) (q (q (q (w 0x278a0adc02f0d96 0x5740d0c0070e8e 0x6400d820882bb 0x267407a88f901f2) (w 0x20040ad80ef016e 0x21e4431887d16ea 0xbc365815d169e 0xbe036800713be)) (q (w 0x23e2ae8127011d 0x6840adc02f1465 0x68600d8a6082bb 0x276c22387b30346) (w 0x16620e5c0b7133a 0x87206cc0d91d0a 0x2984446814f013e 0x23c61b89370672))) (q (q (w 0x2c46a8abb030e 0x2dc4ce856d13be 0x1512047c8b111f2 0x1c0432c409f8c0e) (w 0x16941f585a712e6 0xc25781c9098e 0xb1c0208be2829f 0x2202020c0d70eee)) (q (w 0x102000c001003a 0x131a00ec7b9029e 0xc01d80d71646 0x400e81f500b2) (w 0x69461b891d02c6 0x21cc35585cb0696 0x21f43c387c31002 0x21e44318871103e))))))))) (q (q (q (q (q (q (q (q (w 0x269c1c386c9169e 0x656187990f16 0x417e882d0e45 0xf644c289b113b6) (w 0x5740ad89df00da 0x6003802f13aa 0x97c1a78031186d 0xe1ec887d1002)) (q (w 0x2614001800106d1 0xbc4ea86c9169e 0x1c4ef815b02ba 0xc41df400180da) (w 0xa0c000800393a2 0x21f4400898507b2 0x1b240ad815d169e 0xbc4ea806d13be))) (q (q (w 0x1ac5304001800e 0xe7c0f080cb0222 0x131a00ec3b105be 0x2e420c84df0c0a) (w 0x15c06c8599023a 0xd4404781cb03ee 0x1e641c1837b1362 0x1fc43d084470f5e)) (q (w 0xee0df89db1b1a 0x106228809d07e1 0x183469782cd0a15 0x12b438e871b09e6) (w 0x27c02084c70cfe 0x1cb40df81bd0076 0x23e42ab856d13be 0x1fc4223882b0706)))) (q (q (q (w 0x37c4ed8d8d1016 0xee4ed84470f66 0xd3c32f81310e3d 0x155c00e803b0c1e) (w 0x172c376838311f2 0x1f0c400887b0d56 0x21cc522887d0f0e 0x21e44318871103e)) (q (w 0x1b240ad815d169e 0xbc4ea806d13be 0x56c1ec8001000e 0xe9c29b401d800e) (w 0x202402084c70a7a 0x6fc0de88330f9a 0x2d8434086850372 0x207c43e8b751142))) (q (q (w 0xcfc43c886310e2 0x276c0d085988077 0xec171833f1362 0x26c44ed8def0772) (w 0x30fc40086ab0b96 0x1b245a7887d16ea 0x2d7c05b403b93be 0x1cb400e803b133a)) (q (w 0x5745a7887d16ea 0x275403689df0d92 0x60008007005e 0x56c000828307b1) (w 0x6036800713be 0x241a003c0b712fd 0x1d44000401d81ea 0x31447438264805f))))) (q (q (q (q (w 0x1061538a128077 0x316a017c02f0069 0x124400940358686 0x10d202bccdf0e42) (w 0x185c009870d0ab2 0x18e4463803b04ba 0x1661a58b188077 0x2047c02f063d)) (q (w 0x15f4171409d8e8a 0x1bbc43e8b7501ea 0x6fc363809d17ee 0x23c036802f13b2) (w 0xfe402b408f9466 0x28cc15185db0cc2 0x15e000808f0c72 0x15a047c34b03b9))) (q (q (w 0xea202bc0010ea2 0x15c2e489d91956 0x15e017800100da 0xbc02b87531339) (w 0x6b410640018002 0x2eaa017c06909ba 0x16dc05840578696 0x1234009406d8932)) (q (w 0x27614e849900da 0x396a04fc31b1329 0x2e630085fd1952 0x366397816b0e69) (w 0x14bc2b881a9138d 0xb1c10882c881bf 0x4c615482ba823b 0x53e72c8e2b0b81)))) (q (q (q (w 0x56e4c98743132d 0x1be2062cdf10189 0x1adc09d874315b2 0x13dc5ae415d8dba) (w 0x2e6c66d81c51bc2 0x203c2c587f71482 0x13d435a89c70fa2 0xe0c0be82a709fa)) (q (w 0x34b420d41638daa 0x22f45ae833902d7 0x58c313814f097e 0x2414505817d0706) (w 0x28a450a80f5039a 0x13cc0ad82a702ba 0x53e07d80630d6a 0x1b7435b813b0815))) (q (q (w 0x57607a890482b7 0x56c3b7416382fa 0x15b41d8814f0e5a 0x53c0ad8a20829f) (w 0x22741258492829f 0x14bc31987351926 0x1e720adc6d1070a 0x2f5c66d81c304fa)) (q (w 0x1e2404e4187854e 0x5f445e890500de 0x4b4164409d830a 0x9c45ba87871686) (w 0x329c39a8c93113a 0x282c5eb81871bfe 0x117c09883470466 0xe1415389c9142a)))))) (q (q (q (q (q (w 0x27425f80750442 0x13f40a787570d6a 0x1d14514413189ea 0x53c3ab89930262) (w 0x270c03688bc8263 0x1e2464f827104ee 0x4c607d813080db 0x12fc22f8de103d5)) (q (w 0x53e3268a150d6a 0x1fdc482806d077d 0x336c05f8a410a66 0x56c3e8884d0b9a) (w 0xa9c5148385029e 0x13f427a89930e8a 0x27432689c9142a 0x602036c0fb0262))) (q (q (w 0x182c3958339097e 0x15b41d884f307ba 0x1b451086bd0d6a 0x2742778904813b) (w 0x69c505409d8e2a 0x264a04ec00b013a 0x1dbc04e813181f6 0x1b6036856d0762)) (q (w 0x1b40be81331209 0x1b614b89e1052e 0x5f404ec0f511f1 0x307c66182128267) (w 0x14044f0414f8016 0x1b614b806d11c6 0x289c0adc4ff13c1 0x1e04116418580da)))) (q (q (q (w 0x13fc0998ab106ce 0x13fc04e413380da 0x21746dd41338266 0x1b60c2806d0266) (w 0x274099c17d0f01 0x13fc5588367045a 0xbcc06341858e2a 0x4c2588add03b2)) (q (w 0x17541be8a8d1aaa 0xa432786e70b0e 0x282c07786bd06fa 0x31e0c28a2709e6) (w 0x31c20d83e50659 0x31e5058185144e 0x288406384ed0261 0x22f20c3c15d00da))) (q (q (w 0x2f5c490828102d6 0xfc19c83470676 0x1d140ae8a291392 0x614513806d09e6) (w 0x140447184fd09ea 0x31e0c380c713c2 0xd1c19d8d2b1cd5 0x26f4502803f1242)) (q (w 0x1d0c507886d1412 0xa0c55884f509fa 0x614506806d1412 0x28343ab80c700a6) (w 0x5ae0638053030a 0x26120c3c74313c9 0x61c24481a595da 0x61403689e313be))))) (q (q (q (q (w 0x28920c3c16b018e 0x9ec50b41a78e86 0x37c46f873517ae 0x29045ba87f7113a) (w 0x6a60df83851686 0x2bb411684ed0039 0x1adc2f58e9a8393 0x76607a89088397)) (q (w 0x1d0c4cb81e589da 0x288a0e4c1c90396 0x23c20d3c1c9034e 0xa0c1e88aed013e) (w 0x385204fc1a70912 0x227442d80df11be 0x29045ba8abf0fee 0x6fc1c28b430fca))) (q (q (w 0x27145088aed1322 0x13f427a81a7013e 0x6140368187097e 0x278a04fc16b018e) (w 0x31c04f80df8eae 0x6a45154187830a 0x13d45dd874b045a 0x1d5c50c833309fa)) (q (w 0x31c0b5809f030e 0x27da036c06d030a 0x1d8c4eb409f8916 0x1b43ac89d6818f) (w 0x261421681fc82d7 0x2bb455889df13ae 0x1b40b58af3018e 0x5ae03682e0818f)))) (q (q (q (w 0x326c1dd41858eb2 0xa9c1c18d22830f 0x23c20d3c9911206 0xa0c75a8afd0716) (w 0x9ec44788768353 0x19e43ce81dd0a82 0x264448181a70706 0x1ad436681a91422)) (q (w 0x1a1a0d3c6fd0696 0x77454781bd097a 0xe2c15386d103be 0x282447f898b0506) (w 0x14c37e80f5034e 0x141c27c834b0d6a 0x69e3b180fb0666 0x6f636a81bf03bd))) (q (q (w 0x283c4848a25132e 0x1d8c0d380f50e9a 0x2bcc063805301f6 0x31e0b5806d030a) (w 0x3e40b5cdc50031 0xc740c2c07517d6 0x122446640c7818e 0x1d8c4ef41a791c2)) (q (w 0x261421689e48393 0x2bcc0e48ab115da 0x7264eb874d0eb2 0x1d5c4fe84890a35) (w 0x14c4fb8a0315e6 0x14245798743052e 0x7763b181cb91b2 0x7ae05283851505))))))) (q (q (q (q (q (q (w 0x2bcc28480fb034d 0x7760ee81cb0eb2 0x236c284839d15e5 0x2bca0eec05303ba) (w 0x239c28481f78eb2 0xa5c0e5874d03ba 0x31e03680c70392 0x106a0e4ca591841)) (q (w 0x3d40e5c0ff0c96 0x264c368842083bb 0x28a445e817901f6 0x72c2c087510942) (w 0x3d4482875d144e 0x31c279806d13fe 0x1b40ee89fe8397 0x33d44b241dd818e))) (q (q (w 0x8061d880fb03c2 0x290407d8d831325 0x80445e84c90fee 0x72c07a89050716) (w 0x1ac4b24201818e 0x264c1cf80cb0222 0x1fe455f80fb03c2 0xd2c69788bd123a)) (q (w 0x8045148747144e 0x72c07a89050762 0x1b406389ff03ba 0xe43fb420189e6) (w 0x5e414383bf0073 0x24141c58d2f117a 0x7740e58a2101ea 0x27fc07d899309e6)))) (q (q (q (w 0x282a0e5c0c700da 0x5e445c86d50512 0x1d1c5138d2f117a 0x264c0e583831452) (w 0x24140ee820101f6 0x31c4ff84f301ea 0x289a0e5c00b00da 0x3ec1cc41dd8ad2)) (q (w 0x31c0e588e313c2 0x28a43a381dc8403 0x27fc0e588e30402 0x26b2036c06d018e) (w 0x31e4ce89a109fe 0x218c12681530189 0x1f745208ad714b2 0x612062c6250fae))) (q (q (w 0x278428088e314ca 0x1c0a0e5c9ff00da 0xa5450541dd8a66 0x241407d899303ba) (w 0x28843a48a2901ea 0x26ac4ff81cb144e 0x1b45138e0300da 0x44407783e28397)) (q (w 0x72a100c06d14ca 0x106a0adc9ff02b6 0x278428488e301c2 0x56c3b08a270402) (w 0x5720e5c06d1356 0x28a431282c1072a 0x72c50585c70eaa 0x1da451080fb1326))))) (q (q (q (q (w 0x72e03689ab02b6 0x1da40e587550529 0x56e03689ab02b6 0x14044ce41cb852e) (w 0x3c03689a1119e 0x15bc73b420182b6 0x2672062c7d7018a 0x472104c00f097e)) (q (w 0xb041c98209018a 0x3ec4bf82a7037e 0x171c3a189af0c4a 0x26940b683331352) (w 0x13d435a8715026e 0x1d5c007899d09fa 0x26840e58201018e 0x316036815b001e))) (q (q (w 0x31e31285c703f5 0x476160839504c1 0x26a44bf85c70c4a 0x26bc14b876301f6) (w 0x3c0b680c50e9a 0x1f22036c06d02b6 0x3282062c34306aa 0x1e20adc34b0d66)) (q (w 0x119c31040798c56 0x72e26e802f0b26 0x8920fdc06908b5 0x2c3ff42018016) (w 0x83e005836e8413 0xe8a092c00b0249 0x2c11c42118016 0x8b60058ab2844b)))) (q (q (q (w 0x39a022c00b0089 0x10dc03f400b8016 0x5240a683250042 0x9e43fc87a50776) (w 0x1745cb8885050e 0x2854510893911a6 0x8651383490d6a 0x4d203fc3f9047d)) (q (w 0x1f8c09840e782ee 0x24141198a0b0c4a 0x15e441a8a5901ea 0x3d4482853300da) (w 0x444015841a826b 0x11fc45e82990166 0x29da015c07508ea 0x24140bb802b026a))) (q (q (w 0x28844718a6501ea 0x4d638a89ab13fe 0x3d44c981dd1209 0x1d24514417781f6) (w 0x4d45108a0b02ee 0x57209ac9ff1356 0x14c409a41dd8a66 0x106a09ac71514ee)) (q (w 0x1d407c8167035a 0x3b653280ed09ba 0x32211bc7e5127d 0x1c7438f81970c1a) (w 0x21144478359006a 0x264c2008b970f0e 0x171c1ab86b31392 0x3b44f080fb0193)))))) (q (q (q (q (q (w 0x2884471806d1416 0x28a4073890481db 0x29940e6802b01ea 0x11a015c9ab1442) (w 0xa8c66f888701f6 0xfe401580e7852a 0x238c09a8a2701da 0x6040ae402b93fe)) (q (w 0x60c4f086b501a6 0xac47181310692 0x8144c9402b93fe 0x42444780fb0f0e) (w 0x1d8451387551452 0x2412076c9e11356 0x2afc3fc80f5145a 0x3b41a489e1014a))) (q (q (w 0xae09888e30056 0x26ec076c75f144d 0xac4c98135872a 0x14cc50586cd11c6) (w 0x3ec07a89051452 0x27fc4d5802b0ea6 0x1ddc03b828a839b 0x8ac3cb87c90faa)) (q (w 0x45c08a81c5076e 0x1b541a482eb0706 0x5240a682a719b6 0x2afc52087a50ff2) (w 0x34c05287d70fbe 0x28544e4806d13c2 0x60c1a4802b0c9a 0x3d4482813111c6)))) (q (q (q (w 0x1de4ff81cd1416 0x1f5c5208b9b02b9 0x6fc36a89e1014a 0x73403b813111c6) (w 0x1b4409a40779416 0x3d448288e31326 0x26ac4ff8a2903ba 0x28a407d8ead0056)) (q (w 0x3d448289ff11c6 0x337c64f8720822b 0xfe408a81178efa 0x1de01580770bb6) (w 0xae03b852d0055 0x1de0be853307f5 0x3bc20d83e31635 0x289a08ac02b14ca))) (q (q (w 0x45209ac9ab0e92 0x5265108a2902ee 0x1dc490865507b9 0x3ec4c980f5120a) (w 0x524312802b00da 0x1de51089ff1452 0x32540a4c8b9144d 0x22f40418d2d18a6)) (q (w 0x1fdc19a8e5904e2 0xb9c6948a410672 0x24140be83830836 0x264c15386d501ea) (w 0xac03a80fb022a 0x149c6e9414d9442 0x33e421281990af2 0x171c0bd828508fe))))) (q (q (q (q (w 0x5dc03388bc82ef 0x29144318839006a 0x2fac3f287e90fd6 0x3e420d893f1a66) (w 0x241451089c900da 0x4d435986d501ea 0xac4d580fb1326 0x282c03b89ff029a)) (q (w 0x2884276815c806b 0x282c01a8131029a 0x3b44d5403593fe 0x1de5aa815c80cf) (w 0xd44ff8a2900ce 0x3ec4c981bf054e 0x26ac3a98a0b022a 0xfcc2874067806a))) (q (q (w 0x2b6c0f140ed890a 0x1fdc44e88bd08fa 0x326458f8d2d0af2 0x289c64a841b107a) (w 0x2fc19c83470676 0xe14299803f1d62 0x28544e4806d1452 0x264c36a82a7026e)) (q (w 0x3ec07a890502fa 0x2fe07689ff0056 0x2fc1c187450291 0x1b5407a890502fa) (w 0x2fe4ff80fb1326 0x37142088beb0459 0x22f42f38071093e 0x2c3452087f70892)))) (q (q (q (w 0xb7c15381bf03c2 0x28a409883b10056 0x282c01a80bf13fe 0x6fc2b0413580ce) (w 0x5f409881498daa 0x1d1451380f5120a 0xd403380bf026a 0x106a01aca0b13fe)) (q (w 0x5e445e806f032a 0x3ec4c9806d02b6 0xac3ae8a27022a 0x264c0638a2080cf) (w 0x1d5407d87691452 0x241450589ab022a 0x315205fc03501ea 0x1fdc69788bd02f2))) (q (q (w 0x144c3258a4101fe 0x28a43b585190836 0x264c1c182a70762 0xd407a890506a6) (w 0x31e51080bf0056 0x1d1c20d810d03f5 0xac01a8185018e 0x1d440338a28818f)) (q (w 0xd407a8905018e 0x106c0f08bea806b 0x2fc1d8803501f6 0x14cc53d402b8056) (w 0x2d4c4a6888e806b 0xd2c1c182a70da2 0x2fe119802a80cf 0x2fc01583f901cd)))))))) (q (q (q (q (q (q (w 0x1b444b48a42817f 0x11d42a840c7872a 0x26ac0be841b006a 0xe540638a270ebe) (w 0x28a407d8993054e 0x2fc07a890500da 0x45a01ac9ff0056 0x272a063c5db07f2)) (q (w 0xd4641886f0186 0xfe405f85db018e 0x1c02015c02b01de 0x23c64b4035889e) (w 0x23e1c286d10696 0x122c46d844b1959 0x276435a808f141a 0x2fe1418053141e))) (q (q (w 0x23c2061c6b3011d 0x5f40a440c795da 0x424577820481cf 0x45e0378690822b) (w 0x1c740cb87e1056d 0x183456b8a4518da 0x1fdc3fc80cf01aa 0x2bb408e897e8263)) (q (w 0x3c4d786250b8e 0x47614b816d1202 0x4d636a873f046d 0xf9446e819b1975) (w 0x3bc49f80190fca 0xa5c09a80cb01f2 0x25fc36a874314ea 0x4742f5816d15da)))) (q (q (q (w 0x4d66dd810f001e 0x1fac431883902ed 0xccc455893f0fd2 0x13940a741498daa) (w 0x20c65e8d2d02aa 0x3bc07c810d0032 0x20e03885eb1b76 0xce41a180570292)) (q (w 0x268407a88f3026a 0x2bb43a6897f14ea 0x5b44808297001e 0xe42244057823a) (w 0xd2446d8083116e 0x2fc4fb8c7d0672 0x2824507898b0506 0x2bb414b805700a6))) (q (q (w 0x2fe24481e48073 0x2fc4cb83d10141 0x262205fc28315da 0x2bcc3ac8a030912) (w 0x240a05fcaed017e 0xce401f811d81ea 0x1fdc22488bb0106 0x23844fe8b0d1482)) (q (w 0x7ac3ac82a7037e 0x28944ef8a231322 0x762041caed017e 0x6a205fc489037a) (w 0x2bb405f899701ea 0x264205fc0830696 0x1acc05f8a25011e 0x15c14b80390106))))) (q (q (q (q (w 0x19dc0ef403995da 0x2914636871d0b32 0x24e43fc80cf01aa 0xd2c0be83350302) (w 0x283447f82830d6a 0x2814504898b13b2 0x216458e87f68107 0x1b540df82a7113e)) (q (w 0x237205fc34b09da 0xf943f282930336 0xd2c05f8ae5127e 0x3d436a84ed120e) (w 0xf0449c8130817f 0x5f41a5883b09ae 0x261406389950d6a 0xa0c2e380bf1cb6))) (q (q (w 0x20c6dd80b50986 0x2bb401c874301ea 0x14c199829700ae 0x26440738902816b) (w 0xa3c04180b51702 0xe43a6874301ea 0xa5c199805315da 0xe6036802b00ae)) (q (w 0x26b202bc7631341 0xa9c0df8b550eae 0x15a041c0531346 0x1d8c4c44057801e) (w 0x27642398a0c816b 0x20c13040bf941e 0x25fc00789af052e 0x2052041c0fb001e)))) (q (q (q (w 0x1c424f841307ca 0x29043fb8449117e 0x283451581bf1686 0x283c07381d8818f) (w 0x14c06386b3011e 0xa5c04185f10eae 0x265475880a0811f 0x3ec041808f132e)) (q (w 0x30c62040838eae 0x20c02b875715e6 0x20c07d80b5052e 0x1b401580390e96) (w 0xac3318a268057 0xac6b089f08073 0xb6016815680af 0x1b6046861f0899))) (q (q (w 0x61a041c0e103f5 0xd2c37e88510aea 0x326c001408d8d66 0x100a001c6fd0506) (w 0x23e1a583c1162a 0x164c23381930825 0x66c1ef84dd005e 0x1d416584c11c3a)) (q (w 0x223c4448787064e 0xa9c5c68109120a 0xd5c3598a651326 0x34c01589f1094e) (w 0x26ac3b08a270a12 0x2784237805713fe 0x15c4ff89ab11c6 0x38740348b1a805f)))))) (w 0x5ac02f14ca 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089081),(1,3711995432021519977689167828598825),(2,1823994134176776196),(3,100059853537332),(4,8301958157964865077381),(5,9408699752542410678324),(6,119860593524869),(7,2040001),(8,93696436957029485011869727),(9,14631420108),(10,6288175926842787762340842975961129),(11,14429601924),(12,9798992004),(14,138552894521374),(16,343045836792250741857401105715523773243412),(17,8560081975006121230376),(18,14362280022),(19,4685864854623413854237),(20,1144046262251348114),(21,14429388853),(22,5111711971772292278799479522500661),(23,74960116133577355971436584),(24,100609676443681),(25,314473948506191866878059012134),(26,62566523405080371067895854),(28,136347764326453),(29,42374254129621236336501446597071503401),(30,15503646772),(31,4685909879624235917343),(32,11363757329598632009769),(34,132501687664680),(35,9408879927317052702761),(36,117655865049152),(37,113260906135695),(39,1013427576855535702),(40,574473698805677192465142054952),(41,2040039),(43,136347495702581),(44,309521886338902306918628737060),(45,117660092907572),(46,309520072064697645889489379357),(47,9195020328),(48,1835104),(49,1491011),(50,801735851965055028),(51,314474553190408538990240505887),(52,9195003944),(54,8117504253867792375965),(55,9731907624),(57,11437553347727475515423),(58,1122344),(59,5030569934310513977925313916977190),(60,25943070313769708529553813395801614673812893368337),(61,1391682108208373813),(62,1148554804646903873),(63,1044962122244219013),(65,1135039058029879336),(66,6383285104566225477684),(68,59243748473242993550229637),(69,139654957023358),(70,21104030026469165132006064885307203637),(71,11419297439439636340614796115491891771213563133984),(76,12953526312),(77,130857387352104),(78,14429093918),(79,1139537160098857056),(80,118209714241566),(81,62871743390167550533894278),(82,11363577191111229612061),(84,981897982155620454),(85,8302030241950000717958),(86,4868293345967713883544851808583721),(87,314474553042879622396837797929),(90,74960116147088154853548072),(91,1581108),(92,1720444883825246273),(93,15827675737901775355923),(94,15033172008),(95,628949710769570595685823602741),(96,13909376512961571889193),(97,38388006873149807222235177),(98,14610384314609596538926),(100,337590350458073402813618314212674516623389),(108,520002634509189900009084166208304552615956),(110,4686035992508094652447),(111,136905371910228),(113,10537312308),(114,10000310324),(116,702643465285042229),(118,132505581248552),(120,16711606312),(126,12454934677320096870618803214969939076950065718724845006815264),(127,9150598493086072537208),(128,314474553079777630087809523753),(129,16711868468),(130,3568541233077613930657007818268912989440827410),(131,3210026233041367851037),(133,314468810017930061362114166815),(138,4686035991408583024669),(139,1044958821762605096),(140,1148544913673740328),(142,131955824656414),(143,38388006850631809420754975),(144,38387453524891682856165414),(145,990895282651873427),(146,9408623198495705374772),(150,8560081958505124519973),(151,1032478869355378396349382189109),(153,37782732329121247551463455),(156,101165606961204),(157,16712015912),(158,140204444401788),(159,8560118003803140194344),(161,140203168571432),(162,36573843384974869593858077),(163,124826276857169123924754470),(165,9335065898634903167060),(168,101165741277224),(169,1720444884026351671),(174,136353871233054),(177,9150553400457030017057),(179,574473698252265853157117050920),(180,14020088509751603200051),(181,101164197658756),(182,16710942784),(183,123709823770783),(184,103366374359080),(185,6287861445940965755745994382024722),(194,118209849303080),(196,3456759799952514301659015063176339587286056964),(197,26643054691),(198,4259615217133325877717608864581077478777798686),(199,138554573168781),(200,15238406790593871536159),(203,1711436583985127484),(206,139102583783488),(208,5637390341),(209,1315079681447600132),(210,16710795318),(211,4868228962203493682039162933682204),(212,3691789775305025165071558646399017),(213,11073388584),(214,11074052136),(215,20106723629176317131498320186482860038),(216,1062977068563013765),(217,11074052148),(218,1044936280432230440),(224,11602063203521004759501972476541663822177571676180),(227,262464748901864310168371920935),(228,15237582630764162170942),(229,623994322876162925066179354664),(231,100616522227752),(232,127005875298344),(233,127004801294376),(234,15975425360015923781673),(235,9408965512752537133215),(237,819750800901324841),(240,9150449853405432553513),(243,20771641885506934479092479140827562013),(245,314467902954580923272155963421),(246,314470925933343347038734303240),(247,136351723749428),(249,631423777828923343596953002141),(251,136904298168416),(252,1112492474402897972),(254,136904298184788),(255,420610109544294033325885302574594197520437),(256,12483674284),(257,6789194543930004275240),(259,8855301943827497320489),(260,103915527053364),(261,8560118009300832550952),(262,8560118009300698333224),(263,139100905914420),(264,140200551743647),(265,131956026753228),(266,139104396042404),(267,136353804320784),(268,314473344338429959794820833318),(269,940931148534693700615275003949),(270,1080987620459790493),(271,7646782895130054670844387771473973),(272,16175145000),(273,93998668456996079970009126),(274,12819341489),(275,93091568025197764837515309),(276,4259929638372505564529667108835480893705797676),(279,89464347848995859083894822),(280,11363685274753373151252),(281,15503908904),(282,4685855836428371927069),(286,1135039060378640481),(288,134155921825832),(290,59243416400315122732539956),(291,623994324093756124719643525173),(295,1044962121572483205),(296,101167351963784),(297,33854018585813373099032620),(298,20771337609745775615891122542405337132),(299,15237542063728671211558),(300,14093884489946423287870),(301,933445177628180507861923258416),(304,118210385412126),(305,127006747459719),(308,4686036005153149476917),(310,136903559790678),(311,314474553079813667132507963450),(314,117659958976566),(319,911220587149068666456068571181),(326,93091900341310668878880788),(328,72846340749790158718566440),(329,882795697455374469),(330,139654084747479),(331,16711868456),(333,132504104607784),(334,132503030603816),(335,1315888261392278411975339895129120678389088300),(336,5030513005691731720777233460330512),(337,140203236450511),(342,123315119551120690450546719),(344,12282388532),(346,12013690932),(348,74357940935334443680751763),(350,619044377583625476289812717621),(352,314470019275912664308439752745),(353,1387141674136010772),(360,14362271799),(361,8265109688767195111479),(362,1697926882869567526),(363,567642165837551512716315800057129845751828),(364,1098979475155214388),(365,9002857882567748780084),(366,139102583390224),(369,170428463505446),(370,6267544374017579297857590547357737),(379,5152356025789320103266586926432316),(380,132506654711860),(381,101717106917416),(382,12416639028),(384,16107708528),(386,12416639016),(389,8322211925),(390,1499268),(391,828762946682650664),(392,12415565864),(393,89464680079549716725309476),(394,16711622708),(395,16711860310),(396,117653515976756),(398,16711622696),(400,113809990754437),(401,1396180759765016631),(404,130870721258093759498174490),(407,864776898751397949),(409,67),(411,17114800312),(414,16912449588),(418,14020088509750529450013),(422,1148548762098712766),(425,12282208296),(429,132506655138007),(430,307041168527758110209454997532),(431,9298280545262623260864),(432,9002853371271070253108),(433,38387453448309597328900127),(434,16979255381),(435,12281905236),(436,12281610270),(437,126458266435638),(440,15975425339125202853919),(441,15101280465),(443,2576175535806817837663254319800352),(446,16980435149),(461,51180389599220720981609355570940543006),(463,11363757335096324431892),(464,72846562295392469364818062),(466,1135012671898640540),(469,314473344338484008488108744757),(470,11437553313092724973609),(471,886400735498763035597200941135),(474,16174915720),(478,38387859353240412939870237),(481,309520675531379683284700413984),(483,93091752515155400356765716),(484,1711473419906539573),(485,1396182409099534389),(486,111225344864159681416273961),(489,765085332285368784425711026229),(490,38388006967725399397015572),(491,108203214796074095909134377),(503,126451958202465),(507,86869539561502),(513,34712057843815907153570499981615663598148126113836),(514,100063679094838),(515,37782141889190203077427231),(516,38388007003782237519675452),(519,604187585512204520441643073576),(525,136353871331448),(526,8560172056894273388596),(527,13221134366),(529,14020088513048594620445),(531,93095183987873621645631538),(533,11437553349376742957087),(534,38388006967746290789048373),(535,68626567915882336072864278090709655593),(541,117660630065216),(542,101165740589108),(543,73751264200020963558432829),(544,123709957972109),(545,117660696969302),(554,596757224898214188945348034656),(555,38388007003777839204311069),(558,262474421489161483201370275844),(560,114362363207689),(561,127006882062376),(562,314474553079777626238512078879),(565,38387859380282902230523945),(566,115457101809206639930646575),(568,96718751551107552250159121),(569,38388006895678801146470453),(572,111225861386506744732450857),(573,945882908765635709908103430191),(579,14094708658023879335967),(586,4686036011203483729982),(593,2576175540341064555076347834392593),(594,70125999572398986744700968),(596,139102583504926),(603,279805581928377254618731978783),(605,76473413563726246045360213),(612,11806208975237504294929),(613,1013430876867526855),(619,2535581002713029497046704324870164),(621,15638257704),(622,1908776),(625,15385147559110341468186),(627,132506252402834),(628,1697926885889548343),(629,1108009217821393103),(635,14647097636781151133702),(646,1116993873329234040),(647,132505111412776),(649,1396185707835744306),(650,101167351791748),(654,8892375579807630630952),(655,38387859416312248334196767),(656,4686017987455434006559),(658,11806425149670294986797),(660,314474553190408538990575878175),(662,16175079639),(668,127556637491333),(673,1697913688528707625),(682,7748766872050815134043690043424806),(685,17114800168),(687,1302660),(689,628947897750361596845895565510),(690,139104395182176),(691,1139537164662259740),(693,117653515960360),(699,1071984270166253608),(706,13208949690512576405571),(708,1148557009844371552),(714,136905706864680),(726,139652339015799),(728,10536517672),(729,132506252394620),(730,14093884498192089227295),(733,1071984270166769830),(743,1044958822367002760),(745,70126183868684796527968296),(748,9076843046387410665607),(750,1013427576855535701),(752,314474553079777614144354091056),(756,4828269244114166900325524046922763820886802436),(764,1139540463667921060),(769,12349145109),(772,8302030241949530955840),(778,38388006841624609830600733),(795,1139534415614607388),(802,9150598491985956544632),(804,1080995317645164718),(805,1013422626704695429),(817,139104865665144),(828,2576175535806559587752570792615984),(845,945862058669541020986787151934),(852,1121499673254854708),(864,2007092),(889,96718751479049958212427805),(898,14093884494344268242975),(904,136354475982934),(913,12282003540),(914,75566055071188231870718099),(921,63473212966837899587181743815665393708),(922,1720444884026638398),(923,1445725306757038142),(954,3481897),(955,1787965337157812228),(960,37782732185000561783078943),(962,38388006895667805359087654),(963,3547445),(964,1139531116677685405),(968,138004548583588),(969,3481873),(970,1751958533056086060),(973,3252501),(974,4686022490505305563183),(975,139653412757623),(976,3318043),(978,3514653),(980,963852242866847796),(981,3514655),(986,12282003542),(987,11437553347727743967282),(992,131948912320599),(993,3547433),(995,14352044320389790793794),(996,1783483730447679532),(997,172884214037719771400932070998304895778876),(999,1842030525603495980),(1004,792358399828260159625506553904),(1011,3137847),(1024,3547457),(1031,14610298737421724516418),(1036,1022420481855488052),(1037,38388006850631808145678353),(1038,3514709),(1040,3449175),(1043,2150173130585465956269840052797468),(1046,12349120564),(1053,309519165960660268824102510624),(1057,172884213875445638383925584918761343156265),(1063,139654150996065),(1067,136904768675892),(1069,11363487112520941248532),(1071,115759001155155279460712518),(1073,3481969),(1078,126458266435614),(1079,132506655137927),(1087,9224385467181551575197),(1088,419247152002633912475140212974033521770502),(1090,15790975927630359339028),(1096,136351723749406),(1097,1085491219617390725),(1104,11437373174605322534943),(1107,16107430020),(1110,81922609545268),(1123,132506655056079),(1125,16913186940),(1128,101164801630260),(1129,37782068102212808392048669),(1134,15385147558008749203492),(1140,1441187618040832017),(1141,4686036011203685048382),(1143,37783433282871452972195881),(1146,1044962121035686024),(1152,16107044928),(1157,14020097521897922011165),(1162,136351723847800),(1163,37783433390982034291671069),(1164,596757224676839743213832044608),(1165,11437512786193771020319),(1166,11806208974137992667153),(1174,314473344264642967556929617951),(1175,11437373169107428777991),(1178,299616552193046385068060434461),(1180,37783212016539602115731488),(1183,11437512807084491972649),(1201,139104327958615),(1203,131955825246260),(1206,37783433413493434687594525),(1209,1032478869355459468289835966483),(1211,515045321852306619917969440901),(1212,12282011700),(1213,126458199482487),(1223,139104395755684),(1228,1085495068646211720),(1229,38388006990255492161773599),(1241,38388007003766291043885087),(1243,11437553330685045284895),(1245,314474553264218049226603929629),(1247,299617157098853693286393544736),(1254,299616552193046382318341840913),(1255,139646433435735),(1257,139652339056761),(1277,139104394936384),(1289,11363757328498919055401),(1302,11806208974138932191261),(1303,8855473083358559150134),(1305,15034138745),(1306,123159664599125),(1308,15101075568),(1311,117658214146076),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,131953744666676),(1317,1071984270166614182),(1320,981902380337037433),(1322,1544804497485185079),(1324,3383679),(1325,9002857885865813893172),(1326,314474553264204533479919493149),(1328,8859058206),(1329,623996137740767002339090776239),(1330,101712879157288),(1331,130300450308180),(1334,126458199482470),(1335,9150598493085333971064),(1346,36572293687334791633207316),(1347,3416405),(1349,127558516514868),(1353,1085495068646228104),(1356,14056991010045139886135),(1358,3164365417335621246404594833367072),(1359,124826276857169123924820030),(1360,11363739315200122454036),(1362,3023207),(1364,139103255052384),(1366,262470492037476332793191841836),(1368,8053899348),(1371,10671390774),(1372,139654620700759),(1373,81919253839900),(1375,3416373),(1376,139103321096256),(1378,68176164061248),(1379,15348154987920413311017),(1380,38388006850631808615448607),(1381,11806488200064943783967),(1382,572025328839942191),(1387,3383655),(1392,4464391319254735290388),(1393,1144046262251348174),(1395,8859074590),(1396,1144015470958985270),(1398,2039991),(1400,4686036011203080978492),(1407,2576175539735826751410799137669158),(1408,136353804419100),(1411,136901613486132),(1412,136901613240372),(1414,11437553318590417354790),(1419,38387564200847577683779625),(1427,35665710034614559919308829),(1430,38387896201690914952200230),(1431,1144046262788169905),(1432,314474552489409746191140593681),(1434,139652406214782),(1435,11363716799950899028004),(1442,1121520016635379776),(1444,14093884494345342033979),(1446,1099005867595431973),(1448,9298240003512342618217),(1449,14020097521899197399100),(1450,38388006895662307465281567),(1453,314470925970277376929588224038),(1456,11437373174605322436639),(1457,309521886338974364513270726688),(1460,292173496529775498564542390301),(1461,8855473070164419616798),(1462,314473646274736963220765335593),(1466,3547447),(1469,139102583488540),(1473,1148541614467727558),(1474,139650191532151),(1475,1724948479962562591),(1482,114361021636748),(1483,1878069769794920477),(1488,14020088513050473570349),(1497,35062058781549237465686036),(1498,2398355982998929981472),(1502,38388006751547119590703133),(1503,1080973324325200008),(1504,14093884496544566927454),(1505,2576175540341064627155384631164976),(1509,1085495068646211729),(1516,2393604140929220606014768808468521),(1520,14093884498192089145375),(1522,136353804632183),(1523,134156593717453),(1525,12349317253),(1531,16912425077),(1532,1080990362929848404),(1536,14093884496542821785631),(1537,136353804714048),(1544,1080943079768596521),(1548,1085494518890414216),(1556,14093884498192089202719),(1557,14093884496545103724606),(1558,287228385649131817761157406740),(1562,14020592917858610585653),(1563,11806425149670160670752),(1566,76473782561670216627486877),(1575,936845490053587077),(1579,108202919607636518030991401),(1588,136905708339252),(1590,14020088509750529499195),(1598,4685765761687045447728),(1606,1117025212765765648),(1616,314474553190408538990576066592),(1617,1396185707164516383),(1618,15237582609869884022815),(1620,14093884496544365289527),(1621,140203907670231),(1628,314473344264642967556124303377),(1629,623994323909180582197724250245),(1631,14093884491596093415511),(1634,11806425149670295044137),(1638,139103657705574),(1639,2576128491667288936085707345477676),(1640,31132238211059700178690080),(1642,14093884498194169970782),(1643,1139510768799842358),(1647,140202431144134),(1649,14020088513050138124341),(1650,932341890560434312),(1659,1108018014988288207),(1662,16712122552),(1665,119860593524820),(1666,12349243527),(1667,135805256892580),(1670,1099010816069132452),(1672,139648648118398),(1676,1148545463832297679),(1677,136897520074836),(1679,86321663098964),(1680,2474746160557239841457292339200020),(1682,115457101809195093984813111),(1683,11363757332347545362452),(1686,990895282651799685),(1687,123709958094993),(1688,1144046262788145329),(1689,1116979029250982008),(1691,1139543212446990500),(1696,123709823836367),(1697,8855473069064907989020),(1700,114362497958021),(1703,8855473088856117289024),(1712,136347495702615),(1715,123709957972125),(1716,11806208975238309601309),(1718,16175079557),(1720,1139534415481462938),(1722,11806488200064943972400),(1729,1396185707835744309),(1736,35665710025607360463233053),(1742,1855518784765788208),(1748,314473344264642967556124303389),(1762,12349235336),(1764,11437445230550093045801),(1769,309519165997544756919495245870),(1773,14093884498193834369118),(1774,4686036011203080994878),(1777,990895282651873413),(1781,2576165636820860997555478229082153),(1782,38388007003775087808012329),(1785,933444573054567718107344601165),(1786,14905541226988472623148),(1788,14020088505352482988085),(1791,14905446628856040955950),(1794,990895282651824275),(1799,115457101795695841719599151),(1806,136350113235064),(1811,101165002113040),(1815,9335151507164628492452),(1816,136348301197342),(1818,172884213733441533455185132102504478523436),(1819,623995533130310265680986349732),(1820,1013431426018943123),(1822,9408956494009484279928),(1823,1121528263711113328),(1824,1121528257067221088),(1831,11437373174605322559519),(1832,126456051982423),(1838,115457101755155197461012511),(1839,105563787657280),(1842,1013424827337719824),(1843,132506654990502),(1846,136349240860792),(1852,1396172513025081382),(1853,413521845775871021164353986589),(1856,9335151509363181977757),(1865,14093884498194371297374),(1870,115457101755155196991250463),(1871,1121520012743393308),(1873,139102583701558),(1881,11806479192865823432752)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613037 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ec2088b2f0415 0x131c2d28a0b09b6 0x2dd4097882105da 0x14fc44e8895112e) (w 0x28a437e8be1072a 0x1d8451382a717ca 0x2efc4c98905094e 0x1d40888d33009a)) (q (w 0x2d453289f113c2 0x27fc4d5802b005e 0x15c4ff875500ae 0x27fc4d587691356) (w 0x454185402f80ae 0xac4f88a2913c2 0x31e4718993016b 0x5fc45e84dd022d))) (q (q (w 0x142402e802107be 0x289c35989e101a6 0x27fc47180c70b12 0x3872010c02f00ae) (w 0x844f083650106 0x1c72063c02b13e2 0x13cc10e8df9006a 0x2cc0438e3d1a5e)) (q (w 0x127413882791452 0x227445e8eb30b6a 0x2dd40bc8a450fee 0xe0c20387e51482) (w 0xd2c06389051c9e 0x1d44f086b50616 0x27c44e48a210042 0xbc02b89ff0056)))) (q (q (q (w 0x142402e40219326 0x30d433740358d66 0x1f941388623148a 0x1bf42898c7d04d2) (w 0x28a43ae8a270696 0x264c01782a70ea2 0x27fc01082210936 0x1d44514402180ae)) (q (w 0x6b42e781ca805f 0x245402ec4dd07ca 0x27fc01580750cc6 0x31e010830500ae) (w 0xba073c02713c1 0x1da44d589e1004e 0xd4c07988e3120a 0xac4f88021018e))) (q (q (w 0x47a010c05713fe 0x2d447140c782ea 0x1e9403c8cd4816b 0x2e5c1cb8885112a) (w 0xd5c52e80d30a12 0x27243b08a2713c2 0x2ae402b89ff142a 0xac4f88a290a7e)) (q (w 0x1e407389aa80f3 0x2d44c980f3120a 0x288401589f11452 0x387203cc8e3117a) (w 0xf140ac40b581c2 0x39b409380b50222 0x2d62c080eb06e6 0x349c59b80cf02e5))))) (q (q (q (q (w 0x1c744478b750f0e 0x282a073c6fd0d66 0x27241f483f51086 0x38747368d49142a) (w 0x2d410e848301d6 0x28a40108761144e 0x27fc510802b13e2 0x78428640b580ae)) (q (w 0x264c01080b501d7 0x104c0358e1c816b 0x11840f641098baa 0x42450581bf1086) (w 0x27c450a89c907c2 0x27fc24780210056 0x2d42918a6f00ae 0x264c01c899b120a))) (q (q (w 0xac4f88ab91452 0x2d602b89ff1442 0x26ac1818beb1229 0x24143318a271036) (w 0xa1403c80b501e6 0x8401589f11442 0x264a03cc8bd1452 0x206c513410981e6)) (q (w 0x27c43b486631356 0x49e0158662822f 0x42208bc1171209 0x16044d584f30186) (w 0x289c24d80210ed2 0x42602b89ff0eba 0x42453788931c39 0x15c4ff8a290056)))) (q (q (q (w 0x1e408b80790213 0x15c4ff8021117a 0x282a03cc02b1452 0x104c1f485d50382) (w 0x207426083df081a 0x129c0698509110a 0x289c359835713c2 0x28544e488e3024e)) (q (w 0x27c455c8a290042 0x15c4ff849d0056 0x45e510807900e2 0x2d41388c4f1c39) (w 0x27fc03c849d01e6 0xa05ac11700ae 0x94418189ab0716 0x241429f899b1326))) (q (q (w 0x288408b8039016a 0x27c455c8a290042 0xe03c80710056 0xd41ef85e71795) (w 0x289c3b489ab13c2 0xac47180030cc6 0x2d602b89ff00f2 0x289a084c1090005)) (q (w 0x424482866301ba 0x37601589f11452 0xee41388c4f1229 0x16d41c5889d1002) (w 0x264c3b489ab0696 0x2d4084890501ba 0x12740018663144e 0xac4f88a2900f2)))))) (q (q (q (q (q (w 0x2782001c05713fe 0x289c0bf807991a6 0x27fc3aa85891356 0x2884142800300ae) (w 0x2d647188bd0042 0x175450580f30191 0x278401a83df0826 0x1d5469789ab09e6)) (q (w 0x238c51080210aae 0x16245138071093a 0x15c00189ff016a 0xa0c0ba8078806b) (w 0xd448287551356 0x844718589144e 0x2884001805713fe 0x3cc0758020806b))) (q (q (w 0x27fc01a80030eaa 0x434128407980ae 0x5e420389931cda 0x26ac01c89f1117a) (w 0xd43aa8079120a 0x15c4ff802b0006 0x32ec0d8802c816b 0x1d04311865d0b86)) (q (w 0x91c48a82ef07ca 0x1c947368251016a 0x11d41b984830e1a 0x218c51082850b02) (w 0x1b941a5891d0ffa 0x22f40bc84071326 0x844d5803913e2 0x16243aa8079120a)))) (q (q (q (w 0xd46b380030056 0x29a016c05713fe 0x1ddc04b808100aa 0x1f1c4078aad0f1a) (w 0x113c06780d50c1a 0x135c41d893918da 0x1acc09b84f3043a 0x1ff43c98179050a)) (q (w 0x24743fc8a45032e 0x192c48a40558696 0x264c02a802d1c7a 0x1e44828179080e) (w 0x27c450a89c9117a 0x1d544d589e10056 0xd401c8a210006 0xb602b89ff0042))) (q (q (w 0x264c0f086031859 0x1acc010802b13e2 0xc3aa89ab0696 0x1c402b89ff0072) (w 0xe603c8905005a 0x15610e83211229 0xf8403680ad0165 0x1546978e3d010e)) (q (w 0xb424e80710072 0x27fc01080350eaa 0xc3a8800300ae 0x92001c05713fe) (w 0x14ac4f240218056 0xac666402d8616 0x269201ac00300a6 0x3c4d74039801e))))) (q (q (q (q (w 0x14c01a8a0c80ab 0x1d6c0ce40358006 0x1bca02bc0030056 0x279431283850e6e) (w 0x1db202bc0570692 0xc2c01a8057001e 0x26140108003005a 0xc2c4ef80210616)) (q (w 0x3c4bf402d8042 0xac09e8002806b 0x2bb4001402d805a 0x2672016c02d00af) (w 0x1e6267806d801e 0x1c543b640818006 0x156c00140878762 0x26141eb8188812f))) (q (q (w 0xd1415f867d13b2 0x2b5c52288dd0e3a 0x17ec3fb87f91482 0x24e446980cd01a2) (w 0xa0c26b8a9d186e 0x394403183570d66 0x21c04b87c100a6 0x8401685050102)) (q (w 0x1b4001402d8006 0xb40c18080810f 0x2352016c0570042 0xb401588d7099e) (w 0x3c4001402d80c2 0x206007800280af 0x1c6c04bc53b1ba5 0x223c6ed8cbf02a6)))) (q (q (q (w 0xb1c3eb878714b2 0x189415386b30f3a 0x3c4d440a78dfa 0xf540a08bbc815b) (w 0x15b40fb40b38186 0x3260168003016b 0x346001802b1689 0xd408a874d00a9)) (q (w 0xc576800300da 0x283a01ac0c9005a 0x262c4ec874d022a 0x17468840d580a6) (w 0x41c484831d00ea 0x3763a68715085a 0x1740138ab711e1 0x265c4c2831d00ea))) (q (q (w 0x35438a874d01ba 0x32401680030042 0x2d4c51240d5806a 0x2943c3888f0e9a) (w 0x3544c889df0a12 0x3241ab86b3005a 0x15e02b8003006a 0x2ce4c580b3141d)) (q (w 0x279450e82e50149 0x225406c40a5885a 0x18940e081ff098a 0x34c2848b9711a6) (w 0x2944c68985132e 0x18c1ab86b30166 0x843a68e510506 0x2892010c00300a6))))))) (q (q (q (q (q (q (w 0x26444ef81eb00fa 0x15b402980211412 0xd4064802d0006 0x860018aed00ae) (w 0x14c46d842d1d3d 0x20446780f1119a 0x238401680c90006 0x2bb40d340358042)) (q (w 0x233c01a874d11ce 0xb401088db0102 0x1b2010c00300a6 0xac00183170616) (w 0x144c3f38258805b 0xd631282a7070a 0x333401a87430115 0xc2c0d289e300a6))) (q (q (w 0x275c001802b062e 0xac00183170616 0xc5c18589df005a 0xc05a802b0006) (w 0x223c5ba8e78805b 0x140c12a40358806 0xf0c047837b0702 0x15c2ba803480af)) (q (w 0xa9c0df82e50082 0x261a01ac6d30506 0x3c479405781e2 0xac03c802480fb) (w 0x2982040c0610006 0x315a047c31d17d6 0x189c1f583cd154a 0x23c2e3803508ee)))) (q (q (q (w 0x276c57689850266 0x84001805313b2 0xac0128333005a 0x2040308025099e) (w 0x1f044fe40358056 0xd6015803513de 0x1d9c0a880e11cbd 0x168c5e1407d80fa)) (q (w 0x208413882ed098e 0x227444b820b16ea 0x2f841ca8475009a 0x104400c86250a7e) (w 0x2efc6e28055054e 0x2fac03a874d12fe 0x1b4c532807d06a6 0x1d9c4cf89a3094e))) (q (q (w 0xc029802b0276 0x21c01a802d0042 0x1f60688034809b 0x24fc2608e350445) (w 0xb242c18b4d07be 0x2b1c55f8a87025e 0x129c35980a706aa 0x1e7436981bf054e)) (q (w 0x1894160838d0dfa 0x333c08040818b8e 0x1c6427b860d07da 0x39c4778a45018a) (w 0xe3404084bf158e 0x1bf4312879d0582 0x1d3435c85eb00aa 0x1acc007897f054e))))) (q (q (q (q (w 0x5b42e380390666 0x21c026807d15da 0x3e01a802d0006 0xc015874d13e9) (w 0x10b402b4039806a 0x14c01589e90072 0xe6016800f0006 0xc740a880e1156d)) (q (w 0x32c1ea404d91e2 0xc7403a898b0222 0x104202bc05306a6 0x14fc5df84a31cca) (w 0xd2c026831d00ea 0x15c21686cf0276 0x30b4574404d86a6 0x44445380cb1212))) (q (q (w 0xc7403a8beb0e9a 0x840018039009a 0x3c1a580350d66 0x10b40d24039805a) (w 0x262a026c05313b2 0xd2c0298aed18fa 0x117442f40578506 0xaac6678733033e)) (q (w 0xb1c42d82c30d06 0x1b3c37e86b303fe 0xdfc1c486250b8e 0x1f61a582830bc2) (w 0x211403e8ccf09c5 0x2f642d4811b0c1a 0x22046fa83ed0f42 0xb1c42d86830556)))) (q (q (q (w 0x18942e386cf0d66 0x17841bf83890716 0x1f61a581ff0506 0x376c65f809708f1) (w 0x220c4458a5910c6 0xf2425f807c8103 0xe241bf808116a6 0x1acc02680570bc2)) (q (w 0xccc141834b0762 0xa7c31385ae809b 0x100a02bc6d308ba 0x65c02b84150a0e) (w 0x33c2f4884b111e 0x284c162839f033e 0x265c15381bf05ca 0x2bb450e86d30b8e))) (q (q (w 0x1340fe874d141e 0xe41418333004a 0x14c015800f0696 0x1acc01081370006) (w 0x2eca007c035005a 0x264408883850196 0xc74056835300ea 0xe42ad8a248073)) (q (w 0xc245f5830c8073 0x30442918d2e809b 0xe1433c84f3165a 0x264415380c3037e) (w 0x14c50486fd009a 0x2b41a58039138a 0x3c01589ef13be 0xc010802d0d66)))))) (q (q (q (q (q (w 0xd40078e3f006a 0x1e4030400f8006 0x3c01580250ec6 0x133c06f40218006) (w 0x3c001876300c2 0xe14046802b004a 0x1d8c030852b0042 0x94367800f0006)) (q (w 0x133c42781a50056 0x3c001876300c2 0x3c3a5802b004a 0x333450640038006) (w 0x23e40a588b0801f 0x584194402191aa 0xd0c1548705071e 0x1b144388a5910fa))) (q (q (w 0x278a015c6fd0006 0x5a4163402d9582 0x265a01ac0030d5e 0x450740398002) (w 0x15e2a38012809b 0x242203cc0011455 0x44d7407d8002 0x21e0008a028103)) (q (w 0xd2046cea31329 0xeaa01ac3550462 0xc362808f8d5e 0x1abc1138d74812f) (w 0x1eda052c3470006 0x27c46d40a7854e 0x1d84501409f941a 0x17e203cc0790002)))) (q (q (q (w 0x2892056c4db0b0e 0x118c4c240b38002 0x30e00089f4816b 0x1552062c0010115) (w 0x1b1c31881bb159a 0x1e404040c98b92 0x1cd433e83ae80f3 0xe1405c8ca90452)) (q (w 0x34e00089e481a3 0xd206ac00111cd 0x21cc522887d0f0e 0x16140858bc0806b) (w 0x291456b8a591742 0x1bbc43988711be6 0x193431285c511d6 0x1bf400186c50d5e))) (q (q (w 0x2ee25580ba81b3 0xb5a06ec04f133d 0x21cc00186af006a 0x15a01ac87d0f0e) (w 0x1bc25283b50a9a 0x29406840578442 0x13aa037c0030d8a 0x1b9c57180290966)) (q (w 0x27bc6b687b48053 0x37e07d806101a3 0x82a073c0fb13d1 0x11a403a80011a62) (w 0xc0e8809b08c6 0x193407380eb860a 0x18206fc5c301be 0x19c57340e78b66))))) (q (q (q (q (w 0xf4c16384bf0203 0x374153834b070a 0x261c07389f51ada 0x44ea806113de) (w 0x37c00186af0466 0x2ae05587248213 0x27dc4f4852d1411 0x20c08041098212)) (q (w 0x4541ea88d7097e 0x275432686af0e2a 0xc00089d301ba 0x6415e81228203) (w 0x158c00983fd0e12 0x1042085c0030002 0x2b208bc3f50906 0x109c0cd81590e52))) (q (q (w 0xa9c00186af166e 0x378c08540ad8a32 0x1ec15e80ad0672 0x3744c385870c9a) (w 0x1af4001800113a6 0xdf400987090a32 0x127402580b080f7 0x66c13882dd0046)) (q (w 0x1abc59b87d908e2 0x3740278075130e 0x12a4001800113a6 0x36c09581588097) (w 0x34c42c68022809f 0x8e0e9857704c6 0x13c01182410031 0x1fdc02583391d02)))) (q (q (q (w 0x360c3f28a41157e 0x1c2403d869710fe 0x235c28c81170026 0x27cc35e837d046a) (w 0x275406e89d30202 0x1844c380750002 0xc32680df0b86 0x12fc03340238212)) (q (w 0x12e00186af07aa 0x2b9a011c2330045 0x159c46d804b0106 0x1344fb8235013e) (w 0x19344ec80df1316 0x12e01180030212 0x1d8404c805d02d5 0x1d407c804b1a9e))) (q (q (w 0x193401189f713d2 0x23ea011c0030212 0x235c4fa804b877a 0xc1a9875101e6) (w 0x30a033c769133e 0x261c5f286ef043e 0x1bb43b4899f00ce 0x19e19980030d5e)) (q (w 0x262c03dc08f0005 0x1e7c026802301f6 0x612041c0030002 0x37400140ad8132) (w 0x27bc03380e68163 0x1da44d140678046 0x8cc0338a090106 0x136c075406780ce)))))))) (q (q (q (q (q (q (q (w 0x261c011809681bf 0x19c32689e901be 0x8e00180b10186 0x2dd408a842b11f1) (w 0x1b1435786ef10fa 0x8cc01140678006 0xdac4b689d88163 0x283405686fd11b6)) (q (w 0x2c404189a30ec2 0x132041c0230006 0xc01180830466 0x35b4391402380c2) (w 0x20c69881b48107 0xc140e8809b08d2 0x426d8275016a 0x26cc530409b8006))) (q (q (w 0x27946b6875d1196 0xc268809b0002 0x2c601180610986 0x232c4d983d30735) (w 0x44f2838509b6 0x130c00184d10136 0x2d601180610162 0x28fc09f81d31a3d)) (q (w 0x43457083c70336 0x2afc1c282a70196 0x44f28d830fca 0xce470240cb8006) (w 0x194c2bb8d750032 0x1cd451f86370c46 0x904530853f020e 0x21c444e86ef0196)))) (q (q (q (w 0x360c5208b750fee 0x1abc03a80b50d7a 0x27941c284db0d92 0x277c261809b0002) (w 0x8c03084d10162 0x17445340b18006 0x23e404c80750ed2 0x2b1460180b59366)) (q (w 0x279404d80b11582 0x134426186ed0002 0x29b4001802300c2 0x26e01184c30006) (w 0xc3658183164d 0x134c00140b1870a 0x37e2b68a328197 0x8cc001859b0136))) (q (q (w 0x14d40a2882681d7 0x26fc2fd84390a76 0x1abc2048af11bba 0xe141a583330006) (w 0x41e26980608203 0xc0758143139d 0x277c20f89988213 0x26cc080842d0b86)) (q (w 0x18413a84d11806 0x25ec37680cb0136 0xc084807501d6 0x40603d819c8137) (w 0x1714085c75d13bd 0x2340658aa90202 0x26c465800f0616 0x42400180eb12f6))))) (q (q (q (q (w 0x9d426880b48137 0xc38a80cb00c2 0x2b1205ac09b0212 0x2d4080c30b09a6) (w 0x26e001809b0762 0x3cc51f80c711f1 0x1344601834b06a6 0x42404d80030dda)) (q (w 0x17140418962816b 0x3cc51f84a9077a 0x6740658aa906a6 0x2d4465800f0616) (w 0x42404d80eb0006 0x1da402e8514801f 0x1c54065806100ea 0x404007809b060a))) (q (q (w 0x3e001800f0762 0x1abc02c812d15fd 0xd2c15380030dfa 0x148c2cf8b2c80b3) (w 0x12fc25c85811a42 0x88404b805909e6 0x27bc13880750936 0xe14216867913ce)) (q (w 0xccc35784730696 0x1bf415389e912f6 0xc075814313ea 0x3c024800f13aa) (w 0x86c3e740978006 0xe2c49682ad0056 0xc37e83330d5e 0x291443e88010696)))) (q (q (q (w 0x5d4294402b90e6 0x3cc51f88fb0a12 0x2754357834b06a6 0xc075814313ea) (w 0x1240078097130e 0x1ba04bc00f0006 0x20043c38ad714b2 0x1bbc0e1887d10e2)) (q (w 0x27bc25d862516b6 0x25ec3578a330eba 0x27a44ea814313ea 0x25c46580eb001e) (w 0x12c51f406f8006 0x1d741a984bb01e6 0x27d4037808d1466 0x275400180eb0286))) (q (q (w 0x12404b88cb001e 0x3772007c003001e 0x1c7421c838b0056 0x1bf467186af0696) (w 0xae4398a450006 0x3ac000879f011d 0xc20280498006 0x1be26a80028097)) (q (w 0xc000804b13ca 0x23626a89e48097 0x12c047c4d51339 0x42c4eb404b8006) (w 0x34bc47488a8812f 0x14945a48523038e 0x189472e8a9f028e 0x233428c875d1322)))))) (q (q (q (q (q (w 0x21f440083bd0716 0x1bbc4388a590172 0x3ac000879f0d5e 0x284001800f0986) (w 0x3c4c484c30046 0x1260258049132a 0x3ac000879f0a3d 0x26e4bf82610006)) (q (w 0x246a024c00f0092 0x21f40408b75054e 0x43cf86af0dde 0xc024803901d6) (w 0x2e607a807c816b 0x3c0018049016a 0x11b401580a08093 0x296443e8b751b06))) (q (q (w 0x1e7c35786ef10e2 0x8c00180eb0002 0x12c04d800f0986 0x21cc52280490792) (w 0x43cf86af0dde 0x26e00180eb001e 0x2dd41a588010209 0x21f43c3839f019e)) (q (w 0x43cf86af0dde 0x20405c800301d6 0x12404d89e50072 0x4261804b0046) (w 0x340a024c003001e 0x1af41da80ed1d02 0x278c46a8a6713be 0xc2e2800f00ea)))) (q (q (q (w 0xfc19c806f13b2 0x135404e403f81d6 0x3c058803f0006 0x25c4f1403f8092) (w 0x28042968b508097 0x3c001804901d6 0x1427b80ba812f 0xcec6ff80950f92)) (q (w 0x23a40bc8acb02ca 0x2946b888bb0226 0x1eac3fb800d0526 0x241f281ad157e) (w 0x1f943f58a410036 0x3bc0868d830032 0x35040c28a1101f2 0x3c19985190eba))) (q (q (w 0x160af8385054e 0x2f4002875d11c1 0x8c2e2804b012e 0x3c26180030092) (w 0xd246c84005807e 0x3ac000879f000a 0x1152002c003054e 0x27f447e83b50f12)) (q (w 0x472004c5c311b2 0x1d404b80090eba 0xc02480230b8a 0x3a004c00f0986) (w 0x8d4085400d803a 0x8c2e2800d017a 0x24001800f0986 0x16024803f000a))))) (q (q (q (q (w 0x335c004c4050005 0x144c589950b8a 0x1602480eb0006 0x353c4fd808f0005) (w 0xc0758005135a 0x168413440058092 0x3ac0008785017e 0x1438a80490006)) (q (w 0x5e402b88b0801b 0x3c4ef878111aa 0x126c265850e8037 0x1bb400ec76b001e) (w 0x13cc38a80030002 0x6c33c827100b2 0x170c1998075017a 0x130c00180230b8a))) (q (q (w 0x16840e4401b801e 0x6c6b48b690fee 0xc07580010f3e 0x130c01183850696) (w 0x13cc00e401b801e 0x27433c827100b2 0x170c00083330dda 0x130c00180230e2a)) (q (w 0x6c05e8075001e 0x360028049001a 0x261426a852d1311 0x3ac007800d145e) (w 0x1602006c0490006 0x268424d85470c12 0x25b448c88cf00de 0x1d4076899d076a)))) (q (q (q (w 0x1bf4006897f1a9e 0x3c0758003000a 0x2cd2002c0490b86 0x279403780871ada) (w 0x1450785c50166 0x3c00080eb0092 0x148400140058006 0x3d405688c2801b)) (q (w 0x341fb401b801e 0x7600780f50006 0x6dc0cd86031509 0x240414d820b041a) (w 0xc04c83b10b8a 0xfe1ca80750b86 0xfba024c0ad001d 0xfe00180eb007e))) (q (q (w 0xfc483875f16d5 0xc00780eb01ea 0x6a00ec005003a 0x291452c890b1486) (w 0x350a01fc87310e2 0x6dc4dd820b0536 0x2641ca8b550a66 0x1abc37785c3054e)) (q (w 0x43cf803f0092 0x3d447c800301d6 0xc00784d500ea 0x23200ec005003a) (w 0x7600e80030002 0x23f43b08067120d 0x3c00680f50036 0x82c73d89d6801b))))))) (q (q (q (q (q (q (w 0x26403a8769041a 0x1714480829b0b86 0xc00784c30046 0x24043b488d90762) (w 0x8c02483b10b8a 0xb4c00784c30006 0x342e289010ed2 0x130c01183b10006)) (q (w 0x1da4480400d801e 0x279406a850903ce 0x3403c80870092 0x130c199801d0046) (w 0xec4001800f0002 0xc202800d800a 0x371402e80e88037 0x26403a87690222))) (q (q (w 0x6c4c480490ec2 0xa002c00d000a 0x3ec002400d877a 0xdc403e4005801e) (w 0x23c41408cb8801f 0x1abc3768d830542 0xe200dc003000a 0x2dd400c801b001e)) (q (w 0x341443e80ef01ea 0x1bb45c281e10dde 0xc00080050d5e 0x5a007c0fb026e) (w 0x3e00780db01c2 0xc362807b11e1 0xe2c1e588cc802f 0x21f45ba8017001a)))) (q (q (q (w 0xc35786c50dde 0x265a00bc00f01f6 0x3541a4893501f6 0x4357801700fa) (w 0x3e07a800f0006 0x21f45ba807312fd 0x3c4d786c50dde 0x3ec00186af0002)) (q (w 0x3e07a800f11e6 0x5e00183ef13ed 0xc2e485c3049e 0x282200dc00f000a) (w 0x172c2e1807f09ce 0x6c00280030b92 0x3c07c80ef0032 0x1ac0778018801f))) (q (q (w 0x3e00780f90037 0x23f200bc5c9002d 0x21c4fb89890022 0xfda008c0050006) (w 0x21f45ba8dc9072a 0x1abc0008b850dde 0x260048003000a 0x1435780c10ddd)) (q (w 0x75401c401d8006 0x1bbc43e80090047 0x143578001170a 0x14cc24340098006) (w 0x2447f8a0f1316 0x296443e8b750022 0x45c286ef10e2 0x14e2004c0030d5e))))) (q (q (q (q (w 0x3bc00c83f90bb6 0xa54008c0f90036 0x2600480030002 0x23fa01fc00f0ed2) (w 0x21f45ba801d0856 0x43578b850dde 0x3644c5401d8006 0xc0400e898d11e2)) (q (w 0x21f45ba8015007e 0x43578b850dde 0x243b080050006 0x8c5074015801e) (w 0x2e14377887d002a 0xc00286af0002 0xa543b4800e802b 0x2400a80030002))) (q (q (w 0x1400b800981f6 0x6c29c40158006 0x3bc1fc80f90032 0x1da400485c3002a) (w 0x1400485cb0602 0x2607a800f0006 0xa340d780cd02e5 0xc49787870666)) (q (w 0x21f45ba8005054e 0xc0048a32801f 0x2407389ee802b 0x2dd46c180dc802f) (w 0x1bb45f286ef10fa 0x544e982750d5e 0x6e00480030002 0x2dd42b68d831589)))) (q (q (q (w 0xc004800113a6 0x25cc49f818a803b 0x1abc0cf81890047 0xa9c00180050666) (w 0x13440d0403f8f92 0x21f45ba801b136e 0x1abc3768be50dde 0x2400089d304ea)) (q (w 0x8c06b40498006 0x21cc01f8aa10092 0x29c3e4879b0dfa 0x276c3c3801d0082) (w 0x274c1d6801b09a2 0x2dd413a8001002a 0x1bb45f286ef10fa 0xc00286af0012))) (q (q (w 0x400789d28047 0x6c268801d13b6 0x1bbc43e8275002a 0x1abc00486ed17ca) (w 0x2752007c0230006 0xc0048a350012 0xce469687b48037 0xe2c65c8cc505ba)) (q (w 0x21f440080c5001e 0x1abc00085ad0dde 0x1400180dd0506 0x2dec28c856d002e) (w 0x7600489f30036 0x12a4011c0f3001d 0x7600489f3003a 0x3600680f30951)))))) (q (q (q (q (q (w 0x31400d80dd003a 0x24007800313e6 0x11ec25f80348037 0x2bc4283887d1002) (w 0x21c452c89d50696 0x6c35785ad0dde 0x274c2b68443133e 0x240018001002a)) (q (w 0xa0c12d8dd2803b 0xac0c6837f003a 0x21c44008a5908f6 0x1bbc27c850710fa) (w 0x274c2d682f715e2 0x267c1a5800113aa 0x1abc00a856d0886 0x27ac00180050666))) (q (q (w 0x5600d87150012 0x42a00dc003020e 0x278c001801509a2 0x6c001801509a2) (w 0x8c65c88f8803b 0x134400089e50d5e 0x741418003002a 0x23d44bb4023800a)) (q (w 0x333407b87230baa 0x1274038814b1d3a 0x28fc01182dd0042 0x1bbc4388a59001e) (w 0x44f286af0d92 0x13444f18009003a 0x3400d8003002a 0x44f2800f0012)))) (q (q (q (w 0xc00a84d113c6 0x6e2a58a50801b 0x3c00685b506d1 0x1b24377887114b2) (w 0x134400089e50d5e 0x28ca006c003002a 0x54268800d005a 0x41a00ec0090006)) (q (w 0x24006843b1472 0x1c8a010c003002a 0x3a4a011c30317d6 0xccc29f870504de) (w 0x115c010887114b2 0x1bf41ab871d09f6 0x2914268800113ca 0x5436486ef10e6))) (q (q (w 0xda400e80030d5e 0x3c21d8023147e 0x54268800d0012 0x2406f400d8006) (w 0x1d744b1400f8006 0x232c0078061002e 0xc00685cb0012 0x1da46014015800a)) (q (w 0x9d44e980af1202 0x1bb400a800f00c2 0x342e485cb0012 0x560018001000a) (w 0x18400a85cb01a1 0x140018009001e 0x20c4ef4009801a 0x3c030800909a2))))) (q (q (q (q (w 0xc002800d0b96 0x162ca8003802a 0xdda004c0030ad5 0x2db2006c3510306) (w 0xc18c400f8c4a 0xbec021813e802b 0x3200bc003039e 0xc188400d8a0a)) (q (w 0x8cc03a85d2803b 0x8600182210356 0x8e00c806902cd 0x86004801d0041) (w 0x8400e800312cd 0x17246f540218012 0x13544c289d90057 0x445fb8b85109e))) (q (q (w 0xfe1528076806b 0xddc5a985731531 0x1b0401f82da8083 0x6cc20d403f8006) (w 0x6fc19c803f0087 0xc00688e301c6 0xfc0b18376807f 0x27844c98a2909fe)) (q (w 0xcf400880351416 0x27201ac0030042 0x17240df82190a66 0x13544f289d9070a) (w 0x2e1420280110093 0x15e1f2841a8097 0xc02cc043131e 0xd601080350096)))) (q (q (q (w 0xf941408c8d0825 0x179c20d810f176a 0x3d4482817d0706 0x1a0412b405d8002) (w 0xe0c51689170fee 0x6fc02e406786a2 0x1d144c9803b1416 0x842b680350002)) (q (w 0x12a01ac0030762 0xfc020403b8002 0x13fc51480111416 0x1072008c9e10d62) (w 0x10c00185e700ae 0x6fc03388e301c6 0x3d450589050daa 0xc4f086b11956))) (q (q (w 0x16419e40118022 0xec4c980030022 0x15b43888021006a 0x414a80488023) (w 0x440008b850042 0xd6202856d1466 0x3342007c5c7001d 0xee1c1817d0506)) (q (w 0x11c1fc8cdf0151 0x57201fca0b0546 0xee514803f0076 0x3c0df85c70065) (w 0x1cb414a8a0b0c4a 0x8401d80339442 0xd451089f11326 0x2dc04740118022))))))))) (q (q (q (q (q (q (q (w 0x26aa010c0030022 0xc0088021016e 0x17c148820e8023 0x85469b80231032) (w 0x6ac36082d90442 0x134c00840218006 0x92008c0111ac2 0x17ac68d830b10ae)) (q (w 0xd600880030dda 0x1b040d58075081d 0x2aec713403b8006 0x6fc598800d1946) (w 0x349444e8b750076 0x33f402d89e50d2a 0x277c58381030e96 0x1bb4558806d034a))) (q (q (w 0x16a006c0030bd6 0x3418a8103099e 0x360018011006a 0x38c68288d10031) (w 0x38bc0fc40358006 0x1a542958b170356 0x1d0c63483170116 0xc36085eb0206)) (q (w 0x1b419e86ed1562 0x8f201dc003160e 0x2792020c3b10c9a 0x2c1c0368041066e) (w 0x44006803b0e2a 0xc081403b8006 0xe140df81468083 0x11e1af8cfc8087)))) (q (q (q (w 0x1bb418581030049 0xc5402340498006 0x15b402487150006 0xec006864d0022) (w 0x674023403b8762 0xc18a80b70206 0xec006864d0ada 0x3a8c023403b8022)) (q (w 0x34326856d0206 0x1c1d880111612 0xc5a006c0030076 0x2fdc01540118616) (w 0x34c36a875d008a 0xee00180b7133a 0x6dc458817f1769 0x83409f8271053a))) (q (q (w 0xc4416c802300be 0x166c36081ab0442 0x2dc4ce80d3070a 0x344eb803b11aa) (w 0x1d7419e403b8006 0x34c01d8ded008f 0x2dc4ce800d13ae 0x1474458403b8006)) (q (w 0x182c37e8b6302fe 0xcf45fb88d5065e 0xc4401080450b22 0x2dc4ce86c10356) (w 0x275c3b189e101a6 0x11a010c003001a 0xce402740478006 0x7a47338d7514a2))))) (q (q (q (q (w 0x5bc00d4049836e 0x2dd40248b6111f2 0x30ac6ee889d1002 0x27542c080190a46) (w 0x35b424d886f17ce 0x26741c286c106b6 0x275c06986fd016e 0x344ef89d90006)) (q (w 0x99c2bd83a08037 0x21bc1fa8e6703b6 0x145c28880130c76 0x276400689d70036) (w 0x31c530401b93be 0xcbc1ad8d6d13aa 0x84023801b11aa 0xe144ec85870ba2))) (q (q (w 0x1d8c4f080d30076 0x277c4eb80b7133a 0xb6a00dc003001a 0xc07240218006) (w 0x12e00182b48077 0xac2027c0030d81 0xc0d140578006 0x17600181b280b3)) (q (w 0x822033c0031611 0xc63440698006 0x1be001835c80db 0x1aa2039c0031059) (w 0xc0fc40778006 0x1ee001897880f3 0x296a03fc0030249 0xc21e40838006)))) (q (q (q (w 0x23e00181ee811b 0x91204ac0031515 0xc01e40978006 0x266001833c807b) (w 0xbe204dc0030f51 0xc456409d8006 0x29e00182fc814b 0x38a054c0030629)) (q (w 0xc1b040ad8006 0x16e001805a815f 0x2da058c0030355 0xc04240b58006) (w 0xc60018030810b 0x11205bc00305b1 0xc0b840458006 0x2ee001830e8173))) (q (q (w 0x4e205ec0030b61 0xc52340bf8006 0x2e001800a8183 0x192003c003000d) (w 0x3e401140038006 0x13c00e80b709ba 0x166c00480658162 0x31e00d830b018b)) (q (w 0xaa065c75d00c1 0x32a015c6d50d5a 0x2882065c099001a 0x1d844d4802b0eb2) (w 0x3406380cb13fa 0x1592063c01b0132 0x32e0638099001a 0x2cc512874d1441)))))) (q (q (q (q (q (w 0x3406380cb13fa 0x14454980608167 0x7405b802300be 0x2c42cd800d009e) (w 0x3403040238442 0xb8c1c1807c80a3 0xb54377407d81ea 0x42e489d31806)) (q (w 0x6fc35886d50dda 0x32e5c38c28818f 0x2414066cd6d0abd 0x6fc1c280cb0ec6) (w 0x1d8c01740cf804a 0x14b405a80c7019e 0x6c059802300a2 0x8c3b18c028047))) (q (q (w 0x8e05a80510a5a 0x1a5403c8e371a0d 0x2c4027813b00da 0x1344062402f803a) (w 0x1c5400d802f1442 0x2892036c0230166 0x2d44d480010056 0x1ce039855e818b)) (q (w 0x1044f780cb1206 0x28840548e41070a 0x26a403681bf018a 0x340598023016a) (w 0x92410040238036 0xcfc1a7825280db 0x2ce3e58ddd092a 0x142062c1751941)))) (q (q (q (w 0x66c01040c78a5a 0x6e419c87c303e2 0x2cc3e5887d04e6 0x642059c3850dde) (w 0x1fdc57385231482 0x28fc28880490b02 0x7a473386150026 0x300c00089d3036e)) (q (w 0x134424d86ed016a 0x30aa024c86f0032 0x2ac29182e30fce 0x21bc1c28c19022e) (w 0x274c37e8693021e 0x1bb405a8c030002 0x1602055c86f0032 0x38e410084b514c6))) (q (q (w 0x2ac67b82b90026 0x2742c3805b0e2a 0x126c0278be70ba2 0x21bc6b680190096) (w 0xa045ca88b28027 0x28fc049861504e2 0x12c05980490026 0x35b424d809b0032)) (q (w 0x18c027886f17ce 0x274c5c280470d62 0x1bb405a8c030002 0x27a404e800913d6) (w 0x14400d84d1018e 0xd4406240138046 0x1602024c6b10a12 0x192c68680ff0cce))))) (q (q (q (q (w 0x191407a804f00ba 0x238c20d8763118e 0x1d444828a290092 0x1d8c50589ab01ea) (w 0x1cc482404b816a 0x740228b01004e 0x1163b187511452 0x131c03883e91831)) (q (w 0x14fc40d8a55117a 0x28a41c280cd120a 0x129c16887630ea2 0x12c3b18a0b008a) (w 0x6c023804b004a 0x26ac00980510046 0x14405a80130ec6 0x134401489ee8027))) (q (q (w 0x28240298a210002 0x6c01180510026 0x241c3b088f28027 0x268c0298c028037) (w 0x262429689908047 0x264a022c013001a 0x264402282750ec6 0x4e00680131312)) (q (w 0x192022c6d10645 0x4c32680478052 0x11aa025c0510e5a 0x27a02dc9d917f2) (w 0x16c356802b1b52 0x18e2e5864d0506 0x268c35685430ddd 0x341ca8063133a)))) (q (q (q (w 0x12c00985cb0da2 0x18e02880990ec2 0x193402d802b10d9 0xae031804b0026) (w 0x18c01580f50035 0x1d64019401b80a2 0x12c02880130c9a 0x1d644d5402b8132)) (q (w 0x14404c87610056 0x1a04586401b8036 0xe1436881b91c1e 0x6a015ca591482) (w 0x1934028872d0052 0x1bb43b5401b8026 0xec438a872d0c9a 0x282a019c0130036))) (q (q (w 0x1bf400780330082 0xa402580130036 0x14439680130c9a 0x23ac05a89a28067) (w 0x6c0098033072a 0x12e05a899c8037 0xcc00d80b504c1 0x1934028872d0052)) (q (w 0x1044d5401b8026 0x6e019801b016a 0x9c40db81751769 0x83409f88f90067) (w 0x1d41c28a3f0182 0x2c4025801d017a 0x1344004406389ba 0x4c32680630127))))))) (q (q (q (q (q (q (w 0x1d6471b40638036 0x1434a8d0700f2 0x13c4f084dd063a 0x7406040058162) (w 0x1245804079920a 0x1e405a80bd1356 0x941b2830b005e 0x14403180050036)) (q (w 0x198a002c0130c9a 0x2282008c8cb0022 0x19cc33a8c010fce 0x1b4443886ef14c2) (w 0x3294530404993aa 0x161c2ea80950092 0x144326802d00b6 0x275400280130b96))) (q (q (w 0xec43b540498036 0x193402487150096 0x126376872d0026 0x292c209858d0041) (w 0x127403880ad187a 0x13a416e8a3f0c46 0x1a6c02789cd1b52 0x21c452c83850baa)) (q (w 0x8ba025c6d10dde 0x114025806f036e 0x2dd44f58ae71b52 0x1b44377887d0f86) (w 0x232c04a833901ba 0x331401585870baa 0xa0c1c2887d1002 0x1bbc438804313d2)))) (q (q (q (w 0x142e586d10d5a 0x124268801301ba 0x1daa015c01b00a2 0x1242ee802b0e2a) (w 0x1cb4009864d0dda 0xb2015c01b00a2 0x1d9c4ce402d8242 0x171c01686fd001e)) (q (w 0x278455881bf0c4a 0x10e13689f0805b 0x1c54396864d0ed5 0xac01680110762) (w 0x4c028801b000a 0x1c440d88b6808b 0x2a403980bf11fe 0x11402988db00a6))) (q (q (w 0x3c02182830c2a 0x1401680110dfa 0x6c015801300a2 0x10e05a8c02801f) (w 0x232022c00f0036 0x8c23288f30152 0x440228767133e 0xac0288005005a)) (q (w 0x1600780130036 0x11a007c0d313c1 0x6e009864d0002 0x21c4ff40238012) (w 0x28a408c80648057 0x3401580090046 0x1a0452284228013 0x1400440238ff2))))) (q (q (q (q (w 0xae06189f08013 0x4fc10683830065 0x2f403a8c031602 0x130c03c80b5003a) (w 0x4c32680b109ba 0x24002800f09a2 0x1d34045802e8013 0x1934006829700c2)) (q (w 0x2600280090026 0x1345ba81bf00f9 0x1ab4377802910fa 0x19340008b850b96) (w 0x240098005001e 0xe0c2178d9c803b 0x2e0c19c890507d2 0x1a8c350802101ea))) (q (q (w 0xdc0c787910b2e 0x6401d805d07ca 0x1d1c07c85c71cda 0x28a401f854f01de) (w 0x14326804f003a 0x18400480130506 0x2044d5401d801a 0xb400e802a805b)) (q (w 0x1e5200ec005016a 0x2bc3d9808500da 0x7d40cd801f00b2 0x5e43ba82170626) (w 0x33443f4833f069e 0x24141c18b61096e 0x300c1418a15009e 0x171c0df80b50986)))) (q (q (q (w 0x7cc109401f815a 0x165c3c8869503ae 0x25c044818f00fe 0x2c087805d07ca) (w 0x155c0398d670abe 0x193402780ad003e 0x3394324400b8b36 0x8440488207069a)) (q (w 0x1a8c0108243074a 0xdc0c784410b2e 0xec02e806b07ca 0x12dc48285570abe) (w 0x166c0058b0106a2 0x19341b2830b009e 0x2e05a84c31806 0x28c20984451c79))) (q (q (w 0x12740388d2f0bb2 0x56200fcd190dc2 0x6403482010252 0xa941fe86430006) (w 0x6dc17385bd0b72 0x5e43fb8bb51482 0xe0c00f82170992 0x130c60186d7120a)) (q (w 0x175404a86e1016a 0x8742af80ad0b0e 0x161c2ea80951a32 0x28b40118d908007) (w 0x7e18583510dae 0x2540018b011c62 0x2c50585870baa 0x3c2688a290c9a)))))) (q (q (q (q (q (w 0x742618c030506 0x340028061016a 0x104001c0090026 0x239c05680768017) (w 0x283c25b801f0672 0x1cc484401d80a6 0x279467e8699003a 0x1400980550152)) (q (w 0x2c00186ed004a 0x34030874d0012 0x6c4c940038006 0xc0068989052e) (w 0x9fc064806e800b 0xe2c6d488eb198a 0x28431285cb0506 0x2b5c52c88631692))) (q (q (w 0x21c443c86251002 0xa4377898b10fa 0x2e1401c85cb0d5a 0x193402089930002) (w 0x1c4c689850026 0x340018989000a 0x4c326802e8003 0x413a89931d46)) (q (w 0x20c01a40058006 0x6a446688a90672 0x1d344cb80271036 0x4c027800700ce) (w 0x262c4c28011130e 0x413a899300a6 0x23c40068989000a 0x19c03940058006)))) (q (q (q (w 0xc00082751326 0x88400b4001800a 0x2c44ef80a50007 0x1600083050176) (w 0x13c03d80b70031 0x1e00083050162 0x1a004c0fb0001 0x40588a210006)) (q (w 0x14004809301e2 0x1ec39140038002 0x2404940058002 0x8941014005800a) (w 0x1c02f81cf01fa 0xc14058805700f6 0xc400180b90672 0x27c4000803d1416))) (q (q (w 0x40788009000a 0x1a001c0090086 0x2c4001813b002e 0x1ec3da40038002) (w 0x133c5198366800b 0x18400082df002a 0xc2c08540078012 0xb7c00480151196)) (q (w 0x47a003c0070002 0x13c00780a7087e 0x2400a803100ae 0x23a005c00105be) (w 0x1c005800d89a2 0x416f8009002a 0x1c5768000800f 0xd8c1858bf8800f))))) (q (q (w 0x54018803d1592 0x193400082df0012 0xe00180070506 0x2400a800d001d) (w 0x2bb4001800105be 0x1400040038002 0x1e2688890800b 0x2600183690001)) (q (w 0x2400180070001 0xe0008aed000a 0x1400184c30085 0x115da) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  intro h28 h44 h64 h75 h76 h80 h100 h106 h114 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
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
  have good : Claims4 f s2613037 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1033,Z4139,Z1033,Z1033⟩,Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z272 u5 5),Z3868,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1199,(R Z2033 u36 36),(R u57 Z2925 57)⟩,⟨⟨(R u75 Z555 75),Z3976,(R u75 Z555 75),(R u75 Z555 75)⟩,Z1425,Z2342,(R u57 Z3112 57)⟩,⟨⟨Z792,Z4051,Z792,Z792⟩,Z1558,(R (R Z2483 u80 80) u108 108),Z3331⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1069 85),Z4162,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z1891 101),Z2803⟩,⟨⟨Z336,Z3898,Z336,Z336⟩,Z1230,Z2057,(R u121 Z2942 121)⟩,⟨⟨(R Z644 u5 5),(R Z3995 u106 106),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1449 21),(R Z2381 u106 106),Z3183⟩,⟨⟨(R Z906 u50 50),Z4070,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1592,Z2601,Z3447⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1109 85),(R u101 Z1935 101),Z2849⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z3917,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1305,Z2142,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z684,Z4015,Z684,Z684⟩,Z1506,Z2402,Z3263⟩,⟨⟨Z946,Z4092,Z946,Z946⟩,(R (R Z1632 u28 28) u64 64),Z2646,Z3512⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3828,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1158 85),(R u101 Z1986 101),(R u128 Z2887 128)⟩,⟨⟨(R u76 Z496 76),Z3957,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1352,(R u37 Z2296 37),(R u121 Z3036 121)⟩,⟨⟨Z728,Z4033,Z728,Z728⟩,Z1532,Z2426,(R u128 Z3306 128)⟩,⟨⟨Z989,(R Z4121 u106 106),Z989,Z989⟩,(R u114 (R u100 Z1750 100) 114),Z2682,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,Z4150,Z1039,Z1039⟩,(R u100 Z1851 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,Z1203,Z2045,(R u121 Z2930 121)⟩,⟨⟨(R u75 Z564 75),Z3980,(R u75 Z564 75),(R u75 Z564 75)⟩,(R u76 Z1430 76),Z2348,(R u121 Z3137 121)⟩,⟨⟨Z830,Z4056,Z830,Z830⟩,Z1562,(R u114 Z2579 114),Z3341⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1078 21),Z4166,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u101 Z1896 101),Z2813⟩,⟨⟨Z379,Z3902,Z379,Z379⟩,(R u57 Z1242 57),(R u57 Z2070 57),Z2946⟩,⟨⟨Z650,Z3999,Z650,Z650⟩,Z1470,Z2387,(R u128 Z3199 128)⟩,⟨⟨Z923,Z4075,Z923,Z923⟩,Z1599,Z2615,Z3460⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3789,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1129,(R u101 Z1940 101),Z2855⟩,⟨⟨(R u65 Z450 65),Z3943,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1312 u28 28),(R u75 Z2209 75),(R u57 Z3002 57)⟩,⟨⟨Z694,Z4019,Z694,Z694⟩,Z1512,Z2411,(R u128 Z3294 128)⟩,⟨⟨Z962,Z4097,Z962,Z962⟩,(R u128 Z1650 128),Z2656,Z3521⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3833,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1168 85),(R u101 Z1996 101),(R u128 Z2900 128)⟩,⟨⟨(R Z510 u106 106),Z3961,(R Z510 u106 106),(R Z510 u106 106)⟩,(R (R Z1365 u11 11) u28 28),(R u101 Z2316 101),(R u121 Z3040 121)⟩,⟨⟨(R Z749 u11 11),Z4037,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1538,Z2432,(R u128 Z3310 128)⟩,⟨⟨Z996,Z4126,Z996,Z996⟩,Z1765,(R u114 Z2686 114),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4154,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R (R u100 Z1869 100) u108 108),(R Z2776 u50 50)⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1215,(R u100 Z2049 100),(R u121 Z2934 121)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u108 108),Z3984,(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,(R u76 Z1434 76),Z2359,(R u121 Z3150 121)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4061,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1570,(R u114 Z2589 114),Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3755,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1083 21),Z1905,Z2824⟩,⟨⟨(R Z404 u80 80),(R Z3907 u106 106),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R u57 Z2952 57)⟩,⟨⟨(R Z666 u69 69),Z4007,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1487 85),Z2391,(R Z3233 u64 64)⟩,⟨⟨(R u114 Z928 114),(R Z4081 u106 106),(R u114 Z928 114),(R u114 Z928 114)⟩,Z1606,Z2620,Z3470⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1140 21),(R u37 Z1959 37),Z2863⟩,⟨⟨Z476,Z3947,Z476,Z476⟩,Z1331,(R u44 Z2226 44),(R u57 Z3012 57)⟩,⟨⟨Z705,Z4024,Z705,Z705⟩,Z1516,Z2415,(R u128 Z3298 128)⟩,⟨⟨Z971,Z4101,Z971,Z971⟩,(R u37 (R u1 Z1672 1) 37),(R u114 Z2674 114),Z3531⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3858,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1182,(R u101 Z2000 101),(R u57 Z2914 57)⟩,⟨⟨(R u76 (R u75 Z543 75) 76),Z3965,(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,(R u75 Z1375 75),Z2325,(R u128 Z3083 128)⟩,⟨⟨(R Z774 u80 80),Z4043,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1545,Z2439,(R u128 Z3316 128)⟩,⟨⟨(R Z1011 u28 28),Z4130,(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R Z1788 u36 36),(R u100 Z2690 100),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3708,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1064 85),Z4158,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u37 Z1879 37),(R u114 Z2792 114)⟩,⟨⟨(R Z322 u5 5),Z3884,(R Z322 u5 5),(R Z322 u5 5)⟩,Z1225,Z2053,(R u121 Z2938 121)⟩,⟨⟨Z622,Z3988,Z622,Z622⟩,Z1438,Z2371,(R Z3179 u64 64)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4065,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1580,(R u114 Z2593 114),Z3412⟩⟩,⟨⟨⟨Z88,Z3762,Z88,Z88⟩,(R u85 Z1104 85),(R u37 Z1913 37),Z2837⟩,⟨⟨(R u1 Z424 1),Z3913,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u121 Z1280 121),(R u44 Z2118 44),(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z672,Z4011,Z672,Z672⟩,Z1500,Z2398,Z3237⟩,⟨⟨Z941,Z4085,Z941,Z941⟩,(R (R Z1628 u28 28) u64 64),Z2642,Z3501⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3823,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1145 21),(R u37 Z1970 37),(R Z2881 u64 64)⟩,⟨⟨(R Z485 u12 12),Z3952,(R Z485 u12 12),(R Z485 u12 12)⟩,Z1338,Z2276,(R u121 Z3026 121)⟩,⟨⟨(R Z720 u80 80),Z4029,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1520,Z2420,(R u128 Z3302 128)⟩,⟨⟨Z982,(R Z4117 u106 106),Z982,Z982⟩,(R u101 (R u65 Z1698 65) 101),Z2678,Z3564⟩⟩,⟨⟨⟨Z261,Z3862,Z261,Z261⟩,Z1191,Z2020,(R u57 Z2921 57)⟩,⟨⟨(R u76 (R u75 Z547 75) 76),(R Z3970 u106 106),(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,Z1421,Z2335,(R Z3102 u108 108)⟩,⟨⟨Z785,Z4047,Z785,Z785⟩,Z1553,(R Z2459 u64 64),Z3322⟩,⟨⟨Z1020,Z4135,Z1020,Z1020⟩,(R u100 Z1799 100),Z2700,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1036,Z4140,Z1036,Z1036⟩,Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z284,Z3873,Z284,Z284⟩,Z1200,(R u100 Z2042 100),(R u57 Z2927 57)⟩,⟨⟨(R u75 Z556 75),Z3977,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u76 Z1426 76),Z2343,(R u57 Z3117 57)⟩,⟨⟨Z793,Z4052,Z793,Z793⟩,Z1559,Z2488,Z3333⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 Z1073 85),Z4163,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z1892 101),Z2806⟩,⟨⟨(R Z352 u69 69),Z3899,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1232,Z2061,(R u121 Z2943 121)⟩,⟨⟨Z645,(R Z3996 u106 106),Z645,Z645⟩,(R u21 Z1452 21),Z2382,(R Z3184 u64 64)⟩,⟨⟨(R Z908 u50 50),Z4072,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1595,Z2604,Z3449⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3784,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,(R u85 Z1110 85),(R u101 Z1937 101),Z2850⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z3940,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R Z1309 u28 28),Z2170,Z2999⟩,⟨⟨Z686,Z4016,Z686,Z686⟩,Z1507,Z2404,(R u128 Z3291 128)⟩,⟨⟨Z954,Z4094,Z954,Z954⟩,(R u128 Z1641 128),Z2647,Z3515⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3829,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1159 85),(R u101 Z1987 101),Z2888⟩,⟨⟨(R u76 Z497 76),Z3958,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R Z1362 u11 11) u28 28),Z2299,(R u121 Z3037 121)⟩,⟨⟨Z734,Z4034,Z734,Z734⟩,Z1533,Z2427,(R u128 Z3307 128)⟩,⟨⟨Z990,(R Z4122 u106 106),Z990,Z990⟩,(R u100 Z1751 100),(R u100 Z2683 100),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1040,Z4151,Z1040,Z1040⟩,(R (R u100 Z1865 100) u108 108),Z2753⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,Z1205,Z2046,(R u121 Z2931 121)⟩,⟨⟨(R u76 (R u75 Z593 75) 76),Z3981,(R u76 (R u75 Z593 75) 76),(R u76 (R u75 Z593 75) 76)⟩,Z1431,Z2351,(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4058,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1563,(R u114 Z2583 114),Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3742,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1079 21),Z4167,(R u21 Z1079 21),(R u21 Z1079 21)⟩,(R u101 Z1898 101),Z2814⟩,⟨⟨(R Z400 u80 80),Z3903,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u57 Z1245 57),(R u57 Z2074 57),(R u57 Z2947 57)⟩,⟨⟨Z651,Z4000,Z651,Z651⟩,(R u85 Z1475 85),Z2388,Z3209⟩,⟨⟨(R u114 Z924 114),Z4076,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1600,Z2616,Z3465⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u101 Z1941 101),Z2856⟩,⟨⟨Z459,Z3944,Z459,Z459⟩,Z1313,(R u75 Z2214 75),(R u57 Z3003 57)⟩,⟨⟨Z696,Z4020,Z696,Z696⟩,Z1513,Z2412,(R u128 Z3295 128)⟩,⟨⟨Z968,Z4098,Z968,Z968⟩,(R Z1653 u80 80),Z2665,Z3522⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3835,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1169 85),(R u101 Z1997 101),Z2901⟩,⟨⟨(R u76 (R u75 Z539 75) 76),Z3962,(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,(R (R Z1366 u11 11) u28 28),(R u101 Z2317 101),(R u121 Z3041 121)⟩,⟨⟨(R u75 Z761 75),(R Z4039 u106 106),(R u75 Z761 75),(R u75 Z761 75)⟩,Z1539,Z2434,(R u128 Z3312 128)⟩,⟨⟨Z999,Z4127,Z999,Z999⟩,Z1782,(R u114 (R u100 Z2687 100) 114),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1060 85),Z4155,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R (R u100 Z1870 100) u108 108),(R Z2778 u50 50)⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1219,(R u100 Z2050 100),(R u121 Z2935 121)⟩,⟨⟨Z618,Z3985,Z618,Z618⟩,Z1435,Z2365,Z3155⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4062,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1571,(R u114 Z2590 114),Z3395⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1085 21),(R u37 Z1907 37),Z2826⟩,⟨⟨(R Z405 u80 80),Z3908,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u57 Z2953 57)⟩,⟨⟨(R Z669 u69 69),Z4008,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1490 85),Z2392,(R Z3234 u64 64)⟩,⟨⟨(R u114 Z929 114),(R Z4082 u106 106),(R u114 Z929 114),(R u114 Z929 114)⟩,Z1609,Z2630,Z3488⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,(R u21 Z1141 21),(R u37 Z1960 37),Z2866⟩,⟨⟨Z478,Z3948,Z478,Z478⟩,Z1335,(R u44 Z2229 44),(R u57 Z3013 57)⟩,⟨⟨Z715,Z4025,Z715,Z715⟩,Z1517,Z2416,(R u128 Z3299 128)⟩,⟨⟨Z972,Z4102,Z972,Z972⟩,(R u37 (R u1 Z1677 1) 37),(R u114 Z2675 114),Z3540⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3859,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1187,Z2009,(R u57 Z2915 57)⟩,⟨⟨(R u76 (R u75 Z544 75) 76),Z3966,(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,(R u75 Z1381 75),Z2329,(R u128 Z3085 128)⟩,⟨⟨Z779,Z4044,Z779,Z779⟩,Z1546,(R u44 Z2442 44),Z3317⟩,⟨⟨(R Z1013 u28 28),Z4131,(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u100 Z1796 100),Z2691,Z3602⟩⟩⟩,⟨⟨⟨⟨Z35,Z3710,Z35,Z35⟩,⟨(R u85 Z1065 85),Z4159,(R u85 Z1065 85),(R u85 Z1065 85)⟩,(R u37 (R Z1888 u5 5) 37),(R u114 Z2796 114)⟩,⟨⟨(R Z323 u5 5),Z3885,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1226,(R u100 Z2054 100),(R u121 Z2939 121)⟩,⟨⟨(R Z639 u5 5),Z3990,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u76 Z1439 76),Z2375,(R Z3180 u64 64)⟩,⟨⟨Z883,Z4066,Z883,Z883⟩,Z1583,Z2594,Z3415⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u101 Z1932 101),Z2838⟩,⟨⟨(R Z429 u11 11),Z3914,(R Z429 u11 11),(R Z429 u11 11)⟩,Z1282,(R u44 Z2121 44),(R u121 Z2976 121)⟩,⟨⟨Z675,Z4012,Z675,Z675⟩,Z1501,Z2399,(R u128 Z3239 128)⟩,⟨⟨Z943,Z4086,Z943,Z943⟩,(R (R Z1629 u28 28) u64 64),Z2643,Z3508⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3825,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1154,(R u37 Z1972 37),(R Z2883 u64 64)⟩,⟨⟨(R u76 Z486 76),Z3954,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1339,(R u37 Z2278 37),(R u121 Z3027 121)⟩,⟨⟨(R Z721 u80 80),Z4030,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1524,Z2421,(R u128 Z3303 128)⟩,⟨⟨Z983,(R Z4118 u106 106),Z983,Z983⟩,(R u101 (R u65 Z1703 65) 101),(R u100 Z2679 100),Z3566⟩⟩,⟨⟨⟨Z262,Z3863,Z262,Z262⟩,Z1193,Z2025,(R u57 Z2922 57)⟩,⟨⟨(R u76 (R u75 Z548 75) 76),Z3971,(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,Z1422,Z2339,Z3105⟩,⟨⟨Z786,Z4048,Z786,Z786⟩,Z1554,(R u128 Z2464 128),Z3325⟩,⟨⟨Z1023,Z4136,Z1023,Z1023⟩,(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37),Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3644,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1037,Z4148,Z1037,Z1037⟩,(R u100 Z1845 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z287,Z3874,Z287,Z287⟩,Z1201,(R u100 Z2043 100),(R u57 Z2928 57)⟩,⟨⟨(R u75 Z557 75),Z3978,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u76 Z1428 76),Z2345,(R u57 Z3118 57)⟩,⟨⟨Z797,(R Z4054 u106 106),Z797,Z797⟩,Z1560,(R Z2511 u50 50),Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3724,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4164,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u101 Z1894 101),Z2811⟩,⟨⟨Z358,Z3900,Z358,Z358⟩,Z1235,Z2064,(R u121 Z2944 121)⟩,⟨⟨Z647,Z3997,Z647,Z647⟩,(R u21 Z1461 21),Z2385,(R u128 Z3186 128)⟩,⟨⟨Z920,Z4073,Z920,Z920⟩,Z1597,Z2610,Z3456⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3786,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1111 85),(R u101 Z1938 101),Z2852⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z3941,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R Z1310 u28 28),(R u44 Z2175 44),(R u57 Z3000 57)⟩,⟨⟨Z687,Z4017,Z687,Z687⟩,Z1510,Z2406,(R u128 Z3292 128)⟩,⟨⟨Z956,Z4095,Z956,Z956⟩,(R u128 Z1645 128),Z2652,Z3517⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3830,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1166 85),(R u101 Z1988 101),(R u128 Z2893 128)⟩,⟨⟨(R u76 Z499 76),Z3959,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1363 u28 28),(R u101 Z2311 101),(R u121 Z3038 121)⟩,⟨⟨(R Z745 u11 11),Z4035,(R Z745 u11 11),(R Z745 u11 11)⟩,Z1536,Z2428,(R u128 Z3308 128)⟩,⟨⟨Z992,(R Z4123 u106 106),Z992,Z992⟩,(R u114 (R u100 Z1754 100) 114),(R u114 Z2684 114),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,Z4152,Z1041,Z1041⟩,(R (R u100 Z1866 100) u108 108),Z2767⟩,⟨⟨Z293,Z3878,Z293,Z293⟩,Z1213,Z2047,(R u121 Z2932 121)⟩,⟨⟨(R u76 (R u75 Z594 75) 76),Z3982,(R u76 (R u75 Z594 75) 76),(R u76 (R u75 Z594 75) 76)⟩,(R u76 Z1432 76),Z2353,(R u121 Z3143 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4059,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1566,(R u114 Z2586 114),Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3747,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1080 21),(R u101 Z1901 101),Z2815⟩,⟨⟨(R Z401 u80 80),Z3904,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u57 Z1248 57),(R u57 Z2076 57),(R u57 Z2949 57)⟩,⟨⟨Z654,Z4003,Z654,Z654⟩,(R u85 Z1481 85),Z2389,Z3211⟩,⟨⟨(R u114 Z925 114),Z4077,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1603,Z2618,Z3467⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3799,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u21 Z1131 21),Z1957,Z2859⟩,⟨⟨Z465,Z3945,Z465,Z465⟩,(R Z1314 u28 28),(R Z2217 u108 108),(R u57 Z3010 57)⟩,⟨⟨Z697,Z4021,Z697,Z697⟩,Z1514,Z2413,(R u128 Z3296 128)⟩,⟨⟨Z969,Z4099,Z969,Z969⟩,Z1659,(R Z2672 u36 36),Z3524⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3841,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1170 85),(R u101 Z1998 101),(R u128 Z2905 128)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),Z3963,(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,(R Z1367 u11 11),(R u101 Z2320 101),Z3052⟩,⟨⟨(R u75 Z762 75),Z4040,(R u75 Z762 75),(R u75 Z762 75)⟩,Z1543,Z2435,(R u128 Z3314 128)⟩,⟨⟨Z1002,Z4128,Z1002,Z1002⟩,Z1785,(R u114 Z2688 114),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1061 85),Z4156,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u37 Z1873 37),(R u114 Z2790 114)⟩,⟨⟨Z305,Z3882,Z305,Z305⟩,Z1220,Z2051,(R u121 Z2936 121)⟩,⟨⟨Z619,Z3986,Z619,Z619⟩,(R u76 Z1436 76),Z2369,Z3158⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4063,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1572,(R u114 Z2591 114),Z3403⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1102,(R u37 Z1908 37),Z2829⟩,⟨⟨Z406,Z3909,Z406,Z406⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u57 Z2956 57)⟩,⟨⟨(R Z670 u69 69),Z4009,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1493 85),Z2394,(R Z3235 u64 64)⟩,⟨⟨Z930,Z4083,Z930,Z930⟩,Z1620,Z2636,Z3491⟩⟩,⟨⟨⟨Z147,Z3817,Z147,Z147⟩,(R u21 Z1142 21),(R u37 Z1961 37),Z2875⟩,⟨⟨Z479,(R Z3950 u106 106),Z479,Z479⟩,Z1336,(R u44 Z2235 44),(R u57 Z3014 57)⟩,⟨⟨(R Z718 u80 80),Z4027,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1518,Z2417,(R u128 Z3300 128)⟩,⟨⟨Z980,(R Z4114 u106 106),Z980,Z980⟩,(R u37 (R u1 Z1678 1) 37),(R u114 (R u100 Z2676 100) 114),Z3546⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3860,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1189,Z2011,(R u57 Z2918 57)⟩,⟨⟨(R u76 (R u75 Z545 75) 76),Z3967,(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,(R u75 Z1384 75),Z2330,(R u128 Z3091 128)⟩,⟨⟨Z780,Z4045,Z780,Z780⟩,Z1548,(R u44 Z2448 44),Z3318⟩,⟨⟨(R Z1014 u28 28),Z4132,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u100 Z1797 100),(R u100 Z2692 100),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1066 85),Z4160,(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R u101 Z1889 101),(R u114 Z2797 114)⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,Z1227,(R u100 Z2055 100),(R u121 Z2940 121)⟩,⟨⟨(R Z642 u5 5),Z3991,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u76 Z1440 76),(R Z2378 u106 106),(R Z3181 u64 64)⟩,⟨⟨Z894,(R Z4068 u106 106),Z894,Z894⟩,Z1584,Z2595,Z3441⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1107 85),(R u101 Z1933 101),Z2839⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z3915,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1288,Z2124,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z678,Z4013,Z678,Z678⟩,Z1503,Z2400,(R u128 Z3240 128)⟩,⟨⟨Z944,Z4089,Z944,Z944⟩,(R Z1630 u64 64),Z2644,Z3509⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3826,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R Z2884 u64 64)⟩,⟨⟨(R u76 Z488 76),Z3955,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1340,(R u37 Z2290 37),(R u121 Z3028 121)⟩,⟨⟨(R Z723 u80 80),Z4031,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1525,Z2424,(R u128 Z3304 128)⟩,⟨⟨Z985,(R Z4119 u106 106),Z985,Z985⟩,(R u101 (R u65 Z1704 65) 101),Z2680,Z3568⟩⟩,⟨⟨⟨Z264,Z3864,Z264,Z264⟩,Z1195,Z2026,(R u57 Z2923 57)⟩,⟨⟨(R u75 Z550 75),Z3972,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u76 Z1423 76),Z2340,(R u57 Z3106 57)⟩,⟨⟨Z787,Z4049,Z787,Z787⟩,Z1556,(R u128 Z2469 128),Z3327⟩,⟨⟨Z1026,Z4137,Z1026,Z1026⟩,(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37),Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z4149,Z1038,Z1038⟩,(R u100 Z1848 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z288,Z3875,Z288,Z288⟩,Z1202,(R u100 Z2044 100),(R u57 Z2929 57)⟩,⟨⟨(R u75 Z558 75),Z3979,(R u75 Z558 75),(R u75 Z558 75)⟩,Z1429,Z2346,(R u121 Z3132 121)⟩,⟨⟨(R Z799 u12 12),Z4055,(R Z799 u12 12),(R Z799 u12 12)⟩,Z1561,(R u121 (R u114 Z2516 114) 121),Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u21 Z1077 21),Z4165,(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u101 Z1895 101),Z2812⟩,⟨⟨Z374,Z3901,Z374,Z374⟩,(R u57 Z1239 57),(R u57 Z2067 57),(R u121 Z2945 121)⟩,⟨⟨Z648,Z3998,Z648,Z648⟩,(R u21 Z1467 21),Z2386,(R u128 Z3198 128)⟩,⟨⟨(R u114 Z922 114),Z4074,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1598,Z2613,Z3458⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3787,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1112 85),(R u101 Z1939 101),Z2853⟩,⟨⟨(R u65 Z449 65),Z3942,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1311 u28 28),(R Z2196 u11 11),(R u57 Z3001 57)⟩,⟨⟨Z690,Z4018,Z690,Z690⟩,Z1511,Z2409,(R u128 Z3293 128)⟩,⟨⟨Z957,Z4096,Z957,Z957⟩,(R u128 Z1647 128),Z2654,Z3519⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3832,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1167 85),(R u101 Z1995 101),(R u128 Z2899 128)⟩,⟨⟨Z502,Z3960,Z502,Z502⟩,(R (R Z1364 u11 11) u28 28),(R u101 Z2313 101),(R u121 Z3039 121)⟩,⟨⟨(R Z747 u11 11),Z4036,(R Z747 u11 11),(R Z747 u11 11)⟩,Z1537,Z2430,(R u128 Z3309 128)⟩,⟨⟨Z993,Z4124,Z993,Z993⟩,(R u114 Z1757 114),(R u114 (R u100 Z2685 100) 114),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1044 21),Z4153,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R (R u100 Z1868 100) u108 108),Z2768⟩,⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1214,(R u100 Z2048 100),(R u121 Z2933 121)⟩,⟨⟨(R u76 (R u75 Z599 75) 76),Z3983,(R u76 (R u75 Z599 75) 76),(R u76 (R u75 Z599 75) 76)⟩,Z1433,Z2358,(R u121 Z3144 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4060,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1569,(R u114 Z2588 114),Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3752,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z402,Z3905,Z402,Z402⟩,(R u57 Z1251 57),(R u57 Z2080 57),(R u57 Z2950 57)⟩,⟨⟨Z657,Z4004,Z657,Z657⟩,(R u85 Z1482 85),Z2390,(R Z3232 u64 64)⟩,⟨⟨(R u114 Z927 114),Z4078,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1605,Z2619,Z3469⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3800,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u21 Z1133 21),Z1958,Z2862⟩,⟨⟨Z469,Z3946,Z469,Z469⟩,Z1316,(R u44 Z2224 44),(R u57 Z3011 57)⟩,⟨⟨Z704,(R Z4023 u106 106),Z704,Z704⟩,Z1515,Z2414,(R u128 Z3297 128)⟩,⟨⟨Z970,Z4100,Z970,Z970⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2673 u36 36) u50 50),Z3525⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3854,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1171 85),(R u101 Z1999 101),Z2908⟩,⟨⟨(R u76 (R u75 Z542 75) 76),Z3964,(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,(R u75 Z1373 75),(R u101 Z2322 101),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u75 Z763 75),Z4041,(R u75 Z763 75),(R u75 Z763 75)⟩,Z1544,Z2437,(R u128 Z3315 128)⟩,⟨⟨(R Z1010 u28 28),Z4129,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R Z1787 u36 36),(R u114 (R u100 Z2689 100) 114),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1062 85),Z4157,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u37 Z1875 37),(R u114 Z2791 114)⟩,⟨⟨Z308,Z3883,Z308,Z308⟩,Z1221,Z2052,(R u121 Z2937 121)⟩,⟨⟨Z621,Z3987,Z621,Z621⟩,(R u76 Z1437 76),Z2370,Z3178⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4064,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1573,(R u114 Z2592 114),Z3408⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,(R u85 Z1103 85),(R u37 Z1912 37),Z2832⟩,⟨⟨(R u1 Z411 1),Z3911,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1274 121),(R Z2112 u106 106),(R u121 Z2973 121)⟩,⟨⟨Z671,Z4010,Z671,Z671⟩,Z1496,Z2395,(R Z3236 u64 64)⟩,⟨⟨Z936,Z4084,Z936,Z936⟩,(R Z1627 u28 28),Z2641,Z3495⟩⟩,⟨⟨⟨Z153,Z3820,Z153,Z153⟩,(R u21 Z1143 21),(R u37 Z1969 37),(R Z2880 u64 64)⟩,⟨⟨(R Z481 u12 12),Z3951,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1337,(R u44 (R (R Z2247 u12 12) u36 36) 44),(R u57 Z3015 57)⟩,⟨⟨(R Z719 u80 80),Z4028,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1519,Z2418,(R u128 Z3301 128)⟩,⟨⟨Z981,(R Z4115 u106 106),Z981,Z981⟩,(R u101 (R u65 Z1692 65) 101),(R u114 Z2677 114),Z3563⟩⟩,⟨⟨⟨Z258,Z3861,Z258,Z258⟩,Z1190,Z2019,(R u57 Z2919 57)⟩,⟨⟨(R u76 (R u75 Z546 75) 76),Z3968,(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,Z1389,Z2332,(R u128 Z3096 128)⟩,⟨⟨Z781,Z4046,Z781,Z781⟩,Z1550,(R u44 Z2453 44),Z3321⟩,⟨⟨(R Z1015 u28 28),Z4134,(R Z1015 u28 28),(R Z1015 u28 28)⟩,(R u100 Z1798 100),(R u100 Z2693 100),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1068 85),Z4161,(R u85 Z1068 85),(R u85 Z1068 85)⟩,(R u101 Z1890 101),(R u114 Z2798 114)⟩,⟨⟨Z335,Z3897,Z335,Z335⟩,Z1229,(R u100 Z2056 100),(R u121 Z2941 121)⟩,⟨⟨(R Z643 u5 5),Z3992,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1442,(R Z2380 u106 106),(R Z3182 u64 64)⟩,⟨⟨Z897,Z4069,Z897,Z897⟩,Z1588,Z2598,Z3446⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3769,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1108 85),(R u101 Z1934 101),Z2841⟩,⟨⟨(R u65 Z437 65),Z3916,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1296,(R u44 Z2130 44),(R u121 Z2979 121)⟩,⟨⟨Z683,Z4014,Z683,Z683⟩,Z1504,Z2401,(R u128 Z3245 128)⟩,⟨⟨Z945,Z4090,Z945,Z945⟩,(R (R Z1631 u28 28) u64 64),Z2645,Z3510⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3827,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R Z2885 u64 64)⟩,⟨⟨Z491,Z3956,Z491,Z491⟩,Z1341,(R u37 Z2291 37),(R u121 Z3029 121)⟩,⟨⟨Z724,Z4032,Z724,Z724⟩,Z1527,Z2425,(R u128 Z3305 128)⟩,⟨⟨Z988,(R Z4120 u106 106),Z988,Z988⟩,Z1712,(R u100 Z2681 100),Z3569⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3866,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1197,Z2031,(R u57 Z2924 57)⟩,⟨⟨(R u75 Z554 75),Z3974,(R u75 Z554 75),(R u75 Z554 75)⟩,Z1424,Z2341,(R u57 Z3111 57)⟩,⟨⟨Z791,Z4050,Z791,Z791⟩,Z1557,(R u128 Z2475 128),Z3328⟩,⟨⟨Z1029,Z4138,Z1029,Z1029⟩,Z1808,(R u37 (R u21 Z2719 21) 37),Z3618⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

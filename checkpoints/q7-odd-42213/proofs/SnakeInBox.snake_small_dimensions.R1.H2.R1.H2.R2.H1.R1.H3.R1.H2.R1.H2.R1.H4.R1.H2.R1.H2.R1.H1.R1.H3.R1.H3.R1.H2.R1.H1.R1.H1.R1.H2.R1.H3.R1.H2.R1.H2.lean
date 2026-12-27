import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2543418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 9445602264933595545776) (lf 1925347)) (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 12819243183) (lf 1794243) (lf 1007715)) (node (node (lf 810733704834072708) (lf 109962437656616) (lf 810733704834072708) (lf 810733704834072708)) (lf 828761849185206420) (lf 120960373522580) (lf 14093884496544902398014)) (node (node (lf 105014032031887) (lf 13422649416) (lf 105014032031887) (lf 105014032031887)) (lf 139101174472891) (lf 17114587343) (lf 3227941))) (node (node (node (lf 873787397950718084) (lf 3457393) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331913224) (lf 112713432342661) (lf 9298240007368015970476)) (node (node (lf 918828892453707908) (lf 92369580261406) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416572945) (lf 1695823) (lf 8523817079)) (node (node (lf 118209782210711) (lf 12080472116) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 991305) (lf 141304358969585)) (node (node (lf 88521357631633) (lf 136354877866086) (lf 88521357631633) (lf 88521357631633)) (lf 1564735) (lf 17248788641) (lf 3457327))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417379) (lf 127007486189767) (lf 140203773452463)) (node (node (lf 7674566190327676371080) (lf 12080021539) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 8781650092566125265038) (lf 17181909176)) (node (node (lf 10404369013426366930962) (lf 138550679928886) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1116998273120780456) (lf 68725718605853) (lf 3162371)) (node (node (lf 1466531) (lf 139654889193596) (lf 1466531) (lf 1466531)) (lf 96114251522628260181950494) (lf 1892455) (lf 3277119))) (node (node (node (lf 13356032135) (lf 10939924496) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 110514274869385) (lf 141303419363537)) (node (node (lf 14161240211) (lf 1925155) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 132505178546321) (lf 14020088513050675347516)) (node (node (lf 88521223348365) (lf 14362894422) (lf 88521223348365) (lf 88521223348365)) (lf 35738222026805) (lf 16980353181) (lf 3358995)) (node (lf 6641602578041397330052) (lf 9371810785588751483038) (lf 62129454243913) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3457383) (lf 548871) (lf 548871)) (lf 127005338427527) (lf 1597507) (lf 68727060930605)) (node (node (lf 900799099506311300) (lf 10469531676) (lf 900799099506311300) (lf 900799099506311300)) (lf 11745419407) (lf 7315628109) (lf 679987)) (node (node (lf 2080563207) (lf 15771959336) (lf 2080563207) (lf 2080563207)) (lf 11437260579116744491030) (lf 6376054855) (lf 141304358985951)) (node (node (lf 8191210140627843072142) (lf 138551887888456) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472885) (lf 122610245099679) (lf 3227943))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 101716705222821) (lf 1679557) (lf 62129856897071)) (node (node (lf 87420906365063) (lf 10603749406) (lf 87420906365063) (lf 87420906365063)) (lf 91882494582086001678942224) (lf 7449731143) (lf 8523800679)) (node (node (lf 963870386419851410) (lf 138550545711156) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107974313) (lf 6241869851) (lf 141304358904001)) (node (node (lf 12953329823) (lf 16108052592) (lf 12953329823) (lf 12953329823)) (lf 35738356211759) (lf 1153043565163184288) (lf 3424565))) (node (node (node (lf 2617434119) (lf 3506557) (lf 2617434119) (lf 2617434119)) (lf 1925295) (lf 127007083520135) (lf 9372026984762365821102)) (node (node (lf 7674638256168252833928) (lf 12885426211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8855301943827497320616) (lf 14027448521) (lf 8389615675)) (node (node (lf 120407194837147) (lf 109964048269376) (lf 120407194837147) (lf 120407194837147)) (lf 8254873627) (lf 16980353243) (lf 3293443)) (node (lf 29139809902597) (lf 106115691372703) (lf 108203214782563847118798886) (lf 3473729))) (node (node (node (lf 2751537159) (lf 105562780467216) (lf 2751537159) (lf 2751537159)) (lf 15906218125) (lf 936859236700815496) (lf 1153054011731837104)) (node (node (lf 3556941843) (lf 16107462768) (lf 3556941843) (lf 3556941843)) (lf 1482805) (lf 12470404365078690807826) (lf 14020088509751603462204)) (node (node (lf 8117288054694580748428) (lf 1925187) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 69825364451359) (lf 3424537)) (node (lf 30239321546759) (lf 1441187619047702560) (lf 57731273269289) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 811075) (lf 16175177933)) (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (lf 8781505959783715618958) (lf 15906513101) (lf 2056371)) (node (node (lf 5838921751) (lf 139649252048936) (lf 5838921751) (lf 5838921751)) (lf 11437512784544503480342) (lf 122060220809414) (lf 1153061709118554302)) (node (node (lf 18144022470673) (lf 15772336214) (lf 18144022470673) (lf 18144022470673)) (lf 103915996946589) (lf 140202699579551) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (lf 828759099802173604) (lf 56630151028807) (lf 69826438291503)) (node (node (lf 113811198713999) (lf 126454441230366) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 14966989007) (lf 7986798647)) (node (node (lf 2214780937) (lf 13087719478) (lf 2214780937) (lf 2214780937)) (lf 136901614297257) (lf 14832853147) (lf 141304224751809)) (node (node (lf 864779649745649808) (lf 16913358972) (lf 864779649745649808) (lf 864779649745649808)) (lf 69823350956079) (lf 13060772241828601151522) (lf 3359031))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 7315267629) (lf 127008023044231) (lf 62129856946225)) (node (node (lf 10134659219) (lf 1335363) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 132505178595473) (lf 16980599003)) (node (node (lf 981886983952621714) (lf 15772155968) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685107355) (lf 1810637) (lf 3416479)) (node (lf 11611218085) (lf 105015911309471) (lf 127008828350631) (lf 3227975))) (node (node (node (lf 4899020805) (lf 117657408552976) (lf 4899020805) (lf 4899020805)) (lf 7449485359) (lf 647235) (lf 1153054011597390000)) (node (node (lf 3556941829) (lf 16912769148) (lf 3556941829) (lf 3556941829)) (lf 11363716799950764785684) (lf 14698602707) (lf 1153060609606910140)) (node (node (lf 1302559) (lf 16643981379) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 69825364353055) (lf 3293467)) (node (lf 56628540137479) (lf 106115691421857) (lf 66527500509225) (lf 3227993)))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (lf 10920688686960707141640) (lf 1859779) (lf 132507057627309)) (node (node (lf 95118293082253) (lf 138548935098396) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 15906611405) (lf 137454121795762)) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (lf 101717107859607) (lf 999917328870719638) (lf 141304359002361)) (node (node (lf 2214830097) (lf 139652339056726) (lf 2214830097) (lf 2214830097)) (lf 7084401006900703232156) (lf 17248805085) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (lf 828759099802157192) (lf 56630687883271) (lf 132507192058031)) (node (node (lf 114908697059465) (lf 138549069316126) (lf 114908697059465) (lf 114908697059465)) (lf 132503030833321) (lf 16040714439) (lf 2097401)) (node (node (lf 1269787) (lf 12214689846) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 14698569883) (lf 141303956250817)) (node (node (lf 417827) (lf 138554572243056) (lf 417827) (lf 417827)) (lf 69823216672815) (lf 15839543460) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (lf 11879686309) (lf 8486466157489704943750) (lf 13577312605488242360368)) (node (node (lf 10403111059) (lf 14362001443) (lf 10403111059) (lf 10403111059)) (lf 3959873587) (lf 16174948557) (lf 16846119099)) (node (node (lf 85837127663781805736230924) (lf 139650862661696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12550824091) (lf 14832738461) (lf 3383707)) (node (lf 99517413499013) (lf 140200551833775) (lf 127008761233574) (lf 3539273))) (node (node (node (lf 4899282953) (lf 138548129792016) (lf 4899282953) (lf 4899282953)) (lf 4228243471) (lf 1679555) (lf 958515)) (node (node (lf 99516339626117) (lf 100066832859176) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447589) (lf 14832672917) (lf 2089087)) (node (node (lf 86440483642843358226989070) (lf 17046683715) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 68723570810909) (lf 14967070879) (lf 3359007)) (node (lf 100617059377319) (lf 106115557171361) (lf 876643) (lf 3244383))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 9445602264933595545760) (lf 2056427)) (node (node (lf 110512261111941) (lf 98966515908636) (lf 110512261111941) (lf 110512261111941)) (lf 11879702671) (lf 1053962173398220994) (lf 1007699)) (node (node (lf 1237015) (lf 117659019165736) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 14765555860) (lf 14093884496544365527102)) (node (node (lf 8191075032088930599054) (lf 15772221512) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 103916399665309) (lf 14966972575) (lf 3309861))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 101716168335525) (lf 1646789) (lf 1957999)) (node (node (lf 17043571204103) (lf 98966650126366) (lf 17043571204103) (lf 17043571204103)) (lf 62126769446953) (lf 6376005711) (lf 8121147495)) (node (node (lf 118209782145159) (lf 15772057652) (lf 118209782145159) (lf 118209782145159)) (lf 855785096552431766) (lf 189124053745736) (lf 17249067257)) (node (node (lf 106113677910173) (lf 138553901154406) (lf 106113677910173) (lf 106113677910173)) (lf 35738356244535) (lf 140752388325584) (lf 3178801))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 113812943986823) (lf 131407143362735)) (node (node (lf 7674638247921714299016) (lf 12080930868) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 1712209) (lf 2056315)) (node (node (lf 10404369013426501148690) (lf 139650191573046) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1116998273120764072) (lf 68725718491165) (lf 3187075)) (node (lf 1859747) (lf 106115691405495) (lf 61029942616103) (lf 3375425))) (node (node (node (lf 7305658333200028598407) (lf 92368640737296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 114912455614601) (lf 141303419347153)) (node (node (lf 7748434236364146507923) (lf 1335403) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 16174948497) (lf 14020088513050675216444)) (node (node (lf 103914654638229) (lf 15435874371) (lf 103914654638229) (lf 103914654638229)) (lf 68723839311931) (lf 139103053652125) (lf 3293463)) (node (lf 1368103) (lf 1581121) (lf 62129454243881) (lf 3293521)))) (node (node (node (node (lf 548883) (lf 3539303) (lf 548883) (lf 548883)) (lf 127005875298439) (lf 565315) (lf 13429734148749316948012)) (node (node (lf 900812294115631238) (lf 13087506460) (lf 900812294115631238) (lf 900812294115631238)) (lf 16040452263) (lf 7315496973) (lf 111830139851395718072385586)) (node (node (lf 3691241495) (lf 131952670539816) (lf 3691241495) (lf 3691241495)) (lf 11437512784544503578662) (lf 6376054807) (lf 141304358887647)) (node (node (lf 8191210140077751713934) (lf 139651399532616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557073053) (lf 140202699612319) (lf 3375401))) (node (node (node (lf 78582687194285503361908741) (lf 3506547) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 97318121808009) (lf 13758931077) (lf 69826572574799)) (node (node (lf 113809185431687) (lf 13087522846) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783081) (lf 7449862223) (lf 8523800663)) (node (node (lf 963870385950048390) (lf 139650057355316) (lf 963870385950048390) (lf 963870385950048390)) (lf 136901614297269) (lf 8255135771) (lf 17249067201)) (node (node (lf 10805813393) (lf 16643981419) (lf 10805813393) (lf 10805813393)) (lf 35738356211743) (lf 140752388227232) (lf 3473717))) (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 127008023109831) (lf 9372022478413690945710)) (node (node (lf 1543675923) (lf 12886237248) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 132505178595529) (lf 8523833435)) (node (node (lf 837756402579759250) (lf 117660629778496) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665754) (lf 14832853149) (lf 3318163)) (node (lf 10773096719422698307588) (lf 140200686117047) (lf 108203214755541699262988326) (lf 3522881))) (node (node (node (lf 4899020807) (lf 9664225296) (lf 4899020807) (lf 4899020807)) (lf 3288719399) (lf 110514207752328) (lf 1085498367919390896)) (node (node (lf 29139004465171) (lf 16643981347) (lf 29139004465171) (lf 29139004465171)) (lf 29140480991253) (lf 1761491) (lf 141304224768237)) (node (node (lf 8117414157133615939732) (lf 1597547) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977645) (lf 69825364418639) (lf 3490073)) (node (lf 56628540153895) (lf 1441187619047604256) (lf 66528037642313) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3178861) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 1614019) (lf 16175177901)) (node (node (lf 42333143965709) (lf 10469859356) (lf 42333143965709) (lf 42333143965709)) (lf 1450033) (lf 14832738501) (lf 1859795)) (node (node (lf 47832447049751) (lf 100067638165556) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957911) (lf 122060220809366) (lf 1153061709118423230)) (node (node (lf 35736342749213) (lf 131955757547606) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971885) (lf 140202699514015) (lf 3522857))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (lf 792726454291169416) (lf 56630687899719) (lf 110620845065368920025317422)) (node (node (lf 113811198828687) (lf 10604077086) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849681) (lf 16040730831) (lf 7986667575)) (node (node (lf 270357) (lf 109963377180726) (lf 270357) (lf 270357)) (lf 106115288703145) (lf 14967070931) (lf 17249050865)) (node (node (lf 1335331) (lf 17046683755) (lf 1335331) (lf 1335331)) (lf 69823350956063) (lf 1892579) (lf 3408183))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 7896134315035445444742) (lf 62129722695729)) (node (node (lf 10403094675) (lf 1597603) (lf 10403094675) (lf 10403094675)) (lf 3691421747) (lf 14027432137) (lf 16980598971)) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (lf 16845873339) (lf 2072797) (lf 3457285)) (node (lf 99517145063557) (lf 140200551866551) (lf 131407143297191) (lf 3293511))) (node (node (node (lf 2751602697) (lf 126453501706256) (lf 2751602697) (lf 2751602697)) (lf 4228243495) (lf 745539) (lf 974965)) (node (node (lf 99516339626131) (lf 17046683683) (lf 99516339626131) (lf 99516339626131)) (lf 11363716796102272647188) (lf 14430134419) (lf 1153060609606779068)) (node (node (lf 34636696870935) (lf 16644595832) (lf 34636696870935) (lf 34636696870935)) (lf 68723839311901) (lf 12913148743045081579550) (lf 3391773)) (node (lf 88858040197222780681601030) (lf 106115691389089) (lf 13282160193960348811304) (lf 3293529)))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 1597575) (lf 1597575)) (lf 10920940892388331929636) (lf 1613893) (lf 16980484301)) (node (node (lf 112710479126669) (lf 139648446742556) (lf 112710479126669) (lf 112710479126669)) (lf 26941055115281) (lf 14832738445) (lf 8389599349)) (node (node (lf 118209782145171) (lf 109963242962996) (lf 118209782145171) (lf 118209782145171)) (lf 105015642742935) (lf 8120885321) (lf 141304359002353)) (node (node (lf 4362346525) (lf 15435915366) (lf 4362346525) (lf 4362346525)) (lf 9298023808194401697964) (lf 17248805073) (lf 3260715))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 98530627489893313900199942) (lf 140203907735759)) (node (node (lf 114910844559501) (lf 139648580960286) (lf 114910844559501) (lf 114910844559501)) (lf 106114751766673) (lf 13893165199) (lf 17181909176)) (node (node (lf 17044376608787) (lf 15772074038) (lf 17044376608787) (lf 17044376608787)) (lf 864792845495992488) (lf 16846119067) (lf 17249018049)) (node (node (lf 811043) (lf 139654083887216) (lf 811043) (lf 811043)) (lf 69823216672799) (lf 15168209060) (lf 3522871))) (node (node (node (lf 13355835527) (lf 85771570872336) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 1646665) (lf 13577312604388730732592)) (node (node (lf 12013723795) (lf 14362632278) (lf 12013723795) (lf 12013723795)) (lf 3691405331) (lf 14027432081) (lf 9372081034554964132026)) (node (node (lf 88521223397525) (lf 13422362691) (lf 88521223397525) (lf 88521223397525)) (lf 16845856923) (lf 16980353181) (lf 3490055)) (node (lf 12148121765) (lf 140200551833759) (lf 130857387475110) (lf 3162443))) (node (node (node (lf 92918464454791) (lf 139647641436176) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 1794253) (lf 1007735)) (node (node (lf 10537312389) (lf 105564391079976) (lf 10537312389) (lf 10537312389)) (lf 101716973625493) (lf 14765670596) (lf 69826438225983)) (node (node (lf 86441664369572614550798358) (lf 17047249022) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570745373) (lf 14967038159) (lf 3490079)) (node (lf 96218610196615) (lf 106115557105825) (lf 1007723) (lf 3318163))))) (node (node (node (node (node (lf 548869) (lf 3408231) (lf 548869) (lf 548869)) (lf 100617059360903) (lf 9445602264933327044768) (lf 1941613)) (node (node (lf 110512261177481) (lf 100066027552796) (lf 110512261177481) (lf 110512261177481)) (lf 16040468655) (lf 6241787981) (lf 1007667)) (node (node (lf 2080563219) (lf 126455112319016) (lf 2080563219) (lf 2080563219)) (lf 846777897163456660) (lf 1761367) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104918) (lf 131954818023496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 17114587295) (lf 3162407))) (node (node (node (lf 2483101701) (lf 3539313) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 13490495621) (lf 69826572574823)) (node (node (lf 25840603766799) (lf 100066161770526) (lf 25840603766799) (lf 25840603766799)) (lf 62125695639569) (lf 7449747535) (lf 8121147479)) (node (node (lf 819742003734659206) (lf 131953475846196) (lf 819742003734659206) (lf 819742003734659206)) (lf 855784546461073558) (lf 1794139) (lf 141304358969537)) (node (node (lf 10805829789) (lf 139653412798566) (lf 10805829789) (lf 10805829789)) (lf 35738356244511) (lf 122060556337312) (lf 3375413))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1006706695) (lf 1006706695)) (lf 1925293) (lf 127008023060679) (lf 140203773255855)) (node (node (lf 7674638256168252850316) (lf 12214255651) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 62127843385361) (lf 8523849851)) (node (node (lf 87421711769747) (lf 12885450816) (lf 87421711769747) (lf 87421711769747)) (lf 4228358203) (lf 1567303803656044572) (lf 3227907)) (node (lf 1351717) (lf 140200686117051) (lf 61029808136231) (lf 3408193))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 114362699792580) (lf 141303419347121)) (node (node (lf 1220629) (lf 1925283) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 8855378520966094717072) (lf 14020088513050138345532)) (node (node (lf 121506572181645) (lf 15436636262) (lf 121506572181645) (lf 121506572181645)) (lf 33539064504349) (lf 1826911) (lf 3375385)) (node (lf 30239724216359) (lf 35738356260897) (lf 66527500755017) (lf 3227987)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178857) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 581699) (lf 13429788191944845393964)) (node (node (lf 900812294115631236) (lf 109961632350236) (lf 900812294115631236) (lf 900812294115631236)) (lf 16040583343) (lf 14027432133) (lf 2056419)) (node (node (lf 5838725143) (lf 136350717116456) (lf 5838725143) (lf 5838725143)) (lf 11437512784544503578646) (lf 103367511432038389123694614) (lf 140204578824383)) (node (node (lf 1318945) (lf 126458199326806) (lf 1318945) (lf 1318945)) (lf 139101174472877) (lf 140202699579599) (lf 3408169))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (lf 101716168319113) (lf 1613957) (lf 69826572574767)) (node (node (lf 96217938927759) (lf 109961766567966) (lf 96217938927759) (lf 96217938927759)) (lf 132503030849705) (lf 7449731087) (lf 8523800631)) (node (node (lf 963870386419851398) (lf 105565330604086) (lf 963870386419851398) (lf 963870386419851398)) (lf 106115288719529) (lf 14967087323) (lf 141304224751857)) (node (node (lf 12953329821) (lf 16644923512) (lf 12953329821) (lf 12953329821)) (lf 69823350956087) (lf 140752254009504) (lf 3506485))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 118211393151111) (lf 1974385)) (node (node (lf 3422773267) (lf 548899) (lf 3422773267) (lf 3422773267)) (lf 8855301943827497287824) (lf 16174948559) (lf 8523833403)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819341499) (lf 16980353243) (lf 3326211)) (node (lf 10773132750418740527108) (lf 140200686117039) (lf 108203214782563847118569510) (lf 3547567))) (node (node (node (lf 1140924421) (lf 13087408144) (lf 1140924421) (lf 1140924421)) (lf 4228259887) (lf 114362699792520) (lf 9445818464107209818288)) (node (node (lf 1946329093) (lf 16644333688) (lf 1946329093) (lf 1946329093)) (lf 11363464594523139899412) (lf 1794259) (lf 141304224653533)) (node (node (lf 8117414157133615939724) (lf 16107044931) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221977629) (lf 52232641437727) (lf 3522841)) (node (lf 56627600613383) (lf 1441187618913386528) (lf 66528037642281) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 1630403) (lf 139104396091597)) (node (node (lf 9887797121270329483268) (lf 131951865233436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622121) (lf 15906480325) (lf 1859763)) (node (node (lf 84023517546408279781031942) (lf 105565196386356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015777091751) (lf 118211594469526) (lf 1153061708313116862)) (node (node (lf 2214846481) (lf 136353804124246) (lf 2214846481) (lf 2214846481)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3162411))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (lf 828755251310133384) (lf 56629748359175) (lf 140203907735783)) (node (node (lf 927837190414786694) (lf 131951999451166) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751766697) (lf 14027448463) (lf 2039929)) (node (node (lf 270345) (lf 117659958689846) (lf 270345) (lf 270345)) (lf 136902151184565) (lf 16846151899) (lf 17249050817)) (node (node (lf 303139) (lf 17047576702) (lf 303139) (lf 303139)) (lf 69823216705591) (lf 15906414757) (lf 3424567))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 8486430125394151096454) (lf 13577312605488510992464)) (node (node (lf 12013707411) (lf 13422362659) (lf 12013707411) (lf 12013707411)) (lf 3959857203) (lf 132505178579145) (lf 17114816731)) (node (node (lf 51129237069845) (lf 136352327729216) (lf 51129237069845) (lf 51129237069845)) (lf 12819325083) (lf 1810589) (lf 3514795)) (node (lf 12148088997) (lf 140200551866527) (lf 130857387704518) (lf 3375433))) (node (node (node (lf 4899086345) (lf 131951059927056) (lf 4899086345) (lf 4899086345)) (lf 3154436111) (lf 12175328519692063703106) (lf 1007733)) (node (node (lf 10537312403) (lf 17046986878) (lf 10537312403) (lf 10537312403)) (lf 11363716799950764670996) (lf 14832787653) (lf 1139548160517701820)) (node (node (lf 52228882915351) (lf 16912449603) (lf 52228882915351) (lf 52228882915351)) (lf 33538661785629) (lf 14967070935) (lf 3490077)) (node (lf 88859811084653856798556166) (lf 106115691323553) (lf 893035) (lf 3178845)))) (node (node (node (node (lf 1335443) (lf 3408241) (lf 1335443) (lf 1335443)) (lf 10920940888539839889416) (lf 13758963909) (lf 16980484269)) (node (node (lf 112710479093893) (lf 10603487262) (lf 112710479093893) (lf 112710479093893)) (lf 62125695672361) (lf 15906480269) (lf 8121131061)) (node (node (lf 100615985488007) (lf 117659824472116) (lf 100615985488007) (lf 100615985488007)) (lf 855785096552530086) (lf 712777) (lf 17249067261)) (node (node (lf 35736342732817) (lf 15772467302) (lf 35736342732817) (lf 35736342732817)) (lf 9298023808194401632412) (lf 14966988961) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 98531217785703672605851654) (lf 140203907735727)) (node (node (lf 97317584773257) (lf 11274616867) (lf 97317584773257) (lf 97317584773257)) (lf 132504104607917) (lf 16040845519) (lf 17181909176)) (node (node (lf 32437673631771) (lf 131953610063926) (lf 32437673631771) (lf 32437673631771)) (lf 1116998273120780468) (lf 9224371956933029675162) (lf 17248952513)) (node (node (lf 1351843) (lf 138555109113976) (lf 1351843) (lf 1351843)) (lf 69823216607263) (lf 129757540286628) (lf 3391803))) (node (node (node (lf 11208417415) (lf 86871082516496) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 99135754491495030974873608) (lf 141303419363565)) (node (node (lf 14161207443) (lf 15435874339) (lf 14161207443) (lf 14161207443)) (lf 12282405043) (lf 16174948553) (lf 2072701)) (node (node (lf 103914386186381) (lf 13423370312) (lf 103914386186381) (lf 103914386186381)) (lf 9224227824150620029082) (lf 16980353229) (lf 3293453)) (node (lf 11611185285) (lf 140200551768223) (lf 1071983720075411622) (lf 3195211))) (node (node (node (lf 110510650499207) (lf 86871887822876) (lf 110510650499207) (lf 110510650499207)) (lf 91277957943850287122137102) (lf 1925325) (lf 974931)) (node (node (lf 12147990677) (lf 11274838056) (lf 12147990677) (lf 12147990677)) (lf 846777897163571364) (lf 14765670548) (lf 14093884496544902529118)) (node (node (lf 86441664369572614550765582) (lf 117661166649416) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557187765) (lf 17114587351) (lf 3522847)) (node (lf 127005338443943) (lf 106115288670369) (lf 1941739) (lf 3514795))))) (node (node (node (node (node (lf 155655) (lf 3424615) (lf 155655) (lf 155655)) (lf 127005875364007) (lf 9445602263833815416992) (lf 68727060930637)) (node (node (lf 756683911430455428) (lf 105563585773596) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819226791) (lf 7315529805) (lf 811059)) (node (node (lf 3691175955) (lf 11275165736) (lf 3691175955) (lf 3691175955)) (lf 1499191) (lf 6376054867) (lf 141304358985967)) (node (node (lf 8191210140627843104910) (lf 136352864600136) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557138605) (lf 140202699612375) (lf 3211559))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (lf 101716168335497) (lf 13490495621) (lf 62129856897103)) (node (node (lf 9961593105863934074886) (lf 105563719991326) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 62126769446929) (lf 6375989319) (lf 8121147447)) (node (node (lf 963857191810515078) (lf 136351522422836) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115288719541) (lf 6376104027) (lf 17249067249)) (node (node (lf 10805829777) (lf 16107044971) (lf 10805829777) (lf 10805829777)) (lf 69823350956091) (lf 140752388325536) (lf 3391797))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 118210990497927) (lf 8855513644349823500462)) (node (node (lf 7674638256168252850312) (lf 12215148598) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 12396576851988690042896) (lf 8389615707)) (node (node (lf 102815008792731) (lf 13087801408) (lf 102815008792731) (lf 102815008792731)) (lf 4228341787) (lf 1810651) (lf 3252619)) (node (lf 29140078370853) (lf 106115691372719) (lf 108203214782563847118798918) (lf 3440961))) (node (node (node (lf 1140924423) (lf 100065222246416) (lf 1140924423) (lf 1140924423)) (lf 15906349229) (lf 936859236700815496) (lf 1153054011731837136)) (node (node (lf 1946329107) (lf 16107044899) (lf 1946329107) (lf 1946329107)) (lf 6863008549520194945170) (lf 1728595) (lf 114852565098911132447113276)) (node (node (lf 6936696433977169445004) (lf 876611) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860085) (lf 69825364451415) (lf 3408153)) (node (lf 56628003282983) (lf 1441187619047702576) (lf 66527500754985) (lf 3277139)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (lf 8486285992611741450374) (lf 680003) (lf 16980517101)) (node (node (lf 15944059559941) (lf 117658213859356) (lf 15944059559941) (lf 15944059559941)) (lf 16040452239) (lf 14832771277) (lf 2056403)) (node (node (lf 3691175943) (lf 138549740404776) (lf 3691175943) (lf 3691175943)) (lf 11437512780695877238806) (lf 118211661586583) (lf 1153061709118554334)) (node (node (lf 2214846493) (lf 14362173526) (lf 2214846493) (lf 2214846493)) (lf 139101174472861) (lf 122609976598687) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 1630279) (lf 69826438291535)) (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 106114751783057) (lf 14027448519) (lf 7986798679)) (node (node (lf 2214780949) (lf 12214362166) (lf 2214780949) (lf 2214780949)) (lf 136902151184567) (lf 16846135515) (lf 17249050873)) (node (node (lf 12953329809) (lf 16912449643) (lf 12953329809) (lf 12953329809)) (lf 35738356146207) (lf 1859683) (lf 3522869))) (node (node (node (lf 79187223900077411688054791) (lf 3383707) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094042157) (lf 127007486173319) (lf 62129856946281)) (node (node (lf 82814444134824463330082835) (lf 1597475) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855301943827363070096) (lf 14027448465) (lf 17114833147)) (node (node (lf 981886983818403986) (lf 12885778496) (lf 981886983818403986) (lf 981886983818403986)) (lf 12685107379) (lf 14832853149) (lf 3350935)) (node (lf 99517413531813) (lf 140200686117023) (lf 108203214782563297027211302) (lf 3211591))) (node (node (node (lf 2751537157) (lf 109960827043856) (lf 2751537157) (lf 2751537157)) (lf 3288719375) (lf 114362699776136) (lf 1153054011731607728)) (node (node (lf 3557007381) (lf 16912449571) (lf 3557007381) (lf 3557007381)) (lf 11363716799950764785700) (lf 1728659) (lf 1153060609606910172)) (node (node (lf 8117414157133615890572) (lf 16107724912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311925) (lf 69825364418591) (lf 3277083)) (node (lf 56628540203047) (lf 106115691421873) (lf 62129453998121) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 57727649128485) (lf 1728707) (lf 139104396091565)) (node (node (lf 86321394720901) (lf 136349911810076) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 13758931085) (lf 1728691)) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (lf 105015777091735) (lf 122060220711062) (lf 1148555359906676926)) (node (node (lf 4362346527) (lf 138552827412566) (lf 4362346527) (lf 4362346527)) (lf 139100905906333) (lf 14967087313) (lf 3195179))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (lf 828759099802173576) (lf 56630687948871) (lf 132507192058063)) (node (node (lf 927837191354310790) (lf 136350046027806) (lf 927837191354310790) (lf 927837191354310790)) (lf 97318390276241) (lf 14966972615) (lf 1693419988264583272)) (node (node (lf 1261025489326342152) (lf 126456051843126) (lf 1261025489326342152) (lf 1261025489326342152)) (lf 136901614280873) (lf 14967070875) (lf 17249018097)) (node (node (lf 319523) (lf 136355548954736) (lf 319523) (lf 319523)) (lf 69823216705567) (lf 15839543492) (lf 3473719))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (lf 7315234829) (lf 8486466154191170060422) (lf 13577312605488510992432)) (node (node (lf 14161191059) (lf 13423108168) (lf 14161191059) (lf 14161191059)) (lf 3557187603) (lf 114912724066449) (lf 17114816699)) (node (node (lf 85837127663781805736280084) (lf 138551351017536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16845889723) (lf 16980353229) (lf 3547567)) (node (lf 11342749829) (lf 105015642808479) (lf 130857387704486) (lf 3424585))) (node (node (node (lf 40134926016521) (lf 136349106503696) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 1695949) (lf 958563)) (node (node (lf 12147925139) (lf 98967321215016) (lf 12147925139) (lf 12147925139)) (lf 101716973740181) (lf 14161584277) (lf 1153060608667254972)) (node (node (lf 52231030431771) (lf 16913031292) (lf 52231030431771) (lf 52231030431771)) (lf 68723570810925) (lf 17114587355) (lf 3522845)) (node (lf 88859811120685952352403462) (lf 141300197744801) (lf 909419) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 10920940892388331929608) (lf 13758963909) (lf 15906480301)) (node (node (lf 918828891648401540) (lf 10940039198) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446957) (lf 8707854109071898083468) (lf 8389566517)) (node (node (lf 118208171532423) (lf 126455917625396) (lf 118208171532423) (lf 118208171532423)) (lf 855785096552530070) (lf 991319) (lf 141304359002305)) (node (node (lf 4362346513) (lf 131956831289446) (lf 4362346513) (lf 4362346513)) (lf 9298010295745849426076) (lf 17248788689) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 118211393167559) (lf 140203773452495)) (node (node (lf 6493974569610265067656) (lf 11275624488) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 16040714383) (lf 2039992)) (node (node (lf 50029859676187) (lf 136351656640566) (lf 50029859676187) (lf 50029859676187)) (lf 1116994424628740264) (lf 1810525) (lf 9482770506747171700928)) (node (node (lf 1368227) (lf 139654620758136) (lf 1368227) (lf 1368227)) (lf 96111964126363120197550110) (lf 15839297700) (lf 3211583))) (node (node (node (lf 13355901063) (lf 9663963152) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 114912455614661) (lf 132507192107217)) (node (node (lf 12013756563) (lf 15436374118) (lf 12013756563) (lf 12013756563)) (lf 12550840499) (lf 14027399313) (lf 14020088513050675347548)) (node (node (lf 121508719730843) (lf 14362001475) (lf 121508719730843) (lf 121508719730843)) (lf 1548349) (lf 14832738461) (lf 3211535)) (node (lf 12148056197) (lf 9371810785588751548590) (lf 66528037642343) (lf 3293515))) (node (node (node (lf 110512261111943) (lf 10940022812) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 1794255) (lf 974899)) (node (node (lf 12147925125) (lf 13087604776) (lf 12147925125) (lf 12147925125)) (lf 846777897163571348) (lf 14094467220) (lf 14093884496544902529086)) (node (node (lf 122606218076311) (lf 126457259802696) (lf 122606218076311) (lf 122606218076311)) (lf 106115557187741) (lf 14967038111) (lf 3178789)) (node (lf 100616656707719) (lf 7121298999747529801888) (lf 1958123) (lf 3195235))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x270e0c983ab07d1 0x3e40ec83910609 0x271e16e831e938b 0x272607c81d30609) (w 0xeec4e5c6c50e01 0x98c0b349cd8d5a 0xf3412549cf84c2 0x1a0c38043c5878a)) (q (w 0x1cac2d6467d8cfa 0x27e24b809e93a3 0xc3a4e9c58d0a21 0x1ec24eac5cb0d0e) (w 0x27663b289d7909e 0x175a4edc8451085 0x189437f49dd8d2a 0x28405580c293bf))) (q (q (w 0x1a3c38740ab8906 0x1b4430786ee93c3 0x56c069814a93c7 0x5bc1a8815082b7) (w 0x1a1418649e582d2 0x160c2bc848293cf 0xf407a802093d3 0x13f24f5c4fb09fa)) (q (w 0xb4c18649ed8d1e 0x1bba4f8c11313df 0x213c42649f38d9e 0x15ec21f851693eb) (w 0x27e621284fe93ef 0x3bc17849fb81fe 0x27fe19b86be93fb 0x2806397873b12ad)))) (q (q (q (w 0x20c23b9c8450ee5 0x1bca501c84d109e 0x2552502c6cf0e3e 0x1f12503c8b70352) (w 0x20fc3ee4a09908a 0x282e36786f28fbb 0x209e3ac88270d15 0x1ea2506c7190d71)) (q (w 0x177c32c4a0f906e 0x284e4eb87a49423 0xc7a50ac6350e21 0x11142ec4a1787b6) (w 0x286e50487a69433 0xd2629583490285 0x144a295c4450a29 0x107427d4a1d8afe))) (q (q (w 0x28862238516943f 0x2882511c3ad0e01 0x213c3e14a258afa 0x282e38e8a0a944f) (w 0xc2c514c9d70f85 0xad41254a2b87d6 0x9e413a830a945b 0x28be20e850284f3)) (q (w 0xbca518c4dd0b59 0x19e41764a3385a6 0x213c40d42ed85ea 0x28d630786f685eb) (w 0x1dd23a5c74b0ec5 0x1fec3ef47558eaa 0x1d8e11e84750f3a 0x1dd607b82e105fd))))) (q (q (q (q (w 0xc1251bc0f70041 0xe243794a39839e 0x8f43a7879e9477 0x1e9c42288328f3f) (w 0x28fe27584fc947b 0x13f2520c6ab137d 0x157c2414a438ac2 0x12342364a458a9e)) (q (w 0x21143d34a4788d6 0x23b44b980209493 0x292e223851492e7 0x92a526c1f90645) (w 0x289c42643d387a6 0xfb2527c3eb144f 0x1a5c28a4a519436 0x6f40df823494a7))) (q (q (w 0x1f1c41b883494ab 0xfac52cc6b714af 0x29762ba8a2094b7 0x14f252fc84f1005) (w 0x155c2d14a618da2 0x1e763ce823c94c7 0x2132532c5531415 0x80c11b42f585ea)) (q (w 0x299e0a48182909b 0x19ba534c4b90c95 0x289c4ef4a6b8e7a 0x22ac0104a6d8d52) (w 0xc8446348ab913e 0xfa2537c1bf0382 0x283c4234a719452 0x27ae52289ea941f)))) (q (q (q (w 0x1b8a522c837108d 0x29d61768a73941e 0xc0a51bc0ff146d 0x123c1ce846f0062) (w 0x8420e85030aba 0x1a5c27684ef0906 0xb842978698873b 0x109420e80210906)) (q (w 0x28dc1ce84ff09fa 0x107407d8502873b 0x13bc24180210abe 0x28ba53bc9eb09da) (w 0x29e627684830abe 0x266253dc42309fd 0xa8c1d689930e42 0x16e253ec3ed07d2))) (q (q (w 0x14fc51f4a7f8c0a 0x2a0e21684fe9503 0x91c29a87090db5 0x275c42047098492) (w 0xeb435686e30616 0x12442db4a858d8a 0x13ea544c48d150f 0xeb41854a8b8852)) (q (w 0x2a3e3e183e8951b 0x1ab41d68a710615 0x282650488429523 0x21143c64a9387d2) (w 0x20dc3e34a958f4e 0x1d5c3f74a978f1e 0x16ea54cc7bb0a1a 0x1b6434c4a9b8846)))))) (q (q (q (q (q (w 0x2a7e3ab884a953b 0x3f453c4aa18dc6 0x8fc123839d13d6 0xcd419b832b041a) (w 0x821cec6bf037e 0x13f4289803d01a2 0x13ac297853509f6 0x114c27589ea94f3)) (q (w 0x27ae03081bf082a 0xfaa3f5c8370fd5 0x20dc3eb4aa38766 0x1eec54f86e08faf) (w 0x2a96367870e953f 0x1ed642988370f69 0x343cc882f0e89 0x16ec1328620954f))) (q (q (w 0x20dc3c74aa98b6e 0x2ab629f85009557 0x1d663ac87b1061d 0xbba557c42d1551) (w 0x210c3704ab185a6 0x2ad616e83009567 0x28ae35683ad1455 0x16da546c6ad1519)) (q (w 0xb4c1854ab78c36 0x2aee04d80c09573 0x92a55ec6ad1571 0xf7a1c2c385072e) (w 0xd560c4818306aa 0x38a1cbc74f0e99 0x98412543df85c2 0x271c18082ff07a2)))) (q (q (q (w 0x1ff43f6474d85ba 0x1fb6171824a8e9f 0x2af255fc6c50dbd 0x1b4434c4abd875a) (w 0x2b0e36286e29583 0x1b8a562c3c30805 0x2a4c3714ac79082 0x2b2e50d83e89593)) (q (w 0x18642414acd85e2 0x10543378669095e 0x19bc12f8666959f 0x27c635989f08ccf) (w 0x89613f82250419 0x1b82568c6d70495 0x1a7c1f68ad39412 0x18243704ad586de))) (q (q (w 0x2ace3a88ab295af 0x1db256cc6510dc1 0x1d14006476d8eae 0x9fc20047458e8e) (w 0x51c0c24747850e 0x2a762788a9c95b7 0x1f6c3a188130c15 0x1fb418f4add88ea)) (q (w 0xbf256fc1bf040e 0x1d5c3c94ae185ba 0x1eee3ab87ba8f27 0x1d5c3d74ae38616) (w 0x1ebe553823c8eaf 0x8f2553c1db15c1 0x1a1c18547998f32 0x2404100893295cb))))) (q (q (q (q (w 0x2ba61be824a95cf 0x2bae1c883830495 0x2082576ca090dd1 0x52429e48219046) (w 0xbfa577c6d50b16 0x98417f4af18076 0x37e06f82e695e7 0x271a57ac32b15c1)) (q (w 0x18742dc4af78656 0x1ab4085831095f3 0x2bf6342870095f7 0x1d063a187410019) (w 0x1e423a1c3bb15f5 0x180c56847919046 0x2bee039887095a3 0x1da257fc1490905))) (q (q (w 0x1b3c3884769906e 0x8960df82249603 0xc26188867f0611 0x13f2188c2d3061d) (w 0xe72581c0e50a7e 0x174403084150882 0x2c1621685ba873b 0x13bc181803f0041)) (q (w 0x28dc27e85030d2e 0x2a8655087ca946f 0x2a441d686791591 0x5140b54ac98d8a) (w 0x105453b8452960f 0x1b8a584c061037e 0x210c585c2f10d0a 0x27aa3a8c7510f4e)))) (q (q (q (w 0x22b2421cb09088a 0xafc06249eb821a 0x2c3621685029613 0x13ea587c42308dd) (w 0x3942804b118846 0xb9434c4b1385e2 0x5140714b1589de 0x1eb458540e381ea)) (q (w 0x120a424c69f1092 0x213c3c54b0b89e2 0x5240b54b178f62 0x2c6e06981829633) (w 0xbba58ec3ab1571 0x13ac2894acb9596 0xd6c1ac8698963f 0x18241bb86e086b7))) (q (q (w 0x11d43ee87f69643 0xe6e1a8839a8fbb 0xfb205ac2890169 0xde44434b238542) (w 0xe1e1c38ae8964b 0x195a574c1df0601 0xbc2593c6fd05ea 0x28a41844b299426)) (q (w 0xcac35d4b2b87d6 0x61425d8afe965b 0x2bfe20a89e90312 0x114c597c57f0b49) (w 0x2bfc23b855909b6 0x21ec35f833b0632 0x66c0cf88bb1136 0xfb41d0818d032e))))))) (q (q (q (q (q (q (w 0x1e3c41b87c707ce 0x262c03c85ef043e 0xba44da8061082a 0x270448882a306de) (w 0x2cc60f189bb12b2 0x16ec018861f03c1 0x134c20f846f0b6e 0x2ccc2118aa89667)) (q (w 0x26d42e881bf1662 0x1cbc39d82e90e6e 0x29dc44d4b318d72 0x213c3d282f101de) (w 0x1acc088830f0f62 0x78c22284411332 0x26d40308415037e 0x1cec4ac836f0d3e))) (q (q (w 0xb4c35c872f1382 0x1ec659882011286 0x112c53bc51d1331 0xbc4077889b1086) (w 0x25641b7869f136a 0x1ae439789c10e76 0x2cc4100894305a6 0x144a599c7b11316)) (q (w 0x26644f4844b1616 0x2c7408181111176 0x211c370867b061e 0x1ea442288370f66) (w 0x88c53f8b330f4e 0x174420a81e30d7e 0x25641b7869f136a 0x1ae439789c10e76)))) (q (q (q (w 0x2cc4100894305a6 0x2cd62bf8b1e9617 0xc3c58e81031176 0x1ecc42386e10cf6) (w 0x114c53f8845106e 0x11dc11187a70f52 0x1ec458586bf1666 0x2cc4100894305a6)) (q (w 0x1744030841503c6 0x1cec4ac836f0d3e 0x174635c872f1382 0x1e9e2dd84950b71) (w 0x28dc3d4c5551135 0x16923d8c35f06e6 0x210c2aa84b7095e 0xfb40c6819b1136))) (q (q (w 0x1e3c41b87c70f62 0x262c03c85ef043e 0x10540df81e3073a 0x1cbc4e089b500c2) (w 0x1afc19b89110546 0x1cdc4dd85d11256 0xe7635c873b12b2 0x13fa2e8c33b0d7d)) (q (w 0x66c1f6478f89d6 0x1c8c1ce47b186e6 0xecc380439d8d72 0x124433448438ade) (w 0x1e410f46698cde 0x1cec36048478bde 0x29fe0598186946f 0x1962585c6250df9))))) (q (q (q (q (w 0x214a17ac6fd05ea 0x1cdc35d4b1d906e 0xf8412182c89663 0x16cc2ec4b338502) (w 0x440078126966f 0x2cee04c816e9673 0xb2a59ec6410495 0x1014201828504b6)) (q (w 0x2d062bd8510967f 0x2bc616e8af115e9 0x2d0e27885750a21 0x2d1608d84f30a29) (w 0x1c4a5a3c11b12e5 0x26fa5a4c3cb0afa 0x1cc4374b4b8d8a 0xe2c1254b4d80f2))) (q (q (w 0x16143894b4f86fe 0x17c030832096a3 0x2d5625c864896a7 0x207a5abc5b30bad) (w 0x207e4038657106e 0xed41dc85670ec5 0x1bf425184870c12 0x214c32c86570dfe)) (q (w 0x201c42788371036 0x1b140f585cd1006 0x1722401c6250d52 0x15bc4e6481f903e) (w 0x101c1e38b4e96b3 0x2d3c5624b5b880a 0x2d6c15e82b10496 0x2d7634085c6958b)))) (q (q (q (w 0x155c5afc4d30b59 0x2c7658e880696c3 0x228a17ac6c505e9 0x27a648c892313d2) (w 0x55a404c8231011 0x13342d5417782ee 0x2d962bf85aa96c7 0x2d9e266857b0b55)) (q (w 0x4ec05180a50f5d 0x6440bd817d027a 0x4f613f8404814b 0x20d20c8c2070639) (w 0x29163718835948a 0x92a5b4c4dd0cdd 0x51c1ae4b6b8786 0x2db61e5831c86bb))) (q (q (w 0x5aa5a4c72b1691 0x179c4bf4b6f828e 0x18142de4b718be2 0x2dd630786f096e7) (w 0xc025bbc0550bb1 0xe5c0064b798d2a 0x2dee2be8516872f 0x4f61e3813d0639)) (q (w 0x6225bec4df018d 0x1aac4214b7f815a 0xf861a683e09703 0xc721e9c3d907a5) (w 0xa1c1904b838516 0xf845c2c2dd138e 0x184433643e1938e 0x2bce5798300970f)))))) (q (q (q (q (q (w 0x14325c4c57d0a25 0xc8a5c5c8570e9e 0x195a5c6c1e30742 0xa8443a4b8f8c4a) (w 0x1f343e54b918546 0x2e4e1e989c68f97 0xf825cac2590591 0xb7417f8b850e9a)) (q (w 0x2e5e1e589c687c3 0x261a5cccad10e21 0xa944374b9b8a3a 0x5c0944b9d930a) (w 0x20dc4034129825a 0x201e2a984fc825b 0x20de308841f0b6d 0x92a5cfc28515a1))) (q (q (w 0xe7a5d0c38d0702 0x17525d1c23f048e 0xa944a94ba58b66 0x1f343be4ba790d2) (w 0x2ea636286fe8efb 0x210a520c6a51481 0xdcc44248438d8a 0x18f45684bab9282)) (q (w 0x22425d6c7150e26 0x22325d7c9a306e6 0x293a5d8c98906e6 0x2aa25d9c8430766) (w 0x26125dac5030aa2 0x16f25dbc5f10bda 0xe404f4bb98d1a 0x2d602c80b4813f)))) (q (q (q (w 0x1b6a173c1c105cd 0x17fc32546038c06 0x116620a84588c97 0x1152323c5ff0c8d) (w 0x10542294455882a 0x8360df820c88a7 0x83a108c1bf0421 0x105422b420f837e)) (q (w 0x19262ff864888af 0x782310c5fd0c41 0x17fc53441e1837a 0x37e1ac80de8db7) (w 0x2d521acc327172d 0x17d43064a698bfe 0x182e2fa860a8c1b 0x7da0f9c1b703e5))) (q (q (w 0x6dc0fa41f7836e 0x13a620784e883eb 0x10f221dc40d0875 0x17dc319443d881a) (w 0x16c62fc85b08c67 0x7320e5c1b50395 0x1a7451941cd836a 0x213603f884c8bf3)) (q (w 0x277a519c32b15e1 0x1a843804af18d52 0x288e3568a2296ab 0x210a5cbc3310d7d) (w 0x91456748438d56 0x2bfe0d28afe959f 0x2eca240c48114f1 0x2e143a64a798d56))))) (q (q (q (q (w 0x2ae00d80aa8e9b 0x32401c5e31005 0x1d4c015400d8e92 0x13e3ad804e8057) (w 0x8f2067c761019d 0x1e5c11e47498f2a 0x8f63cd823c8ea7 0xd2a13ec7a104f9)) (q (w 0x1f6c23a434b8f7a 0x1d863ef84748eb7 0x13a223ac7e108e9 0x1f9c27447958fca) (w 0x1e5e40085b089d3 0x1a2a2d8c7ff0b61 0x20b4345479b9052 0x1a2e415868a8f43))) (q (q (w 0x33a3bcc84f0ef1 0x21141a540cf909e 0x1e6e422879a8697 0x9f2015c8230055) (w 0x1ff43b5427d9046 0x1dee3fe877a8ed7 0x1dda027c7fd009d 0x20f43c247778f9a)) (q (w 0x1d2641e87488f0b 0x1d4a3adc83d0eb5 0x20fc2d84753907e 0x1e0641787808b63) (w 0x1f423c4c82f0f11 0x20bc3f847bd905e 0x1e5641787948f9b 0x8f23e8c8171021)))) (q (q (q (w 0x1fec3ae423d902e 0x1dc63fd87708ebb 0x1f8a3e9c7fb0fa5 0x1fec3f947db8ff6) (w 0x363fd800c8fbf 0x823b0c7fb0ec1 0x104c0104417882e 0x1f8646780208827)) (q (w 0x823f1c96b0041 0x105401044098812 0x106620c8020882b 0x8223cc4790041) (w 0x257401047e591fe 0x1fc64a380208fcf 0x823f9c9770041 0x25bc01047fb92f6))) (q (q (w 0x1ffe4b080208ffb 0x82400c9310041 0x2464010481192ca 0x208e4368020902f) (w 0x120a010c88b0041 0x234c241401f803e 0x5600a84829053 0x20a200dc01b0905)) (q (w 0x70406f448391ca 0x6ce0d987e081bf 0x10223f0c8e30fc5 0x70c20c440991a2) (w 0x1e5e0dd87968833 0x1f922d8c1bb0b61 0x235c3f347e3917e 0x1f9e46587f08fcb)))))))) (q (q (q (q (q (q (q (w 0x1fea3f8c8f10fe5 0x23a43fe47f391ea 0x1ff646d87fe8ff7 0x20423ffc8c71001) (w 0x230c40b480191be 0x205e43088229023 0xc8a010c87f0041 0x3c055482395be)) (q (w 0x1a4c5b986e88157 0x20a628184ff0a7e 0x296a415ca5907d9 0xdbc44c482d8766) (w 0xb543d7482f86da 0xbc40e4883d85ae 0x1374587483f85da 0x6c00f8972908b))) (q (q (w 0x11ba427c9ad002a 0x1762430c4dd084e 0x160400d486d8402 0x99c379487f8aee) (w 0x1adc51e82f09117 0x295c1f448cb85a6 0x234e1b6882a919f 0xecc467c8cf0d6d)) (q (w 0x2494312891e91bf 0xecc1d5894291cb 0x24660e9830091ff 0x24c61b783731105) (w 0x16044a3c4cd0b45 0x22b41d5893292bb 0xb5c09d80ce92c3 0x1c5412d8b9e819f)))) (q (q (q (w 0xf3c20284030e26 0x2944177413b8b22 0xabc15d8b6a92cb 0x101215dc4070806) (w 0x2e84157896b878e 0x7b43d7496f8576 0x1b3c38947af83ce 0x25ee083874492ef)) (q (w 0xd7251ec68f0a29 0xa8c1f6435d85be 0x6dc0da821a94a3 0x41c16d830c94af) (w 0x29661938ae085b7 0x296e0e280650441 0x28256fc0a90825 0x7ac2e54497892e))) (q (q (w 0x3dc07f840896d7 0x2e7e07e84fc96e7 0x287a5d9c43f13a5 0x6c3f94bbb8aba) (w 0x171a5dec9b5002a 0x26405f4bbf8c4a 0xc9c18f4bc18152 0x25ee087897a9787)) (q (w 0xc32556c0e51559 0x47c5104bc58216 0x2f1e08f8a4a9443 0xda45e4c6c90dc5) (w 0x46408f897286d3 0x2d1e0918b469797 0x2f3613682710dfd 0x2f3e13682710e09))))) (q (q (q (q (w 0xc1418182dd0681 0x2f4e226801a97a3 0x172a5eac4450a21 0x19ba025c0490096) (w 0x1e410e4bd78c6a 0xc9c1c48ae097b3 0xc0c34886f297b7 0x9b4137817c97bb)) (q (w 0x2f7e22285d484df 0xfa25f0c4eb0a01 0x13ac5cf4be3874e 0x2f0e16e8bc297cb) (w 0xfa25f3c03f0825 0x14aa5f4c363074a 0x6f45f3452b89d6 0x1b3636686fe97cf))) (q (q (w 0x134605784d10189 0x18ca5f5c01f0829 0xd8c5f146339032 0x18e410385d69033) (w 0x5400d87fc97c7 0xf024c8c991003e 0x2a5c10f43c18f82 0x1a3438b47c187d6)) (q (w 0x2fb65a38512952f 0x2fbe22381230a29 0x1c0a5f8c7cb07d1 0x289c381c7050cf6) (w 0x2c74381470587d6 0xc343428a2297e7 0x2e625fac9d713ea 0x1ca415e82b1078a)))) (q (q (q (w 0x2fde4fa87009733 0x19a25fcc1eb0439 0x1ca431a8b990c6a 0x2fee2758bd48cd3) (w 0x2ff626584d5109d 0xeb4549ca931585 0x300636986f097ff 0x2ef2569cad307d1)) (q (w 0x1bfa5dec9b5003e 0x1c8435c4c038d5a 0x25e42c888a88e43 0x301e3b58136980b) (w 0x302615e82b10495 0x8607e80ff0041 0x2fae21f844717d5 0x1fea605c2b30189))) (q (q (w 0x30364d4801f0036 0x303e3e189d70619 0x10525fac6ad17e9 0x13ac4fd4c1181ee) (w 0x135c210846e9827 0x182457683ec8843 0x163c2884aed86e2 0x3dc0104c15887e)) (q (w 0x2fd61d68bf48043 0x17642ea828b0419 0x10860408420982f 0x3066236803308c9) (w 0x13fa60dc1eb1655 0x7ac3e04c1d81ee 0x30861468646983f 0xfaa611c05108cd)))))) (q (q (q (q (q (w 0x180a536c6c514da 0x48c28b4c258a5e 0x13cc20b4c27888e 0x30ae36286fc9853) (w 0x185630a855d13e5 0x30b615980ad0189 0x30be07e8aeb05fd 0x22ba618c42f08d9)) (q (w 0x12cc3244c338216 0x1e643c481f4986b 0x42c1d5830c986f 0x30ee026843a9873) (w 0x30f608583ab02f9 0x1ac41d481ef0615 0x25ec0f8830e8617 0x30fe3ce8799001a))) (q (q (w 0xb6063802d0189 0x1442620c1f90639 0xeac1844c438b0e 0x1ac461f4c458216) (w 0x17541ce85d6987f 0x1b82623c6f9073b 0x5420a4c4986de 0x13fc2a8854701a2)) (q (w 0x2142625c05f09f6 0x1b145934c4d8f36 0x1af2593c6a90c4a 0x1c8c35e4c4f8e5e) (w 0x126c0b280a098a3 0x304063825d006a 0x314e25b845882cb 0x1bba5aac56516a9)))) (q (q (q (w 0x140a62ac60f0e66 0x18d45cc4c578aa6 0x2dde0298b769733 0x2c0262cc6110ce1) (w 0x1cc435e4c5b8e3e 0x317e02a87e298bb 0x145428984b708a9 0x10c42e34c6189e6)) (q (w 0x189438144318c4e 0x24042f2890498c7 0x319e02887e298cb 0x31a630981db0b71) (w 0x1402635c5eb1215 0x16cc2dc4c6d8b6a 0x31c62d985b698df 0x2ba25c1c28d1705))) (q (q (w 0x13ac28a4c7381fe 0x31de211850298eb 0x31e607f80f70fc5 0x172263dc20b166d) (w 0x1741074c7d963a 0x2c2e3548b0a98ff 0x2ba2640c4eb09f5 0x9fc1074c8381f2)) (q (w 0x1bda643c323190b 0x13743384c898aa6 0x25be0d7896e9917 0x31d2553c391154d) (w 0x308c4fb4c8d8246 0x13e42a8801b0992 0x502611c4470a8e 0x20c2647c79d0ee2))))) (q (q (q (q (w 0x16cc34c4c9193ae 0x325621284fa9927 0x13f264bc73b0b4d 0x13f264cc4fb007a) (w 0xeac1f54c9b96e6 0x13f40698408993b 0x327e29885391932 0x21041f38ad90dfd)) (q (w 0x1e6c41387c510a2 0x104420782d306de 0x2e2a56cc3ad0d8a 0x103408988430ade) (w 0x168a5c5c6b3081e 0xf40804ca189ba 0x140a651c4fb01a6 0x13f2652c0fb084a))) (q (q (w 0x108c4ad4ca781f6 0x32ae588895a9953 0x1ccc656c4e30b51 0xeb44138a8e995f) (w 0x63439389790d8a 0x104420785a50b46 0x312a547c36f05a6 0x144c288895b084a)) (q (w 0x32c64b488d10a42 0x32ce31f84410ba9 0x1c3a65ac0b30311 0x209c5634cb78c6a) (w 0x104420782d306de 0x32e62758a7a958f 0x169265dc09d13c9 0x1c5265ec57b0992)))) (q (q (q (w 0x330631d8cbf8b02 0x330e00f80150811 0x12d40c44cc5899a 0x331e53d895a896b) (w 0x1b143cd88330d6d 0x332e13281e09993 0x2dae208840d16d5 0x3312666c38f0de5)) (q (w 0x14846634cc589b2 0x32d62c18cb4998f 0x147c4ad8c1312bd 0x13ac4af4ccf8a42) (w 0x1c52668c51f198e 0x333c2044cd38b0a 0x1bc2667ccd101a6 0xe3630e86cf071a))) (q (q (w 0x1bc60a780d319a1 0x1bc266ac6f306a2 0x154c66a46f18da6 0x1022378c7350de2) (w 0x334466ac0d301f6 0x32c2378c6f119af 0x34c080857d1766 0x25e42908cc712b6)) (q (w 0xbc43d288270d8a 0x335c44480ef06f2 0x257c27586f112ea 0x245c169869d0a3e) (w 0x327c208840f199e 0x331a378c92f0d4e 0x1d540ab853f1946 0x3bc17884eb0f5a))))))) (q (q (q (q (q (q (w 0x257c09c82e905a6 0xdcc0cd869b0a3e 0x2dcc6684bb39112 0x251466b8bb3122e) (w 0x1bc64ba892f0de2 0x2a6a5d9c51f12bd 0x108c2df4ca38b66 0x34c07088069963)) (q (w 0x3252663c6f101c3 0x256c4af84eb0aa6 0x102437885210a3e 0x10b462b46f1998e) (w 0x1bcc1a8814f19aa 0x1cbc2a98c990d1e 0x186c37a4c958812 0x25c464f8c948deb))) (q (q (w 0x133c2d54c958de2 0x144c25b8514998f 0x1bd62ae86f4999f 0x2f1266ac583198d) (w 0x38464a4bc585a6 0x13f424984fe81c3 0x335e59b8962992b 0x2dae35885e916d5)) (q (w 0x331266ccc0f07d1 0x1b145114cc592d2 0x14fc6628a8e99b7 0x1a7c56c8ac712da) (w 0x1ae2547c6c50d5a 0x33764bc8ac78e46 0x44c4f886b31531 0x15f4454895f0756)))) (q (q (q (w 0x1594207840d0b0a 0x1b146268cda93e3 0x15944f889790d5a 0x1a7c1698411081e) (w 0x2a6658e85c693e3 0x1044206862515e2 0x189454c8b0a963b 0x2a663628411081a)) (q (w 0x245c169869f0f35 0x215466d8945066a 0x104420788051012 0x1ae2626c6c50d5a) (w 0x14744af4cdf8e6e 0x338e39d86b899c3 0x51420481df1609 0xdcc0cb88891152))) (q (q (w 0xeb43e583e707d6 0x15cc282812a8813 0x22a40a287f70312 0x6340cb88890ea6) (w 0xfac1b9837106c6 0x259c466847107ce 0x1fde070897508e6 0x4444ad844512bd)) (q (w 0x275c5558309108e 0xa1c3fb87c30f8e 0x175c0f1820d0512 0x288c37f86230c5a) (w 0x16cc60b840910b2 0x258c19b88fd0546 0xeb45478b1d122e 0x25b435f8ce3128a))))) (q (q (q (q (w 0x25d43628c9f19be 0x1bc44b880e10d5a 0x44428647f7925e 0x22a42bf895f19cb) (w 0x23f415183eb032e 0x214c19b87cb0fd6 0x27c466d891710b2 0x10346718945075a)) (q (w 0x15944ba86ad081e 0x337c4b687f70d7e 0x38449786f112e2 0x258c2d984088fef) (w 0xcdc47e82a30bc6 0x27c466d891710b2 0x2512204c6bf0aca 0x10262048ce799c6))) (q (q (w 0x3396207840d19c9 0x22a4674c3bb1789 0x1eec672895f0afe 0x1a7c34587a10e9e) (w 0x1ab4208840f05a6 0x25b2345c5650d8a 0x140a204c40919be 0x108c5da4ceb8aa2)) (q (w 0x258c4ad85b316e6 0x23f44b685e30bde 0x1fdc4b4833719be 0x1afc378897101c2) (w 0x339a5dac6f112e2 0x10245da8917151e 0x25c464f892f0fee 0x337407089750de2)))) (q (q (q (w 0x28fa070c6f112e2 0x69c2d544098aaa 0x144402f85128de3 0x47c22685168fef) (w 0x156c2ab814d0036 0x13ac3fb4a8f802e 0x327e2f18b1c976b 0xeac0bd877b0f71)) (q (w 0x42c622819719bb 0x31345b5895a99cf 0x339c4548c05178e 0x15940f586bf09d6) (w 0x42c66e8c38978f 0x31364ff8916980b 0x4e45e388fd13e2 0x178c54c49f1976a))) (q (q (w 0x1ce4392896d12f2 0x1afc19c88fd0d72 0x2ed42b289f1128a 0xeb45f985c68e73) (w 0x25b44a289790c4a 0x1ae439687310e32 0x11aa38cc411081a 0x256c223842300fe)) (q (w 0x1cc44b6833b0bc2 0x1c6435c86bf0e5a 0x2c724f8c92f0aca 0x178c47e4a99875a) (w 0x1afc396833712da 0x24bc4f887190d72 0x2ed439c89750aca 0x192238cc0e1125e)))))) (q (q (q (q (q (w 0x17642ea8209097a 0x12c4278801a8e5b 0x11b452385150a2e 0x146239cc05300ba) (w 0x337c39649f1823e 0x176402e8b7b0a2e 0x17463a4b1d88a2 0x258c22885b30bb2)) (q (w 0x145a38cc0e10e32 0x17642ea805d0e16 0x1c2e22886b90b66 0x25e25bdc05d0a29) (w 0x1ac435689630e16 0x1c2e070892f0e32 0x2b6238cc61f03c1 0x30d42364ad98d3e))) (q (q (w 0x2cdc5bb85d50412 0x256a5e3c4490b66 0x31d639b8bc70a3a 0x1ae266ec1a50b4d) (w 0x257c0708ac718ea 0x178454c4c758e16 0x25d44b689450d8a 0x1cbc39b873b12f2)) (q (w 0x30843894a998e46 0x27fc47e4ce78e1e 0xeb448b8ced993e 0x25b44a286c515b2) (w 0x1cdc39d897912ea 0x2a32677c7230e5e 0x173c342880b0f76 0x10442068625193e)))) (q (q (q (w 0x2c422e7c3ad03d6 0x33bc35c4c9f8aa6 0x24bc385895f0d66 0x16da385cc7512c6) (w 0x1a7c1784c758846 0xdb41784cef85a6 0x1b4c29d814e99e3 0x33ce265846e829f)) (q (w 0x25c267ac1a90b4d 0x2f4a67bc70b0a3e 0x47c2d485190922 0x1b4c29d81510afe) (w 0x1bdc37980170d1e 0x25a42ad81ad071e 0x15fc0a64bd38e6a 0x1cd467a45378a6e))) (q (q (w 0x52c1a886f299eb 0x14dc0a7873519ea 0x14c4547414b802e 0x25a45e985370296) (w 0x2ed44af414b802e 0x288a0a7c0e119ee 0x30143bd868510ae 0x42c0cb83ab02f6)) (q (w 0x15fc2be88a912f2 0x52c4a2814f0aca 0x25c435380e10272 0x33dc4af892f0e16) (w 0x2bc433a86b68273 0xfa20a5c6a7075a 0x1484655414f8336 0x215e4b885390a62))))) (q (q (q (q (w 0x245c1b78a711789 0xeac0cb855517ca 0x2882547c8a9029a 0x256c5478bd38afe) (w 0x257c35380170a42 0x155463b4a8f8a3e 0x25c45478974980b 0x384385813910ae)) (q (w 0xb4c1784857925e 0x169c269887e951f 0x2c424e8c72b13a2 0x5342758cab8a62) (w 0x33d607080170252 0x33d40bf8a211765 0x33d6070870b12e2 0x288252eca5d1765))) (q (q (w 0x53428f895f0a6e 0x25c400b8cf514ba 0x2eca0a6c0e10e16 0x2f9448b453797a6) (w 0x25e400d868b0ab2 0x111c51289f70a2e 0x25a452e851f12be 0x297626985a4944b)) (q (w 0x245c00d89790d16 0x15545f28cbd13a2 0x1a2e4ba81ad12d2 0x4a434585391955) (w 0x215c4a2814d144a 0x1c2c4b8813912ea 0x25c429b80e1125e 0x256a070c0e10e16)))) (q (q (q (w 0x25c407081298a42 0x65c1f440e18e16 0x2c420a6c3ab0273 0x256c4af853789d6) (w 0x331229cc5210a3e 0x15f42d1468b8036 0x215e27784fc8e17 0x30024e8c01b1985)) (q (w 0x25a43454a258c1e 0x2f4e247868b899a 0x18824e8c96913a1 0x13bc53d4c0184d2) (w 0x32f62d985ba9957 0x308e2758c2309f5 0x33444b48b731766 0x160c2d24b738846))) (q (q (w 0x29862ba8a609987 0x2742094cb730251 0xf9a5b9c5750af6 0x1b5429e4cc5875a) (w 0x29241784cd18aee 0x12c4259871499eb 0x160c2bc89d099ef 0x33ee3fb841499f3)) (q (w 0xde434e80ef1195 0x154c4ba85551112 0x11042324cfd8d4e 0x177c4ad89630846) (w 0x151c4e88cfd0bd6 0x10fc5d94cff8aa2 0x340e21184649a03 0x15442a389d11a02))))))))) (q (q (q (q (q (q (q (q (w 0x34162758b409a03 0x146c4b1895f0896 0x2744680895b0bca 0x3322680c5510a8e) (w 0x1eca664c411081e 0x40c18686c30f36 0x1c545c483a10e1e 0x104420784eb0af6)) (q (w 0x25e4393863b1766 0x33fc4b68d011992 0x151c2a8897513a2 0x1a7416986a70aa6) (w 0x256c2f58cfc9713 0x27445e984c912da 0x14e45c4848f0a8e 0x4a64978129122e))) (q (q (w 0x2b6229cc68f0ddd 0x25b44a28ad98d5a 0x1cdc39d897912ea 0x1ae45c4c7230e5e) (w 0x2ece497812912e2 0xdcc1b88275191d 0x2fa46228c3d02f6 0x22a40858197029a)) (q (w 0x1fac672895f0afe 0x214c3e587bb0efa 0x1ab41d68cdb10b2 0x1cec4bc8975128a) (w 0x159435c87230e5e 0x11cc0058967119a 0x6ac04d816c82f7 0xa9c444886b0ab2)))) (q (q (q (w 0x5341f5835f06e6 0x25b4397897501c2 0x1c8c4bc83ad0e6e 0x1cec4a28197125e) (w 0x30da13ac12912e2 0x259c466829f0546 0x1e429147eb8012 0xdcc5498155026e)) (q (w 0x7d405381790282 0x1e243e6875f0ede 0x11c43cc8753047a 0x2c0048967119a) (w 0x2b5a005c19708e6 0x39454040a786e2 0x193c0e682208283 0x1cc09b81410dbe))) (q (q (w 0x2c3c0878903ea 0x9dc3f580a70f32 0x2bc437f867905b2 0x2aac3b48c39188a) (w 0x1de44eb89f513b6 0x9d43e187c50f8e 0x42c0cb8b8b12be 0x240028967119a)) (q (w 0xeb4356873712da 0x25e439789750d8a 0x25c439d89450e46 0x1692002c92f0252) (w 0x326a004c559034a 0x2e29f8bb509d6 0xc24005811112bd 0x16cc2eb81e31592))))) (q (q (q (q (w 0x2bc437f89630c46 0xfa43e189f513ae 0x2444483730336 0xeb436280051152) (w 0x25d44b689450d5a 0x1cbc39b873b12f2 0x2ecc48b817b0e46 0x16497812912e2)) (q (w 0x5ec00285510b45 0x160948971125e 0x2e16983ad0619 0x50609486b912e1) (w 0x22a20aac5850de1 0x2dcc4af8b8b19f2 0x5ee133862082f3 0x25d43628ced12d9))) (q (q (w 0x2aa428e8ca884eb 0x9d44b189690b66 0x2e2448b86ad075a 0x1c8c4bc873b128a) (w 0x1cbc49780050e6e 0x11c609489710282 0x112c4e888d10901 0xcdc2d98b1d182e)) (q (w 0xeb413a89630d7e 0x1cdc5c489170d5a 0x1cec4a2847112be 0x50439189790e5e) (w 0x24bc002812912e2 0x1bc62a3853c88e7 0x112c4e884f108e6 0x11c44af8b1d182e)))) (q (q (q (w 0x258c35f83370b66 0x1ab41d6817904ea 0x25e44ba8945122e 0x1cbc39b873b1712) (w 0x24bc00281410e46 0x16094897101c2 0x257c27884810a79 0x151c07088d10a3a)) (q (w 0x9d627887f682f3 0x5e64ad817919c2 0x258c4af84f117a9 0x305a238c6b10d66) (w 0x258c5548bc708be 0x1cec4bc89450b9e 0x25b423886b90e46 0x24bc4b4817909ba))) (q (q (w 0x84c002812912e2 0x17744b141798dba 0x297c10f8b6b03c6 0x11743ec87d50f26) (w 0x21ac2f782a500ee 0x12cc257896d12b6 0x274434584c9099e 0x24bc205840d02f2)) (q (w 0x335a0bcc0050986 0x297c10f8b6b03c6 0x11743ec87d50f26 0x21ac2f782a500ee) (w 0x133c257896d12b6 0x10344e8868b0992 0x1bc2205c4c30816 0x3840bc868d0d26)))))) (q (q (q (q (q (w 0x38649780050816 0x25d40bcc72f0d71 0x386094897101c2 0x7ac1688c9312c5) (w 0x1fbc3dd8309061a 0x22a408983bb0a1a 0x15dc29a857912f2 0x257c4e886b30a66)) (q (w 0x3842b28b730962 0x14497840f081a 0x5045c48c4c81c3 0x23f40948971125e) (w 0x31c44b140e181c2 0x1c8c4bc86ad1532 0x1234248895b0282 0x24bc00280e109a6))) (q (q (w 0x1962002c12912e2 0xdbc17740e18546 0x2cdc39c8c168227 0x340a094c5b3088a) (w 0x14420a0c43f0996 0x40c187440b88aa 0x117e2788512881f 0x16da238c6930b6d)) (q (w 0x11ce34985bb1996 0x28d2240c4dd08dd 0x154c27d45cf8e66 0x1bc638e89f28d17) (w 0x2efa39cc2010641 0x782206c411081a 0xf6c192475f84c6 0xca40ea8ab48edf)))) (q (q (q (w 0xd761ea835c8f9b 0x145c28984511851 0x156404d816887ab 0x1f6614286488fab) (w 0x1fae0ea82df05f9 0x11623f7c2ab1459 0x119423784b900aa 0x1224293847490d7)) (q (w 0x233601f81e09153 0x171c2e5827703e5 0x24be2d9886c91a3 0xc32218c5e10861) (w 0x4ea4b3c6790ce6 0x2c6a09dc72b0352 0x13c4530497581a2 0x134c00d49d18a92))) (q (q (w 0x17ac4cf4a2d8992 0xf4c5804a358bca 0x99c1a6824a94c3 0x3032540c6f30dde) (w 0xb9a54cc9a9002a 0xbc2173c0d505ee 0x13c4621483d907a 0x2c6e30f85bc95af)) (q (w 0x1a4c50fc551143d 0xa3c25f864696d7 0x4f6348813c96e7 0x1a7c0da81b90225) (w 0x1f0c4fa8b808227 0xcac35f4b898cea 0x2ece07f81b29717 0x58606381610185))))) (q (q (q (q (w 0x2f625dfc6250b91 0x24625e3c1b5036e 0x148446a491981fe 0x2f5628f88d897a7) (w 0x64c4674bd98246 0x7545ed4be986e6 0x1e4441c86b6981b 0x246648c81b29853)) (q (w 0xb7419081ff01ee 0xbc11a4c378652 0x2f640d9423583a6 0x2e2c475831b046a) (w 0x246211ac0d10652 0x34411a831d00ba 0x1f3419482dd186e 0xc6e28f88ea846b))) (q (q (w 0x48c08d8c130365 0x148428f88d511b2 0x2d5a3e6cb8b11d6 0x15f458f4919840e) (w 0x2f662758c9e96af 0x30de2908cb911a9 0x304c2758bef010d 0x165c2374235846a)) (q (w 0x13ac58f84231622 0x118460e45978f9a 0x2040d984f3168a 0x2f4c2cb823500fa) (w 0x23ac5ea8b8b11d6 0x2c5c54642359716 0x17b41518a568b2f 0x1c7447388f30b2e)))) (q (q (q (w 0x165e0dc81b70e66 0x5400d801f0365 0x23542b28bfa8367 0x148446e8a2311b2) (w 0x1adc0a586750a3e 0x21644eb88310d4e 0x6dc0dc8a8d0f76 0x16cc0ea8a9a8297)) (q (w 0x17ac2ef88d511ba 0x23cc2cb88bd0296 0x1c7447588e71192 0x231439787330e6a) (w 0x14dc46a414b846a 0x154c28f852111b2 0x23ac0a586b88b2f 0x444187414b8b2e))) (q (q (w 0x1f363498a9a8b2f 0x31f2511c5b317bd 0x6ec0db8af10c4a 0x2d165f985c8962f) (w 0x1ab45e9c72311e5 0x2f5635c8235118a 0x1edc46a8791108d 0x23cc1518a8d0252)) (q (w 0x1ae466f872311ce 0x231447081b9036e 0x232419b88bd046a 0x178c58b4bdf866a) (w 0x23cc47386c5075a 0x8d446287230e6e 0x22f45ea814b11de 0x2c5e19a88c9066e))))))) (q (q (q (q (q (q (w 0x2f7e5ef88dd0d72 0xeb45f9c7b50dfd 0x6e40db86c5151a 0x52c4778235118a) (w 0x2f7e5ef86be987b 0x83411280ad16f9 0x63446a806110be 0x175c2ea806500e6)) (q (w 0x188c10c8a2b108e 0x2d6461e82a3113a 0x237447988e70b66 0x6d458b87230e6e) (w 0xcdc45e814b11de 0x1edc3c883351192 0x44418787bb10b2 0x2f5435f8bdf11b2))) (q (q (w 0x6e40db8235118a 0x6dc5df414b8d72 0xcd435f42258376 0x22760a5831a846b) (w 0x1fae199837d0fd5 0x308a515c0f71765 0x238429088d50846 0x23ac44e88d91456)) (q (w 0x227446c8c370296 0x114a0a5c14b11d6 0x28ae2eb889d8972 0x2c5e0a581131181) (w 0xc6a5d9c4230a01 0x147446a4bbf865e 0x139c17980e514f6 0x6ec0da81b90f36)))) (q (q (q (w 0x29240a588c10d3e 0x80c22485d889cf 0x2f7e39286b897ab 0x2322611ca49162d) (w 0x1b144798c2317be 0x8e2273c4e70636 0x1c844734c3783ae 0x239c2708b0e987b)) (q (w 0xa8c46a806510be 0x295c5e3821d0542 0x217e3c681b5036e 0x1bf439b864f11cd) (w 0x1b8442f85070d72 0x2b1c47986c5104e 0x214434f81bb0372 0x1d5c42587a506de))) (q (q (w 0x139c28f88eb0226 0xcc445e814b1182 0x2efc464851f11d6 0x6ec2cb88c48377) (w 0x139c3d981b9036e 0x6ee2f686b68373 0x2372273c42310d5 0x6e435f4225844a)) (q (w 0x1b020dcc51f11d6 0x5e447745078662 0x315a0dcc1b90b2f 0x12c42d646c18846) (w 0x6e60dc831a904f 0x231418dc32f0d75 0x1a9447587250d66 0x1c960dc86ab11e6))))) (q (q (q (q (w 0x6e435286bf11d5 0x86409a83ec90bf 0x1eac52487910f8a 0x6d40db836f0226) (w 0x22f4151814b1182 0x1acc462885f0662 0x23240dc86a511d6 0x283447741138e4a)) (q (w 0x23ac35588f30226 0x23cc61e81b90d4a 0x6e435288eb0d56 0x232458b85968227) (w 0x1ab4112413599c6 0xcbc4798445118a 0x108c35f8bdf08d6 0xa8c03288d51192))) (q (q (w 0x6dc52b821d178e 0x236466f88e7036a 0x1e443d28a5f0226 0x2cda09ac1350f56) (w 0x14ac22281290632 0x178c35f88d511ba 0x238410981350bde 0x337c473811311b2)) (q (w 0x308c39788ee826b 0x23040db8abd0f66 0x2e5c46286b90296 0x22f435f83391192) (w 0x4d635c8bd3026a 0x201a0a5c8e10365 0x151c0a541b389d6 0x177c35b414b8aa2)))) (q (q (q (w 0x15ec21f8510836b 0x235429b814b036f 0x13ac09a88eb0a42 0x1e92089c11311b2) (w 0x10443cb41358eb2 0x6e620885b08297 0xe3210cc49d1801 0x1c9c4ae42258e3e)) (q (w 0x10460d587d4871b 0x22a2206c6a90819 0x15344f1449d8bea 0x33e07580ce8b2f) (w 0x232a075c01718c1 0x1cd44b745b18d4e 0x1c9634e88d28e3f 0x20b23acc6a111bd))) (q (q (w 0xa7c57647978d42 0x22c007808c8f57 0xb3411f82ce8117 0xb3634e85b0811b) (w 0x21da167c47d0cd1 0x2d1223ec90d010a 0x1a3c63645b18d52 0x158437986f717ba)) (q (w 0x3192334c0fd072a 0x1c7455247d596e2 0x217e3938cac905b 0x16b2454c4950ded) (w 0x2b942e448bd89be 0x2316138826d1183 0x16b2219c4330b8d 0x1cf426e8555035a)))))) (q (q (q (q (q (w 0x232e07f8c109193 0x9340e648d389fa 0x23563838698839b 0x236635286a71269) (w 0x2cf246ec6410e2d 0x169a46fc5dd0bfe 0x15f428c4827904e 0x13642ac85a891c3)) (q (w 0x23ae1e78b5091cf 0xf9a477c3dd14fd 0xeb435682d3181e 0x257650186b691e7) (w 0x442bf811907a9 0x11145a1496f803a 0x1b2c2b386fc93c7 0x28360d381829407))) (q (q (w 0x44c2b3856b0ec5 0x136c26780148acf 0x29608980a494af 0x20fa401c1131005) (w 0x44c3d7483f8226 0x1d0608987408f5f 0x1d121cbc113072d 0x44c00647458226)) (q (w 0x1e76089879c801b 0x1e623cfc1130f3d 0x44c3a447998226 0x1d4e08987528e93) (w 0x1d8a11ec1130479 0x44c4bd47638226 0x29fe0898c3e92f7 0x4e2089c1131079)))) (q (q (q (w 0x3d43f141398766 0x2a9633f8afc907b 0x2b964be8ca31319 0x2bb64818b971269) (w 0x175a57ec4350b95 0x2162587c5b30402 0x9643354b1797e2 0x343c1425984ca)) (q (w 0x1e240f947838396 0x1a1c2e441f38f32 0x2d1652f830f167b 0x18c41dc8bf31571) (w 0x46c2894bbf83de 0x124c4544bc789e6 0x8dc01882309153 0x9a4133816e97a7))) (q (q (w 0x1d6c3fa854497bb 0x145a294c52917bf 0x1e0a5f8c3d508aa 0xa617782f10052) (w 0x18ac37e84a30ca9 0x20e4410883113ea 0x8fc12383988dfb 0x2b861948ae08f07)) (q (w 0x2fce10184510bb1 0xc8c18f81f90fd9 0xf4c38b47ed8662 0x303e51489c29803) (w 0x119a608c3ab061a 0x10942818c23805e 0x86c5558852987b 0x18942f181eb0dfe))))) (q (q (q (q (w 0xc3261fc6c50d5a 0x310e16986b30222 0x313630085fd18e9 0x17e2630c05508a5) (w 0x1842ea4c6581ca 0x18042ff8c6d8bae 0x27c622889f098eb 0xc2263ec1eb1571)) (q (w 0x277a647c1eb0216 0x31344c149df8d8a 0x1ada4c1c9ad0a42 0x8824d6c6c5148a) (w 0x13ac2054a459852 0x17f42dc4c29976a 0x130c2d54c4d8c02 0x327e30487629937))) (q (q (w 0xc7a654c1eb043d 0x87a63fc31d18fe 0x23342db4cad80e6 0x17f412288cd8b72) (w 0x65c3cb42458c02 0x1e5e275868a8bfb 0x33262a984eb1931 0x1eba50dca1b07cd)) (q (w 0x882665c2d505ae 0x1845bd4cd780f2 0x3386030845496f7 0x832672c6290ec5) (w 0x91263ac5d718ea 0x17fc63a4ced8672 0x33b2124c6010492 0x29c46214c75866a)))) (q (q (q (w 0x33b636286e094e3 0xa263acc750d7d 0x31f4178830d0196 0x2af405381f105a6) (w 0x1eec362869f06de 0x21444ed88590eae 0x2674065c3ad13be 0xa8c61f4c7d8d5a)) (q (w 0x92448483ad133a 0x254419583371276 0x1afc0bc89b118ea 0x1cdc4d48ac7136a) (w 0x92662681c50d72 0x88c49d85d718f9 0x92449182450662 0x26d439b89a9189a))) (q (q (w 0x5e44d886bf158e 0x17fc35c8c7512a2 0x32a122c9690c02 0x289c1f340cb8d52) (w 0x1152124c6a913be 0xe8462145ff80b6 0x242601d81e08c03 0x204a491c555165d)) (q (w 0x45c07148138e92 0x1b32071c4ef05ca 0x137c2d2493b874e 0x916122898292a3) (w 0x7a63cc81e90e89 0x25a636385270dbd 0x260e36483670dc1 0x1d8a4cec329138d)))))))) (q (q (q (q (q (q (q (w 0x17c22949a9849e 0x26d63628b0a9363 0x1a6c350895d1395 0x31363a98786987f) (w 0x181c36f84850ca9 0x20e4410883313b6 0x195662681f4890b 0x31361d883a70f39)) (q (w 0x1722586c0fb1619 0x18945858c758d02 0x9cc13d85c898fb 0x2ae410a82ee99f3) (w 0x1f2c3dd875707ce 0x12ac251865899fb 0x164144820e8947 0x6943b783db0312))) (q (q (w 0x226c3b7887c99ff 0x161467f476f910a 0x34062c2885e99ff 0x87a683c2a3043d) (w 0x11920e6c21d039a 0x82c2ec421d89ba 0xf1c0df824a9a13 0x91418f83210786)) (q (w 0x71c1b582ec9a17 0x343e31687029a1b 0x16fa031c0a900c5 0xebc3cc4d118c1e) (w 0x1641074d13874a 0x1d7e01b875e9a2b 0x345e0e081bf0639 0xdd60e3837505d9)))) (q (q (q (w 0x88268cc3cb0e25 0x19044164d1b84a6 0x347e30e81e09a3b 0x92a1e2c2450789) (w 0x914055424b848a 0x2abe1228aae8157 0x1d32411c2451045 0x9141c2474d848a)) (q (w 0x2bae1228aea870b 0xe1a554c2451551 0x9145a74387848a 0x2bfe1228afe969f) (w 0xf4a5adc24516b5 0x9145d043d3848a 0xf8612283e09743 0x525c9c2451725))) (q (q (w 0x91415d4015848a 0x6e122801a8577 0x21fa00fc245003d 0x914617487f848a) (w 0x30261228c08985f 0x2e62625c2451895 0x9145624b99848a 0x2fae1228bea958b)) (q (w 0x2a0238fc2450e3d 0x9145304a81848a 0x1fbe12287ee94c3 0x28b2094c2450251) (w 0x91452b4a2d848a 0x1fb612287ec94af 0x2aa2122c2451801 0x544084c018b66))))) (q (q (q (q (w 0x348e08e83229a43 0x1ffa692c3a90f39 0x1fc2693c015003e 0x28b400a8d29803e) (w 0x2ef2695c4d30992 0x2002696c4d30992 0x200600a801f0036 0x34be0d681a910f9)) (q (w 0x348600f801b1a41 0x100c20382b50789 0x74430985b89a63 0x5400f87e29a67) (w 0xf143f784049a6b 0x100c1e187ee9a6f 0x1fbc4b54407880e 0x25ae20383811742))) (q (q (w 0xbba69cc36f0dd1 0x6c6944d3b8d0a 0x9341f34d29802a 0x1e7269ec2ef0052) (w 0x220269fc36106d6 0x34ec3714d4186e6 0x216e0cf885a9a77 0x350e0e081bd0601)) (q (w 0x2b8246ec3dd11b9 0x2bac51c4d4583aa 0x34da51cc3d907a6 0x1cac698837f0716) (w 0xab415c824a86ff 0x6940d688a68717 0xf5c1e8824a9a63 0x34d600d8d3487a3)))) (q (q (q (w 0x92a693c01b1a4d 0x2dbc1254d378786 0x1a544364b6f870a 0x9cc0fa4d478e72) (w 0x3526068881083eb 0x352e161886b16d1 0x35360de8bdb11e1 0x7543f587ef0471)) (q (w 0x34de1e38d368fd7 0x2bc26a7c62d0dfd 0x29a45874d518d02 0x1cf45624d53925e) (w 0xf4456d824a958b 0x3556316865695b7 0x101c5ad82ab169d 0x47408b8972880f))) (q (q (w 0x28ae51585d89aaf 0x21b26acca690bad 0x342c1f04d5b885e 0x61a1f0c2dd15e6) (w 0x318411b4d5d96e6 0x2be60e88af898c3 0x213a6afc6390bad 0x136c4274d618a96)) (q (w 0x2b441ae4d63899e 0x160c427435d8496 0x1ee03d8bc09acb 0x18825aec62516b9) (w 0x21ba5e0c5b9092a 0x1ecc1864d67833e 0x1ee15b807a9ad3 0x7a15bc607193d)))))) (q (q (q (q (q (w 0x1bfa64fc54b0ab2 0x129432b427784ee 0x191438b44a58cb6 0x101e0d684069ad7) (w 0x35826b6c63f1059 0x107c2df4d618ab2 0x16044274d6f8c22 0xe2c6304d718aee)) (q (w 0x351c17189dd0972 0x355239cc2010e72 0x12bc22c49dd8532 0x25ca630c46b08de) (w 0x134c4274d47828a 0x1d5c69e4d558992 0x1a4c5544d3d8f96 0x1fb61e887ec9ae7))) (q (q (w 0x21626bacb530829 0xb944b94d3d9a7a 0x182e409860a9aef 0x204e31d86130cd9) (w 0xc926bcc7451a25 0x354e1008d5307ae 0x19c26bdc4d90b59 0xcb42034d7d89aa)) (q (w 0x213c36a88ea880f 0x169c2d5848f19ee 0x33de1e785850352 0x24da6bfc577109d) (w 0x33726c0c6af0d66 0x6b41bf4cdd8b0a 0xbcc1b581ca86ff 0xa5c3824d8385e2)))) (q (q (q (w 0x34961d18d24852f 0xe162ad83851415 0x190c25e84bf06a9 0x361634385c686ab) (w 0x25da112c2250789 0x361e3678711097a 0x31fa44ec89d182d 0x20fa6c4c31d0e8e)) (q (w 0x5144e7437586ea 0x10ce3578432907f 0x16ea4e7c6370cdd 0x16ea68fc5b71a3e) (w 0x17626c5c42703be 0x28946044d8d80ba 0x363e5db8900944b 0x295652a87ef046d))) (q (q (w 0x8945d0864118b5 0x109c0eb8cbc844b 0x297c4fa8c7c98b7 0x35666ac85d898fb) (w 0x1f926c8c06508cd 0x364e00f80150036 0x273a55bc41f156d 0x185c12549cf8996)) (q (w 0x1a343698be30dee 0x289c55246178de6 0xeb454883e90def 0x36562ad8a0a954b) (w 0x168a580c6471601 0xb226cbc4c90b06 0xa0e06480c10506 0x1bba6ccc00d1a7d))))) (q (q (q (q (w 0x33d26cdc61b0ac6 0x6ac0634cf58cfe 0x2c066c38b009b3b 0x16f26cfc34d0731) (w 0x190448c4da184c2 0x189e3138ce49b47 0x127a2e2c5c501c1 0x107c2b184d70136)) (q (w 0x71c177449f8c36 0x158e37b8acc85df 0x2a043898d871afd 0x282c37787830c36) (w 0x1bde38e86cf11da 0xb4c1d68a1b05e1 0x125e01c84969437 0x280a477c59311dd))) (q (q (w 0x1cac4754a038d56 0x33963508c2a91d7 0x340255fc69b157d 0x6944914d01834e) (w 0x2e356800a9247 0x6ea547c69d151d 0x177c5c74d7f8d36 0x32a62f38ca89b0f)) (q (w 0x2c824efc6a913bd 0xccc3f54b218d3e 0xd76575835c8fd7 0x3122562c1ad1589) (w 0x1a7c69c4c498d3e 0x25ae196896a9a73 0x2efa3a6cd430e99 0xca451c4bbf8d5a)))) (q (q (q (w 0xd5631f83549473 0x33da15bc5f5056d 0x1aa463e4cf78e56 0x189e2fb862698fb) (w 0x1ea462c1ef1189 0x1ac4462407b8342 0x25dc68e8a80918b 0x21643438ae292ef)) (q (w 0x16c63128c630b62 0x2a062f785e9133d 0x313a571c4cf1a69 0x316c6ab4d1d865e) (w 0x3696348832498b7 0x1bda6b2c5791ac9 0x12e44d84385870a 0x1bde587892f0e72))) (q (q (w 0x2b6a12ac2550cad 0x86a39cc3d116fe 0x72417949b18bc6 0x158e2b183e895b7) (w 0x164e2c983dd1ad5 0x363a587c42f1b21 0x169a5bfcbb718d6 0x13246614c6b8af2)) (q (w 0x363e22484149ad7 0x22aa6c8c11d0fe5 0x5420c4da7803e 0x1bca6d4c01b003e) (w 0x177c48f4dab8d1a 0x1f4c21e4dad924a 0x26142ef897e887b 0x36c635c89869b5f))))))) (q (q (q (q (q (q (w 0xd7c1b68d95112d 0x36c63978db09b2b 0x31da023c04703ed 0x16dc68f86ed0076) (w 0x16cc2118a9b0d72 0x213a0fbc51d1b62 0xec62b4db389da 0x16cc2118a9b1a3e)) (q (w 0x36d626785a49a3f 0x347e28e8d1f130d 0x13bc52141f783ee 0x8945024a4381ea) (w 0x18e631c866e844b 0x2c14502c03b0a05 0xfec31c4db7885a 0x137451886171742))) (q (q (w 0x169a30bc7350aa6 0x281c45b8b611aca 0x22f231cc9550e6a 0x4dc0398877035e) (w 0x14744c38639021a 0x255439a8553121a 0x65426f88769b73 0x1cd42a986390b5a)) (q (w 0x27ca6ddc18d12aa 0xc82445c6cf1116 0x6224f9c1c1037e 0x328a6dec583015e) (w 0x147c0fb4dbf838a 0x8f611e83c083ef 0xf062a6855d109d 0x141a140c2810495)))) (q (q (q (w 0x2eec427455d8e5e 0xe626e0c68f0da2 0xb8c4368bbb15fe 0xf4419286950d2e) (w 0x370437986ef04ce 0x157447682011b2e 0xe662ae8c5b0aa6 0x36ac6e0844110d9)) (q (w 0x2e242b14bbb8de6 0x65c2b783b30272 0x298432083849713 0xd7c5c489bf1116) (w 0x261c1cc88b71776 0x255449388ed0a3a 0x363a1c2c55d0aa6 0x1a5c172886d1932))) (q (q (w 0x13b46aa43998d2a 0x10940418c9908de 0x222c6ab8d529117 0x23b428e89870732) (w 0x1ccc38e855d0aa6 0x25cc224892e8733 0x225c52185531116 0x14744c3855d06da)) (q (w 0x26fc1cc88b71712 0x249c4aa83850e3a 0x5e449f43858aba 0x141a1c2c1f7070a) (w 0x185c37b43998e62 0x2e0c5344507865a 0x36ac34885d710da 0x35da2aec2010de6))))) (q (q (q (q (w 0x293418e8bd300a2 0x2e841f883fb14aa 0xcb4283855d0702 0x25ac2a982250402) (w 0x14141cc88ed0e6a 0xe6619c8c5c8703 0x7dc1c28381127e 0xe0614f8c4c83ef)) (q (w 0xe162d981d71609 0x141e20c841510d9 0xe061f4838107d9 0x1b3c38e858512ed) (w 0x7de28f81f68abb 0xbc22b1c3b30ac5 0x137c237461785aa 0x2194436c4230def))) (q (q (w 0x13bc6668100925f 0x154c58885030d1e 0x20424bbc4230e6a 0x3d45834a4d81ea) (w 0x26fa530c97314ab 0x5e447688b70aba 0x9341f6455d8aa6 0x3592583c36b05da)) (q (w 0x137c2d2846f083a 0x154c45b898710ee 0x27646214bbb82f2 0x67c23e8bba93b3) (w 0x261c4aa8213031a 0x21340d28a609777 0xd7c1b68293112e 0x22dc5dd8a7107d6)))) (q (q (q (w 0x154c4458307067a 0x1f0c1d6851d130e 0x147c4aa800b13ae 0x34fa426c1f70222) (w 0x114256850d087a 0xfac381867d179e 0x2e242b7817d026e 0x1f0c42c884d032e)) (q (w 0x1eec3b5877b0e9e 0x2c1d687b913ae 0x7dc08886b30b82 0x147c4aa89ab0a3a) (w 0xeac0cb8a70808b 0x26fc2ae8d9502fb 0x147c0fb8955008a 0x222c4bb404582f2))) (q (q (w 0x1141cc89870aa6 0x249a022c51f0a3a 0x11628f804502f2 0xc1c19d86bf1a3d) (w 0xe66022851f03ee 0x18e46dc83bb13b1 0x26fc28e89871b76 0x23b41f18553044a)) (q (w 0xe640fb80450a3e 0x7de39886b8808b 0x246a022c399008a 0x7dc1cc42258a3a) (w 0x11628f8045124e 0x225a0fbc4ef09f5 0x147c5cd43998a3e 0x12b60d58cae887b)))))) (q (q (q (q (q (w 0x104a2aec2a10441 0x10a4241801b003e 0x40c5c64639885a 0x1dee28f89268e63) (w 0x225c2b08c770879 0x1dec07780e50a3e 0x120c20a4045808a 0x109420e84ef09da)) (q (w 0x11bc27e84410892 0x6fc20b477b88da 0x1a4c27785d916ee 0x13f4281803308c2) (w 0x5e4022477b8ef6 0x21361698c38808b 0xe601c80330181 0x222e1dc81e51571))) (q (q (w 0x276615182a710c5 0x29864ec8b911215 0x18e2538c0a90181 0x12cc00d4b89904e) (w 0x1e7c3194b8d891a 0x88454a82ec8c67 0x2eee27684fc952b 0x183c211847114f5)) (q (w 0x2f3e27684fa88e3 0x9c0e5454d8a9a 0xb0c1998400804f 0x21dc03a89869873) (w 0x105c080850080eb 0x120c00f80150036 0x333262dc61b0c72 0x1a3c27d4c5d8ac2)))) (q (q (q (w 0x16f44848500995f 0x33362bb8cb69213 0x2a3a1e6c3cd197d 0x19141e64d1f81de) (w 0x82422785dc879b 0x28d46d745dd8c86 0x34fe26485a2946b 0x36ca6a9c0d10201)) (q (w 0x168a6aacb111a7e 0x2ca46214d7789a6 0x316c29c868a9653 0x105a29cc5530c72) (w 0x366c00d8c438906 0x1a2c5218b0d0d1e 0x14e62a986390a72 0x2a044c285e312fd))) (q (q (w 0x24042f089049503 0x35b26c7ca811216 0x16042d54d6d8b02 0xa5614a83ea9b2b) (w 0xa522aec0770ab9 0xacc12542958762 0x11e023821a9b2f 0x108c657ccaf0de5)) (q (w 0xfa414f8d249b37 0x1a4c2de4d2587da 0x36be3128a029b57 0x105a6c8c1171b21) (w 0x179448d4db3802a 0x70c54d45e5923e 0x36844844db9837a 0x3686088800a9213))))) (q (q (q (q (w 0x2bba6e0c68719f1 0x1542324aef89da 0xfc46204dc388de 0x25421f8c6971742) (w 0x10344b64ba18356 0x27d46a8843292db 0x2f52620c62514be 0x1d243d14bd58d26)) (q (w 0x12e432342a98552 0x369428c828b0ba6 0x1e8e38987150d1e 0x92a6a8c57d0a21) (w 0x1b5c5f185d5159e 0x2e64388868d0daa 0x2b3e1e587290c6a 0x1f826e2c36f15a5))) (q (q (w 0x13ac5414dc795d2 0x372656389aa9507 0x312a41ac8350d6d 0x309c21f87e1084a) (w 0x26042758b1f1aa2 0x15f45e388e30a42 0x26cc49c898f1b92 0x5400f87e09aa3)) (q (w 0x13ac2884dc98036 0x2484624894e9b97 0x373e29089aa9b9b 0x372a6e8c43f1b95) (w 0x154c2d18dd3895e 0x37444c08dcf0e5e 0x37444c04dcf931e 0x30643f04dd18a42)))) (q (q (q (w 0x3756613843f178e 0x37526ebc6371749 0x2bd44904dd58992 0x1b8462481c506be) (w 0x20743c989db0442 0x1e41518657104a 0x17dc2fd85f5120e 0x20762f089af172e)) (q (w 0x2482197c32f146d 0x1b84624835f1466 0xecc37f885113b6 0x48409188b30fc2) (w 0x20744cd844b0a2e 0x2f1c2fb85fb0bea 0x37444d58dd51302 0x48458f481d935e))) (q (q (w 0x1bfc1d988b3104b 0x14fc36f884113ea 0x269c26687370b46 0x17dc2fd85f5103a) (w 0x26ac197894f135e 0x112c6e546df9ba2 0x1b7e36f86a91336 0xb7419588cb1b8d)) (q (w 0x1a7c4908dcb176a 0x37444d58bc70dbe 0x35444718dcf135e 0x1f8236fc939131e) (w 0x372c5da8c4b085a 0x1f8647184eb163e 0x1f8240ec1ad192d 0x1b7c49c898f178e)))))))))) (q (q (q (q (q (q (w 0x1f8631c84fa8dbf 0xecc6e248b389d6 0x154445948e3832e 0x1b7c2bd85751b92) (w 0x7940f446df931e 0x7a63028c4883cb 0x3122459c7371371 0x27d442586ff0ca2)) (q (w 0xbc450d87a50eae 0x1ab4362869f05a6 0x269e2118c709337 0x26be2bc85470b49) (w 0x36d24dcc69309f5 0x12d42d24a1b8b06 0x34c56f44b58b06 0x6140c484fd09ca))) (q (q (w 0x18e42bc84ed0b4a 0x10b42148423096a 0x7142d785b89467 0x1e44404821b0b92) (w 0x25624580948437 0x3c40f2897b061d 0x8320f2c2d301d2 0x8362eb85d500c2)) (q (w 0x1392245c6ad19d1 0x2c4423d847f0b2e 0x169c0d384ed0a92 0x175a2cbc5490b46) (w 0xdb43ac4a378632 0x325e28f894a95bf 0x201c29e835102b5 0x1bcc2a486d109da)))) (q (q (q (w 0x165c2a485a70da2 0x67c0cb885c82b7 0x229c0ca886886a3 0x184192459786a2) (w 0x21a62ba815a90bb 0x14cc5884ce98e6a 0x14ce2a4873502b6 0x265268cc5771a31)) (q (w 0x33a44be85210636 0xc6c21e4ce98e6a 0x14cc67487351aa3 0x32242da8cae8a67) (w 0x154c39a8bdb0712 0x32be25b8c3c8b6b 0x1cd46aa89770992 0x14e46a884770aa6))) (q (q (w 0x347429987350b6a 0x1fbc20045b58a3e 0xb2c3a3831c8fdf 0x76c69b8401144a) (w 0x2f6c16e83890e6a 0x1b746a683270e3e 0x332408088068e3f 0x209c2414a2589d6)) (q (w 0x154c1c781ad1152 0x7446d8797144a 0x15ec29c438f8e6a 0x26542758cc917da) (w 0x372c5e38cfa944b 0x13ac66485390af6 0x33a6290897c97b7 0x25da67dc5531a7e))))) (q (q (q (q (w 0x154c290897d187a 0x12dc2588d1d144a 0x33ec39a853317b6 0x14cc5ed8d1d144a) (w 0x1a3c48449778e6a 0x186c3778c890d1a 0x2f6c4bb86391322 0x1cd438f838f0aa6)) (q (w 0x33a230dc5b50a66 0x25ac19683f11622 0x1fba1f8c7350aa6 0x1bcc30e86d31a6e) (w 0xe3c5ed83f11912 0x14cc39a8c0d144a 0x154c30d832d0b6a 0x31d437f438f9a3a))) (q (q (w 0x14ce350899887e3 0x105a2dac7af043d 0x6dc6138bc71832 0x186e2bd84c9087e) (w 0x87230ec3bd1a9d 0x5454c841317d6 0x1152369c01b003e 0x331a377c4af0036)) (q (w 0x19d4374471f8af6 0x153c57746e58dca 0x18fc22585d48dd3 0x48c08d84128fdf) (w 0x25ae1bc8d1e9213 0x2a4c1f48a2912cd 0x6bc0634977875a 0x2bbe2a884fa944b)))) (q (q (q (w 0x30366c98bdb8c72 0x144a177c37705dd 0x2d5634786c316aa 0x2c12613c6971929) (w 0x14425bcc1df16f2 0x1832663c415082e 0x1f0a306c79f102a 0xfa433a881597ee)) (q (w 0x2fde1718c088ceb 0xada67dcc7f080a 0xf9a68ec6c90d8e 0xa8c1244d1f86de) (w 0x354606881269a9b 0x16fa591c19f1645 0xbc40e2868503d2 0x2ca20f4c36f05da))) (q (q (w 0x70c2ec4b2985a6 0x355646d8445037e 0x37162c685871a41 0x226e3c51f1239) (w 0x257437f4dc989b6 0x257634d86c50d42 0x28aa6e7c5470c71 0x28ae0e181bf0032)) (q (w 0x15ca6e8c48917bd 0x6f42dc47dd8fba 0x18bc3ee4dd58386 0x29762ac8a5c9bb3) (w 0x115228cc4550a31 0x15445af4ddb895e 0x70c0de87a696bf 0x37762dc86210f4f)))))) (q (q (q (w 0x640e080210601 0x9046ee41c1837a 0x1b320e1c1c3037a 0x30ec2e34241876a) (w 0x6a45b24c3b8b92 0x144c28881251bb6 0x175c5638a689bbb 0x123c2d34ddf966e)) (q (w 0x5e432681c29bc3 0x378e29087e48387 0x15d46f2c5470b4d 0x70c28f89729bcf) (w 0x37a600c801d0026 0x14dc2a381b70905 0x25cc6f184eb143e 0x646f487fd0386))) (w 0xe1c013003a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,999913480244158621),(5,11437553318590417379350),(6,1823994134176776196),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,99515802632220),(19,1315075283132653581),(20,51177630760659505729110241412768743430),(21,128450877253388956818538501),(22,7674638256168252850309),(28,7674732831760427630725),(34,139103724535895),(35,49187399129987718660769329979488239625),(37,108203214755541699262603271),(39,129659876868988179732037639),(49,59847953106111429574983815),(58,1117002668415320073),(61,6383334645262242160775),(69,109962438246537),(70,1080969475564830864),(74,9887945740058032709636),(79,108313439240333),(82,389300641935207681905832873525591345864708),(83,114852565098911132782436397),(85,4422080338314117699579800034803847),(90,113260906021007),(101,314474553079777614694311190581),(103,124824616379946375282081811),(111,100067639189659),(112,111225344864159681416273961),(113,100615985537171),(117,1035946125218201747),(137,419247152002633912475140212974032112369668),(148,1040449724912943272),(150,3449191),(154,11400619292548458135574),(156,1441221704109490207),(157,9408807857626977419423),(158,77380513590157164810723488),(160,132505581248713),(165,27381252195),(166,1441187618913443871),(167,1441187619047702557),(170,1153061706299334801),(173,140754468716763),(176,62870636581021727692275848),(178,66800826099900788803485832),(187,5760439563852157033776580529463316),(188,2072825),(189,1135039063399170237),(190,3210026235790281318431),(200,8523251547150365376687),(217,16980304020),(218,13872496543863466238055),(219,118211594543305),(220,26374619235),(221,13872496543863466237993),(224,101167217795100),(225,1335409),(229,1315075283132653572),(230,732948758678933967724783665156),(240,810742502202318980),(242,540419908648873741938555603450339256508437),(244,940927524376686025993389252628),(249,262460819745340580137078677510),(250,10847144917140509089798),(251,14765555859),(262,8781690634856698331304),(263,1035923583082487942),(264,1035927981531652230),(268,138554573168781),(269,8620608424917873060426100255301670),(270,132504641650884),(274,109963243085876),(282,16711688373),(286,311992928758686608703401328670),(288,14093884494345341984823),(290,77078245444448234050519202),(292,314474553079777614144354091056),(293,102266259734690),(298,111225344864159680141066285),(300,1085498366040055973),(311,86441664311034065799340054),(314,122060489285767),(315,115457101795695838296924199),(316,11437512780695877312527),(318,128452426897000134244352014),(320,860289795288826018),(321,4868293345967529398097962876371080),(330,11806488200064071442464),(331,314470018906806646047871598609),(340,277330607474187983474303238160),(347,309519165997544756919495245870),(349,633883637721715641268445642897),(358,4464580473187998277652),(359,9408924972109419520162),(365,1396180759832092691),(371,837771247731761301),(374,1387141674136010772),(375,93091900318791571029205033),(378,2576175540341064627155384631164976),(388,1396149973036613654),(389,11437445232199360462895),(392,11437512780696078565398),(397,140754200043703),(407,16711688375),(420,1270082716897075218),(421,126035017979635242799349786),(424,86871082803233),(426,591805161882311353947127013526),(428,1148524020133961878),(429,124258908332187),(430,77075699505508196780597405),(436,14020088509750529450013),(442,419247152002633912475140212972383449022470),(447,9408708773486366310557),(448,1000352270494138392211066683424),(450,15503532165),(451,869298644079460514),(453,1085469776657326242),(454,140203907580111),(455,16980123831),(459,1842008532686258180),(460,136349911539740),(461,9298023808193998979227),(462,1121527164602957950),(480,1139547059999326328),(482,1148524020670759074),(486,1153061706232504495),(488,860288145685758111),(489,1148522920622260386),(490,8523395679379461947524),(495,7748447747163028619411),(496,76773578771606326192816276),(504,7748766872050815134043690043424806),(515,9445602261084029599901),(516,14429692052),(517,69521425950599287018160262),(518,13208440776058102145091),(519,11437661434118532382758),(520,923324245609709713),(521,887298196832829572),(522,896305396087570564),(523,950348591616016516),(524,124804368744580),(528,112713431916677),(536,108203214796074095909396553),(537,108202919607636519910301769),(541,12027664488512367419398),(542,16644636759),(553,963883583378350214),(554,1035941177416278150),(555,1035945575462789254),(556,1035945575865442438),(559,122060489285782),(568,139104395796628),(569,950367285595668612),(570,15053020595190753755202),(572,923326993851793540),(574,9150490359409638965264),(576,132504641634440),(577,119860593524899),(578,933444573054567718107344601165),(581,1396185707164639263),(587,108313439338637),(590,15053034108739421585474),(591,1139523419156750481),(593,13577312602189103489072),(594,13577312604388730724400),(598,9335137990867785326737),(602,8117499742019411763350),(616,72845418376549429549342860),(627,1076486769141743817),(628,1801489334743490578),(643,69822218352273219801628804),(652,569519521387309359252768997510),(660,32039965665507939912482843),(661,127008023060630),(665,1144031961217425494),(667,14765711561),(668,1153060607459180724),(678,16980336836),(686,89464347903048400192700433),(689,2576153250165031459983562205552660),(691,2576128491667288936085707345477676),(713,1148555357825917087),(715,105563720646689),(728,2576158207669025284389225705693222),(730,3300654586388159899674493626128887333768986628),(738,7464206540028564911541265600159783),(743,139104395952316),(744,1121501872546807976),(750,1040455772629491847),(754,8486403092796035375156),(764,11363739315200122454036),(766,38387859407305049750503455),(767,1035941177416278159),(768,1396220893684228149),(769,1144052860663316666),(773,33853944816841031409844268),(774,37480722275684918933962796),(778,1153061709319905485),(779,11363716799951167463444),(781,968387732828512418),(782,115457101795695841719476255),(784,1135039063399170220),(787,279808000370424893023302664236),(793,277332120402588641210264829996),(796,14631420101),(803,1080995317645164718),(804,1144046262788145326),(805,1144045712428351662),(810,262474118076930293647676858374),(819,1153054011731607725),(820,140754468380829),(826,314472437607126708736328433696),(830,1720444882952806462),(837,16980263108),(864,16980189332),(870,14093884494345342009403),(873,65894390196802672043245680),(877,1144045712428294318),(879,7181353014),(882,1711436585126035516),(884,140202430685341),(887,8486484173537817460935),(888,140204713017564),(890,139104999809212),(891,110514073116808),(894,933445177517486532621052477519),(897,1720444884026638398),(898,38387453479834795660148768),(900,1157563659545469103),(901,1153061707105099984),(908,8744680027829260558468),(911,1153039715999678609),(912,17114800369),(914,299617156655956188533887336477),(918,76775645023140106882039943),(920,828762940978290711),(924,4503148070054836992469201363058833),(928,1751936540138848260),(929,1396185707164516383),(930,1787965337157812228),(931,9445602263833815408807),(932,1751958533056086060),(933,3318039),(934,6789226077373397647508),(935,3514711),(936,126035128903311657187844116),(937,1769972931565568044),(938,3514653),(939,3547445),(940,314473344264642967556929617951),(941,14352044320389790793794),(942,3318029),(943,98967322140813),(944,14942340130748496445506),(945,262470492037476332793191841836),(948,3449113),(949,3514649),(950,3547417),(951,440756830163169145189180882972),(952,3318043),(953,3416349),(954,103366442524819),(955,3547421),(956,3383583),(957,1040452474161930388),(958,3547423),(960,3252517),(961,864795044384989340),(962,3186983),(964,3252519),(967,14430011540),(968,3481897),(969,3547433),(970,1787978535861379090),(971,16980304068),(972,1783483730447679532),(973,126035018231867610875183154),(974,1819512527466643500),(975,1842030525603495980),(976,130568490055422470280331314),(977,633902377990552206066352316566),(979,1679523),(980,139652808818716),(981,37783212016539602115731488),(983,2150190453584585897409895756611588),(984,1441220604597764125),(986,3137847),(989,3547447),(990,3252551),(992,257511175503540295367743766536),(997,3547457),(998,14161617060),(1000,3285353),(1001,3318087),(1002,1035937876733272169),(1003,3449161),(1004,1144046262788145329),(1005,3318097),(1006,262472003637517751443241058334),(1007,3318105),(1008,120960910508238),(1009,756685010740740136),(1010,900800198816596040),(1011,864771401797632064),(1013,869294245227544712),(1014,75262384554053699334561942),(1015,1148544913740849359),(1016,1134987379439861884),(1017,1143994578694602878),(1019,122060220809351),(1021,1080944183911415920),(1022,963850593599782998),(1023,819735405523927094),(1024,1035947774888738918),(1025,172884213875445638383925584918761343156265),(1027,16980263060),(1028,3481959),(1032,810728206269186100),(1033,77380661380295732351074477),(1034,11843381719552337100862),(1035,657604719426961424),(1036,11806488233050628382752),(1038,1121518367771467933),(1039,2393604140929220610521119093817382),(1040,3481969),(1041,8523251547150365327510),(1042,122060220588191),(1043,140752254001312),(1044,114855184725738376880095292),(1045,299617157098853693286259228704),(1046,140204713033950),(1047,1134992872366907445),(1050,1715937986401435752),(1051,132506319429833),(1054,6198813155830516449320),(1055,52292129844540398049067155),(1057,14093884498192089227295),(1058,16174882952),(1059,10920981438529343397926),(1060,15790975927630359339028),(1062,11437512786193771044895),(1063,1117012568181407864),(1067,14765162643),(1069,702640711069343772),(1070,7342659925882862485639),(1071,9408924967162623557777),(1072,132504641142917),(1076,140754468692183),(1077,8818579612809165349060),(1078,13490069640),(1087,140202699489415),(1093,93696437024583479422476329),(1102,591805162583386717836973244550),(1108,1153060606586691772),(1109,711649014467035166),(1113,1157563659410440304),(1118,1153042464376094865),(1120,7261870196599025378302320429162534),(1122,108210298305266000844955695),(1124,132504641609885),(1125,896315842521899142),(1126,1062973768954380456),(1127,299617157098853693286393544736),(1128,59488916131983744046680402108340305926),(1129,8117513257767505510534),(1130,9482775003198496850098),(1132,117659958976631),(1134,9408965504507206557855),(1135,631419243840446821342454792354),(1136,1148536116573946006),(1137,314474553411877577905983103007),(1138,8855473082259450224692),(1139,9445818455309036028061),(1141,140204511338655),(1143,9408771818932743168154),(1145,38385793119740276307787798),(1151,1144014365272825887),(1156,7932987261437885997188),(1164,130857387352239),(1169,118211459932317),(1175,905322490275201040),(1176,810733703222796349),(1181,14093884494345342033979),(1187,1153054010657964239),(1192,999920077045498001),(1198,4686036011203483729982),(1200,7379517371482253041727),(1202,287221736372624968617094840352),(1203,1396180210076278806),(1204,14020088509751603486811),(1205,11363757365882650009629),(1206,13208949690512576405571),(1207,127008022716563),(1209,1116972980930379896),(1210,8191075032088595030158),(1211,314474552304843223513463783446),(1213,1787965339640979460),(1217,14020088509751603191861),(1224,981902380337037398),(1229,2576175538828136249009048058765332),(1230,855784546662424726),(1235,15839584457),(1236,2150158270771006118243477641109550),(1238,314474553374993101358482817084),(1239,120410483196063),(1240,89464680079540369936924708),(1242,14093884498193834369118),(1244,15235514564),(1249,11806208974138932191261),(1250,828761848849604741),(1251,855785096552554646),(1252,6936804533563372576901),(1253,14093884498194169839678),(1254,14093884498192558907423),(1255,9445818460256972906672),(1256,139102919516314),(1257,1148536116574019782),(1258,7261870196598804012851693875413014),(1259,3383607),(1260,756683909819277361),(1261,3416445),(1262,111225861386506744799698991),(1263,14093884498193834369086),(1264,1153061708313116883),(1265,127008291610825),(1266,544759509646406076895413289100),(1267,11437535333329435811862),(1268,1004414879169675294),(1269,900806792731754519),(1270,16846127252),(1271,11437512784544503603222),(1272,8523395679382683246727),(1273,101167352012950),(1274,3383679),(1275,118211393167510),(1276,115462211010693),(1277,115462211281029),(1278,11363716799950764785693),(1279,16711590057),(1280,141303955292224),(1281,1720444884026613847),(1282,120959433744517),(1283,1116981226327506974),(1284,3121473),(1285,140204712886460),(1286,8191070525740255682702),(1287,3121461),(1288,111225640025578959729721392),(1289,2548021),(1290,9445881521099398504638),(1291,9408668240540568117398),(1292,1040455773166575782),(1293,990905728213704849),(1294,118211594150038),(1295,14094541001),(1296,999917328266420359),(1297,130857387614409),(1298,7674714826158011170952),(1299,3137857),(1300,2629943),(1301,127007955943587),(1302,119860794826887),(1303,120960038019220),(1304,1153054010523590816),(1305,594277717045934274598132768918),(1306,1080990367828877417),(1307,8781690634856899731607),(1308,631407152995754114171500994708),(1309,9445872513898734166197),(1310,138003139313814),(1311,14765711508),(1312,139654620700759),(1313,16979828883),(1314,299617157098853683939135225864),(1315,112713432350856),(1316,3416373),(1317,968389382095683719),(1318,6641535013599545688116),(1319,1724914395571945504),(1320,11806425149670160670752),(1321,118210789007510),(1322,8117414157133750182035),(1323,119860794368133),(1324,869298094457921700),(1325,10921215660898096906281),(1326,999911830708289693),(1327,3383655),(1328,1080956279209861169),(1329,1153060607727632589),(1330,17114833084),(1331,67103463383179566070808718),(1332,1144046262788087982),(1333,1085498366040219824),(1334,314474553079777614144353992736),(1335,101166009729078),(1336,62870046294216368882516103),(1337,11400650854583918886972),(1338,309521886338902304169849552916),(1339,139652339056713),(1340,38388006850631808615448607),(1341,14094508180),(1342,53174333027223593664052744058267050016),(1343,421967749342159459622661963987299036446724),(1344,1080990367828746281),(1345,14429618309),(1346,2576175539735826751410799137669158),(1347,124258841370820),(1348,15168315597),(1349,14765670605),(1350,11437553318590417354790),(1351,11363739317949035880468),(1352,38385793119740276106379296),(1353,314474553190408538990710325280),(1354,257509664014224383754369138696),(1355,1148548762098712766),(1356,1080983771162443888),(1357,15168250020),(1358,1017933926738911410),(1359,11474437830878757224508),(1360,11843372712352948125756),(1361,11806488200064138477599),(1362,38386863053417298511839264),(1363,828762948898234525),(1364,1135039062660972740),(1365,3449129),(1366,115461875015701),(1367,1135039062660972677),(1368,11363716799950899028004),(1369,15385147574505182167100),(1370,828762948898160788),(1371,139103389196489),(1372,11437512784544503603238),(1373,62871706505693199774892168),(1374,11437553318590417379366),(1375,14020097521899533074524),(1376,1139534965237235890),(1377,14020097521899197399100),(1378,8892199939423438389405),(1379,2089209),(1380,314474552304843223513463832608),(1381,287221736446443471758726299680),(1382,287221736446443471758726266900),(1383,9408924972108614131874),(1384,1148555905367113890),(1385,309521886338974364513270726688),(1386,37783433354935644281241632),(1387,140202431144134),(1388,38388006967726499579748405),(1389,93091567993669817861308421),(1390,277331515939624790701357154348),(1391,2576165636215955190222519139557405),(1392,846777347407683748),(1393,8043721780620946448424),(1394,963860487056572488),(1395,8523296573793340145704),(1396,828761849185075333),(1397,851279847053607069),(1398,1121513960731230248),(1399,14094540996),(1400,14093884496544566927422),(1401,828761849185280148),(1402,1121499673590669476),(1403,1121500773102297238),(1404,139103388934313),(1405,963849490866184201),(1406,886400735277397600362601693191),(1407,7527167902863620022422),(1408,77380661434356521609183406),(1409,14093623317),(1410,15167946885),(1411,96725429056282854917668884),(1412,72845455256526777146785932),(1413,14093884496544566927454),(1414,14765236357),(1415,936859236565573641),(1416,14765670601),(1417,762637562868388334203147034674),(1418,137454121574547),(1419,1724914395572043808),(1420,66499000599473590939918484),(1421,1017926228882333860),(1422,1121523315976626311),(1423,14899929238),(1424,14020088513050473570349),(1425,1441187618913329169),(1426,7084252354570109820981),(1427,314474553079800153585719427120),(1428,35062058781549237465686036),(1429,19647332212727234408218646),(1430,140754199961781),(1431,990910129481449631),(1432,16712081592),(1433,76775644847480476873851038),(1434,14429708438),(1435,15503769766),(1436,117658348609669),(1437,66497856833787026402869393),(1438,108203214782563847118413862),(1439,5192891141994123632034088530215056),(1440,118211594543302),(1441,14698602694),(1442,8377402724799867251619418779992086),(1443,9150553435095270719608),(1444,1148555358362935479),(1445,1144050653183565944),(1446,109960826789897),(1447,869298643609600157),(1448,1153061709118161055),(1449,896317493198864519),(1450,115461677007078480159907902),(1451,17114521750),(1452,14093884498192089145375),(1453,633883637574137181230851162269),(1454,886403456061535570322036416582),(1455,140751247319200),(1456,1153060606586724512),(1457,1153054010657857696),(1458,1153039716066787487),(1459,1153054010188095648),(1460,1153054011731550384),(1461,15235391689),(1462,9408708773487305965734),(1463,5131994375935777747448446611333268),(1464,1035937873579024425),(1465,131957436235919),(1466,1153060609606951100),(1467,127008760733831),(1468,101167217672325),(1469,118211594215559),(1470,7416383839136319127688),(1471,1080973873006977129),(1472,14093884496542821785631),(1473,1076461478293684399),(1474,828762948898250902),(1475,9445818464105330745520),(1476,1153042465517248672),(1477,16711606453),(1478,1076480171736342663),(1479,111225861386506744800010288),(1480,1080943079768596521),(1481,77075810226509984157679766),(1482,8855301943827497287845),(1483,16711606441),(1484,9408924972108614082722),(1485,136352864600151),(1486,8855337954475728314409),(1487,120960373399709),(1488,999920077045473425),(1489,1135011022027219100),(1490,15973802182),(1491,8855301925678172479529),(1492,14093884498194169970750),(1493,9297978754048064987190),(1494,77380661380303427791585442),(1495,9298194926832661831741),(1496,9298059818841827450941),(1497,120960373563540),(1498,14899929223),(1499,1080973869852729385),(1500,138004548583588),(1501,14765744276),(1502,1144034165945630846),(1503,4686022490505305563183),(1504,9298240001318218727588),(1505,869299193969549462),(1506,11437512784544503603231),(1507,122060220588179),(1508,14020088509750529458235),(1509,9150553421901131186296),(1510,14093884496544902029359),(1511,14765744324),(1512,74960485212607560323203220),(1513,828759099802173573),(1514,1040447525889581191),(1515,9445881516150924902576),(1516,16980304073),(1517,119860861976781),(1518,8744747577974843482260),(1519,32039965719552235623956508),(1520,120960709066900),(1521,1085494518957400239),(1522,120960708944029),(1523,108312969494662),(1524,2535600817613557656686692804059165),(1525,65894390187793823386845316),(1526,74961592138865116760277112),(1527,968389382095954055),(1528,549710364806472495737670254724),(1529,1040455773166313607),(1530,15237582613718174720022),(1531,8892199938873414262946),(1532,89464348038150891455676424),(1533,127008492937417),(1534,9150670547930928717944),(1535,314474553190408538990576066592),(1536,1135039062996517060),(1537,14093884496544365264951),(1538,13490167956),(1539,1932061833804546056),(1540,1085473625552068770),(1541,72845455265533976401526924),(1542,981900181313749064),(1543,11474167580812160262173),(1544,292173496529775496914805170198),(1545,118210990350469),(1546,968389382498754719),(1547,8523413684433464918150),(1548,114362699792517),(1549,255035295425001063863829135382),(1550,115461875736723),(1551,2109625634075198725154377962881032),(1552,1080995317645164735),(1553,7674750867053080649861),(1554,1144052860663341242),(1555,13758783636),(1556,1035949974515990728),(1557,14093884498194169970782),(1558,72845455265533977341075596),(1559,6789217068525882196125),(1560,114362699284551),(1561,963857187447693335),(1562,1144046262788169902),(1563,828759099801927813),(1564,77380144655278989490167977),(1565,59489565169092874325779411905010057288),(1566,990906280721301637),(1567,4686036011203080994878),(1568,1022576860013929463193266626622),(1569,65894242622850078675615876),(1570,1396151622304055327),(1571,1148554810150936802),(1572,14020088513050138124341),(1573,7748560361895811629207),(1574,14905541226988472623148),(1575,16980582584),(1576,17114800312),(1577,1035950524204638342),(1578,139105000104156),(1579,16980148372),(1580,1153054009718317232),(1581,76473302838228012242469020),(1582,1153060609606557853),(1583,7342560826347343609896),(1584,8486466154740724072582),(1585,14093884491596093440062),(1586,11363865452273706901540),(1587,6198786132583686111272),(1588,132506319233197),(1589,1153042465584054431),(1590,130857387704455),(1591,15839584420),(1592,15839584452),(1593,101167217918085),(1594,108203399286036679835312166),(1595,14765596820),(1596,815243901531111464),(1597,127006882062471),(1598,124826276857169123925016614),(1599,69520245219352135872135336),(1600,14765711556),(1601,828761849185149061),(1602,1035925232349929606),(1603,569509848836932696514374058118),(1604,140754468831420),(1605,1153054011597332656),(1606,118210789040263),(1607,11437445230550092947487),(1608,3088695),(1609,137454457340082),(1610,14094540948),(1611,117660630065216),(1612,14765670533),(1613,140752387833937),(1614,11806208971389683367967),(1615,121509860581523),(1616,1153054010657964233),(1617,15503794340),(1618,120959769223301),(1619,120960373203077),(1620,89464975227449398050234376),(1621,13490094227),(1622,10920940892388331929617),(1623,8228238763155584000133),(1624,15839338660),(1625,1148544913740783817),(1626,7637807826662960914582),(1627,9445881521099398504670),(1628,14430052500),(1629,4462669916623847844076646281920645),(1630,15503753380),(1631,1153061708312993982),(1632,1153061708514320574),(1633,990906281123643551),(1634,11806488200064943972400),(1635,8191322731717166416004),(1636,16980304005),(1637,2150190453584401461496005454520324),(1638,9445881521099398504667),(1639,118211594543254),(1640,1148538865957093530),(1641,1153061708312854687),(1642,1153035314799042705),(1643,10920940906132697063460),(1644,292173496603584993957834391574),(1645,14093884498192558989367),(1646,1153061707104641181),(1647,2040049),(1648,1035941177416278183),(1649,2040001),(1650,14093884498194371297374),(1651,77380661420845722727334094),(1652,117661166936150),(1653,13758922900),(1654,14020097521899197530172),(1655,11363757332347545362452),(1656,93091568047714663261249556),(1657,1085481323140251784),(1658,15385120549605124513812),(1659,1148554257374634104),(1660,108203214755541699262930991),(1661,348489191385846118302980837260211961217184),(1662,71946858883413538964472055771764768809),(1663,631418940022481845457115127958),(1664,1148550410895876241),(1665,13960290502),(1666,14430101702),(1667,89464680084053315413131272),(1668,1040455772025577607),(1669,7121271975400583823510),(1670,11363487112520941248532),(1671,14093884491595489198127),(1672,139104395755684),(1673,14610298723676822274079),(1674,1035923583082487951),(1675,104465954168995),(1676,9445881521097921798327),(1677,89464532510091380156342280),(1678,37783470270965980770877486),(1679,11806479192865823432752),(1680,981897982156111924),(1681,7010591510957521100935),(1682,1000352269977598010409483690016),(1683,981897982156128310),(1684,1135026966690889852),(1685,1135026966892191868),(1686,1144034166146932862),(1687,106113676853276),(1688,88521222651934),(1689,132506319167657),(1690,981897982156013608),(1691,869299743725289634),(1692,14020088505352482988085),(1693,940927521757207821935511511076),(1694,521331861267616592092728403237966515945478),(1695,1153043565163176137),(1696,6198808639032118452264),(1697,101167217795220),(1698,103366375415977),(1699,74959267587872811111186552),(1700,6641507992001781465140),(1701,5192893615154893952986959507366057),(1702,314474553079777614144354091049),(1703,115457101795695841719599151),(1704,963857191810539654),(1705,810733704968315012),(1706,127007083225174),(1707,9150409306713055330424),(1708,9372026980363782176934),(1709,1040455771018829895),(1710,594283460661206683532781674650),(1711,1085494518957334694),(1712,1117014217448464504),(1713,1117012568382251128),(1714,1117015316825890936),(1715,900799095143669793),(1716,15348222528170928521238),(1717,990905730965176479),(1718,140204712976591),(1719,132504910110884),(1720,1148554259388268664),(1721,1135039061654339780),(1722,60150848751903525773131908),(1723,1153043565163159753),(1724,2150098845719631791801134055735300),(1725,1153054010523623584),(1726,9445818463005617758384),(1727,13872514559911377379369),(1728,126456051982423),(1729,6247705149968904236928393518678020),(1730,108203214782563847118569523),(1731,111225861422538290866479152),(1732,5192866369290580309388714533339304),(1733,124258304303237),(1734,1040455772025315463),(1735,1080990367829262441),(1736,9371770235597569949822),(1737,981897982156275784),(1738,1153061706299728032),(1739,8892168410377017901201),(1740,2150098845719558045365482201071620),(1741,1153060607593357500),(1742,7674638254518985408648),(1743,7084410015749225414812),(1744,11437553330685716389941),(1745,140203236188335),(1746,1130507972356915350),(1747,65894058146376852752597022),(1748,124809201172684),(1749,129756533653668),(1750,8855473082259047522356),(1751,14093884491596093415511),(1752,1139547608345149512),(1753,65894242622850079749456006),(1754,999920077448151185),(1755,15168405637),(1756,1646755),(1757,9335169504513593180193),(1758,7637807818416556523665),(1759,15503794213),(1760,108203214755541696914022447),(1761,114362699776135),(1762,9408843898519966613556),(1763,117659824758836),(1764,999911827889692817),(1765,14899929286),(1766,114855037223830736656498795),(1767,14832746693),(1768,32947139713126520039424028),(1769,122060220801231),(1770,1933475),(1771,132506654990534),(1772,21103746043025966491407435462085197854),(1773,1035942826683719814),(1774,42539961369036512771165799168691290246),(1775,9187559539626686660774),(1776,1153043564424962208),(1777,900800198816596089),(1778,140752388317344),(1779,140752186957984)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2543418,get4 s2543418 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2543418 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37a6153819f07d9 0x236a5f2c55517c9 0x151c2414deb8a3e 0xf2c38a4ded8aa2) (w 0x15f422a8ddd0972 0x137c5974ddd8e56 0x177c312895c9bdf 0x37ce042846a9be3)) (q (w 0x37d6169836f19b1 0x104c20c864d1551 0x106636e81c308f2 0x25ca3f8c68b0fe1) (w 0xa2c3244df78a42 0x59a6fcc5d90baa 0x155427d4dfb8132 0x104c20c87f09bfb))) (q (q (w 0x10ca20cc1c3082e 0x146c4b944338c4a 0x1fc62bd87f68a37 0x29e26ffc5750fed) (w 0x1c740ad4e01832e 0x2a1e5438aa89c07 0x12440f0803108d1 0x11a655485b704ca)) (q (w 0x1e7c15b837b0dc1 0xa6c68d86e09c0b 0x1745b6429b86f6 0xdee16e832706b2) (w 0x106266ec72319b9 0x7c68dca99002a 0x29c2703c4d3145a 0x296c2df4e0980fa)))) (q (q (q (w 0x1b94302842308de 0x1f143e389db1556 0x26ec15185e314a2 0x296e35c89110e6e) (w 0x382e3e289db0dc9 0x66c2208a5b1349 0x226c6968bbd06e6 0x14fc2aa85470aa2)) (q (w 0x1b945048a5094b7 0x34ea706c3730336 0x169a69dca4913b6 0x136c5de4e0f8aaa) (w 0x36443f64e11899e 0x75449547ed91ea 0xbe435f89be9b23 0x38562258dd69c27))) (q (q (w 0x330a70bc51d1315 0x5ac0a486391c22 0x21ec2aa80fd0a06 0x65c0cf889b1176) (w 0x2562661c18d0336 0x1192661ccc3046a 0x31dc211859f14b6 0xbec0bc86b91382)) (q (w 0x386611a89590d7e 0x98c04f8e110b49 0x140c519814902fe 0x6942aa816b02de) (w 0x23fc1b988bb1136 0x1f241f58a510742 0xa8c2f782210f22 0x1ae44e087371376))))) (q (q (q (q (w 0x1afc19582fb02f2 0x256470c898b00f2 0x24447098cc3046a 0x71447a892b1b22) (w 0x4cc528409f937e 0x1e4452487c905da 0x17bc1b782210f1a 0x25644dd89c10546)) (q (w 0x1e439d87370e5e 0x5fe48881c50d72 0x98e21184731621 0x340a3c6cc770076) (w 0x27042a38d2d14b6 0x5fc4c5878d0aa6 0x338c4ac417f85d2 0x7ac188417f82fe))) (q (q (w 0x2812661c11114b7 0x108c2394a05807e 0x5fe0bf89be9a5b 0x2d3a6c8c6110b6d) (w 0x34b453d42af855e 0x26c615189b09a5b 0x384e34f836f1595 0x384a70cc2a31a3d)) (q (w 0x23fe4a188ff05a6 0x2564709c3390d7d 0x1fcc07a883e9c37 0x386c0bf407b80f6) (w 0x2cbc53b483f937e 0x2cbe436898b0aaa 0x37fc0c386011331 0x13f407a87f30152)))) (q (q (q (w 0x166c70884ed0292 0x275c35f822d165e 0x1fb44a18ab10f4a 0x270403d869f06de) (w 0x21ec2aa872f140a 0x6340cd819f1136 0x37fc4cc407b838a 0x28cc06887f30a3a)) (q (w 0x384427684fb09fa 0x69c39b88f50b3e 0x1fcc24d81f68c03 0x2cbc05480a1092e) (w 0x262c30080c70192 0x21ec0e881a710da 0x29241d087c51bd2 0x250c1698ab11596))) (q (q (w 0x714198822d0452 0x1a7c39b89bb00f6 0x1ae439789c106de 0x13fa03dc6bf03ae) (w 0xfe275803f0076 0x27c0bf807b107d 0x5e44df407b937e 0x65c5cb88fe83ef)) (q (w 0x7dc4e08e1312b2 0x22ec0bf89bf038a 0x92a03dc09f00f6 0x2aa204fcd0b05c6) (w 0x6dc5de417f8aa2 0x14dc2758a1f0a8e 0x7dc290898a83ef 0x1bba114c07b03ef)))))) (q (q (q (q (q (w 0x169c2d585470aa2 0x14b425b86388937 0x180627583d50a2a 0x1bbe2ea84bd0a21) (w 0x1fb625c84bd0a2d 0x305a41fc07917f1 0x112c5a0486d9b1a 0x28ce2a3801491ff)) (q (w 0x59a565c5511af5 0xbb2597c0d101b2 0x5425a0c0ef06f2 0x13bc60e41518a62) (w 0x2ef62f88cd68a63 0x1ec114851f1331 0x5a41cd816e80f7 0xe6e3428aa08453))) (q (q (w 0x6761b9819d07d9 0x7a222fc57508bd 0x20ec419875713b6 0x2a862c4863883d3) (w 0x13f25fcc4450439 0x1a4c2dd4c178a9e 0x169260ec42314f6 0x3dc27e4cd78aaa)) (q (w 0x9341764d0b89de 0x16cc1ce4d7b849e 0x66c0778acc873b 0x1a7c1d68d8d85a6) (w 0x1c9c5eb4e1186e6 0x32646a9845e97af 0x386e278854709fa 0x526bec6191af9)))) (q (q (q (w 0x246a5f5cbeb087e 0x19342f58dad17f6 0x246c651891e9c3b 0x2c1270fc5ef0bc6) (w 0x38862f0891f0b66 0x14440928c151895 0x1afc19888c3163e 0x246c212800f0022)) (q (w 0x3056275803f1c42 0x3054235852d17d5 0x1094041846f091e 0x326401f8e211236) (w 0x348260ac4eb1186 0x12c629684b1091e 0x2fac11684991961 0x14b4258846508de))) (q (q (w 0x1afc27588c309f6 0x34465c452d8846 0x230c5da8b1f198e 0x108c1328c709c43) (w 0x178c70f891f03c2 0x14b6710852d11ee 0x922675c42919d5 0x151c6904e1f875a)) (q (w 0x136c2678d209c43 0x178c59e8a8c9c47 0x2a3631286a903d6 0x32ee23d85591975) (w 0x2a4a05bc28f016d 0x2cfc388428f8766 0x2cfe146824a8e23 0x78c2178a530649))))) (q (q (q (q (w 0x16c2529c5c90b8e 0x178c35483ad03d6 0x38960bc89288b63 0x331a713cb37123d) (w 0x38a61ea811f0232 0x244a715c00f0201 0x4b44604e2d875a 0x147448e48c18f76)) (q (w 0x2a8e0cb8aa29c5f 0xf4466381dd0b71 0x2bfc6908693089a 0x117c226c5130a2e) (w 0x2a8c45181210012 0x2f1c3e587b11106 0x244c30288590986 0x16c459389b505ea))) (q (q (w 0x19344728e251186 0xa8c48f85e30d52 0x149422642f591ee 0x1f745e381210012) (w 0x244c30286070986 0x2a3432b86590946 0x214c42a812d1042 0x389449089171186)) (q (w 0x178c32688e50a0a 0xbd447b82a3123e 0x2974670444d9146 0x1a5c57f84bb064a) (w 0x48428985170312 0x6941d083ad1226 0x21643dd844c8a4b 0x247c712852513be)))) (q (q (q (w 0x1504561444d9146 0x128c33b86070fba 0x20840908a530cae 0x244c1d08a5f13b6) (w 0x9243e187c50f92 0x220c49887b11c3e 0x248448b88a3089a 0x193447285051c4a)) (q (w 0xa8c48f85e30d52 0x29b2124c2f511ee 0xa8c12481970766 0x92647b891f1c4a) (w 0x19c43378267167d 0x27d458542f5869a 0x14962288c8c889b 0x32b22d8cbf70801))) (q (q (w 0x163c55042a5854a 0x216446088528cef 0x2c7a460c6ad0dfe 0xa7432d49318206) (w 0xabc15d429d8bde 0x338c49342af96b6 0x294e26a8c588577 0x14dc0a08a1f1c41)) (q (w 0x2f6c690414189d6 0x117c06884fc94bb 0xe144088a5d0a8e 0x16cc47f88f717e6) (w 0x50448d85e50be2 0x14d434c414189d6 0x14d606880d50a26 0x14bc30080db0d31))))))) (q (q (q (q (q (q (w 0x13ac29a84fd09fe 0x15d452e40db8b66 0x36b470e88ff0a5f 0x5062758141124a) (w 0x37fc27e8c991a91 0x23fc52e854708be 0x4406d453589d6 0x2b5c13a84548bcb)) (q (w 0x2a8641a8abe8c03 0x1d1205bc4bf016d 0x3002035c07100d6 0x357438b4aff8846) (w 0x274e4f089d2964f 0x123c69084c90449 0x12c46e98e20844b 0x151c11244b1891e))) (q (q (w 0x274a112c4b1123a 0x300a258c4b3095e 0x108c6b94b3f875a 0x18146584b5b94f6) (w 0x11fc2ba8c2897ef 0x246c2e08e2f1807 0x30a627682251622 0x26b634d86a11359)) (q (w 0x371a62cc5b3123d 0x1b74712892717b2 0x279e4f38b3e97b3 0x1452646c5b317e5) (w 0x46c190451588a2 0x3d45d94cad85ca 0x13ac5254bb389de 0x5060a08c3e9497)))) (q (q (q (w 0x9bc3ce87df0a45 0xfa41f5881906e2 0x2fd442c87c30efa 0xaec48a819719b6) (w 0x141449083bb0282 0x2fbc4898bd91252 0x292c08f88a30206 0x13ac48d87f70aca)) (q (w 0x119c11284fa8283 0x5044958dc5083a 0x111c52580510fee 0x14ba0a0c4eb1236) (w 0x1554586426f8af6 0x14be65c891a8a47 0x178460a852d1235 0x4b418686870b8e))) (q (q (w 0x2cfc42c88530f76 0x40c5cb8913075a 0x144458f8249085e 0x249448a86c509d6) (w 0x239471286b50576 0x9bc29a891f0d52 0x3ec526424989d6 0x2c7c068841484df)) (q (w 0x922296cdcb176a 0x3482124c6b90e6e 0x148429745358aa2 0x2972297c249124e) (w 0x1df623d847709d6 0x308a3efc0171c55 0x27dc2648d53007a 0x3484290891b17d6))))) (q (q (q (q (w 0x14bc12489271186 0x54c70d81530efa 0x9bc29081408efb 0x249c297877d1106) (w 0x1a6c67641418492 0x1df636a8ce68a5f 0x1852472c42d17c1 0x14b451f46158e36)) (q (w 0x169238dc4eb1932 0x151c29a491f8356 0x354c017846e8a6b 0x2faa4fbccb90846) (w 0x8944fb855f0a9e 0x144428988c30e36 0x2b1c49348c389d6 0x24ac461891b0a42))) (q (q (w 0x1a0440f48c38282 0x1ac41d686251182 0x27de1468648903f 0x32f2525c3ad07d5) (w 0x89c11685d908c2 0x12243b044618b66 0x1b84371856b189a 0x212c5018c2b0dfe)) (q (w 0x1aac3d2875713ea 0x1b5c1c54a038d8a 0xa021c5c66f0e1e 0x3822140c34d04b6) (w 0x2904299434d89ae 0x2906077888e8a67 0x41608281091af1 0x4261d783a50e91)))) (q (q (q (w 0xebe0d585551179 0xf7a45ec4491a11 0xf7e16e82ff0632 0x81c48c828d0649) (w 0x7c41b8452851b 0xc9425c8a690236 0x1b6400b85d90bae 0x13bc34c8ad106ae)) (q (w 0x91c00e85b305ba 0x3dc1ef46d98486 0x1a641ad83530db2 0xd6e16e85b309de) (w 0x99c1efc0f70605 0x81c12581db0b72 0xd6c00e82dd0b66 0x16e430989f6840f))) (q (q (w 0x1a6412582fb0e1a 0x35c14683250642 0xd6c00e82dd01a2 0x81c2eb85d90972) (w 0x99c18140d78b66 0x7a309c1db0b72 0x234a368cab70da2 0x114c34c86d1184a)) (q (w 0x368c146811b01ba 0x12e406b86130496 0xd6c10385d90bae 0xb742d98017003a) (w 0x81e6dc8a2a81af 0x13b431c8d910035 0x17c19283570d32 0x92c16e85d308a6)))))) (q (q (q (q (q (w 0x81c2d98be318d2 0x2c1420943578c6e 0x2cb428d435b8b76 0x77c3fe87e50cba) (w 0xd5c2ec820b06b6 0x16dc10385b301ae 0x1764105835b17ce 0x81c06b85b306ae)) (q (w 0x10540ef835a86af 0x16cc2eb85d50416 0x1fea28dc20701ae 0xd6c0ef86378832) (w 0x184c27b85ba8da3 0x1c341e9869903b6 0x17c146832514d2 0x16cc368820b0bb2))) (q (q (w 0x146c10380d705ba 0x16dc32f8464851b 0x22f46c58423082a 0x81c28d828d06ae) (w 0x1b42103c0d70b66 0x11142118d55043a 0x141406b85b3117a 0x2cb46fb428d840e)) (q (w 0x1f942db85d50cba 0x1b440ef8be7082a 0xa342d980d706b6 0x2cb429088ec81af) (w 0x375446b85d70cba 0x35c0df81c311d2 0x342206bc28d0b66 0x81c06b828d88a2)))) (q (q (q (w 0x70c47440d78b66 0x81e2788ac08387 0x28321abc4db1b39 0x26521adc1490af2) (w 0x2ba46ba451b99d2 0xc0a32ec2dd195a 0x33a21c9c1db0726 0x2c8c43a465f8a3e)) (q (w 0x146a36cc90b12a6 0x11fc324470d887a 0x341c4c947fb8c06 0x76c58d48d79206) (w 0xe1c0ed8a5891d3 0x15bc38249199a6e 0x27de0cb887c8adf 0x283607980f90c6d))) (q (q (w 0x2d3410f8b91174d 0x2bc26780c29457 0x296631c85b6949b 0x309c27d855f0fbd) (w 0x153c3ef455f8d2e 0x297627684ff09f6 0x18e452c87191979 0x1c8c59647198b66)) (q (w 0x151c2a88d349583 0x107426a846e95d3 0x16dc0ea8c589637 0x1c7a596c4231962) (w 0x3244184471f835e 0x1a9c34d83bb0d6e 0xbfc17084189723 0x217a5d3c30503be))))) (q (q (q (q (w 0x4bc1f4485f8356 0xc340fa830e97c7 0x151c2a8884e83eb 0x51e0a3818697df) (w 0xf32299c6b50a65 0x95c04a43cd8e56 0x20962bf8824812b 0x9ba60ac5771c05)) (q (w 0x69c6de426f81fa 0x31662a88d769847 0x2de2256c55b0959 0x1b5468c4b7981fe) (w 0x260e34f89829923 0x37ba278c4f11bfd 0x1ab41204ce1834e 0x12c62c684b08483))) (q (q (w 0x32a48cc3c71231 0x17d430640cb95b2 0xbbe34f82ee8c1b 0x1bba56cc0111975) (w 0x178421946ef8896 0xbd614082f48867 0x18ca2c6c58d13a5 0x350c1f046338bee)) (q (w 0x1ce60d0873887c3 0x31024e9c6b51b61 0x16cc6ef4c418bc2 0x1b4e24186d29977) (w 0x20fa673c69f1a75 0x1a7c471483f8bd2 0x115e6ee845691c7 0x266449a8cc51295)))) (q (q (q (w 0x8a4130816e99d3 0x2f7411442618ebe 0x17d46e642298432 0x1c9c36a8ccc97bb) (w 0x2eb61e98bac999b 0x175a676cb9917ad 0x341e3468ad104fe 0x114c00d805b14cd)) (q (w 0x5240a28d1a80b7 0x38142a28abe94cf 0x11d4362869b056e 0x1b4a2a2c75b0fea) (w 0x2fe470a89e3083e 0x35fc481475b8c9a 0x1b1c29386e28feb 0x5c08d851893c7))) (q (q (w 0x156c1ca816e8a33 0xc9c69b831c957f 0x1a7c1bc89fc97f3 0x28662d98a1893fb) (w 0x6c554844f1bad 0x14c424c84ed082e 0x34262d9850309fe 0x33721a6c09b0699)) (q (w 0x15f43fb4d198aaa 0x151c2a88d929a43 0x32263998c889a77 0x66c1d68b17167d) (w 0x215e07a88569a87 0x2d962bf8de116c9 0x3392605c4e31815 0x15ba254c4a70952)))))))) (q (q (q (q (q (q (q (w 0x9ec2e6456f8766 0x15e46f2427384e6 0x35262bf871a84f7 0x122c4cb857f1171) (w 0x89c2364d559b42 0x262435c85db0b36 0x188c286851d085e 0x318c381867d1346)) (q (w 0x1d3c2b287bb10b2 0x14744c4467d8f72 0x22ce45986b88e9f 0x4441d686bf0cfa) (w 0x147c4de85d10d5a 0x24a46aa830707c6 0x2a2e2a88a8a8cfb 0x15d42bd8d2909d6))) (q (q (w 0x1eb660387ac98c7 0x16aa603c4b10b55 0x22e26aac5a7091e 0x1a1459f4d5d943a) (w 0x1eec42a89e69aeb 0x202e1d6880b1012 0x2b3242ac51d132d 0x66c66c49e785a6)) (q (w 0x40c2aa8899105e 0xb4c4788b1f0e36 0x1ab419b892918c6 0x255c56389c1075a) (w 0x1afc19889410672 0xa9c5254c63921e 0x137c3a74d77833e 0x15540d58d798b4a)))) (q (q (q (w 0xce44ab8cd9105e 0x44419b892905a6 0x250463189970d66 0x367648786bf0662) (w 0x22640c685551af1 0x35dc43c8d9d0336 0x24a46d089d70f86 0x318c4cb83370cfa)) (q (w 0x255c1988941075a 0x19f648786bf0672 0x19f4631cac71381 0x1264638467d9166) (w 0x175c3118b3e9af3 0x368e2a88d289b3b 0xa8c40f86050435 0x178c31281eb0d5a))) (q (q (w 0x207e34985b88437 0x1dec27e84ed1a55 0xc343118d748ef7 0x78c4eb89f50bb6) (w 0x66c1f58b2b0f86 0x155469488990882 0xeb435685470aa2 0x2624088867d0546)) (q (w 0xbec6514d2b8a3a 0xf8c19d8d2b0ef6 0x262433e8213060e 0x86c3db477b8a3a) (w 0x1dec4d181eb0612 0x1dee1d6867d0222 0x34ae081810b1ab9 0x159438d85471b45))))) (q (q (q (q (w 0x268c47f8d2b17ea 0x1f0c4eb8a5f151a 0x2f9444c819b07d6 0xa8c3bd899709d6) (w 0xc1c1f1833b11e2 0x22cc1d6867d0426 0x23023bdc6bf18c6 0x2bbc6944a8d8c4a)) (q (w 0x280435c4aef8c72 0x280418d477b8ef6 0x14b432e431b92ae 0x1f042b281e31b96) (w 0x22e40cb83b30e0a 0x17bc03c88f1104a 0x19f418d82a31312 0x189416e832b18e6))) (q (q (w 0x2b044e080d71346 0x262442a877b1282 0x15ec2ba8d288bdf 0x15546fe871b0852) (w 0x2bba32ec4eb11e2 0x3bc09b8103199e 0x1da432e88991c36 0x22e40cb8aa30f8e)) (q (w 0x2b1c27588251382 0x17bc494874f132e 0xc6c151898900f2 0x22cc33e877b1282) (w 0x19762f18b8e8bdf 0x328c2df89a30c0a 0x292441082ed038a 0x66c52887c50f92)))) (q (q (q (w 0x108c1518899105e 0x37f465284728e9f 0x84c211874f0aaa 0xc6c17488b30cfa) (w 0x2b1c4e0877b1282 0x2e2c712431b8bde 0xc6e3bd89410636 0x226233ec5551949)) (q (w 0x2e2c49480ef180a 0x3942f7877b1282 0x297c4ea431b8636 0x17be41d88310f76) (w 0x1d3e0a4854b0a79 0x1dee27685471621 0x2c9a3a3cba30e8d 0xb2a417c6d50292))) (q (q (w 0x100c12d8711027a 0x1c4a09ec3cb080a 0x24aa12dc6d50b16 0x1c9c65042cb8282) (w 0x676153819c8807 0x2b4a153c0e518ed 0x150433c82d9056e 0x25dc66c862d0c56)) (q (w 0x1b141d681111a86 0x162e0cd83730d56 0x29c7028c4d1a9d 0x1f0c3e289f513b6) (w 0x1b143b084750702 0xe062a0854306e6 0x2e5c3c687cd1621 0x24a448b858b1226)))))) (q (q (q (q (q (w 0x3294131447597b2 0x249c5cb88830aaa 0xec4ba810084c7 0x16fc6818b5b0976) (w 0x168470686050846 0x89429a85510b32 0x98c0a984750a7e 0xa8c48e8e011146)) (q (w 0x1cdc49589250492 0x2f6449486b9158e 0x2e5c47b82bb122a 0x1afc19d8225924e) (w 0x926493851d1236 0x98e31481e70b91 0x1ad415d82130ba1 0xd8c16c8cd888eb))) (q (q (w 0x18144ef8b2c86c7 0x19e43e18ad313ea 0xaec48a8cd907d2 0x14d671286c50d6a) (w 0xc246a789df0ca9 0x174636289d713ea 0x17443e18d77125d 0x10c03f853506e2)) (q (w 0x155442b8ca50c6e 0x2b1c495858b1106 0x24841b1851d1236 0xaec48a864d122e) (w 0x244c35981110d6a 0xd8e712847511ee 0x137c1a689e90b49 0x228c28e891b0aaa)))) (q (q (q (w 0x17c02e8e26869b 0x1694711835b1852 0x388a23ac0a90aaa 0x11d42d2826f1776) (w 0x1084408426f8aaa 0x27a428e834d1236 0x220c2aa885704de 0x65c0cd88651146)) (q (w 0x24541b1818d033e 0x922137c6b50576 0x9bc35a82bb172e 0x2b1c716892a8493) (w 0x1ad415d8915044a 0x9be5c18c7e844b 0x92428e82251235 0x89466f8924844b))) (q (q (w 0x92615f8d96844b 0x247435c87230595 0x20c2374225844a 0x12442df42bb884e) (w 0x107c5238465045a 0xd36017878e8597 0xd8e27d878d0f99 0x1a4c23980311535)) (q (w 0x1cf40d48a30883f 0x109e04c8b088843 0x371a23ac72b1921 0x50611289270282) (w 0x147c48e857d1185 0x5044958225124e 0x31604d80c48283 0x4f2112c083186d))))) (q (q (q (q (w 0x4f6395837f055e 0x84214ec6090539 0x69466b42af80a6 0x11fc3be437f8b0a) (w 0x162e25d85fe8a6b 0x12442e8c4af1321 0x17fe2c08b628923 0x19b2314c63b1321)) (q (w 0x18ec26687150502 0x15242ab89910b02 0x236c62a860f16ea 0x323c45745498d9e) (w 0x8321e7c3a1079e 0x32a22abc6350b66 0xb1e14982c715f6 0x171a1c3c3870281))) (q (q (w 0x137467646ab894e 0x1c542a386288e23 0x352a314c40318b2 0x15244cb476189ba) (w 0xe261c481408a93 0x1df62bb85811321 0x16ac2a384cd1321 0x6a3c6cacb0b4e)) (q (w 0x26223e6c4f10fe2 0x16cc63448118a42 0x219628f899690ab 0x30b2441c6d50e25) (w 0x2b40d0818702ba 0x22663998a6282bb 0x2c62451c3530495 0x353c56e454f8a9e)))) (q (q (q (w 0x272c37f84ab0ec6 0x1d8c14c8adc9167 0x23c628f897c9187 0x141c172811b0649) (w 0x35c0a04507991a 0x244e5ae8b0a91ef 0x18da48ac2350281 0x27e248bc0fb01ea)) (q (w 0x12dc681491b81f6 0x6560ca8136923b 0x1eb2143c2870421 0x2d3407789fd0216) (w 0x6a40d7888d115a 0x2486169818d035a 0x2a62492ccef1269 0x13ac3bd8a1f036e))) (q (q (w 0x3192493c51f1326 0x15e43a74929838a 0x24ae08c8b1e8e9f 0x2884495891b0c6d) (w 0x231413e491b89d6 0xee413c863103de 0x261449389b684f3 0x6b4707427d99c6)) (q (w 0x122c3da89cc918b 0x24be2a88a2e924f 0x18da4abc44308c9 0xc9c0a049a385ca) (w 0x1840298466939b 0x48c08d863693ab 0xcb4161822493d3 0x27e62be8bac844b))))))) (q (q (q (q (q (q (w 0x2f0c1918747013d 0xd3c63f409f9a6e 0x36221a7cba3073e 0x20d4297439f8b62) (w 0x1cf41fd8c8a8b63 0x20d62228c188e8f 0x137430d864b0cdd 0x192c36d8d049403)) (q (w 0xf1c1f782670cda 0xfbe26e873d1a6e 0xfee15883fb19f5 0xfec39e87470809) (w 0x9ba1f7c73d07de 0x15f45a487150d22 0xbc55a426f8796 0x99c1a781df10c2))) (q (q (w 0x2b141c7839f07de 0x137441a826f0026 0x28021a7c73d044a 0xd3c1e183c71812) (w 0x894009873d04de 0x16c2137c4dd106a 0x28ca1a7c69d06f2 0x521cfc73d14a6)) (q (w 0xe7c650857514a6 0x10fc682439f8e7a 0x15d42a880148787 0xe7c1fe85ab0b5a) (w 0x1cf426e83c304de 0x1a94351898c84df 0xaf615e8d7c873f 0x30f42ca82cf08b1)))) (q (q (q (w 0x11ec62c85510842 0x4c26e873d08ee 0x1202167c26f001e 0x542a38503005e) (w 0x110410e43ef884a 0xfd41fe8c8687f7 0x16ac0d48b3916d2 0x137439e8c530972)) (q (w 0xfbc1fd8225001e 0xb3c26e8c19084a 0x21a112c27d04de 0x108c42284650886) (w 0x273c273426f89ba 0x1e32167c2c316d2 0xfbe26e873d123a 0xb3e26e873d059d))) (q (q (w 0x340c2f384411319 0xb3e26e82cf1206 0x1814650853f1541 0xb0c5b48c8b097a) (w 0x1a6c39e82cf04de 0x2664299838f132e 0x3302137c3ef035e 0x1dec4c8826f0796)) (q (w 0x89413e873d0a3e 0x242420a846484df 0x1192167c1230236 0x2fac00d801f0826) (w 0x137430d82cf08be 0x37b42ba8ca087df 0xfbc27581b70906 0x89413e873d04de))))) (q (q (q (q (w 0x6f60de8d6e836f 0x101c15e82cf013d 0x137439e838f065a 0x2b1415e809e84df) (w 0x35ba167c73d071e 0xc9c39e82bd03c2 0x9be0de826f059e 0x9bc091811b08f1)) (q (w 0xdec09341bd837a 0x10840688d530b2a 0x232462c8551125e 0x9be23d84770e7a) (w 0xd6408084ef143d 0x154449784210b2a 0x6f413788c918b2 0x8940db847708f6))) (q (q (w 0x23c40dbc27d0e7a 0x2b2c6f38d92837b 0x32643f2422596ce 0x34ec6c98575178e) (w 0x16d2137c4eb0f9a 0xa6c1b4829301ce 0x1e4c4ed866d026e 0x20ec41986050eda)) (q (w 0x1f545a686b71542 0x1a6c4c0895b1202 0x1b144bf86a310de 0xa6c161866e8537) (w 0x12e429f80231316 0x168c08187e508ae 0x333c47f8bc71b96 0x1f3413784cd0af6)))) (q (q (q (w 0x634275838f1312 0x8940d6888d035e 0x11ec60642258e7a 0x6f4275822508ee) (w 0xbb20dbc1b704fa 0xddc29781bd84a6 0xedc1de8762844b 0x342c502841684df)) (q (w 0x2e64642429b89fa 0x263215ec4011872 0x1efc1df42cf8a3e 0x1c6c22943278ea6) (w 0x37e42cd84df0b3e 0x219c0d38a4d0192 0x89c42587cb1bd2 0x32ec62488a50406))) (q (q (w 0x231c4a186c511c6 0x86449e823f0d72 0x16e412f86051a66 0x2be44a0836f03a2) (w 0x24b419b81410b66 0x32656386bf0672 0x89e2d98bc11979 0x1c6c0538a031269)) (q (w 0x324c3ab87091096 0x13f407282e705da 0x231c002854709da 0x188c0e2893d1272) (w 0x16cc2eb8a69048e 0x1a7c35c8223166e 0x24b419b814106de 0x250436286bf0672)))))) (q (q (q (q (q (w 0xbb2053cac71286 0x18140728c49141e 0x29c6938a5919d6 0x5044a0836f0d8a) (w 0x250c19c892d066e 0x2cdc25c81c5158e 0x16cc35f82230bae 0x296424c8c5a814f)) (q (w 0x106406d8a431a4e 0x29c022893517e6 0x88c59b85d70972 0x1afc19b88c70b66) (w 0x1a62053c385127a 0x13ac51f841901aa 0x1bb4022893517e6 0x29c2dc82270dd6))) (q (q (w 0xcdc35c85b3070a 0x1cdc49e80c90d7e 0x1cec19d40a78d72 0x29c064c6bf0d72) (w 0xbec6848c7081ab 0x16cc65184231b16 0x147449942238d7e 0x24d4463822304bf)) (q (w 0x21b428a40d581aa 0x14c438c42e788a2 0x1ffc06d8d270c72 0x13ac17386ef118e) (w 0x2c12053c5b3014e 0x3542d980a7007e 0x35e2053c6b90e5e 0x16cc6db8aaf085a)))) (q (q (q (w 0xa206dc63701ab 0x36a014c2f101d2 0x233206dc5b3162a 0x13cc64942e78c42) (w 0x16cc1468be705ca 0x99401f81e086d3 0xfe65e80d718e2 0xb9a1dfc72f10d1)) (q (w 0x23541038a69047e 0x2cdc225850f002a 0x1ae435f83130632 0x28dc4f480d70b66) (w 0x16cc4f4842b0d7e 0x117c31c4313807e 0x112c189803f07df 0x29a21fec5b30baa))) (q (q (w 0xda411f8a3d0e0e 0x35c2d985b9119a 0x8fc53443698d72 0x1cbc56382e71bf2) (w 0x1ae43f68369092a 0x16cc01f831307fa 0x36a01fc0a701ae 0x90c53487fb18f6)) (q (w 0x1cbc1738313847e 0x125435c80d70b66 0xda418988cc86d3 0x35c35c85b30e5e) (w 0xda63428c488627 0xc4e35c87230625 0x31c413280d503c1 0x36a1feccbd01ae))))) (q (q (q (q (w 0x11fc17382430c06 0x35c2d9845308ee 0x311c10583fd0846 0xff418985d70baa) (w 0x35e2d986b90e5e 0x36e64982430c05 0x35a105c5771105 0x238a01fc0a7007e)) (q (w 0x283c62440d78d8a 0x2e5c66f803e85cf 0x215c20c403f814e 0x112c2c640a7994a) (w 0x136c2d643138c7e 0x100608f851487fb 0x1a2434182e705e1 0xbc2173c36f0d3e))) (q (q (w 0x6b409e436986d2 0x10161e48d22827b 0x520a8c15102cd 0x158a203c5590a96) (w 0x2bac0b74421832e 0x2624022897c884b 0x4dc3b58848887f 0xf7e17083de88a3)) (q (w 0x29da23dc07b1945 0x120623d898b147e 0x18e2241c47b1c2d 0x120c4cc88ff09e2) (w 0x120427b803d0fe6 0x15d431c403d9a16 0x22ec6a48a768907 0xbc452487c5029a)))) (q (q (q (w 0x5e44e0869f06de 0x11ec4c588f501ca 0x256401e814105a6 0xf66718481007e) (w 0x8fc32486ef14ed 0xe742dc86ed0c42 0x11ec4c5807b0b66 0x1ae401e849309ea)) (q (w 0xf603d8cbd19be 0x11b20a6c36f19dd 0xe7623585db171a 0x29c224807f0406) (w 0x11ee2c88e288407 0x21040f189f51b39 0x12063628ac3150a 0x266a249c3ab19b1))) (q (q (w 0x18fc65f44bd875a 0x143e1698cfc89cf 0xf21f3c9d907cd 0x13b460b4515958e) (w 0x82610488de8a5f 0x11ba299c561111d 0xf740c344d789ae 0x2bac6fd4187815a)) (q (w 0x3cc0a2818706ba 0x15860888c32830f 0x158e1d68a611655 0x88a2c6c3731a85) (w 0x50466f81c302f2 0x13245168db28447 0x2ddc235459589a6 0x5462145b58892))))))))) (q (q (q (q (q (q (q (q (w 0x186e6a0890e8bb7 0xe76028805d0739 0x2bac1c883830411 0xbec65e42098032) (w 0xbec11343838a06 0x32ec276823f09fa 0x1b4422780610c72 0x337c0e18d0b0b66)) (q (w 0x1860bc86bf0706 0xbec17b80db044d 0x252a06dc6bf09fa 0x89e362888f0b1a) (w 0x158c17bc51d1291 0x2ae05582270222 0x158c2c6c2f71295 0x2ac0d281ab0ac2))) (q (q (w 0x1a5c27b86130592 0x78c2d2818d01b6 0x11fc2ee84b30c46 0x37e45d28b370e5a) (w 0xcd418d803d00c2 0x2c745bb8179158e 0x1b4435f83830852 0x27fc685803f0b66)) (q (w 0x1b62030ccdf0386 0xeb442c87cb07ce 0x186c47d40db967e 0x252c1b9888e866b) (w 0x88c03081408707 0x324c1238c2480c3 0x18dc44e82e1041a 0x8362d9803f060e)))) (q (q (q (w 0x28414185970155 0x188c5bb803f0592 0x229a055c5b318da 0x1eec2b1885916b2) (w 0x89c2b0830f0b2e 0x16e416882690182 0xd5405581db0c26 0x188c25f886d03c6)) (q (w 0x31b45bb844f1976 0x18e447f820d0bba 0x35455484f509f2 0x168401e86ad0b66) (w 0xfc18387230b3e 0x15442a38cdf13fe 0x2ae2a9831b0aaa 0x31c060825d0141))) (q (q (w 0x35600d8d1a8143 0x18411a80ab0d71 0x352030c2230282 0x2ae2ac8c9f0a96) (w 0xff206ac01f01a9 0x136c48f420d8356 0x5a404b84e48447 0x1f72113c00f14ce)) (q (w 0x1ed459f42358d96 0x97600d85da848f 0x3632134c62b056d 0xd84566428386da) (w 0x30d456b80d486ab 0x7f423686610966 0x288c50c82cb08c2 0xfc18384450252))))) (q (q (q (q (w 0x2a094c6b90d7e 0x135a123c6c5048e 0x1dec10142cb810a 0x18144d342038aaa) (w 0xde43ab884b0dc2 0x254c101888713fa 0xcec66f869f05a6 0xba401f83070d7e)) (q (w 0x2b1c01e86c500c2 0x2d6a101c1790636 0x337c4cd80e5125e 0x2b1c01e83ad06de) (w 0xfc03081790636 0x13f45ea863687cf 0x155433e885701ca 0xf9c4c988951652))) (q (q (w 0x80c1b783ad0506 0x337c563833b007a 0xba401f83070d7e 0x1840bc831b0d3e) (w 0x2522094cce30252 0x373c625420399c6 0x70c6e58b1f0e36 0xf9e27588ff19be)) (q (w 0xf9c2ba8a8b01a9 0xff666f84eb11fe 0x1ae439d8e111295 0x1454030803f07fa) (w 0xf21fec1790636 0x15fc2be887d124e 0x18401f83e70aca 0x113e1b784bc87cf)))) (q (q (q (w 0x11861c288570c6d 0x14fc58e8cdf07ce 0x16cc34f836f0902 0x1841698ac7007a) (w 0x155423043e7807e 0x1afc19d83e7110e 0x338c2d98cdf163a 0xba401f83070636)) (q (w 0xf9e1fe817900c2 0x266c37f80e91a79 0x1ab436283ad0c46 0xf40218c6d0426) (w 0x1afc56387fd0676 0x337c4c985b3161a 0x252c1b7855510ae 0xba4183800519c6))) (q (q (w 0xff4447803f05a6 0x5e41f389970d3e 0x283c67743e780c2 0x33621fec69f0dc2) (w 0x252401e836f075a 0x1841698e13158e 0xf9c08886b30252 0xc1c0644461807e)) (q (w 0x84c03082e9007e 0x32423089008193 0x11861f3851d0252 0x36841238651153d) (w 0x1a7c088836f11e6 0x14741f342478d8a 0xff61bc83fc88db 0x35201ecd190079)))))) (q (q (q (q (q (w 0x8342d388270aee 0xff607783fc8903 0x91c456803d1119 0x25241b7817d0336) (w 0xf9c030803f1c26 0x4a4064890108c2 0xf60bc831b08da 0xbbc67781e50f31)) (q (w 0xfe1698307000a 0x4a42368cdf1309 0x14744c2403d807a 0x32619b814080c3) (w 0x56a094c6c515a9 0x155442b415b8e5e 0x4e451389de83cb 0x21644ef42478766))) (q (q (w 0xbbe24583bb0f76 0x219a19bc3ad1be9 0x216a1f3c93d1bd2 0xeb456644618336) (w 0x13bc2ca446d85a6 0x108c3bd8b1108de 0x46408f87e68967 0x12fe0f589b0897b)) (q (w 0xb226bcac71221 0xd4c30142498492 0x13d657487e086a7 0x13de01e849b1b95) (w 0x13e601e85770a69 0x240228ac0fb11c9 0x1cac2d545618a42 0x176e39588c48ac7)))) (q (q (q (w 0x25aa2eec51f1205 0x20f2301cbc51426 0x36dc62f461381f6 0x13bc349846508de) (w 0x2b8a30dc42309f6 0x2f940a0462b8a5e 0x192607e81408c7f 0x23ec36e833506de)) (q (w 0x189401e89048c97 0x1986488890b0e7e 0x1d42336c4d91131 0x2bdc0a046838d3e) (w 0x11fc2c386008d13 0xb8617081408b0f 0x6246e480a914cd 0x1092300cc23030a))) (q (q (w 0x25d463340fd81fa 0x15e40d380b906b6 0x2e626784db1a6a 0xa2212c2531b0d) (w 0x2c1a014c1f3167a 0x502352c19b01de 0x7640a043918722 0x73e0e7814083b3)) (q (w 0x50217ec2fd0281 0x27140a043018602 0x1b664e381408d67 0x50217fc2ff0281) (w 0xdf40a0432b8656 0xc0e181814086fb 0x502182c3050281 0xba408046db9392))))) (q (q (q (q (w 0x3e607c81408203 0x502079c0f30281 0x3fc0a040f781ee 0xbee17d814081ff) (w 0x502199c3330281 0xca40a041d383a6 0xb7616e81408653 0x50216fc2df0281)) (q (w 0x76c0a041d583aa 0x77e0ef814083b7 0xcfa1a1c2e90685 0xba419d433f85d2) (w 0xcf6174833c8677 0x5020f0c2e903c1 0xe540a042f985f2 0x1bae57a8140872b))) (q (q (w 0x502377c74d0281 0xba406f470995d6 0xd661ac814081bf 0x50238ccaf30281) (w 0x2e140a0472d9726 0x1d365e181408e8f 0x5023a8cbd10281 0x31e40a0478d93f6)) (q (w 0x1efe61781408f6b 0x502010c0210281 0x28ec0a047d5954e 0x1f9e64181408fc3) (w 0x502239c2e908e5 0x19a40a047f39826 0x1fee46581408cd3 0x1e0a3ffcae10281)))) (q (q (q (w 0x26740a0478385d2 0xf861f08140906b 0x5023f5c7eb0281 0x35140a0435d86ba) (w 0x216e51c8140907b 0x112430cd8b0281 0xba46cf404585d2 0x14e6174853890cf)) (q (w 0x502436cb790281 0x7040a0488391a6 0x22661748d528383 0x11a244ecd0b0281) (w 0x14c40a0446985d2 0x1dd63ba81408a63 0x5023afc2e90ebd 0x2b040a0437b86f6))) (q (q (w 0x232e48c8140918f 0x2f72130c2e904c1 0xba42af48cd85d2 0x1b4636881408abf) (w 0x502469c8e90281 0xba452e43938726 0x237e506814091ab 0x5023efc2e90fbd)) (q (w 0x31cc0a048e3974e 0x8a6174822891cb 0x502474cbf90281 0xba41b148f5957e) (w 0x107e174841e86c7 0x50248ccb8b0281 0xa6c0a043df87be 0xaf615e81408537))))))) (q (q (q (q (q (q (w 0x10fa48ec2e91a59 0x21540a042e985d2 0x61e0c38140887f 0x502104c2090281) (w 0x3f40a04855973e 0x5062ab898c81fb 0x9ba2abc3890b9d 0x1f72137c5710ad2)) (q (w 0x1b1437f89cb0956 0x247e0e382ec8b9f 0x24e608e81170ff9 0x223a4cdc521036d) (w 0x3c456d499d8aaa 0x26c61208a7e934f 0x19342ef8aff1319 0xd145e689a89383))) (q (q (w 0x16c437e865712d2 0x20e4410883313b6 0x20c44fa8c2b12ba 0x1a6c35086b7090a) (w 0xef42a243458d8a 0x15a42b887dd076e 0x151634e8ade876f 0x16c600d80151b4d)) (q (w 0x195e56386c11379 0x2d6a360cd7314f5 0x195e49786570dba 0x1f1237eca511219) (w 0x1a0a4b4ca510d06 0x381a4d4c6dd066a 0x2cec1ae44c98992 0x17431b49c58e12)))) (q (q (q (w 0x20d418e86db01b2 0x70c42d82dd0652 0x119422486d080bb 0x29ea224c5310b66) (w 0x1543fd86d10d26 0x1b46298846508de 0x13fc10cc2191b55 0x25cc0ef80ff0082)) (q (w 0x19ec63a46db8a62 0xd7c53289bc938f 0xa8c0cd86fd0f62 0x1fdc66349c9921a) (w 0x13ac664880701a2 0x26da4e5cb570afa 0x195a4e4c9551392 0x3484201897301a2))) (q (q (w 0x273e275857d16ae 0x2b224fdc57b17dd 0xeac14149ff83d6 0x29244ed83688507) (w 0x2dac6ad43698d3e 0x2654086870d0a1a 0x28062b2857d1ae2 0x143423e84df1861)) (q (w 0x14142b6810d0e1a 0x33c035456d90ee 0x2fec0818987026e 0x28042b6899516ae) (w 0x294437e8d130ec6 0x1d9c1738de9053e 0xfa43d8826d0fd2 0x66c07783690f8a))))) (q (q (q (q (w 0x1b2436385fb0cf6 0x26fc4b885430f4a 0x1d5c42586e50d8a 0x24fc342836d13fa) (w 0x2852035c69f0506 0xe8403589b70e4e 0x3bc1b487c507d2 0x26fc1b686c30336)) (q (w 0x1074587406b8d8a 0x43438681370a1a 0x15f46b8899509b2 0x1b0c39387130aca) (w 0x10746f940cf8cf6 0x4362be8d7118a6 0xd423389cf08b1 0x191c061823f092e))) (q (q (w 0x1f7c086871716e6 0x261c32b84df08fa 0x21dc3b184a10862 0x27246f4829f14a2) (w 0x1ac4d080cf136e 0x1d9c17383e302a6 0xa4c1d088050fd2 0x1f141f487b104da)) (q (w 0x1b0c0cd80ef06d2 0x1b1c34085fb0cf6 0x25c42a1853f0d92 0x212c37286c5137e) (w 0x1a141b689fd0eae 0x1ae4a8870c806b 0x2f2c22a85d317a5 0x2d5c6708d210a22)))) (q (q (q (w 0x128419e806b09d6 0x8f43b181a7060e 0x27246f4829f10ee 0x2d4438b8727136e) (w 0x9b414983a107c6 0xda43e283e90f62 0x17ec361819b01de 0x150c29f86c90d8e)) (q (w 0xd445b858512e2 0x212c37286c5137e 0xdb434289fd0eae 0x21c420e82ca806b) (w 0x264c6f489c10fea 0x197c45785850806 0x147c41987c50dba 0x22b41c28e2880d7))) (q (q (w 0x70c29b8b7f146a 0x1ac2be87130e4e 0x14dc4c5406b8a42 0x148403580c39332) (w 0xe14283406b8a3e 0x2edc51a896115ce 0x1c9c0e1853716fe 0x33e1d0857d0e26)) (q (w 0x11943ef802f0829 0x12cc63b84ef0b2a 0x4363bd8b110846 0x1484067865f11b6) (w 0x5c414180c30a3e 0x1adc290851f00d6 0x20cc34f8153006a 0x1f140cd83e90742)))))) (q (q (q (q (q (w 0x19ec36180ef06d2 0x212c372853f0d8a 0xdb434289fd0eae 0x329407a8478806b) (w 0x1b4c32680d480d7 0x1adc34188328187 0xa0e0778379019f 0xb4c2458a1313f9)) (q (w 0x9f613e89528597 0x151c2a883c30185 0x15046ec40c38a6e 0xb9e4d6895d187e) (w 0xdcc17385431359 0xcf60d288e685cf 0x1c5a1c2c1450c6d 0x2e421e1c70f07ee))) (q (q (w 0x183c64443f783d6 0x265c41289408807 0x209464b44799172 0x2e221c7c38f114e) (w 0x154c0d4873510d2 0x24d4452892d0f2e 0xee428f8479071e 0xfba1c7c3b1077a)) (q (w 0xfbe2758797199e 0x30c24bc5211291 0x7d2283c03d12aa 0x15f460341f5820e) (w 0x14de3508d4e8a1b 0x5ba2b6c6a10c39 0xdb466c415182a2 0x14cc4cb45d385a6)))) (q (q (q (w 0x962299c36f06da 0x264c43884e110d6 0x29243e28a511646 0x240c0e281e105da) (w 0x85410b85ca89c3 0x340c17686a9085e 0x198c1f687571332 0x1f14402884b0e42)) (q (w 0x25a43418d391326 0x16bc30286ed132e 0xf44c68a9b0b7e 0x856299853f0846) (w 0x39410a803b09c1 0x14cc35c8903007a 0x318210bc42306c6 0x247460e800f0062))) (q (q (w 0x85e211803d042e 0x2d6c26584431a05 0x1ff437684990036 0x13b40ef86b90b6e) (w 0x29ec60e85030d26 0x29f224cc4230a62 0x1bb44cb83831c16 0x1ae430284fb0a7e)) (q (w 0x24d454d85bf0d26 0x66c35f832b05f6 0xf8c24c8649111e 0x37f444742fb8846) (w 0x1a4c27d82150336 0x85621186b91536 0x240c3ab8b971249 0x14cc69c82151096))))) (q (q (q (q (w 0x1bb44cb8ce31296 0x1ae430284fb0a7e 0x108c54d85bf0d26 0x235424785d0842b) (w 0x8b4630846f08d6 0x26721c1c6bf007a 0x85e1c182170336 0x8542118ce31296)) (q (w 0x12442db438381ca 0x8b4349846f08d6 0xe0c1b18bcf09f6 0x108c35f80e5042a) (w 0x307410b8502842b 0x108c671894b042a 0x32417d8902842b 0x1afc671894b042a))) (q (q (w 0x85e01885bc842b 0x271a17dc1c51051 0x18943db88c11012 0x23021b1c3ad157a) (w 0x264a1c1c1eb075a 0x240c2f685e70282 0x197c21187608283 0x264c4a587290c6a)) (q (w 0x12445b4865e8923 0x264c4a587290586 0x1266394866e8923 0x1522270c4dd0cbd) (w 0x20e4299c6b70d36 0x5044c682c70f22 0x1ca446d82b11732 0xac6481893511b2)))) (q (q (q (w 0xf3c3148a530ef9 0x504299883b0f76 0x1264388863d131a 0x1ca446d865f09c2) (w 0xac4481893511b2 0x5064c9894b0922 0x5060a0899b1295 0x504158cce31329)) (q (w 0x1a1437041419296 0x1a1c1318112858f 0xbb417881c70392 0x85610a89948227) (w 0x22ba131c4230439 0xfa41d081050316 0x1d82082c95f131e 0x4144a5818b8e7a))) (q (q (w 0x4dc0ac8091011e 0x32ac06980d10332 0xaec042841510e2 0x20cc35b85e71206) (w 0x26343b587550f8a 0x12ec4248683073e 0x26441bc83fb096e 0x36e4520888f132e)) (q (w 0x1dec26e869d0846 0x21a048c84500ca 0x107c0d78a7b005e 0x108c629818b0b56) (w 0x34639e884509ba 0x2f62d580bd0cdd 0x154c29f851f0121 0x29ea048c2630aa2)))))))) (q (q (q (q (q (q (q (w 0x108c041802f083e 0x62e11581e0820b 0x4da048c0c30121 0x181469c42bb82e6) (w 0x8ac3ab866b1096 0x9644aa81e11682 0x118c08284b901a2 0x14fc2118c6108b2)) (q (w 0x71444b80c304c6 0x2fba115c091137a 0x244131822b0882 0x9640c5866a8457) (w 0x2ff401d84b918c2 0x11c430783c1008a 0x98c211822b0a9a 0xee0618091132a))) (q (q (w 0x1994094838b137d 0x22da094c6050526 0x26fc0c188511702 0x1c9c2d08683006a) (w 0x60e1bc80ef0a7e 0x19bc05e8129010d 0x34c4aa819b0306 0x29ec20a80d11132)) (q (w 0x118c08284bb0972 0x11644de86930c0a 0x2a6c2df8c6118a6 0x265401d8ca31a22) (w 0x98c2118db9112e 0xee66f80c30122 0x1f7c48e807f1089 0x40201dc03b001e)))) (q (q (q (w 0x140c34984ef1b6e 0xee211803b09f6 0x20dc03f8cf30035 0x1a4c2768473082e) (w 0x36e427d8b0d10ae 0x255a043c03b0846 0x21a048c01b0996 0x87201dc03b0aaa)) (q (w 0xec2988db9082a 0x13546e140878846 0x1a4c3c640918122 0x24404340bd90c2) (w 0x1dec01d80bd0846 0x13bc276825c8077 0x24602f885c810f 0x1cfa05ec07f0fd5))) (q (q (w 0x286c1bf80d5093e 0x1dec2aa84c9075e 0x65c44b8877116e 0xec4aa819b033e) (w 0x370c4b940d1831a 0x1324211867d03ca 0x41601d877b01a7 0x24fc149842f1005)) (q (w 0x24344748a2508ce 0x2754054807d1342 0x25cc22480bd11a6 0x26dc2118db90202) (w 0x1dec26489ab12e2 0x33dc4df80c3132a 0x13bc6b28db70076 0x140c2d286970d26))))) (q (q (q (q (w 0x13240c6842309f6 0x36ec4de803b0ef6 0x63c45b80d107c6 0x41444b819910ee) (w 0x29ec3af8218817b 0x1b6c0b280c10582 0x108c0078081005a 0x3441f18dbb031a)) (q (w 0x2bc01d877b0992 0x66443b80bd17de 0x41444b818f116e 0x18dc4ba8caa801f) (w 0x2bc00780a100fa 0x2f42a88bef1aca 0x63c0cc88b710ee 0x1dec2648105112e))) (q (q (w 0x32aa007c18d0076 0xec069407d81ea 0x2ac63b408188fe 0x2a6a050c03b0102) (w 0xec2118ab708d2 0x3ec4b9807f00aa 0xec04080ab1766 0x35202ac0a10c92)) (q (w 0x1924211805511aa 0x2ecc05080fb12e6 0x26e401d80810156 0xec21180810156) (w 0x2061b7896880ab 0x28646589cd0645 0x36e401781010da1 0x1dec26480550846)))) (q (q (q (w 0x315c36040bd8076 0xec21180bd19d6 0x4dc28589b4817b 0x2124341876b10a2) (w 0x34e1bc80ef01a3 0x1a0c4aa87c50339 0x34c4df870f0e56 0x11945548c530d1a)) (q (w 0x19400789b710d6 0x265401d877b0992 0x3bc50f80170186 0x26f41bc84fb0a7e) (w 0x15444b84ef0d16 0x170421180bd0a62 0x4166b8856281a7 0x6bc08280d1137d))) (q (q (w 0x21dc23e896912aa 0x19400789b701a6 0x265401d877b0992 0x14fc0778a1f0186) (w 0x1a2c4de837909f6 0x14c402a889709de 0x2682007c423017a 0x287c345800f1802)) (q (w 0xec21180bd09de 0x1564f4874c801f 0x32e43f980f70c6d 0x110c36d40bd8076) (w 0x1324233855317de 0x3c211803b0ef6 0x1dec26486d081a3 0x12ca069c4231b72)))))) (q (q (q (q (q (w 0x3460078db901a2 0x1d5c0f681e706e9 0x1b8c402884b0b9a 0x1a7c31286c50d06) (w 0x1324237412986f2 0x3c01d84230ef6 0x17740618560801f 0x62e3938cc08307)) (q (w 0x33c20ccc1d90605 0x226407541ed8d3a 0x332430987b50fc6 0x2434275803d100e) (w 0x13d2075c0c30306 0x243427583bf0fe2 0x2432075c0eb0306 0x13d210cc18309ae))) (q (q (w 0x876275857b0aea 0x350c450882511f1 0x15544408335048e 0x242c330821d0e36) (w 0x1be43628cdf0d72 0x22fc075890f0432 0x338c47d803d120a 0x50a075c183121a)) (q (w 0x55c3b882f1019a 0x313450183a71b5e 0x1eac54988510eaa 0x23f448389a91092) (w 0x3ac4818ce311f6 0x243401e89050c4a 0x33634f88810306 0xfb417886531b09)))) (q (q (q (w 0x1f2c3ab8369025a 0x2c2c42c885110a6 0x1b14357856b086e 0x27f20a1c69f0c4a) (w 0xe0411d82d51406 0x1a7c07780cd0286 0x66c6a188f91232 0x23ec47e89071102)) (q (w 0x3ac48186af19c6 0xf448286250d8a 0xa2066c183121a 0x194c2e383b10872) (w 0xda409683e907da 0x216442888530f96 0xb5434386250d5e 0x2402014c69f05e2))) (q (q (w 0x20144ec84331742 0xf4482836915aa 0x3ac4818ce311f6 0x15543628183121a) (w 0xa46d78bde8433 0x1a1c10c86090c0e 0x54c47e890705e2 0x3ac48181430d3e)) (q (w 0xf44828ce311f6 0x2c82014c183121a 0x1b143ab8a031096 0x36bc15b421d8d3e) (w 0xb5442883b10432 0xbc43418a930d0e 0x87434f81430052 0x240c01e89050c4a))))) (q (q (q (q (w 0x243467188fb01d6 0xa648388fd0306 0x13f41148261103d 0x155432686dd19c6) (w 0x18a0a1c183121a 0x180405c805b062a 0x218c5d082231436 0x3ec014811d033e)) (q (w 0x24640a180e50c26 0x3ac67188fb060e 0x6942d286bf0c9a 0x24340b880cd0aaa) (w 0x286c04340298306 0xcec06d88550446 0x15540d2802911f2 0x338c47d86bf019a))) (q (q (w 0x189432686c502e2 0x60c486803d120a 0x16e28e89008053 0x3ac48180639942) (w 0x2e60c1890d0e6e 0x242c0c18cdf1219 0x165402d40298052 0x215c0d288550b4a)) (q (w 0xcd41b7852f0aaa 0x23ec45f80290c96 0x2434075890319c6 0x16a014c6dd0306) (w 0xa426b40cd8992 0x168a014c183121a 0x56c05c80cd819a 0xa418d872f0aa6)))) (q (q (q (w 0x60c48680eb1206 0x1cbc0ad80cc8053 0x3ac4818183121a 0x3ac02d89028173) (w 0x91c3918910819b 0x2e8426f83350b46 0x338c47d803d120a 0x13242d140db921e)) (q (w 0x29e448887230a6a 0x243c06680db13b2 0x23ec01e890b0172 0x2434075890319c6) (w 0x63401488a10306 0x2e439b80628173 0x60c48680eb1206 0xcd426d862a80c7))) (q (q (w 0x15bc1f489d90c96 0x210c42c87cb0766 0x23ec48780eb1206 0x65c0c1890d19c6) (w 0x1cdc33089111216 0x16942d3872f0e46 0x243467188fb00c6 0x18e01488a10306)) (q (w 0x2e642183b3162d 0x3ac481833509ae 0x23ec2aa88810326 0x243c0c1890d19c6) (w 0xa445080630aa6 0x18e0998b288053 0x3360c186b91219 0x3342cc859b0c35))))))) (q (q (q (w 0x3ac481805b0052 0x13602681f28053 0x343a02dc3610c2d 0x3e40b740cd8762) (w 0x93455840db812e 0x182c255893a81d7 0x1f3c61d40fb95ba 0x1b3437f87530d02)) (q (w 0x9ac4e341438d52 0x300a0adc6a9179a 0x77c1814171807a 0x2ae402489ee8307) (w 0x1cd41c48d9a8093 0x1dec29c42198aa6 0x31746578100843b 0x1a3c27785951a7e))) (q (w 0x2c443bd8c77043a 0x1cd42a982191b72 0xfe4627870c8433 0x88e0bc870c843b) (w 0x114c2190af6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,999913480244158621),(5,11437553318590417379350),(6,1823994134176776196),(7,16644644984),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,81922609283100),(19,1315075283132653581),(20,1376296),(21,128450877253388956818538501),(22,7674638256168252850309),(26,74958013056127568376668189),(28,7674732831760427630725),(29,1974473),(30,2040039),(31,422001312795394800300169552841032769847337),(34,139103723774005),(35,49187399129987718660769329979488239625),(36,11437512784544503603207),(37,108203214755541699262603271),(38,262464748901864310168371920935),(39,129659876868988179732037639),(42,72543482146128639558713396),(45,11363716802699946532884),(46,5172608716976298732051708656123956),(48,131954818023511),(49,35062058781549237465686049),(53,66498484149187421605634182),(58,1117002668415320073),(61,17047003262),(62,13490167955),(64,309519165370242854677112946708),(67,14161658060),(69,109962438246537),(70,1080969475564830864),(72,896320791733747847),(74,1207024624592855044),(79,5192920838652087482667328964100246),(80,7121267462454033694772),(82,389300641935207681905832873525591345864708),(83,990902429477290097),(85,131956228079773),(90,113260906021007),(91,131402243891334),(92,38388006850631809420754975),(94,118210989965364),(97,1761481),(98,62871706577752443885592718),(100,136901614182452),(101,38388006967746290789048373),(102,14093884491595489222703),(103,2535600817613557656701536076996628),(104,136352931708980),(105,16107774004),(106,131956026753228),(107,4686036004053637832735),(109,66497856775238581174181940),(111,100067571884085),(112,111225344864159681416273961),(113,100615985537171),(117,93091568025197764837515309),(121,86321663205428),(123,10000425012),(124,86321663090740),(125,34894767849227302456351525277814587190979089252396),(126,66497340275413366634283060),(127,10000310324),(128,702643465285042229),(130,77078171522354055457538168),(132,14352044306644888551455),(134,990902429813014581),(137,267915539338625677685291750230832213008933719877255174),(148,95044101763244070989860468178763065620455105371545620),(150,3449191),(154,11400619292548458135574),(156,1441221704109490207),(157,9408807857626977419423),(158,77077876306883885906804893),(160,1148535560240545856),(161,34897343597547565584627032955580259486736526458924),(163,67102393593621030745907342),(165,27381252195),(166,11363757335096324431892),(167,1441187619047702557),(168,465521675725584822268471689356),(170,1153061706299334801),(173,945894393560854487196821233711),(174,4888610422728648514998616997470353),(176,62870636581021727692275848),(178,66800826099900788803485832),(184,136903896260808),(187,5760439563852157033776580529463316),(188,2072825),(189,1135039063399170237),(190,3210026235790281318431),(191,1135039062661112004),(193,846774596413726772),(195,5172564143276018035603335202086964),(197,140203907473598),(200,8523251547150365376687),(202,10330316304961767612424),(204,6936777507566152359988),(206,11806479219254303629329),(217,16980304020),(218,13872496543863466238055),(219,869295341517537352),(220,26374619235),(221,13872496543863466237993),(222,11363685274753373151252),(224,101166008926236),(225,1966243),(229,1315075283132653572),(230,732948758678933967724783665156),(231,95119098552372),(233,92919806599220),(234,11342749748),(236,95118829854772),(237,11611185204),(239,11074052148),(240,774711505958502453),(242,1286291),(244,113948490185369423318523924),(246,93091752515155400356765716),(249,262460819745340580137078677510),(250,6288274921542192697173355966652422),(251,139652406165625),(257,136902620020800),(259,1139534965237276850),(260,631419243840446822990715346996),(261,140754602909886),(262,1153042464644505745),(263,1035923583082487942),(264,1035927981531652230),(266,117661234036822),(267,1062973770027835525),(268,16980189377),(269,128453054316012459142864937),(270,9335016381581406740641),(273,16980295880),(274,940927521831035346569444827156),(275,326707630253518710233325391745822972084357),(276,139103187886273),(282,2576170584953465835903058050564126),(286,311992928758686608703401328670),(288,1720444884026351671),(290,77078245444448234050519202),(291,38388006967746290789089311),(292,596749969941091719748711989381),(293,102266259734690),(298,111225344864159680141066285),(301,1153061707037786271),(303,109963377303606),(308,2576175538829833561149505236582446),(311,314468810017930061362114166815),(313,108203214755541697383882799),(314,122060489285767),(315,115457101795695838296924199),(316,70622499146272975151635090492348579887),(317,140752186507423),(318,131948912115776),(320,105016045478050),(321,309521584181342487390324170781),(323,1035932929870848134),(326,1040455773166428295),(327,314474553190408538990575878175),(330,11806488200064071442464),(331,314470018906806646047871598609),(333,8117310575441093902388),(334,111225787599515054718165033),(338,10920981455571303841809),(339,14765596693),(340,277330607474187983474303238160),(343,1035927981531652233),(344,117660697165910),(347,309519165997544756919495245870),(349,84627131806909561951125512),(350,348491517757945247546074372038327826169908),(355,14020088509751603200051),(357,4686035974915774210077),(358,4464580473187998277652),(359,126458199482470),(365,1396180759832092691),(366,12282388532),(367,12550823988),(368,12013690932),(371,1416267481396878667906750636703334907116765213),(372,8523359642333554999349),(374,1387141674136010772),(375,38388006967746290117943327),(378,9445818447611515347106),(379,109964048392256),(380,103916265316404),(381,114855184653668137854009381),(382,846777896962129972),(383,846777896961998900),(384,828760198978109492),(386,846777896022474804),(388,1396149973036613654),(389,11437445232199360462895),(392,11437512780696078565398),(393,1153061707843297487),(397,16913473660),(403,262462633466165444101101944862),(404,101717107875892),(405,136901614297140),(407,16711688375),(409,106115288604724),(411,314474553264073912597447180310),(413,864792845495894069),(414,9445818455309036019869),(415,1116994424628641845),(417,1116998273120665653),(418,2576175541247758991868556340953154),(420,1270082716897075218),(421,126035017979635242799349786),(422,118210654445701),(423,314474553374993096960435986461),(424,86871082803233),(425,1144052860663316669),(426,287221736446438968159098896404),(427,7563957790076728098952),(428,1148524020133707828),(429,8080390062947265814670),(430,77075441242078467832651828),(433,314470925970277376929588224038),(436,126035128867268016761905172),(442,419247152002633912475140212972383449022470),(445,1148524020133584948),(446,106115557187636),(447,140201692487837),(449,314473646274736963220765335593),(450,8855153314043402436740),(451,869298643609600052),(452,139101174472756),(454,140203907580111),(455,572025330517663791),(456,103915459944500),(457,1139508573870653492),(458,139100905775156),(459,1842008532686258180),(460,136349911539740),(461,11843372709052802367539),(462,8523377657286786998407),(463,126458199482487),(475,4237314471934856119139067150331502117645705247),(481,9408965508355497402529),(482,1148524020670759074),(486,140201625657519),(488,860288145685758111),(489,1148522920622260386),(490,8523395679379461947524),(495,103365100068916),(496,9371774752391269875764),(499,96722920826060015942467638),(503,16980304022),(504,7748766872050815134043690043424806),(507,2576175541247426918920890756620310),(510,4612235516959246426141),(512,1040449725516734599),(513,16980517052),(514,7121271975399778410631),(515,121509860581509),(516,14429692052),(517,69521425950599287018160262),(518,13208440776058102145091),(519,11437661434118532382758),(520,923324245609709713),(521,887298196832829572),(523,950348591616016516),(524,80273342496881),(528,314471832295536066892524675092),(530,911162256773433676025727131685),(531,72845455256526777952116878),(536,108203214796074095909396553),(541,12027664488512367419398),(542,16644636759),(543,132506654711860),(550,15237582629114559127646),(551,38388006967725399397015572),(552,309512817329044202414858731528),(553,963883583378350214),(554,1035941177416278150),(555,631418941018705121673944907910),(559,14698602646),(560,85771571175457),(566,314471831225602389870454767636),(570,140202430963895),(572,1134975281590091806),(573,9408879927314166833284),(576,77380661375798726639198353),(577,122609976590533),(578,933444573054567718107344601165),(581,1396185707164639263),(585,292173496529775496914872295446),(587,109964048670784),(589,9445768915712799727776),(590,15053034108739421585474),(593,13577312602189103489072),(594,13577312604388730724400),(596,14093884498194371043399),(598,1139543211775336593),(600,1153061706769506511),(601,120959769264264),(602,8117499742019411763350),(606,7932964730244871258176),(607,89464680079549716725309476),(612,131956026777801),(616,72845418376549429549342860),(627,1153061707843231934),(628,1801489334743490578),(632,14698602631),(635,9445854484106726408352),(636,1153061709051461851),(643,127008022986816),(646,1153061706769490080),(647,8782575547291691768124030245576745),(650,120960708747397),(652,569519521387309359252769267859),(653,136353804779606),(657,1286277),(658,127008022913159),(660,32039965665507939912482843),(661,127008023060630),(662,999917325649092740),(663,14698127508),(664,13154541620),(667,115457101795697490987040815),(668,1153060607459180597),(674,314473343821745462803484106781),(679,8080520668986331078804),(683,1139543211641413684),(686,89464347903048400192700433),(687,923345687764066357),(691,2576128491667288936085707345477676),(694,115457101795697490986917919),(707,1148544363515273416),(709,126457260597391),(710,117661167517760),(713,1148555357825917087),(715,105563720646689),(728,981897982155931678),(730,1040455772227010695),(738,7464206540028564911541265600159783),(743,519972560685220444057103921903401056059422),(745,292173496603562474858977927190),(749,140202632290461),(754,1040451924875559059),(759,933442456770242035414397665302),(764,11363739315200122454036),(766,38387859407305049750503455),(767,1153061708514320544),(768,594278321250454555242496442513),(769,309521584181099266069793857565),(773,33853944816841031409844268),(774,4575283464424686731308),(778,140204713058509),(779,11363716799951167463444),(784,1135039063399170220),(787,279808000370424893023302664236),(793,33854018585804027250196524),(795,131951194325124),(796,14631420101),(799,14429691956),(804,10537312308),(810,262474118076930293647676858374),(814,111225861386506744732450857),(815,14362935417),(819,1153054011731607725),(820,140754468184116),(822,139104395968717),(826,314472437607126708736328433696),(827,122609976516767),(830,13490167941),(833,15385147558008749203476),(836,1121500773102043188),(837,16980263108),(850,11807303351597028188189),(853,886400735498763035597200941135),(857,828757449729155124),(872,8855374014617151094836),(876,855785096552300596),(879,7181353014),(882,1711436585126035516),(884,140202430685341),(885,1121499673590530100),(887,6789226065278165745716),(888,140204713017564),(890,139104999809212),(891,110514073116808),(897,1720444884026638398),(898,38387453479834795660148768),(900,851275997957562420),(901,1153061707105099984),(902,16644751560),(908,828760199582089268),(909,122060556394658),(911,1153039715999948945),(912,17114800369),(914,299617156655956188533887336477),(918,77075810226505035684167732),(920,828762940978290711),(924,549700692145365843257385468049),(928,1751936540138848260),(929,1396185707164516383),(930,1787965337157812228),(931,828762948495392820),(932,1751958533056086060),(933,3318039),(935,1126020317460029597),(936,74960485212600413229056052),(937,1769972931565568044),(938,3514653),(939,3547445),(940,314473344264642967556929617951),(941,132506655056073),(942,3318029),(948,3449113),(949,3514649),(950,3547417),(951,440756830163169145189180882972),(952,3318043),(953,3416349),(954,103366442246196),(955,3547421),(956,3383583),(957,1794249),(958,1148540514888941654),(960,3252517),(961,864795044049289269),(962,3186983),(964,3252519),(967,14430011540),(968,3481897),(969,3547433),(970,1787978535861379090),(971,16980304068),(972,1783483730447679532),(973,126035018231867610875183154),(974,1819512527466643500),(975,1842030525603495980),(976,130568490055422470280331314),(977,633902377990552206066352316566),(979,1679523),(980,139652808818716),(981,37783212016539602115731488),(982,1391629878520086536),(983,2150190453584585897409895756611588),(984,1441220604597764125),(989,3547447),(990,3252551),(991,6789203555527171481652),(992,257511175503540295367743766536),(997,3547457),(998,118211594518663),(1000,3285353),(1001,3318087),(1002,828762948361232436),(1003,3449161),(1004,1144046262788145329),(1005,3318097),(1006,262472003637517751443241058334),(1007,85771907293237),(1008,9445872513898734166068),(1010,900800198816596040),(1011,828760198508224564),(1014,131406069620886),(1015,1148544913740849359),(1019,122060220809351),(1021,896305396288897076),(1022,963850593599782998),(1023,846777346602336308),(1024,1035947774888738918),(1027,16980263060),(1029,108505778314892924187762710),(1032,138551887888505),(1033,77380661380295732351074477),(1034,11843381719552337100862),(1035,657604719426961424),(1036,11806488233050628382752),(1038,1121518367771467933),(1040,3481969),(1041,8523251547150365327510),(1042,14429905055),(1043,140752254001312),(1045,299617157098853693286259228704),(1046,140204713033950),(1047,5172608729671458909241187981582493),(1050,855784545856962612),(1054,103366375317556),(1055,10920936402533539455012),(1059,10920981438529343397926),(1060,15790975927630359339028),(1062,11437512786193771044895),(1063,1117012568181407864),(1067,14765236371),(1069,631407152995700067127346233396),(1071,9408924967162623533201),(1074,138552827412601),(1075,7084410015748688412725),(1076,140754468692183),(1078,12349120564),(1087,140202699489415),(1089,8117513257766230212660),(1093,93696437024583479422476329),(1100,702644564997996597),(1102,14765154356),(1105,1130507421997170850),(1108,1153060606586691772),(1109,711649014467035166),(1113,34894767858756870447681650797276955995298635137068),(1118,1040455772226904199),(1120,314473646274736963220564008998),(1121,18112881600840249774432616872984059948),(1122,140752388104349),(1123,140204444147764),(1124,132504641609885),(1125,869299743725207604),(1126,14020390255875379257397),(1127,299617157098853693286393544736),(1128,59488916131983744046680402108340305926),(1131,6004187518583481351833409825325064),(1134,9408965504507206557855),(1135,1080950232232017972),(1136,1148536116573946006),(1137,6936804515419081547828),(1138,101167016222772),(1141,140204511338655),(1143,9408771818932743168154),(1144,117661166936136),(1145,38385793119740276307787798),(1146,9334773163559008436276),(1147,15503646772),(1151,127008023134415),(1156,7932987261437885997188),(1161,7748766872050815147554488925798470),(1162,16711688244),(1163,131951932645510),(1164,16711606324),(1165,8855437072708851196061),(1167,11363464594522804396052),(1168,495234352325363097091336216617),(1169,118211459932317),(1171,4686035996356385349663),(1172,11363937525265336819765),(1173,122060220391571),(1175,13758963860),(1176,14899929111),(1180,7896030709700805820502),(1187,1153054010657964239),(1200,7379517371482253041727),(1202,287221736372624968617094840352),(1203,1396180210076278806),(1204,2535581002713029497046704324870164),(1205,11363757365882650009629),(1206,13208949690512576405571),(1207,127008022716563),(1209,1116972980930379896),(1210,8191075032088595030158),(1211,314474552304843223513463783446),(1213,1787965339640979460),(1217,1711436585125765173),(1233,1080964527896445060),(1235,11363716796102272688133),(1239,120410483196063),(1240,34896808379662800849669149034555489482536300724228),(1242,14093884498193834369118),(1248,623986464858357913336641560662),(1249,11806208974138932191261),(1250,42373604926609097886983108837594243124),(1251,13208422760010325221414),(1253,140204712845474),(1254,106115288719412),(1256,139102919516314),(1257,139104932659272),(1258,936859236566360199),(1259,3383607),(1261,3416445),(1262,111225861386506744799698991),(1263,14093884498193834369086),(1264,1153061708313116883),(1265,14020088509750731038780),(1266,544759509646406076895413289100),(1267,287221736446443472858439221268),(1268,1080982120351064196),(1269,900806792731754519),(1270,16846127252),(1271,11437512784544503603222),(1272,8523395679382683246727),(1273,101167352012950),(1274,3383679),(1275,711654507393851420),(1276,77380661380299579031126178),(1277,1117015317967200376),(1278,1387177408264028189),(1279,2576175535806817837663254319800352),(1283,1116981226327506974),(1284,3121473),(1285,140204712886460),(1288,111225640025578959729721392),(1291,9408668240540568117398),(1292,127008023060646),(1293,990905728213704849),(1294,118211594150038),(1300,2629943),(1301,732933046185684400274856550438),(1306,1080990367828877417),(1311,14765711508),(1312,963856087936049173),(1314,299617157098853683939135225864),(1316,3416373),(1317,11806488200064608370720),(1319,1724914395571945504),(1320,11806425149670160670752),(1322,8117414157133750182035),(1323,119860794368133),(1325,93696104915636158239940630),(1327,3383655),(1333,1085498366040219824),(1334,314474553079777614144353992736),(1335,101166009729078),(1336,62870046294216368882516103),(1337,11400650854583918886972),(1338,309521886338902304169849552916),(1344,1080990367828746281),(1345,14429618309),(1347,1135039062661013700),(1348,15168315597),(1350,314473646385417427662821318694),(1351,11363739317949035880468),(1352,38385793119740276106379296),(1354,257509664014224383754369138696),(1355,1148548762098712766),(1358,1017933926738911410),(1362,38386863053417298511839264),(1365,3449129),(1366,115461875015701),(1369,15385147574505182167100),(1372,11437512784544503603238),(1373,62871706505693199774892168),(1374,11437553318590417379366),(1377,14020097521899197399100),(1378,8892199939423438389405),(1379,2089209),(1381,140753663271072),(1383,9408924972108614131874),(1384,1148555905367113890),(1385,309521886338974364513270726688),(1386,37783433354935644281241632),(1388,7563885733033251340421),(1390,277331515939624790701357154348),(1394,963860487056572488),(1398,1121513960731230248),(1400,14093884496544566927422),(1406,886400735277397600362601693191),(1408,77380661434356521609183406),(1409,14093623317),(1410,15167946885),(1413,14093884496544566927454),(1414,14765236357),(1417,762637562868388334203147034674),(1421,132504910110856),(1423,14899929238),(1424,14020088513050473570349),(1426,7084252354570109820981),(1431,6936696433976968110220),(1432,16712081592),(1433,76775644847480476873851038),(1434,14429708438),(1436,117658348609669),(1438,108203214782563847118413862),(1439,14093884496544365289527),(1440,1387177408263913501),(1441,14698602694),(1442,8377402724799867251619418779992086),(1443,9150553435095270719608),(1444,1148555358362935479),(1445,1144050653183565944),(1446,109960826789897),(1447,869298643609600157),(1449,896317493198864519),(1450,115461677007078480159907902),(1451,17114521750),(1453,1135039061184553108),(1455,140751247319200),(1456,1153060606586724512),(1458,1153039715865460895),(1459,1153054010188095648),(1462,9408708773487305965734),(1463,5131994375935777747448446611333268),(1464,1035937873579024425),(1467,127008760733831),(1469,118211594215559),(1470,7416383839136319127688),(1475,9445818464105330745520),(1482,8855301943827497287845),(1485,136352864600151),(1486,8855337954475728314409),(1488,999920077045473425),(1492,14093884498194169970750),(1493,9297978754048064987190),(1495,9298194926832661831741),(1496,9298059818841827450941),(1497,120959769223315),(1498,14899929223),(1499,1080973869852729385),(1500,138004548583588),(1502,10921017467326362361892),(1503,4686022490505305563183),(1507,122060220588179),(1508,14020088509750529458235),(1509,9150553421901131186296),(1510,14093884496544902029359),(1515,1148550411634475184),(1517,119860861976781),(1520,120960709066900),(1521,11806208975238779297813),(1524,2535600817613557656686692804059165),(1526,74961592138865116760277112),(1527,136354274590840),(1528,549710364806472495737670254724),(1531,13490225261),(1533,127008492937417),(1535,314474553190408538990576066592),(1538,13490167956),(1540,1085473625552068770),(1541,8892118861433455886476),(1542,981900181313749064),(1543,11474167580812160262173),(1544,292173496529775496914805170198),(1546,17114833115),(1549,255035295425001063863829135382),(1551,2109625634075198725154377962881032),(1552,1080995317645164735),(1553,932349587141869713),(1555,13758783636),(1558,72845455265533977341075596),(1565,59489565169092874325779411905010057288),(1568,124826276857168573095288894),(1570,1396151622304055327),(1573,7748560361895811629207),(1574,14905541226988472623148),(1575,16980582584),(1576,17114800312),(1584,8486466154740724072582),(1589,1153042465584054431),(1590,130857387704455),(1591,15839584420),(1598,124826276857169123925016614),(1600,14765711556),(1602,1035925232349929606),(1607,11437445230550092947487),(1609,137454457340082),(1610,14094540948),(1612,14765670533),(1613,140752387833937),(1614,11806208971389683367967),(1618,120959769223301),(1619,120960373203077),(1620,89464975227449398050234376),(1622,968375087236694163),(1624,15839338660),(1625,1148544913740783817),(1626,7637807826662960914582),(1627,9445881521099398504670),(1628,14430052500),(1633,93696104915653750560301097),(1634,11806488200064943972400),(1635,8191322731717166416004),(1636,16980304005),(1637,2150190453584401461496005454520324),(1638,140203907670235),(1639,118211594543254),(1640,1148538865957093530),(1641,1153061708312854687),(1642,1153035314799042705),(1643,122059750637725),(1644,292173496603584993957834391574),(1645,14093884498192558989367),(1646,1148554808942387357),(1647,2040049),(1649,2040001),(1650,14093884498194371297374),(1651,15385147558008749203492),(1652,792358399828260159625506553904),(1655,11363757332347545362452),(1658,15385120549605124513812),(1660,108203214755541699262930991),(1663,631418940022481845457115127958),(1664,1148550410895876241),(1665,13960290502),(1667,77078282337941328869294242),(1670,11363487112520941248532),(1673,14610298723676822274079),(1674,1035923583082487951),(1675,104465954168995),(1676,140204443951261),(1678,37783470270965980770877486),(1679,11806479192865823432752),(1680,140202162667655),(1682,1000352269977598010409483690016),(1687,106113676853276),(1688,88521222651934),(1691,869299743725289634),(1692,14020088505352482988085),(1693,121509860933704),(1697,38387896273750158593155101),(1699,74959267587872811111186552),(1702,314474553079777614144354091049),(1703,115457101795695841719599151),(1704,963857191810539654),(1706,140752388202656),(1707,9150409306713055330424),(1708,9372026980363782176934),(1711,1085494518957334694),(1712,1117014217448464504),(1713,1117012568382251128),(1714,1117015316825890936),(1715,900799095143669793),(1716,15348222528170928521238),(1717,990905730965176479),(1718,140204712976591),(1725,1387137825576951828),(1727,13872514559911377379369),(1728,126456051982423),(1729,6247705149968904236928393518678020),(1735,1080990367829262441),(1736,132506319429828),(1738,1153061706299728032),(1740,2150098845719558045365482201071620),(1746,1130507972356915350),(1748,124809201172684),(1751,14093884491596093415511),(1754,999920077448151185),(1755,15168405637),(1756,1646755),(1759,15503794213),(1760,108203214755541696914022447),(1761,114362699776135),(1765,14899929286),(1768,32947139713126520039424028),(1773,1035942826683719814),(1777,900800198816596089),(1779,140752186957984),(1780,1441214007528095761),(1781,14362632313),(1784,4686036011203685048382),(1790,14094467229),(1800,4686035980413466746909),(1802,132506655056079),(1803,139651399532631),(1804,96718677764131257546350633),(1807,314474553079777614144219832368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2543418 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a111c2190445 0x12bc1118cc91132 0x209c0d682290b46 0x1bca114c7350aa6) (w 0x13f434784eb043a 0x154c10c88270452 0x37c103421d8e6a 0x21a429c420793a2)) (q (w 0x2002115c7350453 0x213a11dc84f007a 0x874115424d8aea 0x2e6a115c2190cbe) (w 0x338c11582b10432 0x87610e87350452 0x8a610e85530aad 0x86610c865f0561))) (q (q (w 0x22a444e87cd0825 0x70c11187971992 0x154c3f0868f0452 0x88e10e83890e6a) (w 0x1b3c58087830de5 0x27d413b8ab88453 0x8ae1dc86ad13ae 0x96616e885b0639)) (q (w 0x297c4fa89c715e1 0x2c0c371425d8c4a 0x98e41e802884c3 0x2bf2135c69b17d1) (w 0xb5c0e481130f5e 0xbb433f868705aa 0x144a089c5e905e2 0x31442be831713c2)))) (q (q (q (w 0x1fb461042778e46 0xf46288277062e 0x14c2cd816084ef 0x2ccc190851700b2) (w 0x2d4c66f86bd0246 0x7b20b0c32b05ba 0x1f12149c2d301de 0x4c440542b199ea)) (q (w 0x1e2c4e38a4b11ae 0x189412e83830f86 0x1ac44c985e30546 0x84c1d6803d131a) (w 0x7560ea80288263 0x1ad4160c03b0a35 0xb060bc82c08607 0x15211cc2390051))) (q (q (w 0x1a5417f40559196 0x19e43428ab2862b 0xc5e1f48cd90f8a 0x44a17fc69105fd) (w 0x984677433581ca 0x98634f8a4913b6 0x351a11dcbdb0475 0xd860c481850152)) (q (w 0xe0659f84ab0c65 0x353a1c4c2c11325 0x121c11a438b871e 0x11e0238a44846b) (w 0xebe2f085eb1341 0x345c18e81f90e11 0x3121dfc32905ba 0x14bc00d40c589b6))))) (q (q (q (q (w 0xd5e1ab80c7099e 0x8fc142853b0489 0x3f40b489e510fe 0x155400b80bb09b6) (w 0x1b5400d40178c92 0xb2414284c1048a 0x26404d887f10be 0x19241ab80170182)) (q (w 0x17c02880178aaa 0x2cbc0a8405180ae 0x15e12183910132 0x62441a80ad1a29) (w 0x21f43b7858507b6 0x63416e830708c2 0x2ee0cd81970df2 0x87c456806516f9))) (q (q (w 0x20ec1518793108e 0x1c9c34d86b7116a 0x54641687151172 0x15dc2c080c50b61) (w 0x22dc2f386a302a2 0xf64144828b0d12 0xa40f1820f190a 0x31616e8cff1162)) (q (w 0x16042d8855901f9 0x2641ec818d0aee 0xd440cb889f07a6 0x5bc42f88de82a3) (w 0xe4404c81510aaa 0x634062832507a6 0x2ec67f889f06a2 0x3f2062c19705ba)))) (q (q (q (w 0xf4c1ec80990aaa 0x3f616e8cff113e 0x2440298059002d 0x227c06280fd064a) (w 0xf8c16e8cff06a2 0x5e05d8197031a 0x7fc35980f31155 0x27cc190872d10b6)) (q (w 0x5c1948835142e 0x5e0cb82dd0176 0x2ee1ae87090331 0x7e41ae81cf0ffd) (w 0xca41df8d17063a 0x3402062c3db05ba 0x3f640b86370aaa 0x62c19e825b0029))) (q (q (w 0x520a8c5850e4e 0x191405d41699aaa 0x4c2c28cd302d2 0x3e40c140bb81f2) (w 0x2340af8a1a82d3 0x1c24059829111de 0x236009870702d2 0xd7438481d90ea1)) (q (w 0x3e4009808d0b26 0x54441780bb07c6 0x102046c18d0b0a 0x2426d848d0116) (w 0x335a004c09d01f2 0x5bc17c80090992 0x23400a8407013a 0x31416e832b0632)))))) (q (q (q (q (q (w 0x3f40a8882f01f2 0x5c2c2811d022e 0x1f9c1ed818d033e 0xb7408e811701fa) (w 0x36d2004c19f002e 0x104466885b10b02 0x22ac6a880d901ba 0x10644f80511672)) (q (w 0x19243df81f904b1 0xb742aa80410652 0x2792020c89f07c6 0x3e42be8ba10b0e) (w 0x2a5c10b4051812e 0x2c432280390182 0xe644f83d30afa 0x17405b82c90059))) (q (q (w 0x1c2456881670e2e 0x295c0c586210072 0xf4c028854b080e 0x25c02b8ad911ea) (w 0x46c09188ab01f2 0xd4444f80410afa 0x6340cb80170012 0x231c1cc400987c6)) (q (w 0x2443e8121111e 0x260cb819b002e 0x2200bc19b13ed 0x147c457400991ee) (w 0xf4201cc1970c7e 0x14c53840418faa 0x1bbc08e829a80a3 0x155432481c10602)))) (q (q (q (w 0x15e01c815305ba 0x89a02ec0410db1 0x133c26d84df0156 0x3e404b802d1816) (w 0x2cc431b402d815a 0x47413f802d1aae 0xb741eb831d022e 0x23616e87be8117)) (q (w 0x2340e18b3111d9 0x65c45b408b8116 0x63404586bf011b 0x1f9c40b408b80ae) (w 0x67c1a8811d022e 0x102045c2dd0116 0xd4443b868913e6 0x1060458057033e))) (q (q (w 0x3104312881b01c1 0x22ec45888b5115e 0xf440b08d8f115a 0x31c04c84c309be) (w 0x7fc0148b95017e 0xf8c31b805300b2 0xe8401e8009031a 0x1c2437580f301f2)) (q (w 0x27cc19087471662 0x2416e868907c2 0x1060cb80410116 0x10445b88ed00b9) (w 0x10602b808b032e 0x223a029c19b112d 0x66c41280578a3e 0x176020801700b3))))) (q (q (q (q (w 0x10402e86bf00a5 0xcac02c80528083 0x19241c940598082 0x1bd202ec05905ba) (w 0x32d410280d51b4a 0xe54324854f16de 0x22e1e8811d0ab6 0x1d440b580370709)) (q (w 0x156c1ca88df11ea 0x1ccc33440378116 0x6341f1805d006e 0x164020832b0652) (w 0x236c2bf84ac806f 0x70c476851f102e 0xdc00e80130032 0x67c02c80410656))) (q (q (w 0x17631f8058806f 0xd8439c839101b5 0x36c02889728117 0x359404d8c2d0e12) (w 0xc946118d610116 0x5b2028c4e305ba 0x109c26881811ac2 0xf443848099057e)) (q (w 0x142045c4e307ae 0x14604580db1aae 0x2b4605809b1ac9 0x25e271870902ba) (w 0x2bc6ab81470491 0x15646b08d651846 0x3cc0b5409d89c6 0x27402880af828a)))) (q (q (q (w 0x14643b808b012e 0x6a045c64902d5 0x140204bc11d1846 0x26c04b8413082e) (w 0x22c0a4864902de 0x5ba045c0af01b6 0x22c1e880990c92 0x7c20b86988117)) (q (w 0x26c00d8da906a6 0x302c01685830af2 0xf44159815d015a 0x138c16e83910e12) (w 0xb42aa808a805b 0x240c68059006e 0x22e47b8872805b 0x144016851f10e1))) (q (q (w 0x164020832b031a 0x23b2016c05d033e 0xcac02e802d1bd6 0x83406a402d8082) (w 0x63466a80ab18d6 0xb4004873f00b2 0x10419583e3006e 0x354324892e80a3)) (q (w 0x17605585a70af2 0x63402e852110dd 0xf8c01b873f00b2 0x14443b8009005a) (w 0x166020832b033e 0x22a02ec18d1935 0x160c02e80e10c4a 0x1adc41c882100b2))))))) (q (q (q (q (q (q (w 0x21e42f6869b0d42 0x14443b887510f6 0xf8c01b802d0e7e 0xca4014832b0012) (w 0x232004c19f0082 0xcac00480170072 0x332466340098082 0x262a016c4eb0fee)) (q (w 0x147c49a40378186 0x10628e87e48073 0x337c4b980c31bc5 0x1c9c38540518c6e) (w 0x14402087fc80b3 0x1322020c4131b72 0x15f43be405d89ba 0x23639184f88117))) (q (q (w 0x222a04bc1211271 0x17ec46640998d5a 0x27635389ee8137 0x2d6a057c6a70621) (w 0x13cc28c40b18076 0x2de39389f88167 0x12205dc0c309ed 0x17d430540498d4e)) (q (w 0x3060cb8c9c817f 0x17ba062c5f515b9 0x1a841a740c78d62 0x36e0d5848081b3) (w 0x180a06ecdb90965 0x740c340e18d4e 0x3e60c9854481e7 0x9a207ec27102b5)))) (q (q (q (w 0xdbc1b441178c5a 0x51e3548912828b 0x7a20a8c1a11389 0x944461415b8d3e) (w 0x57e354827882bb 0xbfa0b0c1bf0579 0x59e34887191146 0xa20b4c2b50051)) (q (w 0xaac014416b8572 0x5be161802882db 0xa20c0c3310051 0xcb401441838672) (w 0x6661998028830f 0xa20d0c2c50051 0x21401441bf855a 0x1fe03f8028810b))) (q (q (w 0xa20e0c1d30051 0x7e401441cf8652 0x7660fd802883a7 0xa20f4c1fd0051) (w 0x74401441f98402 0x75e0eb802883a3 0xa2041c0830051 0x7fc01441fb845a)) (q (w 0x326064802883fb 0xa20ffc2310051 0x8dc0144201845e 0xa61198028840b) (w 0xd020f0c21303c1 0x84c1a1420d8426 0x85e109833e841f 0x22ca109c2130675))))) (q (q (q (q (w 0x178c09442278bea 0x1e3c6fe81008253 0x8be01d87e4845b 0x782118c1d50b75) (w 0x7862db85bb04ca 0x8ba102c16f0409 0x25ca119c6370a42 0x90e31b823799be)) (q (w 0x90a122c1f90bb1 0x2ab417642338466 0x17c4117424399ce 0x1a14589422f8c6e) (w 0x181437286e10a7e 0x276c12181c50b7a 0x13ac020822c8487 0xffc0e98b4e8083))) (q (q (w 0x4841e48a6f0646 0x372a0e9c307030e 0x30c275857d08ae 0x18dc28f8236845b) (w 0xc9a020c0410ffa 0x2f341544237844a 0x7ec65682328493 0x61c10240318062)) (q (w 0x7460e8820083f7 0x5ae0b581bf0495 0x9320dfc04b026d 0x61c5b642018af6) (w 0x1ab4186420583f2 0x10a42df424d875a 0x17844c942518c22 0x1a4c10a8d9112fa)))) (q (q (q (w 0x265401e898d09f6 0x25f210ac4290aa2 0x18446e189930bd6 0x16dc6db8a89082e) (w 0x10a427d869309de 0x10a464082150f4e 0x17c41142158aa2 0x91469b818708a6)) (q (w 0x96e2a082b684b3 0x352132c1d703fd 0x1b7c1db42698a8e 0x37c44da84850776) (w 0x27d441989db0c4a 0x1b1435086b71062 0x9e6283894c84e3 0x1a140b981750e01))) (q (q (w 0xbca0b9c2f102ae 0x31a0bac0e905ae 0xeac4f3427f83d6 0x1e41518c1e850b) (w 0x32435f42898bc2 0x157420d82fa8193 0x1dc3eb8aab08ba 0x33e34e80ce80ef)) (q (w 0x2c12108cb7b0421 0x1afa145c5b303ae 0x326444c42918302 0x3fe07f8a828537) (w 0x622154c42f0251 0x87a155c5170b16 0xa8c60d42ad8f16 0xad652786fe8567)))))) (q (q (q (q (q (w 0xd3215cc69303c1 0x31f415640338066 0xd9c30b42ad8bc6 0xc7414081fe857b) (w 0x1bc0e48a948503 0x178c0f5836280df 0x108c15c84fa8587 0xdec0b0831c8573)) (q (w 0x5861e589cd05ba 0xb1631d84b10cdd 0x251a0f4c1e91abd 0x348420542c98af6) (w 0x199c68342f98afa 0x2ee217dc63517ae 0x77630f81dd0856 0xf0a0e8c08903a1))) (q (q (w 0x1fec24d83cd02ce 0x372c17c8d210972 0x1c520b3c57d09d6 0x12e417c431187e6) (w 0xc662758dcb0e2a 0x3254134431d8afa 0x352134c7fb09fa 0x309a105c4e70416)) (q (w 0x23ac5a481270fbe 0x4f4191869105ca 0x70c0c381f9040a 0x204a0e1c3cb0416) (w 0x7640444205899a 0x151c2bb85a88113 0x6c00a823283b3 0x640204015803e)))) (q (q (q (w 0x244470401b8026 0x2dc0ee80410246 0x2cc34786910036 0x62c00a857d1692) (w 0x2e1a00dc4750796 0xdf41c38c090c7a 0xf2c4e681611a2e 0x2465658014803f)) (q (w 0x2d9413d8b670029 0x379c04840b38352 0x160c00a409196ce 0x151c02e40b784f6) (w 0x520b0c5ab0b4e 0x2d7c0b085810aee 0x7060e0830083bb 0x16441ed81210f45))) (q (q (w 0x4c00c805084f7 0x61c09e4051803a 0x146028813a827b 0xaf41788dc10479) (w 0x1a8c35389368277 0xb960fc8a18847b 0xbec3f784d90029 0x1c9c2be8cb70d1a)) (q (w 0x3469242fb999a 0xc8e25284c68643 0xca66aa850d0029 0x238a195c5211265) (w 0xb7c54e432d91be 0x17404585aa85bf 0xcc638e8c1516c2 0x52060c2a30181))))) (q (q (q (q (w 0x1c9c0c587130daa 0xd9c5e443338afa 0x1eec1b7803e8673 0xfe1d483a30eae) (w 0x7a19dc36f0a1d 0x5439484d90036 0x6e23a83cb0316 0x8ca00fc1d50051)) (q (w 0x6411940298232 0x702009c01d0026 0x664f482dd039e 0x76009872b02cd) (w 0x46608c842d0c6d 0xc820b3c5150c6d 0x3c4074813303e2 0x1d5c1b7814d018e))) (q (q (w 0x26044c489330f96 0x148441d898512fe 0x10bc28981030d6e 0x12e4416869d146a) (w 0x13ac28887f708aa 0x742063c23d000a 0x84456883f507e6 0x1c3c286871f0022)) (q (w 0x1cac11683cd0632 0x115425c80c7092e 0x4c27585110fee 0x22340e58b40818f) (w 0x1d5c08485230efe 0x20ac467883b053e 0x1a8c1b781970d6e 0x26144bf8989115a)))) (q (q (q (w 0x8b401184970a42 0x2f1c4f481210dbe 0x1a7441680c7060e 0x12e451a85130a0a) (w 0x13ac28887f708aa 0x233c08c89608047 0x22344c4819b0d36 0x18fc24b85211762)) (q (w 0x31c0cc801c818f 0x6427f823d105a 0x115425c80230ff6 0x14443fb8513146a) (w 0x8e200cc01309d6 0x62011c08303ae 0x24a42dd40198186 0x324a063c63917c2))) (q (q (w 0x31c36a853d01be 0xcaa063c5b309d6 0x31a06fc01917f6 0x6427588ff0aaa) (w 0x1a9c35b883b0eae 0x11ea063c69d01be 0x31c009887d0516 0x642838293109a)) (q (w 0x1adc41d87570f76 0x31e34e80df0d4e 0x1544625848d0b45 0xe84063872b0416) (w 0x1adc41d87bb013a 0x372c34e80df0d4e 0x40c00c84eb11fe 0x10204ec01316ae)))))))) (q (q (q (q (q (q (q (w 0x85414580d50bca 0x141469088ff013a 0x106009801909d6 0x645ab828b13d1) (w 0x23fc13440418082 0x4c2758d211b96 0x6600c8041013b 0xb12020c97b015d)) (q (w 0x18ec38786d702d6 0x1c9c06184eb05f2 0x4c17d40af8026 0x6600c80af815e) (w 0x272a01fc03f0675 0x176c44640c78026 0x1d5c01f89fd1292 0x2dc206ac2d31302))) (q (q (w 0x30c00c8bb705f6 0x9fc4bf40df8026 0x1fec27e8d3b11fe 0x1a6c35b883b01aa) (w 0x148449986a71312 0x13ac69080c30032 0x372c2178b570206 0x6600980df018e)) (q (w 0x326206ac7fb1505 0x13ac47f81099a76 0x2a5c12141198186 0x20cc1d08757085a) (w 0x1a8c35b88cf1076 0x46417c897f0972 0x37c6e5836f032e 0x34845ab811b0466)))) (q (q (q (w 0x6441288ad09d6 0x31c29089890d36 0x139c08440df8186 0x30c39583cb045a) (w 0x34845ab811b0466 0x37c06a410989d6 0x8cc29081091292 0x34846e580190236)) (q (w 0x4c27580c316ae 0xdbc59240198afa 0x13f4035889881ab 0x11941ce8083091e) (w 0x13ac222852b08d6 0x5d2035c013083a 0x2cfc36f40df8396 0x7fa084c5fb0bee))) (q (q (w 0x5bc0fd828d0062 0x3662018c5b3030e 0x1a741d6850f0092 0x2663dd80990d4e) (w 0x45208cc2d506a9 0x19cc608404b8096 0xdb416982850216 0x42c249413381de)) (q (w 0x21420b5c2d30d62 0xb8c18f417584c2 0x70600983d10496 0x120a0fdc1eb1579) (w 0x343408942118af6 0x90e40a83e8847b 0x9a626784db0029 0x353470f83b31149))))) (q (q (q (q (w 0x91c452427f8546 0x844640429f8302 0xb16009871b0423 0x100c39981630121) (w 0x10a43e642e38366 0x215c64082fb8466 0x19cc33a431f961a 0x26fc45b83b30842)) (q (w 0xdb42b2857d0afe 0xc8644b80ef00a6 0x19b443482c90029 0xa6c27e42c98e66) (w 0x5466685868537 0x1641c684dd09b2 0xcee0c186ba80b3 0x8ca19ec377123d))) (q (q (w 0xcfe27589f10516 0x245a0d1c1a303a5 0x13ac27e81d38fee 0x13ac6538bec8683) (w 0x8cc3ec82648687 0xa3465685d70896 0x9162d981f9048a 0x85a09ec0130279)) (q (w 0x146395805104f6 0x85e00981871589 0xcea132c1ad0121 0x4c38d427b8e76) (w 0xb1629f82c4851b 0x4840b4816d0381 0x33ba090c1870346 0x2ffa0d1c69f14e6)))) (q (q (q (w 0x2c2a0e0c36f0d3e 0x26840c789df02ee 0x61c4128245116e 0x210449f877713ea) (w 0x1b1437181a31096 0x26dc34f82c5137e 0x88c4de837901de 0xa1c00881d082ef)) (q (w 0xfd41e583c507e6 0x143438f831d045a 0x348414d8bef0626 0x225c0bb872b16ae) (w 0x16b2008c01309d6 0x1c7c6f38bef1ac6 0x1eb46774177835e 0xd020e8c37901de))) (q (q (w 0x44116c5550422 0x5cc09b401192aa 0x22dc178818f0cfe 0x214442588250eae) (w 0x1b8c49f876b0eaa 0xde40d188490d06 0x5ce362869f058a 0x5cc116c22d112d)) (q (w 0x8b20b9c223137a 0x261c03c817301de 0x3bc1bc845082e7 0x22dc0818897031e) (w 0x1cac0288b57118a 0xb140b989bf0afa 0x261c03c8223137a 0x4606189550022)))))) (q (q (q (q (q (w 0xf4a028c0130495 0x4c1ea41738026 0x92e00987fa845b 0xd72143c01317e1) (w 0x4c44143138026 0xd0600989088677 0x179217ac01305e9 0x4c296434d8026)) (q (w 0x27e009809e869f 0x1b42086c0130219 0x4c0a843538026 0x28600980a082a3) (w 0x2b3a016c0130059 0x4c12c43558026 0x156009805484b3 0x652009c0130501))) (q (q (w 0x42c0e8419580e6 0x26fc2be80ae8503 0xde40d186c5015f 0x26f4162889701de) (w 0x99400889550446 0xd5e4aa80110e7a 0x75e0eb80330471 0x8042ce86190ce1)) (q (w 0x75c5a38bed013e 0x5bc39e84eb0122 0x24fc10b81870446 0x27e4aa801106ae) (w 0x225a0ebc9fb0421 0x22dc0c681ad0502 0x88c4de80b30122 0x24fc4aa80110e7a)))) (q (q (q (w 0x29210bc09f00f2 0x2fc06283bd0ae2 0x1b9c09f808f0126 0x55c0ac833d057a) (w 0x1dcc52489db0ef2 0x1a7c09b87670eca 0x23e362837901de 0x23c08181d7163d)) (q (w 0x26f44b889ab058a 0x27c03c864d0446 0x21dc0c680b3116e 0x2440d6889702ee) (w 0x23e4aa80110e7a 0x23c4df83550035 0x261c10b89550022 0x22641f740118186))) (q (q (w 0xd2200dc1b31992 0x25400180710576 0x1e040138a75006a 0x1e743cc875d0ee2) (w 0x1ec41f48299068e 0x1f140ab8159033a 0x1a0c3d5876b0eaa 0x6c4de869f1092)) (q (w 0x26dc4c389ab058a 0x225c1b680ef00a6 0x8440e9401b8022 0x9e2ad84eb0366) (w 0x2d2c0d140358036 0x39448b893f1a42 0xb1410884fd0686 0x1554275801106de))))) (q (q (q (q (w 0x6c01a89bd00e3 0x154c10882c88037 0x22da047c01b006b 0x3844147893f104a) (w 0x225c1b68053058a 0x2bc049c69f0022 0x23e00d808f137a 0x26fc49f86c50345)) (q (w 0x13f402c8bed01ca 0x13ac2aa85150422 0x26f4008836f058a 0x6e047801b05c6) (w 0x534005812f0381 0x4e445b8825127e 0x212c3e587bb0eae 0x155402c89bf1586))) (q (q (w 0x23e008836f058a 0x26844db82c3127d 0xc8411682c917da 0x33242a989bf1132) (w 0x13ac00880c70366 0x6c415f8204812b 0xccc49f83db02e6 0x40c2a88bef03a2)) (q (w 0x1c9c5ab80590122 0x25a404989b7137e 0x3bc1b68095137a 0xf8c162889700a6) (w 0x261c00d80790022 0x4417180270023 0x26f403880108037 0x26f434f808f0036)))) (q (q (q (w 0x4606180110036 0xecc5618a091c31 0x5e4008401b86de 0x35407281a2804f) (w 0xa3425e85551506 0xbbc453857f143a 0x13ac13c89590d8a 0x9840978d6880b3)) (q (w 0x1ab40e083ad0346 0x1c61b782d30d8a 0xc2c2188d1d1a71 0x1a043d988051096) (w 0x5340d186830eae 0x23e358836f05a6 0x39407787a9147d 0x16403889a5011e))) (q (q (w 0x2a0a02cc4eb007a 0x167c2c5803302ca 0x2ed420c83e70b42 0x24ac3e5828d1b96) (w 0x1b8c14f884b0afe 0x250c49686c506de 0x6040028059126e 0xf435f86b90306)) (q (w 0x22d2019c31b0d3e 0x212c41287cb0272 0xdbc0388ac3127a 0xcc4dd827b12a6) (w 0x2b1c275831b0d3e 0x9e00882c5004e 0x6044a480cb1265 0x1afc01e897f0306))))))) (q (q (q (q (q (q (w 0x26144c581791312 0x9e0088027158e 0x33242a98211069d 0x742019c4eb100e) (w 0x2ec0818891031a 0x8ec2bd8ccf118a 0x4439d84eb007a 0x6340e88d2e811f)) (q (w 0x1cec58f80bb0206 0x8442a880148127 0xbbc44d40958af6 0x2ec0c68281112a) (w 0x155439d808f0126 0x23e0088095051a 0x1644dd807112a5 0xb141838005011e))) (q (q (w 0x16603c801109d6 0x24dc35480ef0251 0x1449e8943110a 0x269400d88b080e3) (w 0x44a00dc69f129a 0x212c0e3840d0eae 0x1a0c3718a75100a 0x25a2047c69f0d8a)) (q (w 0x23c44d89590336 0xa3a00dc0d50036 0x22544a988b50336 0x2a0c072801b1376) (w 0xcbc41289e901aa 0x10bc02c86df00e2 0xa3458f8dcb0aaa 0xc6c34f8171012a)))) (q (q (q (w 0x2a0416285050066 0x6e0138011007a 0x1f1452f8a490479 0x248405d40598f86) (w 0x24cc1118989012a 0x1c60b8832f0e76 0x159418d8bc70059 0xecc0cb870514da)) (q (w 0xa8c4998825115a 0x189403889490586 0xf44bf89851316 0x6e00880270036) (w 0x9dc10983f30651 0x15f439183190d7a 0x9c00d803d0b0e 0x21437b401b8022))) (q (q (w 0x6e061801a804f 0x8e2016c10f0875 0x42038c1ff055e 0x22c2008c01b19be) (w 0x1c3200dc937104a 0x190c12c40858022 0x7e46ac85d7047e 0x3c042408f8b66)) (q (w 0x64401189a2801f 0x22f46ac83c702da 0xdfa011c1f90b66 0x3744370408580ba) (w 0xa5a049c6c51586 0x343cc8c4d0c62 0x36033806d0e8a 0x2e2033c72b03b9))))) (q (q (q (q (w 0x5a4310406d8326 0x3a04fc2390b72 0xcbc49a40a599c6 0x44052894a815f) (w 0x313c0c182f68173 0x2ee007831b0172 0x313c05d821d0425 0xbda05dc00f0636)) (q (w 0x14744bf40bf84f6 0x1e944eb8a5b018b 0x3bc12f811119de 0x3c01e80b91b02) (w 0x3c05d80bf06f2 0xa4400740bb8172 0x31e1348154817f 0x3c05c832f05ed))) (q (q (w 0x15ac15b40bb8176 0x26d46d782410dc2 0x1e943ab89f51096 0xb4c34f8bbf05e2) (w 0x21c206ac6c50c4a 0x2344578de9018e 0x266414287c50e46 0x33bc065869f1492)) (q (w 0x5e44c689350636 0xdb4007803d0022 0x262a063c19b01de 0x154c1d083ad0452) (w 0x147449981110ba6 0x66c1f1831b0e5e 0xf405d80c71b02 0x2b1c4c5410f801e)))) (q (q (q (w 0x31428e89330196 0x3c01e80c7021e 0x1844c940c78176 0x31e00880c700c3) (w 0x1a7c05f805914a1 0x5e44c6897d0636 0xf4008895f131e 0x66c077836d001e)) (q (w 0xc6c28e89d280b3 0x162087c059001e 0x189c59e41138a3a 0x34344fe82bd1996) (w 0x1f0c3e28a5f1492 0x294403785410a86 0x2fc54082a30102 0x256c4c0897f0d5e))) (q (q (w 0x164087869f0226 0x3bc1b6800f007a 0x4406380610336 0x159c0a340598176) (w 0x18243038a5f13ea 0xa8c5288ad50f86 0x35341d883a70d8a 0x1dc14e833480df)) (q (w 0x297c3e3869f098a 0x1f144ed8a490f86 0xc6a03bc7c91042 0x352040c00f02f2) (w 0x2564002837901de 0x24b401e894d158e 0x3c008827b1296 0x253205dc45b04fa)))))) (q (q (q (q (q (w 0x4d2063c03d19c6 0xb4c0f58cef0222 0x354671892c81ab 0x36041bc80ef018e) (w 0x3c05d80b9007a 0x256415484648177 0x108c563805d0a7e 0x25344a2877b021a)) (q (w 0x1abc077894f007a 0x44197894b129a 0x2ec05f800f007a 0x20402c845b04fa) (w 0x24d422789988177 0xf9a063c0111482 0x1dac3e281370222 0x11bc424868300ca))) (q (q (w 0x108c02e853f004e 0x3bc0cd877b021a 0x3c56380c706f2 0x9e05d808100b2) (w 0x24f45638e111375 0x3c05d8081004e 0x14fc0864027817e 0x3bc0cd8969017f)) (q (w 0x20405d805906f2 0x25d40804027804e 0x2c400a84bb005e 0x16842a88d0308de) (w 0x1ae4086805d0b32 0x22d4017c77b0846 0xde436e89bb00da 0x2ec0138993158e)))) (q (q (q (w 0x3c00880590102 0x32c563889a804f 0xa44442803d1122 0x20400780a5110e) (w 0x1ba02cc027112a 0x119400b889b085e 0x108c017872300ba 0x147444686b90ef6)) (q (w 0x224c4448011111e 0x294443836f0dba 0x225402c85e30102 0x3c01e80271122) (w 0x13ec3498a86804f 0xae2017c42308de 0x7f42024059994a 0x8ca036c0e30466))) (q (q (w 0x2aa041c08300fe 0xbc2358c610886 0xf4211807d0106 0x1f63578cc2805f) (w 0x3c008881d0b19 0x252a052c0270aaa 0x9ec4a480110a3a 0x165c0b540b1801e)) (q (w 0x1c8c68c80db115e 0x444c680cb1332 0x9c2aa800f007a 0x262a05dc08106de) (w 0x25fc45680cb19ba 0xf405d817d0a3a 0x3c013827b0aaa 0x2c604080b106de))))) (q (q (q (q (w 0x31e007801115d9 0x31c28e82911265 0x2e2058c00f0162 0x31e007803d018a) (w 0x87a065c03d0189 0x262c06d8b4d173a 0x1e4442c873b136a 0x14743db87bb1292)) (q (w 0x2e406381eb00fa 0x155404080a50aca 0xf40588a81004e 0x23cc70b407d801e) (w 0x2ec109811118a2 0x1f41f1836f0546 0x2c40078081060e 0x296057894a80fb))) (q (q (w 0x14744a4832f1265 0x1f40078011014a 0x2be2af8324814b 0xab400a863903c6) (w 0x2ba05cc5650af2 0x52405a84e50c72 0x6140c486010b4a 0x69404b84b50172)) (q (w 0x91c6a688af0742 0x25f403c82a306de 0x211a057c555161a 0x1dc55588210b8a) (w 0x13146f487c70f92 0x266439180db10e2 0x24d45868233015e 0x257c4c7898d12fa)))) (q (q (q (w 0x9c0f285550022 0x1f4007803d1502 0x20405282a306de 0x32c00740778162) (w 0x19455d40af80ee 0xd6c05c8269002a 0x47425a80a90c02 0x1132054c1a50aaa)) (q (w 0x37a403787c30a12 0xe84054886f033e 0x1b141238d4d115a 0x256c4c082a306de) (w 0x1284303852880df 0x1b2419c89830696 0x1d143d786391a26 0xbac07280e90a06))) (q (q (w 0x8840ca81c70392 0x276c55587691456 0x2d346f487c50f8e 0x36c4f588ad10de) (w 0x262c391808d1a32 0x2c34119804300de 0x14744c0895b1266 0xdbc1518077015e)) (q (w 0x54c03e80a507c6 0x7942aa80810d3e 0xf40588a81004e 0x440174043801e) (w 0x3c04086dd004e 0x155402180590086 0x44030402f804e 0x18c19b4043805e))))))))) (q (q (q (q (q (q (q (q (w 0x24f44dd8111075a 0x1abc34f8291158e 0x9f41b7803d133e 0x26bc00a406188b6) (w 0x10c02c806080c7 0x442aa802f1326 0x460408027001e 0x36c1348d950155)) (q (w 0x2b1c4cc40278356 0x10e01d897c805f 0x3e0088cdf001d 0x4628e803b1265) (w 0x336c1b786c502e9 0x1e6432a804080b3 0x1061838005001e 0x3c34e8be305e1))) (q (q (w 0x1be127825480c3 0x1de04781870489 0x1f64b7857f067d 0x262040c2191295) (w 0x1eec007800b020e 0x2214412887c811f 0x2f3425187dc8133 0x173c08b832719ca)) (q (w 0xa0c15e86070a82 0x1a8434e80ef01b2 0xbb2052c6c5001e 0x2a60078d7b084a) (w 0x1362e3804d0b91 0x2a2040c081132d 0x70a037c62500de 0x194402640a98e56)))) (q (q (q (w 0x1a1c09d8d1f0532 0x8941398326815f 0x3c34e82bd1be2 0x1a7416382f08163) (w 0x27c411940b5801e 0x2ee290800e8173 0x1e5c664834107dd 0x1a1c1c5804c818f)) (q (w 0x32e31286a30d0a 0x250a06ac1411331 0xc206cc9350032 0x644c6403183f2) (w 0x34bc04840db934a 0xce2071c2790e7a 0x3c34e89831ba2 0x22bc00c88ba8203))) (q (q (w 0x256400c894a820f 0x1a74353803e821f 0x1cf4132403f801e 0x26417184788227) (w 0x1246cc80608133 0xb4c0af83ad049a 0x12607480f1001e 0x1864c780191365)) (q (w 0x45e4af801912f1 0x4761bb81bd0169 0x16e007869d00b5 0x3c34e80eb1989) (w 0xc8c32d40eb86d6 0xd9417841298c1a 0x4be007869d05aa 0x4d61458bb30465))))) (q (q (q (q (w 0x196425182350a6d 0x18b406683b10bfa 0xa64007869d13ba 0x30c10e8988819b) (w 0x4ee05d808104f2 0x4fe4bf80c3059d 0x5064c480c3132d 0x14e20a3c1f71331)) (q (w 0x52638e8c151ada 0xc64a480311265 0x5364c980191375 0x257a0aac0c31309) (w 0x144b1895b05ca 0x1624035801482af 0x18e2035cbfb0b1e 0x31c3cb85b3040e))) (q (q (w 0x4fc0a084eb11fe 0x50605d800f027f 0x5662d988bd0269 0x156c0f2808301b9) (w 0x25f42a9810d01bb 0x5060a089970176 0x5020b2c51f001d 0x2aa0a0c00f0a3e)) (q (w 0xec2d981591966 0x21637480848157 0x3c05d8505027d 0x1d5c4d3808e827f) (w 0x14169800f0d3a 0x31c499408f860e 0x20ec0dd8992818f 0x263c34e808f0606)))) (q (q (q (w 0x11a047c00f0d42 0x3343cc87891b7e 0x27d4410805b1a1a 0x20c441c87930eae) (w 0x17b415186b71076 0x1a844c7895f0d3a 0xa9c0478389001e 0xba40a0813b0aa6)) (q (w 0x4fc16780450176 0x5244cc4047801e 0x4fc1678045008e 0x3c09f8865001e) (w 0x11e28f86de808b 0x23e06182231291 0x3c047851f0101 0x79c1c783f08103))) (q (q (w 0x23e2f386a30c62 0x1bec006804b026d 0x3134124804d0e96 0x1a1c16b80cb01fa) (w 0x4bc39283e90d0a 0xa4c35281ed01f2 0x1f2c077836d0336 0x297c41d87570eda)) (q (w 0x1adc41889f50212 0x3600786a30d3a 0x50c38186810d55 0x12e1d68109167e) (w 0x3360aa87330de5 0x12c3128b550aa6 0x2a3c0af810306be 0xeb400580eb0092)))))) (q (q (q (q (q (w 0x1eec3e5883905a6 0x42452f883b0eae 0x1adc41889f50a0a 0x3c04086a30d3a) (w 0x2344317843a8017 0x2d540664049809a 0x40c08a83b304ba 0xbc4012835f026e)) (q (w 0x20ec3ab876d05e6 0x1a7435b883113ea 0xc282800f0d46 0x1f4c02440258002) (w 0x1263a987870f3a 0x974025c09902a9 0xbc4012819707ca 0x40f980490d0e))) (q (q (w 0x1e743a5855314be 0x42441d875700b6 0x1adc41889f50a0a 0x3c04086a30d3a) (w 0x5541af84028003 0x360c0e580cb05da 0x297c3a4877f0002 0x20c44fa85050212)) (q (w 0x20ec3ab808100b6 0x3c351869d0d6e 0x1bc2fe804a8003 0x20ec3ab80011af6) (w 0x1a7435b88391042 0x34005800f0d46 0x6ca000c0810a0a 0x2ec022800101ca)))) (q (q (q (w 0x15cc3de87f88003 0x1b2c2e384a71876 0x1bfc38185fd0d02 0x297c31880fd0762) (w 0x1a7435b883113ea 0x1414000800f0d46 0x602280bb0102 0x25f400680dd111d)) (q (w 0x4007851f0102 0x552000c0bb008a 0x42ef80bb006a 0xe22005c045001e) (w 0x177c005800d8a3e 0x6022800f0002 0x2e4ad80c312bd 0x6fa012c00f0a3e))) (q (q (w 0x7b41ba868700d2 0x1db4077836d0336 0x20c452f883b0eae 0x1a8c34e85e70d6e) (w 0x30c0634035801e 0x1adc41d87bb03f6 0x3c351869d0bce 0x121c09440498102)) (q (w 0xa8c312865d1422 0xfaa006c00d0bce 0xa8409b821f0e62 0x1f6c0068073033e) (w 0x1f2c686805b0f3a 0x20843ab87930eda 0x27d404780471072 0x12401c883114be))))) (q (q (q (q (w 0x1adc41d87bb03f6 0x204351869d0bce 0x15c2ad82a7001e 0x1eec0fd8047006a) (w 0x297c4fa808f1076 0x1a742f386b71062 0x23c404086a3004a 0x4107800f0092)) (q (w 0x9404083e30d6a 0x605d800f008a 0x8a2006c019006d 0x1854497816310ce) (w 0x99c02e85a30116 0x282c60a871d0662 0x147c2a989990de2 0x4007800d11e2))) (q (q (w 0x170405d808107c6 0x61c0364001808a 0x5845af80b6804b 0x3c0618864806b) (w 0x600080bb1312 0x21f4448806b111d 0x22b40908932806f 0x8da01cc97d1292)) (q (w 0x116007869d057a 0x11e4be80191315 0x12644d8019111d 0x472025c1c517ed) (w 0x20cc4ed883b0eae 0x3c4b580a480af 0x1cac0d4803480d3 0x1ae023800d1332)))) (q (q (q (w 0x252a036c10f020e 0xc44bf406f9192 0x1c020403192fa 0x52c3d087950006) (w 0x8ac120879f0f32 0x193c2a089d713ea 0x68c3d287570c12 0xde44b583fd059a)) (q (w 0x1b1400786a10d3a 0x15fc48d404185a6 0x25fc44888b1131a 0x25f403e88ac80e7) (w 0x2060618ae480fb 0x1cc2fc81c500fa 0x22e007864d0082 0x108c09a84d31b85))) (q (q (w 0xdc06185551382 0x436e807d001e 0x23e05d864d00e6 0x1adc41d87570115) (w 0x2ec34e8041011e 0x10600780010d42 0x8a00dc01b1319 0x252c011c935030e)) (q (w 0x10400d807d0186 0x2ec03686f90c9a 0x1c0fa401b801e 0x6e43c287a109d2) (w 0x17cc407880d0fa2 0x1e943ab854113ae 0xde44b582cd0346 0x1b1400786a10d3a))))))) (q (q (q (q (q (q (w 0x38c4be400785a6 0x38c03780368083 0x24d201bc0bb0082 0x106061894b036e) (w 0xdc00380318062 0x1b4000801b04fa 0x52003c00f0176 0x35ac4f680870e9e)) (q (w 0x34c400dc555125e 0xde061888f115e 0x3bc01b807d12fd 0x1e05d800701ca) (w 0x29540b3811f0555 0x22344568d2f0aaa 0x714658897d1292 0x2a3c2fc803786be))) (q (q (w 0x20ec3ab864d0b82 0x2c2c2b28df10742 0xd1430289f50d8a 0x20c452f840d0c4a) (w 0x177c351869d0d6e 0xdc179406f801e 0x33e43ee868713c6 0x1bc05880450952)) (q (w 0x12141d085650c0a 0x2c2c2068069068a 0x170436286251be2 0x20ec3ab80570c9a) (w 0x27d452f883313b6 0x1adc41c88211062 0x3c351869d0bbe 0x223201bc00f00da)))) (q (q (q (w 0x2232022c9490226 0x1cf405940398072 0x30c037c949115a 0x10e13e804300fb) (w 0x2efc4d84037806e 0x27d441d87bb05a6 0x19f401240879062 0x252c45789351482)) (q (w 0x2c8404380390186 0x3c43628625081a 0x401b80e901de 0x297c41989db0176) (w 0x1a742ef86b71062 0x10c00780070d46 0x1e05d800f00da 0x25fc4a480771265))) (q (q (w 0x2d2012c6f90c9a 0xde1bc8b410096 0xe64a481b71265 0x1e007851f000d) (w 0x10e4c080c3131d 0x2ec00780070a3e 0x1e5400180de800f 0x1e640a587810f36)) (q (w 0x2c842b681010f3e 0x15c452489db10b2 0x3843d987bb0ad2 0xb4c1dd848b124e) (w 0x1b1400786a10d3a 0x252c011898c8007 0x9432686f90186 0x55c00380010006))))) (q (q (q (q (w 0x1144be40038176 0x960b78a6a8047 0x944a685071295 0x2ea4311802309ba) (w 0x122c07087bb10b2 0x8e00786a10776 0xc2025c0c31269 0x2ec001827d0046)) (q (w 0xe0038001001e 0x2c844b6826f1615 0x12144ed8a5f13ea 0x37c435b88331062) (w 0x1a7432686250bbe 0x8e362800f0d42 0xe41dd80e10089 0xc613e800f12fa))) (q (q (w 0x188c01280c31295 0x122c3dd88591752 0x137400786a10776 0x8c13e80310082) (w 0x400780bb0006 0x8544e04003800e 0x223c5208379059a 0x344cc8067035a)) (q (w 0x3c05d80470dba 0x2662012c001000f 0x9406c82e50152 0x3c05d80470c9a) (w 0x9f43ad80d4808b 0x43c05d8047008a 0x290401b4045801e 0x344cc813d111e)))) (q (q (q (w 0x3c05d80470002 0x276c01280d90c9a 0x1adc41d88330eae 0x3c351869d0bbe) (w 0x35400c8146804b 0x43c02280db004a 0x2ec021800f0006 0xbc2001c00f0a3e)) (q (w 0x51402d8057015e 0x1d5c3e5836f0d3a 0x26c4188a5f1076 0x177c1f1883313b6) (w 0x69400d4025801e 0x193c32982b48037 0x65c06b83b30eb2 0x3c350836f0d3a))) (q (q (w 0x6c52040378d8a 0x10e07280c3115e 0x1160238c050091 0x276c2b485710125) (w 0xecc3e285f50486 0x1a740cb813901ae 0x3c35080ef06de 0x2c021805b8d8a)) (q (w 0x400180bb02ca 0x25f4204888c80ef 0x59407780e500ee 0x3c05d80450176) (w 0x11607780e502ca 0x15c44ed800b0125 0x10843e285f50ad2 0x3c34e813901ae)))))) (q (q (q (q (q (w 0x2c6c031407786de 0x35ac041873f09ba 0x6c0d280f5006a 0x30c44788af0aaa) (w 0x1be41f186dd0d6a 0x11b42718d6680c7 0x15542d389330e7e 0x248c0d2857f104a)) (q (w 0x18c4be88ad111a 0x3c34e86b500ee 0x1be41b783e30dba 0x276c112822680c7) (w 0x4642b489f51492 0xa3c3e187c50912 0x4e406b83b30842 0x3c350836f0d3a))) (q (q (w 0x29d2041c19b0d8a 0x2040e2810d0a7e 0xdbc00780bb0d3a 0x1140b280010006) (w 0x59403181530d8a 0x400180450176 0x264c0ad81b48103 0x30c040803b0846)) (q (w 0x114007869d0d42 0x2060b280010006 0x25f445688251265 0x66c23680830102) (w 0x3c34e800b00c6 0x594022836f0176 0x5fa031c0010006 0x1b742d9810d0846)))) (q (q (q (w 0x2ec03180470002 0x92040c165001e 0xe7c2ef86b7059a 0xec4c9808101b6) (w 0x4001836f0d3a 0x2ec02380c3008a 0x960b28063001e 0xbc4026c6870099)) (q (w 0xe943ab8a5f0c4e 0x15c2a0854304da 0x9ac415883b1062 0xe7c2ef86b7019e) (w 0xec4c9808101b6 0x1a7406180250266 0x184022800106de 0x18c05d8047022e))) (q (q (w 0x66c0a9800f02ca 0x2ac06c40258006 0x2144578197050a 0x2664007836f0d3a) (w 0x194402640818186 0x1d5c0a28a5f05e2 0x20c402b8299074a 0x20ac467883b1066)) (q (w 0x36c1cf85df0d6e 0xa1401d89930102 0x266404288af032e 0x1841b7869d0186) (w 0x11c0128049001e 0xc0b2804500c6 0xe000800f0176 0x20ac457818d0069))))) (q (q (q (q (w 0x1cfc2f682a3006e 0xf8c1b7803b1326 0x1be436e869d0d6a 0x96061800f0d42) (w 0x223c2aa8dc3014d 0x27d4410805d00d2 0x15c211877b0eae 0x35fc41d88311072)) (q (w 0xd439e827d0bda 0x1a8402188af0352 0x263c05d800b001e 0x400180251296) (w 0x2fc14140358186 0x54c16580410bda 0x3c35080bb0d3a 0xd40008003004a))) (q (q (w 0x108c2d981e0806f 0x19f413e8023131a 0xd401b888f1192 0x30c4c780251296) (w 0x9600180010176 0x278c255814f0125 0x212c42c8ba90f8a 0xfc1d6826100b2)) (q (w 0x1b1400786a10d3a 0x20c03b403586de 0x24cc41288ad00b6 0x13ac4c0800b006a) (w 0xb34499403592fa 0x1bc4568bb7104a 0xa6c1434037801e 0x149447f8c990422)))) (q (q (q (w 0x24cc141897f0a7e 0xc416585ed0046 0x54c0778379006e 0x260400786a10d3a) (w 0x9401a897d09d6 0x8e05d80010006 0x8c4468555063d 0x2ec012897d09d6)) (q (w 0x11a011c00f0a3e 0x3c05d80230086 0x3c01d8046804b 0x3c011814d0176) (w 0x66c15887248063 0xdbc151888f0f62 0x51c036800d010a 0x41c2f680470d3a))) (q (q (w 0x8c0008025001e 0x9600180310176 0x19fc1cf8dbf12c9 0xdbc0cb82a31056) (w 0xd600785ed0d3a 0xde42f680bf019d 0x19c0d68a41111e 0x9401a810f028e)) (q (w 0x400180470062 0x3c05d8023001a 0x82c2a8810c806f 0x6b41e58037073e) (w 0x1c033872b01b2 0x51c0068035021e 0x8c02380030002 0xc4326800f0176)))))))) (q (q (q (q (q (q (w 0x6bc0334001804a 0x3c28f80008007 0x1e22f80948003 0x17fc56581d90029) (w 0x416f400f8e4e 0x7a4118863900a2 0x42d9843f1c2a 0x265c0618810802b)) (q (w 0x108c54383528047 0x8a012c0010b66 0x2ddc11940238a3e 0x12540bd809f0eea) (w 0x16cc637828b0462 0xc6000819903aa 0x2f4223807f08d5 0xbea01ac0010846))) (q (q (w 0x201c3458cc901ee 0xde000802309d6 0x73c16e81d50025 0x16d2009c00104c6) (w 0x267c21180bd0b66 0x42f685e7176e 0x10b433b80b8807f 0x34c478404189d6)) (q (w 0x147c01b82c10a42 0x322011c0010046 0xc6c4de40378002 0xce01980438046) (w 0xcc01180d10e19 0x8e02181790002 0x1c411c81af0111 0x1cf4048886d03fe)))) (q (q (q (w 0xd40ea801502de 0x34a019c0010332 0x18941c140358002 0x40ef8b048087) (w 0x4ac02f8208808b 0x2b446e818905fe 0x1554079815107ba 0x40d385850c92)) (q (w 0xb8407b8300809b 0x1f744eb874280a3 0x15042a185c30f86 0x233c0a782430c5e) (w 0x2ec40cd8d4317fe 0x1b141d6897f111a 0x11c4c080150c7e 0x1436e803b12fa))) (q (q (w 0x1a9c011869b060e 0x5544c940578002 0x25f4019894880b3 0xc1c02c803b00ae) (w 0x16e00080fe80af 0x15e28f852100ad 0x2b4c6a1864f119d 0x1b741d68bb10336)) (q (w 0x223436286a70d36 0xaac3fb802880bf 0x22b41d081a90afe 0x28d44bf82711be2) (w 0x16c02f89490062 0x25f402384eb0c7e 0x1a6c18380050dba 0x432680350046))))) (q (q (q (q (w 0xa602b851f0a42 0x7a02bcc0f1889 0x403280750342 0x94c12b802a803f) (w 0xe5c00f841b01ca 0x7c464084fd01f6 0x15042a1849d03c6 0x25dc18b83090a7e)) (q (w 0x275c4fa82db1262 0x18bc31887c30f92 0xeb46a183e90486 0x3444d580050d8a) (w 0x754128820109d6 0xcc4aa837300a6 0x18fc44b8023060e 0x26dc00a89a10d62))) (q (q (w 0x7e0008029132a 0x25cc6ed82f507bd 0x1c9c1998d211b96 0x54100801f137e) (w 0x3440ea89b704a2 0xa44ca805b09d6 0x2fbc19d40158002 0x16cc47f8c6d0baa)) (q (w 0x350c31186251342 0x8c1b984eb0d8a 0x7e000863f112e 0x30444e186790735) (w 0x268445b853f0d62 0x2740818bcb0676 0x15f45ab8d211b96 0x8c1b9801f137e)))) (q (q (q (w 0x18fc44b805b09d6 0x543268029132a 0x2cd445b401f8002 0xaaa015c1030216) (w 0x22dc503857f1796 0x1b82019c3a10776 0x10c41af86e304b6 0xb4434382d905fa)) (q (w 0x276c096830d12ce 0x214442981ef0f76 0xcc4ef88c110b2 0x26fc36286250056) (w 0xebc4d0801d0d62 0x7c4aa81990062 0x16c44b80150c9a 0x8c36e89950c7e))) (q (q (w 0x261c0ea8307000a 0x56000802901a2 0x5200fc00100a1 0x401480d1087a) (w 0x323c173888c802b 0x11c4bf863f075a 0x14290865f1302 0x1adc41d87bb060e)) (q (w 0x4353869b16e2 0x227413a822e8053 0x34ec60688cf0422 0x13ac70a83ad1762) (w 0x148432f80470c7e 0x1a9c011869b0dba 0x42d980450076 0x20641c08cda8057)))))) (q (q (w 0xa2018c6c5052a 0xae011803b0056 0xc465c85c10051 0x22543e589f50c92) (w 0xdc41b9883b1062 0xeb401f88cf0d6e 0x1a6c015814d1326 0xa600086a70046)) (q (w 0xae4c6863f1121 0x148432f863f1119 0x66c01d80318002 0x264c31f8894807f) (w 0x4014819b007e 0x53 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,140201223004305),(2,1491011),(3,14967038102),(4,100609676443681),(5,5771952195),(6,118205956694088),(7,140203907481760),(8,132503365673014),(9,12282282024),(10,16643448872),(11,86871888109601),(12,17114521721),(13,110511590187156),(14,77077507471090400282214452),(15,12349374611),(16,81922609283100),(17,124),(18,138554573119689),(19,9445881515600296255633),(20,4464616516279339507753),(21,1035883995160018972),(22,98530627489893313900109847),(23,136903559987286),(24,13422764060),(25,41210733355915899998422234988836020279),(26,1966281),(27,2039848),(28,7379242626616215994422),(29,1974473),(30,2040039),(32,1040449724644319378),(33,314473646385417427663022645289),(35,900789202827526216),(36,702630819223224348),(37,110513133109302),(38,5172586445541530647246046198210705),(39,129659876868988179732037639),(42,8855405535415623516212),(43,2398346975799004094493),(44,131948912230472),(45,1761413),(46,14631444681),(53,7121159354069992259656),(57,72544035138566102699982876),(61,17047003262),(62,1085485712528637982),(70,140204444614875),(72,140753663352992),(74,14967062743),(75,824246153117728854),(80,869295344537747508),(89,1153054010187980959),(96,11806425149669825126431),(97,1761481),(98,126457259802711),(104,136352931708980),(109,1035897191648772182),(130,77078171522354055457538168),(131,711638018477965342),(135,864760405808562240),(152,5050914267210340127817505995825190),(163,139646433435734),(167,1441187619047702557),(174,2211045117290069552543044051877937),(184,136903896260808),(187,9445849976657331495032),(197,140203907473598),(230,732948758678933967724783665156),(231,101717106917416),(234,11073388584),(237,11611185204),(251,139652406165625),(254,100616522227752),(257,136902620020800),(262,1116998273120780329),(269,128453054316012459142864937),(281,9798992004),(285,981900181313093734),(293,109411407282228),(303,109963377303606),(312,21104030033902548466414372910241693727),(314,122060489285767),(316,118210385723456),(318,131948912115776),(319,3691789775305025165071558646399017),(324,279805581411868421654376161312),(326,14899970263),(338,10920981455571303841809),(341,569519521387264314457717989526),(345,279805581116707001826910928918),(366,12282388532),(380,9408875423717761073352),(386,846777896022474804),(388,1396149973036613654),(392,77380661366792629110907041),(393,9408623198495705374772),(394,1022420481855356980),(398,9445881510102537142462),(405,109963377582134),(406,72542485981398117366243380),(418,2576175541247758991868556340953154),(422,127008291610771),(424,86871082803233),(428,1148524020133707828),(445,1148524020133584948),(449,314473646274736963220765335593),(495,103365100068916),(507,2576175541247426918920890756620310),(512,1040449725516734599),(519,11437661434118532382758),(542,16644636759),(596,14093884498194371043399),(606,7932964730244871258176),(607,89464680079549716725309476),(632,14698602631),(664,13154541620),(799,14429691956),(804,10537312308),(912,17114800369),(928,1751936540138848260),(929,1396185707164516383),(937,1769972931565568044),(940,314473344264642967556929617951),(949,3514649),(957,1794249),(967,14430011540),(968,3481897),(969,3547433),(984,1441220604597764125),(989,3547447),(992,257511175503540295367743766536),(997,3547457),(1042,14429905055),(1045,299617157098853693286259228704),(1055,10920936402533539455012),(1102,14765154356),(1120,314473646274736963220564008998),(1138,101167016222772),(1147,15503646772),(1151,127008023134415),(1162,16711688244),(1164,16711606324),(1173,122060220391571),(1200,7379517371482253041727),(1211,314474552304843223513463783446),(1254,106115288719412),(1258,936859236566360199),(1259,3383607),(1263,14093884498193834369086),(1274,3383679),(1279,2576175535806817837663254319800352),(1300,2629943),(1317,11806488200064608370720),(1327,3383655),(1344,1080990367828746281),(1350,314473646385417427662821318694),(1352,38385793119740276106379296),(1362,38386863053417298511839264),(1379,2089209),(1385,309521886338974364513270726688),(1423,14899929238),(1441,14698602694),(1442,8377402724799867251619418779992086),(1451,17114521750),(1464,1035937873579024425),(1493,9297978754048064987190),(1495,9298194926832661831741),(1496,9298059818841827450941),(1498,14899929223),(1502,10921017467326362361892),(1509,9150553421901131186296),(1527,136354274590840),(1538,13490167956),(1542,981900181313749064),(1590,130857387704455),(1620,89464975227449398050234376),(1641,1153061708312854687),(1647,2040049),(1652,792358399828260159625506553904),(1676,140204443951261),(1680,140202162667655),(1693,121509860933704),(1727,13872514559911377379369),(1728,126456051982423),(1765,14899929286),(1773,1035942826683719814),(1784,4686036011203685048382),(1802,132506655056079),(1803,139651399532631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2543418 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xc4c06d864118d9 0x71403d81db097e 0x19241968305062a 0x20ac083804906be) (w 0x17b4326869b1496 0x1f2c3d880c10f26 0xa8c3538d7f1076 0xfe00080230052)) (q (w 0x41c02486490035 0x10c039401b8002 0x193422d801b0d8a 0x86c4bf401b8bda) (w 0x32a40154043808e 0x8c00d804300f2 0x9200dc0010546 0x25f2015c0230dba))) (q (q (w 0x10e000888d0c7e 0x21c41af804d19d1 0x192431f8305115e 0x100401040458002) (w 0x21f427580410f1e 0x71400f8045111e 0x16cc0158043177a 0x1ec401f819f0036)) (q (w 0x20e43e587930182 0x19346bf82a31076 0x83435380230052 0x400a830707c6) (w 0xfdc4bf401b8a3e 0xd34119402196e2 0x3854606857504ea 0x1f402d810b0042)))) (q (q (q (w 0x11c275803b0046 0x148413e803b12fa 0xae06189488053 0x8201fc0c30085) (w 0x103a010c10b0186 0xe842e482ab0d0e 0x37c4312857f0352 0x30c4bf88ad03d6)) (q (w 0x1eec2f6802b0042 0x35fc4188a5f1076 0x8601186a70052 0x1d4c18787cf0059) (w 0x172430484a90d0e 0xed41dc83450b9a 0x26340f58df10c4a 0x17b41838005131e))) (q (q (w 0x27d452f883b0f76 0x843538d7f1062 0x7da010c0230052 0xc43840198032) (w 0xa9402380191332 0x35fc41d879303d6 0x36c2f680230d4e 0xe0148021021e)) (q (w 0x303444e84f10465 0x30c47f805b1a76 0x66000800309d6 0x193436e802512f9) (w 0x6c00180230052 0x5400d8019002a 0x1e0038b1e8007 0xe28f85210005))))) (q (q (q (q (w 0x4001863f112d 0x149c0ae8ad28033 0x19e416c84ab0a86 0xe0c4ff8aa50f82) (w 0xdcc0cd83ad1522 0x1b140f58307000a 0x28c21a804e8037 0x3b40e6877f0e82)) (q (w 0x1e443b5813701ce 0x42c3a187b70f72 0x24445b8877031a 0x1439e80b302ee) (w 0x17a40f58079060e 0x2a344db40058002 0x6c4aa8033000a 0x170403c89ab0d8a))) (q (q (w 0x164c385e903d6 0x7c1ef83f90419 0x1edc3c8883f038a 0x3c0c583a10612) (w 0x3e00081eb060e 0x41200dc3ab0511 0x255400e872b0622 0x63c00789b70036)) (q (w 0x376c23b84b9116e 0x372c0818bcb024a 0x15f45ab8d2105f2 0x8c2e08005137e) (w 0x3444c38015060e 0x265402d801909d6 0x2d0a002c0010006 0x8ec27e84f10496)))) (q (q (q (w 0x144d088ff17de 0x4001899509d6 0x400180d1087a 0x43248c048007) (w 0xc025832a800b 0xa8c3d8400f8a3e 0x8cc0fe8012802b 0xb740e788e5003e)) (q (w 0xc2009c00103aa 0x22b2002c153000a 0x245d888250eb2 0xec01c897d008e) (w 0x8c34d86dd0c9a 0xfc44740098002 0x16c02a89488033 0x28200ec0010186))) (q (q (w 0x17404b823313aa 0x1dec45788e50a62 0x25f413889cd0846 0x5400e898d1296) (w 0x1a8435b883b0f96 0xb7447b80230d36 0x2e00080590016 0x1ac1ac837b024d)) (q (w 0x20ec3e58015021e 0x108c35185310d6e 0x51c02380db001a 0x2402c80190016) (w 0x4c47b80230d36 0x48c11940098002 0x2e003805b0236 0x3c00285210011)))))) (q (q (q (q (q (w 0x267a002c51f0006 0x17b42f38b710076 0x3c47b8013000a 0x2c4ca40058002) (w 0x10f40028003127e 0xe000800501a2 0x2ec45d782891129 0x1b741d6897706e6)) (q (w 0x24f45d5827e800b 0x24ac00b8005126e 0x2ed414682330a7e 0x18fc00380950206) (w 0x8c36e8cdf02e2 0x16c01b80c3007a 0xa002c0010006 0x42c159400999be))) (q (q (w 0x15a005c961115a 0x3644a88b506e6 0xe8445d87230639 0xf400682b30036) (w 0x40f5863f002e 0x2b1c4c58943134a 0x40c5da82331256 0x240b88007012a)) (q (w 0x30c01b805b000a 0x16001803d0046 0xba006c0370005 0x340f580090262) (w 0xf4002898d126a 0xeec46040058006 0x12f40f58625114e 0x2454003827912a6)))) (q (q (q (w 0x2a0402d80230d8a 0x4001803d0186 0x24545638958800f 0x2400380010006) (w 0x24b2003c005001a 0x140018007122a 0x245400140078002 0x14003894b0002)) (q (w 0xc24514814e800b 0x14740f5888d1762 0xd44c240078222 0xc243dd885913be) (w 0x8c088851d03d6 0x4e01a80c4801f 0xeb4001803d001e 0x2600680050012))) (q (q (w 0xc01d87211c2d 0x2a007c0050012 0x261468c802706a2 0x2d12005c08d0e46) (w 0x334c3e1862313ae 0x22341d08961002a 0x2614391800b000e 0x1b7401a8e171502)) (q (w 0xc01e8d810046 0x147400781110012 0x1e00681eb000a 0xf400380130009) (w 0x12003c00f0006 0x97a004c0070022 0x140038009006a 0xec28e8202800f))))) (q (w 0xd44a440098006 0x24001851d122a 0x24640008007000a 0x10006) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h12 h28 h44 h64 h76 h106 h112 h114 h116 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2543418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,Z1654,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z180,Z3943,Z180,Z180⟩,(R u85 Z1157 85),(R u101 Z1898 101),(R u57 Z2923 57)⟩,⟨⟨(R Z506 u76 76),Z4022,(R Z506 u76 76),(R Z506 u76 76)⟩,(R Z1338 u122 122),(R (R u106 Z2168 106) u122 122),(R Z3234 u64 64)⟩,⟨⟨Z764,Z4108,Z764,Z764⟩,Z1530,(R u112 Z2416 112),Z3491⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3829,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1015 u28 28),Z1751,Z2803⟩,⟨⟨(R Z298 u69 69),Z3963,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1199,Z1958,(R u57 Z3000 57)⟩,⟨⟨Z557,Z4044,Z557,Z557⟩,(R Z1391 u123 123),(R u44 (R u12 Z2243 12) 44),Z3295⟩,⟨⟨Z805,Z4151,Z805,Z805⟩,Z1553,(R u112 Z2477 112),Z3540⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,(R u85 Z1061 85),Z1797,Z2850⟩,⟨⟨Z401,Z3983,Z401,Z401⟩,Z1225,Z2009,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z643 u5 5),Z4063,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1445 u76 76),Z2339,Z3317⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4167,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1579,Z2594,Z3610⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3899,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),Z1848,Z2893⟩,⟨⟨(R u65 Z450 65),Z4006,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),Z2056,(R Z3180 u64 64)⟩,⟨⟨Z708,Z4084,Z708,Z708⟩,Z1501,(R u106 Z2374 106),Z3401⟩,⟨Z930,Z1603,Z2653,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3789,(R u1 Z11 1),(R u1 Z11 1)⟩,Z981,Z1659,Z2768⟩,⟨⟨(R Z189 u76 76),Z3947,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u85 Z1167 85),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨⟨(R u12 Z517 12),Z4029,(R u12 Z517 12),(R u12 Z517 12)⟩,(R Z1362 u28 28),(R u44 Z2175 44),Z3240⟩,⟨⟨Z775,Z4112,Z775,Z775⟩,Z1539,Z2421,Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1026,(R u114 (R u106 Z1755 106) 114),Z2813⟩,⟨⟨Z331,Z3967,Z331,Z331⟩,Z1205,(R u37 Z1970 37),(R u57 Z3010 57)⟩,⟨⟨(R Z561 u76 76),Z4048,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1422,(R u37 Z2285 37),Z3299⟩,⟨⟨(R u112 Z813 112),Z4155,(R u112 Z813 112),(R u112 Z813 112)⟩,Z1558,(R u112 Z2485 112),Z3566⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1068 85),Z1801,Z2856⟩,⟨⟨Z405,Z3987,Z405,Z405⟩,Z1230,(R u112 Z2042 112),(R u57 Z3112 57)⟩,⟨⟨Z648,Z4067,Z648,Z648⟩,(R u21 Z1467 21),(R u112 Z2358 112),Z3325⟩,⟨Z897,Z1585,Z2616,Z3617⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3903,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1112 85),(R Z1867 u116 116),(R Z2907 u116 116)⟩,⟨⟨(R u12 Z462 12),Z4010,(R u12 Z462 12),(R u12 Z462 12)⟩,Z1288,(R Z2086 u42 42),(R Z3184 u64 64)⟩,⟨⟨Z719,Z4092,Z719,Z719⟩,Z1510,Z2398,Z3434⟩,⟨Z944,(R (R Z1629 u28 28) u64 64),Z2657,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,Z988,(R u37 (R u1 Z1678 1) 37),(R u114 Z2791 114)⟩,⟨⟨Z261,Z3954,Z261,Z261⟩,Z1180,(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨⟨(R u12 Z522 12),Z4033,(R u12 Z522 12),(R u12 Z522 12)⟩,(R Z1366 u28 28),(R (R Z2217 u108 108) u123 123),(R Z3259 u123 123)⟩,⟨⟨Z779,Z4128,Z779,Z779⟩,Z1543,Z2427,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1037 u116 116),Z1771,Z2824⟩,⟨⟨Z336,Z3974,Z336,Z336⟩,Z1217,(R u101 Z1986 101),(R u57 Z3014 57)⟩,⟨⟨(R u12 Z570 12),Z4052,(R u12 Z570 12),(R u12 Z570 12)⟩,Z1429,(R u101 Z2311 101),Z3303⟩,⟨⟨(R Z824 u76 76),Z4159,(R Z824 u76 76),(R Z824 u76 76)⟩,Z1562,(R Z2511 u50 50),Z3572⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1080 21),Z1811,Z2863⟩,⟨⟨(R u65 Z434 65),Z3991,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1235,Z2047,(R u121 Z3137 121)⟩,⟨⟨(R Z670 u69 69),Z4074,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u85 Z1481 85),(R u112 (R u106 Z2366 106) 112),Z3331⟩,⟨(R u114 Z922 114),Z1591,Z2636,Z3645⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3908,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u21 Z1133 21),(R u37 Z1878 37),(R Z2911 u116 116)⟩,⟨⟨(R u12 Z473 12),Z4014,(R u12 Z473 12),(R u12 Z473 12)⟩,(R Z1311 u28 28),(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨⟨Z724,Z4097,Z724,Z724⟩,Z1515,Z2402,Z3447⟩,⟨Z956,Z1635,Z2667,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1010 u28 28),(R u101 (R u65 Z1704 65) 101),Z2795⟩,⟨⟨Z287,Z3959,Z287,Z287⟩,Z1191,(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z551,Z4037,Z551,Z551⟩,Z1375,(R Z2222 u123 123),Z3291⟩,⟨⟨(R u12 Z788 12),Z4132,(R u12 Z788 12),(R u12 Z788 12)⟩,Z1547,(R u112 Z2464 112),Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1041 u116 116),Z1785,Z2839⟩,⟨⟨Z386,Z3979,Z386,Z386⟩,Z1221,(R u101 Z1996 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,Z1438,(R u101 Z2320 101),Z3308⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4163,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1571,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1103 85),Z1817,(R Z2884 u64 64)⟩,⟨⟨(R u65 Z443 65),Z3997,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1248 57),(R u112 Z2051 112),(R u121 Z3150 121)⟩,⟨⟨Z697,Z4078,Z697,Z697⟩,(R u85 Z1490 85),(R u112 Z2370 112),Z3341⟩,⟨Z926,Z1597,(R (R Z2644 u116 116) u123 123),Z3660⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3916,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u21 Z1143 21),(R u101 Z1890 101),(R u57 Z2918 57)⟩,⟨⟨Z502,Z4018,Z502,Z502⟩,Z1325,(R u106 Z2161 106),Z3211⟩,⟨⟨Z745,Z4101,Z745,Z745⟩,Z1519,(R u112 Z2412 112),Z3460⟩,⟨Z967,Z1644,(R u37 (R u21 Z2719 21) 37),Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,Z1655,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z183,Z3944,Z183,Z183⟩,(R u85 Z1158 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4024,Z512,Z512⟩,(R Z1339 u122 122),(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3235 u64 64)⟩,⟨⟨Z772,Z4109,Z772,Z772⟩,Z1532,(R u112 Z2417 112),Z3495⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,Z1017,(R u114 (R u106 Z1752 106) 114),Z2806⟩,⟨⟨Z305,Z3964,Z305,Z305⟩,Z1200,(R u37 Z1960 37),(R u57 Z3001 57)⟩,⟨⟨Z558,Z4045,Z558,Z558⟩,(R Z1392 u123 123),(R (R u44 (R Z2244 u42 42) 44) u48 48),(R u112 Z3296 112)⟩,⟨⟨Z806,Z4152,Z806,Z806⟩,Z1554,(R u112 (R Z2482 u108 108) 112),Z3545⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,(R u85 Z1062 85),Z1798,Z2851⟩,⟨⟨Z402,Z3984,Z402,Z402⟩,Z1226,Z2011,Z3105⟩,⟨⟨(R Z644 u5 5),Z4064,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1446 u76 76),Z2349,Z3318⟩,⟨(R u85 (R u65 Z875 65) 85),Z1580,Z2601,Z3614⟩⟩,⟨⟨⟨Z139,Z3900,Z139,Z139⟩,(R u85 Z1108 85),Z1851,Z2899⟩,⟨⟨Z455,Z4007,Z455,Z455⟩,(R u121 Z1274 121),(R u112 Z2057 112),(R Z3181 u64 64)⟩,⟨⟨Z709,Z4089,Z709,Z709⟩,Z1504,Z2375,Z3428⟩,⟨Z936,Z1606,Z2654,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3792,(R u1 Z16 1),(R u1 Z16 1)⟩,Z982,(R u37 (R u1 Z1666 1) 37),(R Z2776 u50 50)⟩,⟨⟨(R Z192 u76 76),Z3948,(R Z192 u76 76),(R Z192 u76 76)⟩,(R u85 Z1168 85),(R u37 Z1915 37),(R u57 Z2929 57)⟩,⟨⟨(R u12 Z518 12),Z4030,(R u12 Z518 12),(R u12 Z518 12)⟩,(R Z1363 u28 28),(R u44 Z2177 44),Z3245⟩,⟨⟨Z776,Z4113,Z776,Z776⟩,Z1540,Z2424,Z3508⟩⟩,⟨⟨⟨Z61,Z3840,Z61,Z61⟩,Z1027,(R u114 Z1757 114),Z2814⟩,⟨⟨Z333,Z3968,Z333,Z333⟩,Z1213,(R u37 Z1972 37),(R u57 Z3011 57)⟩,⟨⟨(R Z562 u76 76),Z4049,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1424,(R u37 Z2296 37),(R u112 Z3300 112)⟩,⟨⟨(R u112 Z818 112),Z4156,(R u112 Z818 112),(R u112 Z818 112)⟩,Z1559,(R u112 (R Z2486 u108 108) 112),Z3568⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1808,Z2858⟩,⟨⟨(R u1 Z408 1),Z3988,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1231,Z2043,(R u57 Z3117 57)⟩,⟨⟨(R Z665 u69 69),Z4069,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1470,(R u112 Z2359 112),Z3326⟩,⟨(R Z906 u50 50),Z1586,Z2618,Z3619⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3904,(R u12 Z150 12),(R u12 Z150 12)⟩,(R u21 Z1130 21),(R (R Z1868 u108 108) u116 116),(R Z2908 u116 116)⟩,⟨⟨Z465,Z4011,Z465,Z465⟩,Z1296,(R u121 (R u106 Z2093 106) 121),Z3186⟩,⟨⟨Z720,Z4093,Z720,Z720⟩,Z1511,Z2399,Z3437⟩,⟨Z945,(R (R Z1631 u28 28) u64 64),Z2664,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3810,(R u65 Z22 65),(R u65 Z22 65)⟩,Z989,(R u101 (R u65 Z1692 65) 101),(R u114 Z2792 114)⟩,⟨⟨Z262,Z3955,Z262,Z262⟩,Z1182,(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨⟨Z531,Z4034,Z531,Z531⟩,Z1370,(R (R Z2219 u108 108) u123 123),(R Z3260 u123 123)⟩,⟨⟨Z780,Z4129,Z780,Z780⟩,Z1544,Z2428,Z3515⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1038 u116 116),Z1773,Z2829⟩,⟨⟨Z346,Z3975,Z346,Z346⟩,Z1218,(R u101 Z1987 101),(R u57 Z3015 57)⟩,⟨⟨(R u44 (R u12 Z578 12) 44),Z4053,(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,Z1431,(R u101 Z2313 101),(R u112 Z3304 112)⟩,⟨⟨Z830,Z4160,Z830,Z830⟩,Z1563,(R u121 (R u114 Z2516 114) 121),Z3574⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),Z1813,Z2872⟩,⟨⟨(R u65 Z437 65),Z3992,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1239 57),(R u112 Z2048 112),(R u121 Z3138 121)⟩,⟨⟨Z671,Z4075,Z671,Z671⟩,(R u85 Z1482 85),(R u112 (R u106 Z2367 106) 112),Z3334⟩,⟨Z923,Z1592,Z2639,Z3649⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3911,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1140 21),(R u37 Z1882 37),(R u57 Z2914 57)⟩,⟨⟨Z491,Z4015,Z491,Z491⟩,(R Z1312 u28 28),(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨⟨Z736,Z4098,Z736,Z736⟩,Z1516,(R Z2404 u48 48),Z3452⟩,⟨Z957,Z1638,(R Z2670 u50 50),Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1011 u28 28),Z1712,(R u114 Z2796 114)⟩,⟨⟨Z288,Z3960,Z288,Z288⟩,Z1194,(R u101 Z1940 101),(R u57 Z2947 57)⟩,⟨⟨Z554,Z4038,Z554,Z554⟩,Z1384,(R u44 Z2231 44),Z3292⟩,⟨⟨(R u12 Z789 12),Z4148,(R u12 Z789 12),(R u12 Z789 12)⟩,Z1548,(R u112 Z2469 112),Z3522⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),Z1787,Z2840⟩,⟨⟨Z395,Z3980,Z395,Z395⟩,Z1222,(R u101 Z1997 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z619,Z4060,Z619,Z619⟩,(R Z1441 u76 76),(R u101 Z2322 101),(R u112 Z3309 112)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4164,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1572,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3896,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1104 85),Z1818,(R Z2885 u64 64)⟩,⟨⟨(R u65 Z446 65),Z3998,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1251 57),(R u112 Z2052 112),Z3155⟩,⟨⟨Z698,Z4079,Z698,Z698⟩,(R u85 Z1493 85),(R u112 Z2371 112),Z3347⟩,⟨(R u114 Z927 114),Z1598,(R (R Z2645 u116 116) u123 123),Z3661⟩⟩,⟨⟨⟨Z173,Z3917,Z173,Z173⟩,(R u21 Z1144 21),(R u101 Z1891 101),(R u57 Z2919 57)⟩,⟨⟨(R u106 Z503 106),Z4019,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1328,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3231⟩,⟨⟨Z747,Z4102,Z747,Z747⟩,Z1520,(R u112 Z2413 112),Z3465⟩,⟨Z968,Z1646,(R u37 (R u21 Z2720 21) 37),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3786,(R u1 Z7 1),(R u1 Z7 1)⟩,Z979,Z1657,Z2753⟩,⟨⟨Z186,Z3945,Z186,Z186⟩,(R u85 Z1159 85),(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨(R u12 Z513 12),Z4027,(R u12 Z513 12),(R u12 Z513 12)⟩,(R Z1340 u122 122),Z2170,(R Z3236 u64 64)⟩,⟨⟨Z773,Z4110,Z773,Z773⟩,Z1536,(R u112 Z2418 112),Z3498⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,(R u106 Z1753 106),Z2811⟩,⟨⟨Z308,Z3965,Z308,Z308⟩,Z1201,(R u37 Z1961 37),(R u57 Z3002 57)⟩,⟨⟨(R Z559 u76 76),Z4046,(R Z559 u76 76),(R Z559 u76 76)⟩,(R Z1393 u123 123),Z2276,Z3297⟩,⟨⟨(R u112 Z807 112),Z4153,(R u112 Z807 112),(R u112 Z807 112)⟩,Z1556,(R u112 (R Z2483 u108 108) 112),Z3563⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1064 85),Z1799,Z2852⟩,⟨⟨Z403,Z3985,Z403,Z403⟩,Z1227,Z2030,(R u57 Z3106 57)⟩,⟨⟨Z645,Z4065,Z645,Z645⟩,(R u21 Z1449 21),(R (R Z2351 u42 42) u48 48),Z3321⟩,⟨Z883,Z1583,Z2613,Z3615⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,(R u85 Z1109 85),(R (R Z1865 u108 108) u116 116),Z2900⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,(R u121 Z1277 121),Z2060,(R Z3182 u64 64)⟩,⟨⟨Z715,Z4090,Z715,Z715⟩,Z1506,Z2382,Z3432⟩,⟨Z941,Z1609,Z2655,Z3701⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3793,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z983,(R u37 (R u1 Z1672 1) 37),(R Z2778 u50 50)⟩,⟨⟨(R Z193 u76 76),Z3949,(R Z193 u76 76),(R Z193 u76 76)⟩,(R u85 Z1170 85),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨⟨(R u12 Z519 12),Z4031,(R u12 Z519 12),(R u12 Z519 12)⟩,(R Z1364 u28 28),Z2196,Z3252⟩,⟨⟨Z777,Z4126,Z777,Z777⟩,Z1541,Z2425,Z3509⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1029,(R u114 (R u106 Z1758 106) 114),Z2815⟩,⟨⟨Z334,Z3969,Z334,Z334⟩,Z1215,(R u37 Z1974 37),(R u57 Z3012 57)⟩,⟨⟨(R Z563 u76 76),Z4050,(R Z563 u76 76),(R Z563 u76 76)⟩,Z1425,(R u101 Z2304 101),Z3301⟩,⟨⟨(R u112 Z819 112),Z4157,(R u112 Z819 112),(R u112 Z819 112)⟩,Z1560,(R u112 (R Z2487 u108 108) 112),Z3569⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),Z1809,Z2859⟩,⟨⟨(R u1 Z423 1),Z3989,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1233,(R u112 Z2045 112),(R u57 Z3118 57)⟩,⟨⟨(R Z666 u69 69),Z4072,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1475 85),(R u106 Z2361 106),Z3327⟩,⟨(R Z908 u50 50),Z1588,Z2619,Z3620⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3905,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1131 21),(R (R Z1869 u108 108) u116 116),Z2909⟩,⟨⟨(R u12 Z470 12),Z4012,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1309 u28 28),(R u121 (R u106 Z2096 106) 121),Z3198⟩,⟨⟨Z721,Z4095,Z721,Z721⟩,Z1512,Z2400,Z3439⟩,⟨Z946,(R (R Z1632 u28 28) u64 64),Z2665,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,Z990,(R u101 (R u65 Z1698 65) 101),Z2793⟩,⟨⟨(R Z270 u5 5),Z3957,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1187,(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨⟨Z538,Z4035,Z538,Z538⟩,Z1372,(R (R Z2220 u108 108) u123 123),(R Z3262 u123 123)⟩,⟨⟨(R u12 Z782 12),Z4130,(R u12 Z782 12),(R u12 Z782 12)⟩,Z1545,Z2434,Z3517⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1039 u116 116),Z1775,Z2837⟩,⟨⟨(R Z349 u69 69),Z3977,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1219,(R u101 Z1988 101),Z3052⟩,⟨⟨(R u44 (R u12 Z583 12) 44),Z4055,(R u44 (R u12 Z583 12) 44),(R u44 (R u12 Z583 12) 44)⟩,Z1433,(R u101 Z2316 101),(R u112 Z3306 112)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4161,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1566,(R u114 Z2586 114),Z3575⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1085 21),Z1814,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z440 65),Z3993,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1242 57),Z2049,(R u121 Z3143 121)⟩,⟨⟨Z678,Z4076,Z678,Z678⟩,(R u85 Z1487 85),(R u112 (R u106 Z2368 106) 112),Z3337⟩,⟨(R u114 Z924 114),Z1595,(R (R Z2641 u116 116) u123 123),Z3652⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3914,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u21 Z1141 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2915 57)⟩,⟨⟨(R u106 Z492 106),Z4016,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1314 u28 28),(R u106 Z2148 106),(R Z3209 u122 122)⟩,⟨⟨Z737,Z4099,Z737,Z737⟩,Z1517,(R u112 Z2409 112),Z3456⟩,⟨Z959,Z1640,(R u37 (R u21 Z2710 21) 37),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3827,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1013 u28 28),(R u106 Z1749 106),(R u114 Z2797 114)⟩,⟨⟨Z291,Z3961,Z291,Z291⟩,Z1195,(R u101 Z1941 101),(R u57 Z2950 57)⟩,⟨⟨Z555,Z4040,Z555,Z555⟩,(R Z1389 u123 123),(R u44 (R u12 Z2232 12) 44),(R u112 Z3293 112)⟩,⟨⟨Z791,Z4149,Z791,Z791⟩,Z1550,(R u112 Z2470 112),Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1788,Z2841⟩,⟨⟨Z396,Z3981,Z396,Z396⟩,Z1223,(R u101 Z1998 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z621,Z4061,Z621,Z621⟩,(R Z1443 u76 76),Z2325,(R u112 Z3310 112)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4165,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1573,(R (R u114 Z2592 114) u122 122),Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3897,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1105 85),Z1841,Z2887⟩,⟨⟨(R u65 Z447 65),Z4003,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1265 121),(R u112 Z2054 112),Z3158⟩,⟨⟨Z705,Z4080,Z705,Z705⟩,Z1496,(R u106 Z2372 106),Z3378⟩,⟨(R u114 Z928 114),Z1599,(R Z2646 u123 123),Z3663⟩⟩,⟨⟨⟨Z174,Z3940,Z174,Z174⟩,Z1154,(R u101 Z1892 101),(R u57 Z2921 57)⟩,⟨⟨(R u106 Z504 106),Z4020,(R u106 Z504 106),(R u106 Z504 106)⟩,(R Z1336 u122 122),(R (R (R u106 Z2166 106) u108 108) u122 122),(R Z3232 u64 64)⟩,⟨⟨Z749,Z4104,Z749,Z749⟩,Z1527,(R u112 Z2414 112),Z3467⟩,⟨Z969,Z1649,(R u101 (R u85 Z2736 85) 101),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3787,(R u1 Z9 1),(R u1 Z9 1)⟩,Z980,Z1658,Z2767⟩,⟨⟨(R Z188 u76 76),Z3946,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R u57 Z2927 57)⟩,⟨⟨(R u12 Z515 12),Z4028,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1341,(R u44 Z2171 44),Z3239⟩,⟨⟨Z774,Z4111,Z774,Z774⟩,Z1537,Z2420,Z3500⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,(R u114 Z1754 114),Z2812⟩,⟨⟨(R Z323 u5 5),Z3966,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1202,(R u37 Z1969 37),(R u57 Z3003 57)⟩,⟨⟨(R Z560 u76 76),Z4047,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1421,(R u37 Z2278 37),(R u112 Z3298 112)⟩,⟨⟨(R u112 Z812 112),Z4154,(R u112 Z812 112),(R u112 Z812 112)⟩,Z1557,(R u112 (R Z2484 u108 108) 112),Z3564⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),Z1800,Z2855⟩,⟨⟨Z404,Z3986,Z404,Z404⟩,Z1228,(R Z2033 u48 48),(R u57 Z3111 57)⟩,⟨⟨Z647,Z4066,Z647,Z647⟩,(R u21 Z1461 21),(R u112 (R u106 Z2356 106) 112),Z3322⟩,⟨Z894,Z1584,Z2615,Z3616⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3902,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u85 Z1111 85),(R Z1866 u108 108),(R Z2906 u116 116)⟩,⟨⟨(R u12 Z460 12),Z4009,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1282,Z2064,Z3183⟩,⟨⟨Z718,Z4091,Z718,Z718⟩,Z1507,Z2394,Z3433⟩,⟨Z943,(R (R Z1628 u28 28) u64 64),Z2656,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,Z985,(R u37 (R u1 Z1677 1) 37),(R u114 Z2790 114)⟩,⟨⟨Z258,Z3951,Z258,Z258⟩,(R u85 Z1171 85),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨⟨(R u12 Z520 12),Z4032,(R u12 Z520 12),(R u12 Z520 12)⟩,(R Z1365 u28 28),Z2211,(R Z3258 u123 123)⟩,⟨⟨(R u12 Z778 12),Z4127,(R u12 Z778 12),(R u12 Z778 12)⟩,Z1542,Z2426,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,Z1765,Z2823⟩,⟨⟨Z335,Z3971,Z335,Z335⟩,Z1216,(R u101 Z1985 101),(R u57 Z3013 57)⟩,⟨⟨(R u12 Z566 12),Z4051,(R u12 Z566 12),(R u12 Z566 12)⟩,Z1427,(R u101 Z2310 101),(R u112 Z3302 112)⟩,⟨⟨(R u112 Z823 112),Z4158,(R u112 Z823 112),(R u112 Z823 112)⟩,Z1561,Z2488,Z3570⟩⟩,⟨⟨⟨Z113,Z3881,Z113,Z113⟩,(R u21 Z1078 21),Z1810,Z2860⟩,⟨⟨Z429,Z3990,Z429,Z429⟩,Z1234,(R u112 Z2046 112),(R u121 Z3132 121)⟩,⟨⟨(R Z669 u69 69),Z4073,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u85 Z1478 85),(R u106 Z2362 106),Z3328⟩,⟨Z920,Z1589,Z2620,Z3644⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3906,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1132 21),(R (R Z1870 u108 108) u116 116),(R Z2910 u116 116)⟩,⟨⟨(R u12 Z471 12),Z4013,(R u12 Z471 12),(R u12 Z471 12)⟩,(R Z1310 u28 28),(R u121 (R u106 Z2100 106) 121),(R Z3205 u122 122)⟩,⟨⟨Z723,Z4096,Z723,Z723⟩,Z1513,Z2401,Z3446⟩,⟨Z954,Z1634,Z2666,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,(R u101 (R u65 Z1703 65) 101),Z2794⟩,⟨⟨Z284,Z3958,Z284,Z284⟩,Z1190,(R u101 Z1938 101),(R u121 Z2944 121)⟩,⟨⟨Z550,Z4036,Z550,Z550⟩,Z1373,(R (R Z2221 u108 108) u123 123),(R Z3263 u123 123)⟩,⟨⟨(R u12 Z783 12),Z4131,(R u12 Z783 12),(R u12 Z783 12)⟩,Z1546,(R u112 Z2463 112),Z3519⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1040 u116 116),Z1782,Z2838⟩,⟨⟨(R Z352 u69 69),Z3978,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1220,(R u101 Z1995 101),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R (R u12 Z586 12) u28 28),Z4058,(R (R u12 Z586 12) u28 28),(R (R u12 Z586 12) u28 28)⟩,Z1435,(R u101 Z2317 101),(R u112 Z3307 112)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4162,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1569,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3577⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1086 21),Z1815,(R Z2881 u64 64)⟩,⟨⟨(R u65 Z441 65),Z3994,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1245 57),Z2050,(R u121 Z3144 121)⟩,⟨⟨Z694,Z4077,Z694,Z694⟩,(R u85 Z1488 85),(R u112 Z2369 112),Z3339⟩,⟨(R u114 Z925 114),Z1596,(R (R Z2642 u116 116) u123 123),Z3654⟩⟩,⟨⟨⟨Z160,Z3915,Z160,Z160⟩,(R u21 Z1142 21),(R u101 Z1889 101),(R u57 Z2916 57)⟩,⟨⟨(R u106 Z495 106),Z4017,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1317,(R u106 Z2152 106),(R Z3210 u122 122)⟩,⟨⟨Z740,Z4100,Z740,Z740⟩,Z1518,(R u112 Z2411 112),Z3458⟩,⟨Z962,Z1642,(R u37 (R u21 Z2716 21) 37),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1014 u28 28),(R u114 Z1750 114),(R u114 Z2798 114)⟩,⟨⟨(R Z296 u69 69),Z3962,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1197,Z1957,(R u57 Z2953 57)⟩,⟨⟨Z556,Z4043,Z556,Z556⟩,(R Z1390 u123 123),(R u44 (R u12 Z2233 12) 44),Z3294⟩,⟨⟨(R u12 Z794 12),Z4150,(R u12 Z794 12),(R u12 Z794 12)⟩,Z1551,(R u112 Z2475 112),Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),Z1796,Z2849⟩,⟨⟨Z400,Z3982,Z400,Z400⟩,Z1224,(R u101 Z2000 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,(R Z1444 u76 76),Z2329,Z3312⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4166,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1574,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3608⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3898,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),Z1845,Z2888⟩,⟨⟨(R u65 Z449 65),Z4004,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1268 121),(R u112 Z2055 112),(R Z3179 u64 64)⟩,⟨⟨Z707,Z4083,Z707,Z707⟩,Z1500,(R u106 Z2373 106),Z3384⟩,⟨(R u114 Z929 114),Z1601,Z2652,Z3668⟩⟩,⟨⟨⟨Z177,Z3942,Z177,Z177⟩,(R u85 Z1156 85),(R u101 Z1895 101),(R u57 Z2922 57)⟩,⟨⟨(R u106 Z505 106),Z4021,(R u106 Z505 106),(R u106 Z505 106)⟩,(R Z1337 u122 122),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z3233 u64 64)⟩,⟨⟨Z763,Z4107,Z763,Z763⟩,Z1529,(R u112 Z2415 112),Z3488⟩,⟨Z970,Z1653,(R u101 (R u85 Z2742 85) 101),Z3767⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

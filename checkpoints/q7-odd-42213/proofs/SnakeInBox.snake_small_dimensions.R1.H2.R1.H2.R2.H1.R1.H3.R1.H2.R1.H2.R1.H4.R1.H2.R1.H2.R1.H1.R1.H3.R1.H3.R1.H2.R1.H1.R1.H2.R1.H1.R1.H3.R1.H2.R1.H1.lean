import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2595841 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362173526) (lf 155655) (lf 155655)) (lf 97318524493969) (lf 123709890928845) (lf 3227941)) (node (lf 87420906365063) (lf 4362592287) (lf 108203214782563847118798918) (lf 3408231)) (node (lf 84122707067016) (lf 1044949476249747592) (lf 62129856946257) (lf 138548666662936)) (node (lf 99517413531813) (lf 6107619411) (lf 8523833403) (lf 15771959336))) (node (node (lf 4630683653) (lf 93091568025196665124454420) (lf 53332690001999) (lf 3473719)) (node (lf 46731190509587) (lf 565315) (lf 15638257833) (lf 3391859)) (node (lf 51129237069845) (lf 14027432077) (lf 1007735) (lf 98966650126366)) (node (lf 783718705347707014) (lf 117112082825364) (lf 1139548160517701820) (lf 139650057355316))) (node (node (lf 10134610055) (lf 532521) (lf 1843297) (lf 3195211)) (node (lf 117108525703317) (lf 13490495621) (lf 876643) (lf 3473791)) (node (lf 35736342749213) (lf 16040714383) (lf 2056371) (lf 1335363)) (node (lf 1532067) (lf 1108007568553853078) (lf 17249067249) (lf 14228676692))) (node (node (lf 110512261111943) (lf 68723570860085) (lf 13060772241828601151522) (lf 3539287)) (node (lf 5838659591) (lf 8486466157489704943750) (lf 9298240007368015970476) (lf 86871619387416)) (node (lf 123705863954585) (lf 123709085556937) (lf 2023655) (lf 16107044899)) (node (lf 7449468943) (lf 14967070875) (lf 3547567) (lf 117661166649416)))) (node (node (node (node (lf 1106053) (lf 139652339056726) (lf 1106053) (lf 1106053)) (lf 132503030800529) (lf 123709890863261) (lf 3424553)) (node (lf 114909770817673) (lf 69823216705567) (lf 108203214782563297027211302) (lf 3539303)) (node (lf 32437673631771) (lf 1679555) (lf 13577312605488242360368) (lf 92369446043676)) (node (lf 11342749829) (lf 14698602707) (lf 14020088513050675347548) (lf 12080119860))) (node (node (lf 11074183301) (lf 99517749035156) (lf 53332689936415) (lf 3277119)) (node (lf 46732801155093) (lf 1614019) (lf 1974505) (lf 3187075)) (node (lf 85837127663781805736230924) (lf 15906480269) (lf 1007699) (lf 109961766567966)) (node (lf 2751782921) (lf 52232641372183) (lf 14093884496544902398014) (lf 14227767360))) (node (node (lf 13356032135) (lf 4362510361) (lf 12986944728738332016672) (lf 3359055)) (node (lf 99516339626117) (lf 1630279) (lf 1925347) (lf 85771570872336)) (node (lf 53330676293663) (lf 62128917192783) (lf 1126035161941164210) (lf 14227767331)) (node (lf 3020201997) (lf 53332287348809) (lf 17248952545) (lf 15033983072))) (node (node (lf 110511187370117) (lf 68723839311901) (lf 15637979301) (lf 3318163)) (node (lf 87421443301511) (lf 99135164195684672269221896) (lf 62129856897071) (lf 98966247473176)) (node (lf 1008894837821505680) (lf 132506252353737) (lf 16577781975) (lf 17046683683)) (node (lf 16040583343) (lf 68725987057755) (lf 3178773) (lf 131954818023496)))) (node (node (node (node (lf 1204359) (lf 138553498501216) (lf 1204359) (lf 1204359)) (lf 483379) (lf 139103053717661) (lf 3244331)) (node (lf 1543675923) (lf 140200551866527) (lf 9076843046387410583718) (lf 3285391)) (node (lf 87421711769747) (lf 1794243) (lf 141303419347153) (lf 13087506460)) (node (lf 1368103) (lf 51132995510293) (lf 14020088509751603462204) (lf 116560312827956))) (node (node (lf 1105927) (lf 516135) (lf 69825364418591) (lf 3522881)) (node (lf 86321931657363) (lf 1613893) (lf 1908905) (lf 3416479)) (node (lf 86441664369572614550798358) (lf 7449731087) (lf 679987) (lf 11274616867)) (node (lf 8560081976655523119240) (lf 103367511405016791359471638) (lf 141304358985967) (lf 876608))) (node (node (lf 40134925950981) (lf 8254890043) (lf 141302345474257) (lf 3473749)) (node (lf 6641530511650192507012) (lf 47833655336967) (lf 68727060930605) (lf 92368640737296)) (node (lf 35736342700049) (lf 53331750363153) (lf 2023543) (lf 15033172003)) (node (lf 15906250925) (lf 53332287332377) (lf 3227907) (lf 1597547))) (node (node (lf 110512261177481) (lf 95507501207548606221221916) (lf 127558517031076) (lf 3473761)) (node (lf 118208171532423) (lf 128107132035271) (lf 69826438291503) (lf 109961363914776)) (node (lf 417827) (lf 8265082710607389065360) (lf 2097398) (lf 11274838056)) (node (lf 62126769446959) (lf 53332555767837) (lf 3326231) (lf 123159530176596)))) (node (node (node (node (lf 1597587) (lf 138554572243056) (lf 1597587) (lf 1597587)) (lf 837768498751226002) (lf 1826911) (lf 3375413)) (node (lf 12013723795) (lf 4362575905) (lf 57731273269289) (lf 3457393)) (node (lf 120407194820755) (lf 7315497029) (lf 974965) (lf 138548935098396)) (node (lf 6912532487) (lf 102762974708232082422267924) (lf 139104127525053) (lf 12080472116))) (node (node (lf 9597689991) (lf 11437512784544167936022) (lf 140202699579551) (lf 3408201)) (node (lf 117108525670547) (lf 117111747322053) (lf 132506789159081) (lf 3359103)) (node (lf 8191075032088930599054) (lf 16040730831) (lf 2023635) (lf 524323)) (node (lf 10994736881380318609442) (lf 1108007568553951430) (lf 9445881521099734106302) (lf 17046683712))) (node (node (lf 84122371432583) (lf 12550824091) (lf 1013431976714698912) (lf 3408215)) (node (lf 47830433718279) (lf 113812943986823) (lf 16175177933) (lf 13087408144)) (node (lf 87045020344130017658339344) (lf 132505178595529) (lf 7986798679) (lf 876579)) (node (lf 15906218125) (lf 14967087323) (lf 3350935) (lf 16913031292))) (node (node (lf 9887797121270329483268) (lf 139100905971885) (lf 57731273482279) (lf 3195235)) (node (lf 84628054144109948558278664) (lf 1044949476249747652) (lf 131407143362735) (lf 126454038577176)) (node (lf 1466531) (lf 1728595) (lf 8523849851) (lf 117659019165736)) (node (lf 35737416572945) (lf 123709890978005) (lf 3522845) (lf 138552693194836))))) (node (node (node (node (node (lf 286727) (lf 15772336214) (lf 286727) (lf 286727)) (lf 132503030849705) (lf 139103322218709) (lf 3211559)) (node (lf 113810124955783) (lf 8523358271) (lf 108203214782563847118798886) (lf 3424615)) (node (lf 87971199107208) (lf 1044949476249731208) (lf 13577312605488510992464) (lf 139648178307096)) (node (lf 11611218085) (lf 14430150867) (lf 17114833147) (lf 131952670539816))) (node (node (lf 10000343173) (lf 103915996881045) (lf 69825498701911) (lf 3506487)) (node (lf 46732801122323) (lf 581699) (lf 16175145191) (lf 3506547)) (node (lf 33537319477269) (lf 14832738501) (lf 974931) (lf 10603724830)) (node (lf 1035923583015338118) (lf 990909030104334484) (lf 2089087) (lf 548928))) (node (node (lf 11208351879) (lf 532505) (lf 12986944728738600517712) (lf 3244363)) (node (lf 99516071190661) (lf 14295867589) (lf 1007723) (lf 3506559)) (node (lf 53328528793629) (lf 1712209) (lf 1859795) (lf 1597603)) (node (lf 1053944579064430754) (lf 53332287348821) (lf 17249067233) (lf 14362001475))) (node (node (lf 84122371432581) (lf 68723570860061) (lf 1892579) (lf 3391835)) (node (lf 84023517438318590189256710) (lf 1646665) (lf 1957999) (lf 10200834072)) (node (lf 88521223381137) (lf 132505178579145) (lf 2023639) (lf 16107462768)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 3383707) (lf 123158724870216)))) (node (node (node (node (lf 1204357) (lf 15033262176) (lf 1204357) (lf 1204357)) (lf 1080961229026328720) (lf 139103322218653) (lf 3522857)) (node (lf 6493974569610265067656) (lf 8523341871) (lf 128108608413863) (lf 3178861)) (node (lf 50029859676187) (lf 1794253) (lf 13577312604388730732592) (lf 98966515908636)) (node (lf 11611185285) (lf 14430134419) (lf 14020088513050675347516) (lf 12080144436))) (node (node (lf 13221666949) (lf 846776247694688404) (lf 69825498701855) (lf 3350935)) (node (lf 46732801187861) (lf 1630403) (lf 16175145161) (lf 3219847)) (node (lf 8117414157133615890572) (lf 5436465223) (lf 1007667) (lf 117658348077086)) (node (lf 89464347790445215167578120) (lf 103367511432038939215151174) (lf 14093884496544365527102) (lf 14362001472))) (node (node (lf 1122313) (lf 4362412057) (lf 12986944727638820388896) (lf 3375445)) (node (lf 117108525670533) (lf 47834058006599) (lf 2056427) (lf 86871082516496)) (node (lf 53328528777241) (lf 62127843418185) (lf 8389566549) (lf 14228414548)) (node (lf 7315234853) (lf 53332287348761) (lf 1157564759124345056) (lf 15435874371))) (node (node (lf 110512261111941) (lf 68723570810925) (lf 15906414757) (lf 3375457)) (node (lf 118208171548823) (lf 99135754527523827993837576) (lf 69826572574799) (lf 10201071640)) (node (lf 1335331) (lf 123709085524113) (lf 17249001705) (lf 17046986878)) (node (lf 16040452239) (lf 68725718605909) (lf 3227925) (lf 138551887888456)))) (node (node (node (node (lf 1335431) (lf 131956831289446) (lf 1335431) (lf 1335431)) (lf 417811) (lf 9298167940976811344076) (lf 3260715)) (node (lf 1812111379) (lf 140200551768223) (lf 1908841) (lf 3375473)) (node (lf 102815008792731) (lf 1053962173398220994) (lf 141303419347121) (lf 116558702215196)) (node (lf 56628003282983) (lf 102762974726248130400632900) (lf 141304224768189) (lf 117659824472116))) (node (node (lf 4764803079) (lf 516119) (lf 123710025097375) (lf 3547567)) (node (lf 99516071190675) (lf 46734412161093) (lf 15638012073) (lf 3441021)) (node (lf 86441664369572614550765582) (lf 100949364644900102929432590) (lf 111830139851395718072385586) (lf 11275624488)) (node (lf 1044928033423917192) (lf 103367511432038939215052822) (lf 141304358887647) (lf 1925184))) (node (node (lf 40133852274697) (lf 12819341499) (lf 141302345474209) (lf 3490133)) (node (lf 7822230220957683957892) (lf 56629748359175) (lf 13429734148749316948012) (lf 98965710602256)) (node (lf 53328528744465) (lf 62127843385361) (lf 8523800679) (lf 15033720928)) (node (lf 12684992677) (lf 53332287234073) (lf 3252619) (lf 16107044931))) (node (node (lf 110512261243017) (lf 103916399665309) (lf 129757540286628) (lf 3490145)) (node (lf 963857191810515078) (lf 114912455614601) (lf 110620845065368920025317422) (lf 116558433779736)) (node (lf 811043) (lf 8855446076609906966672) (lf 2015464) (lf 13087604776)) (node (lf 62125695688721) (lf 68725987057693) (lf 3522841) (lf 126458065109076)))) (node (node (node (node (lf 873787397950718084) (lf 139654083887216) (lf 873787397950718084) (lf 873787397950718084)) (lf 1482805) (lf 53332690034775) (lf 3424565)) (node (lf 12013756563) (lf 4362477601) (lf 62129453998121) (lf 3482023)) (node (lf 981886983818403986) (lf 14027432133) (lf 1007733) (lf 10603487262)) (node (lf 88859811084653856798556166) (lf 102762974726248130400518164) (lf 1153060609606910172) (lf 15772057652))) (node (node (lf 10134560903) (lf 532533) (lf 9371954918371161194702) (lf 3424585)) (node (lf 117110136283283) (lf 13758963909) (lf 15638012073) (lf 3383707)) (node (lf 8191210140627843104918) (lf 14966972615) (lf 2023603) (lf 1335360)) (node (lf 1433773) (lf 999917328870719638) (lf 9445881521099733975230) (lf 13422362691))) (node (node (lf 92918464454791) (lf 9224227824150620029082) (lf 1153045214564941984) (lf 3424599)) (node (lf 5838675991) (lf 118210990497927) (lf 16175177901) (lf 123154966773776)) (node (lf 88521357631641) (lf 114912858284177) (lf 974951) (lf 1925155)) (node (lf 1433647) (lf 14832853203) (lf 3416479) (lf 17046683715))) (node (node (lf 918828892453707908) (lf 139100905971869) (lf 57731273252903) (lf 3228003)) (node (lf 84122774184073) (lf 936859236700815496) (lf 8855513644349823500462) (lf 10201423896)) (node (lf 1859747) (lf 5839167571) (lf 8389615707) (lf 123156577386536)) (node (lf 62126769446953) (lf 123709890977949) (lf 3490079) (lf 139652204838996))))) (node (node (node (node (node (lf 286739) (lf 131955757547606) (lf 286739) (lf 286739)) (lf 97318390276241) (lf 123709890928797) (lf 3227943)) (node (lf 1187857) (lf 69823350956063) (lf 108203214755541699262988326) (lf 3457383)) (node (lf 87971199090824) (lf 12175328519692063703106) (lf 13577312605488510992432) (lf 86871887822876)) (node (lf 99517145063557) (lf 14698586323) (lf 17114816699) (lf 138549740404776))) (node (node (lf 11074084997) (lf 103366241173668) (lf 53332690001951) (lf 3522871)) (node (lf 46731190542357) (lf 680003) (lf 15638257865) (lf 3252619)) (node (lf 51129505521685) (lf 15906480325) (lf 974899) (lf 10603749406)) (node (lf 1384489) (lf 120960574849172) (lf 14093884496544902529118) (lf 1597504))) (node (node (lf 11208417415) (lf 335897) (lf 12986944728738600517664) (lf 3293515)) (node (lf 117108257235077) (lf 14295801989) (lf 1941739) (lf 3539327)) (node (lf 35736342749201) (lf 53331750412361) (lf 1859763) (lf 13422362659)) (node (lf 4094042157) (lf 48934106603593) (lf 17249050865) (lf 14362894422))) (node (node (lf 92918464454789) (lf 68723839311925) (lf 15906709701) (lf 3440987)) (node (lf 87421443301523) (lf 44535120437257) (lf 69826572574823) (lf 10939990040)) (node (lf 123705863938201) (lf 132506252353741) (lf 17114783975) (lf 16912449571)) (node (lf 12819243183) (lf 1810525) (lf 3227913) (lf 126457259802696)))) (node (node (node (node (lf 1335429) (lf 15772418144) (lf 1335429) (lf 1335429)) (lf 1466419) (lf 139103053717709) (lf 3162411)) (node (lf 7674638256168252850312) (lf 8523341855) (lf 9076870068535266394310) (lf 3309933)) (node (lf 10404224882845128286226) (lf 1695939) (lf 132507192074449) (lf 10469507100)) (node (lf 12148056197) (lf 8043744303020015894674) (lf 14020088513050675216444) (lf 13087703092))) (node (node (lf 13221798021) (lf 103366241058964) (lf 69825364451415) (lf 3375425)) (node (lf 46732801122309) (lf 1728707) (lf 16175145129) (lf 3375485)) (node (lf 1302559) (lf 6376005711) (lf 811091) (lf 123155906297886)) (node (lf 792726454291169416) (lf 103366625961301253300994070) (lf 14093884494345342271550) (lf 15033172032))) (node (node (lf 40134925950983) (lf 1531963) (lf 141302345490653) (lf 3391829)) (node (lf 117110136348821) (lf 56630151028807) (lf 1941613) (lf 9663963152)) (node (lf 53328528777233) (lf 62128917192781) (lf 8389566517) (lf 14362001443)) (node (lf 7315365933) (lf 48934106505241) (lf 3162371) (lf 15436636262))) (node (node (lf 92919001391241) (lf 68723570810909) (lf 129757943185604) (lf 3408225)) (node (lf 118207768879239) (lf 99135754527527676485877768) (lf 69826572574767) (lf 10201096216)) (node (lf 303139) (lf 132505178546321) (lf 17181884648) (lf 98967321215016)) (node (lf 1450033) (lf 53332555767885) (lf 3326229) (lf 139651399532616)))) (node (node (node (node (lf 1597575) (lf 138553901154406) (lf 1597575) (lf 1597575)) (lf 12550840499) (lf 8265136760400524181660) (lf 3309867)) (node (lf 10134659219) (lf 139650796044462) (lf 62129454243913) (lf 3408241)) (node (lf 120407194837147) (lf 6241787981) (lf 141303419117745) (lf 117658213859356)) (node (lf 6912548903) (lf 102762089264516544363790356) (lf 141304224653501) (lf 123157382692916))) (node (node (lf 2617368583) (lf 319511) (lf 140202699612375) (lf 3178821)) (node (lf 117108257235091) (lf 46734143692805) (lf 16175145161) (lf 3506557)) (node (lf 86441664369572064459407374) (lf 14027448519) (lf 2056439) (lf 12080021539)) (node (lf 1044931881915957384) (lf 103367511432038389123694614) (lf 141304358887615) (lf 16107044928))) (node (node (lf 40134926016521) (lf 12685107355) (lf 141302345375905) (lf 3539285)) (node (lf 1237015) (lf 56630687948871) (lf 13429788191944845393964) (lf 9664200720)) (node (lf 53330676293657) (lf 62128917192721) (lf 8523800663) (lf 15435874339)) (node (lf 15906218149) (lf 1794139) (lf 3293443) (lf 16107724912))) (node (node (lf 6198790635083801870468) (lf 139100906021045) (lf 129757942939812) (lf 3514795)) (node (lf 1253401) (lf 128106595147913) (lf 140203907735783) (lf 117657945423896)) (node (lf 1351843) (lf 8855446076609906933904) (lf 2097384) (lf 109962437656616)) (node (lf 62125695672361) (lf 68725718556749) (lf 3293467) (lf 15772319828)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 33538661834773) (lf 69825498701915) (lf 3506485)) (node (lf 7748434236364146507923) (lf 11806208975238779502624) (lf 1908967) (lf 3506545)) (node (lf 1286173) (lf 14832771277) (lf 958563) (lf 10940039198)) (node (lf 96218610196615) (lf 120960574963908) (lf 1153060609606910140) (lf 131953475846196))) (node (node (lf 11208302727) (lf 434217) (lf 9371954918371161129118) (lf 3457353)) (node (lf 86321931657349) (lf 14295834821) (lf 893035) (lf 3408255)) (node (lf 8191210140627843072142) (lf 16040714439) (lf 2056419) (lf 548899)) (node (lf 1417379) (lf 1108007568553951382) (lf 9408965512754617893054) (lf 13423370312))) (node (node (lf 92919001325703) (lf 1548349) (lf 1153045214564843680) (lf 3473751)) (node (lf 5838659603) (lf 127008023044231) (lf 16980484301) (lf 131951059927056)) (node (lf 123705863954589) (lf 132506252353743) (lf 974935) (lf 1335403)) (node (lf 4228259887) (lf 16846135515) (lf 3449251) (lf 17047249022))) (node (node (lf 1171471) (lf 1135011022429847708) (lf 61029808365639) (lf 3342691)) (node (lf 720660063086346376) (lf 8560226109437932765320) (lf 9372026984762365821102) (lf 15771828248)) (node (lf 1351717) (lf 6107603027) (lf 8389615675) (lf 126455112319016)) (node (lf 62125695639569) (lf 139103053766869) (lf 3522847) (lf 123159664394326))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138552827412566) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132503030833321) (lf 139103322218701) (lf 3326247)) (node (lf 114908697059465) (lf 8523341883) (lf 108203214782563847118569510) (lf 3506535)) (node (lf 17044376608787) (lf 1695949) (lf 13577312605488510795824) (lf 10940022812)) (node (lf 12148088997) (lf 14295916691) (lf 2072701) (lf 139649252048936))) (node (node (lf 13221568645) (lf 103366241173652) (lf 69825498701903) (lf 3178813)) (node (lf 46730922074117) (lf 811075) (lf 15638257833) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 15906611405) (lf 1007715) (lf 13087522846)) (node (lf 3288670247) (lf 1761367) (lf 14093884496544902529086) (lf 13422362688))) (node (node (lf 13355901063) (lf 4362510377) (lf 12986944728738600452128) (lf 3342667)) (node (lf 117110136316053) (lf 7822338331541218279556) (lf 1958123) (lf 83572547584016)) (node (lf 53328528793617) (lf 62127843434569) (lf 1728691) (lf 13423108168)) (node (lf 7315267629) (lf 48934106603545) (lf 17249050849) (lf 15033172035))) (node (node (lf 92919001325701) (lf 68723839311917) (lf 15906709669) (lf 3490139)) (node (lf 118207768879251) (lf 99135754527527676485877828) (lf 62129856897103) (lf 92369177608216)) (node (lf 123705863905425) (lf 123709085556881) (lf 17114783959) (lf 16912769148)) (node (lf 16040452263) (lf 53332555817045) (lf 3326221) (lf 13422649416)))) (node (node (node (node (lf 1597573) (lf 131956428636256) (lf 1597573) (lf 1597573)) (lf 434227) (lf 121510330736797) (lf 3195179)) (node (lf 7674638256168252833928) (lf 96114251527134608856825886) (lf 9076870068535266394278) (lf 3211631)) (node (lf 10404369013426366930962) (lf 1794255) (lf 132507057856721) (lf 10469531676)) (node (lf 6641602578041397330052) (lf 1744981) (lf 14020088513050138345532) (lf 109963242962996))) (node (node (lf 7231862348606289805445) (lf 417831) (lf 69825364418639) (lf 3506497)) (node (lf 83417800140907063963435012) (lf 1859779) (lf 1908937) (lf 3391869)) (node (lf 52231030431771) (lf 5302181903) (lf 811059) (lf 131951999451166)) (node (lf 1044931881915957412) (lf 103367511432038939215151126) (lf 115457101795695841518534718) (lf 15435874368))) (node (node (lf 40133315338245) (lf 4228358203) (lf 141302345490641) (lf 3424597)) (node (lf 117110136283269) (lf 56630687899719) (lf 68727060930637) (lf 10939924496)) (node (lf 53330676293661) (lf 62128917192777) (lf 7852433461) (lf 14362632278)) (node (lf 12685025453) (lf 53332287332425) (lf 3187075) (lf 1925187))) (node (node (lf 110511187435657) (lf 68723570745373) (lf 129757943185572) (lf 3440993)) (node (lf 118208171532435) (lf 99135754527527676485861384) (lf 69826438291535) (lf 13087473688)) (node (lf 319523) (lf 8855446076609906966728) (lf 17181884648) (lf 11274813480)) (node (lf 62125695688745) (lf 68725987057749) (lf 3211543) (lf 117661971955796)))) (node (node (node (node (lf 1335443) (lf 16912449643) (lf 1335443) (lf 1335443)) (lf 12148170899) (lf 9298167940976811278492) (lf 3326251)) (node (lf 10403094675) (lf 35738356260897) (lf 62129454243881) (lf 3441009)) (node (lf 120409073885339) (lf 7315529805) (lf 9445818464107210014928) (lf 131951865233436)) (node (lf 6912598055) (lf 102762974726248130400632852) (lf 141304224522429) (lf 126455917625396))) (node (node (lf 4764917767) (lf 4228276247) (lf 140202699579599) (lf 3375433)) (node (lf 99516339626131) (lf 11953832472922519257092) (lf 16175145129) (lf 3539325)) (node (lf 7010483411371519295630) (lf 14966989007) (lf 2023651) (lf 12080930868)) (node (lf 1044931881915941000) (lf 135804653068487) (lf 9445881521099734106334) (lf 16912449600))) (node (node (lf 79790579942186610048679940) (lf 12819325083) (lf 1153045214564942032) (lf 3359063)) (node (lf 47830433718291) (lf 56630687883271) (lf 16980517101) (lf 9664225296)) (node (lf 53330676293649) (lf 123709085573321) (lf 1040503) (lf 15436374118)) (node (lf 15906349229) (lf 104576584825608357357961242) (lf 3326211) (lf 16912449603))) (node (node (lf 7379454313395251101828) (lf 103915996946589) (lf 1892455) (lf 3539297)) (node (lf 18143619768341) (lf 128107132035269) (lf 140203773452495) (lf 123155503644696)) (node (lf 1368227) (lf 8855446076609772716176) (lf 2056315) (lf 116559507521576)) (node (lf 62126769446957) (lf 68725718556701) (lf 3326235) (lf 131955623329876)))) (node (node (node (lf 2483134469) (lf 4094074901) (lf 53332690034719) (lf 3408183)) (node (lf 1220629) (lf 1597507) (lf 15638257865) (lf 3359091)) (node (lf 33537051025429) (lf 15906513101) (lf 958547) (lf 92369580261406)) (node (lf 127005338443943) (lf 120960574963860) (lf 1153060609606779068) (lf 138550545711156))) (node (node (lf 13355786375) (lf 434201) (lf 9371950412022486253726) (lf 3490121)) (node (lf 99516339658901) (lf 117111478853765) (lf 909419) (lf 3441023)) (node (lf 1318945) (lf 16040845519) (lf 2056403) (lf 1597475)) (node (lf 1532079) (lf 1108003719927611542) (lf 17249067261) (lf 14227767363))) (node (node (lf 110511187370119) (lf 68723839311931) (lf 1153045214430625952) (lf 3490135)) (node (lf 5838725143) (lf 8486430125394151096454) (lf 16980484269) (lf 85772107743256)) (node (lf 88521357598865) (lf 123709085573265) (lf 2089207) (lf 1925283)) (node (lf 7449600047) (lf 14832853147) (lf 3514795) (lf 116561655005256))) (node (node (lf 43432789811215) (lf 1564735) (lf 56631493189671) (lf 3359079)) (node (lf 87971199107220) (lf 1044945627757707400) (lf 1974385) (lf 131951596797976)) (node (lf 10773132750418740527108) (lf 5704933395) (lf 8523833435) (lf 11275165736)) (node (lf 62126769446929) (lf 121510733455517) (lf 3326241) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207e16783c90755 0x208616a84210755 0x208e02c80630035 0x209606481850459) (w 0xa34413c5790b51 0xdec1d748298aae 0x162429483929057 0x148c29485a8905b)) (q (w 0x17c034801a905f 0xecc29183ac9063 0xece35d8656875b 0x1ac435748338c6e) (w 0x169a41bc66d106b 0x14fc2db483989ca 0x14fc1cf483b8a72 0xf141cb483d8b36))) (q (q (w 0x159c1de483f86f6 0x30c00d484181d6 0x1aec35c48438166 0x16a4423c6ad108b) (w 0x15e42aa84310b1a 0x394074801a9093 0xf1406f83b09097 0xf02426c37b0aba)) (q (w 0xe821ddc3bb0a72 0x1a52427c0cf057e 0x135c3cf4851906a 0x171c3d648538f3a) (w 0x15d442bc7b710ab 0x216e29a859a90b3 0xe7a42ec1610205 0x12ec2ba485f818e)))) (q (q (q (w 0x1e7c431c5c710c3 0x21963c787950eda 0x219e32b86bb0c95 0x157c3f684b51035) (w 0x1eda3f6c5710aea 0x21a63dc881b8b7e 0x1ae4435c6bb0cd5 0x14ca437c44910db)) (q (w 0x15d234fc5e30d3e 0x58439148718b7e 0x1972439c1030f5a 0x1fb243ac6850d36) (w 0x1ac432647ed8b82 0x1dba43cc66d10ef 0x12cc236487b8962 0x21ae435865690fb))) (q (q (w 0x19d4339487f8756 0xa74224862f0ce7 0x2206353864e8c5f 0x220e1d585290b49) (w 0xe72442c6b50b19 0x8cc2d448878572 0x222e2c1859c9113 0x159c21c82db0781)) (q (w 0xb6e16d83ba911b 0x18b2447c2830b51 0x56c38648918d76 0x12d42ba48938206) (w 0x1c2c0638712912b 0x56c05f8720912f 0xae615c83a49133 0x226e2af85631011))))) (q (q (q (q (w 0x22763bb80c70ed9 0xeea44fc6bb0d25 0x31c08048a18872 0x1fe4063879e9147) (w 0x18543348644914b 0x15c2453c1b9060a 0x85c11348a98ac6 0xcbc19888829157)) (q (w 0x220e25d8572865f 0xe561ca851f0735 0xe6e0dc85d90c2d 0x167a30bc383073d) (w 0x10e442048ad84f6 0x2fc06087909083 0x10441cf4897912e 0xbfc18d8300915f))) (q (q (w 0x17c62ec85f09163 0x1942459c5530911 0x21e422548b58d36 0x224644886b8916f) (w 0x1c0245cc6750ca5 0x5943d648bb87de 0x5940ad872c917b 0x5d40bb81b2917f)) (q (w 0x230e35d867e9183 0x6e2462c57f0b51 0x157c2b846158c2a 0x227e44f86b8918f) (w 0xeba205c40b1159 0x1c9c00d482f905e 0x3b4073871d8e3a 0x212c395472781d6)))) (q (q (q (w 0x1c9e393874f0f8a 0xae2395c3f30b19 0xaf41d042b9881e 0x23262b08572915b) (w 0x12c082448b8916 0x40a466c13f1197 0xb141d048cf80de 0x234e18f846c91a3)) (q (w 0x235637883cf0de5 0x235e3ba83cf0eed 0x138246cc0bd0209 0xf8421d48db864a) (w 0xf8609e81370676 0x196a21dc2bd08e1 0x237e35f88dd8d4e 0x1a9c31d48e18756))) (q (q (w 0xbb4472c66f11c7 0x1742474c44911cf 0x1c30888eb8d4a 0x11c40ea84e091db) (w 0x7540db48ef88da 0x70a478c4e103a2 0x190a13ac27504f2 0x23ae182800711d6)) (q (w 0x1632479c4cd0b15 0x163247ac5db0d5e 0x23e622588f7906e 0x23ee2aa84230755) (w 0x23f632686b10c71 0x137423648ff85ce 0x137626e846e9203 0x11ba481c25d044d)))))) (q (q (q (q (q (w 0x21b42d44905830e 0xa142158449120f 0x4e412b82949213 0x17642eb4295827a) (w 0x74428988da8baf 0x61c23781b708e2 0x236e11d86ea8bb3 0x1baa0d0c1770341)) (q (w 0x19cc221490b8482 0x19d432f490d8d86 0xeaa311c623121f 0x18d415b49118aba) (w 0x2dc45542b78b9e 0x163414b88268c6b 0x19ac35686bf088a 0x195c32d85e30bba))) (q (q (w 0x15e41bd85550756 0xe5a14bc3ef0a96 0x178e2a783f10156 0x112a455c5790b19) (w 0x21fc2224837906e 0x1774359858890ff 0x2442327c3970c9e 0x23dc222491186f6)) (q (w 0x244e435844491ef 0x70a48ac23b0f51 0x13442c549178b0a 0x18fe33a863e9233) (w 0x11222f9c5e10be5 0x294385491b86aa 0x247644086b2814b 0x13341588589072a)))) (q (q (q (w 0x247e2a5846f08e2 0x24862c68529072d 0x17742ef86b30ca6 0x1a2eec61b0c3a) (w 0x17722e8c5d30ba2 0x178430545d38a96 0x177e2f086248bbb 0x17861a7849b05d9)) (q (w 0x112a305c8ed0371 0x90c3c4461b91ca 0x184630881b88c3b 0x70a321c6430609) (w 0x1632329c27704e6 0x1abc1c988e58a52 0x1a62357c5db0c9a 0x248e33888ed8d36))) (q (q (w 0x89a492c44b0a16 0x90c3b741d383a6 0x8fc3c44927848a 0x1a6c31e49298486) (w 0x29605480a49257 0x1c8a04dc09b0431 0x19341ca4219851a 0x11ba2edc2b10bb6)) (q (w 0x14ac2d4464d89be 0x173c2e68006925b 0x1c15b85cc8b9f 0xa5e2118296856f) (w 0x23ea265c4cb122d 0x23ea2e6c4231226 0x90c3d4491386f6 0x24be1628470922f))))) (q (q (q (q (w 0x1122498c28d1091 0xe92499c3ad10d6 0xaf41814935858a 0x24e615e839c926f) (w 0x24ee3bc84230f0d 0x1c8a49ec3f10e31 0x8ec434493f81be 0x250e11d87b69283)) (q (w 0xdec1f888b70bc5 0x251e02582ec928b 0x4124a4c86b0885 0x1cc082494b80de) (w 0x8e431183b0929b 0x9043b646238aba 0x25460c68228929f 0x1e4a4a9c2410ef1))) (q (q (w 0x25563748791078e 0x255e238832508dd 0xe824acc23b0f41 0x56c4a6495b8706) (w 0x10c414285a892bb 0x247648e858c92bf 0x9b405583f7107e 0x12bc2ba49618a9a)) (q (w 0x2596257857292c7 0x100c2b885390739 0x1674233822492cf 0x15d42b885350a76) (w 0x247648e839692d3 0x152c2bc896b87ee 0x25be27285a492db 0x229a4b8c3f7072d)))) (q (q (q (w 0x1422085c1090216 0x25ce2d2889f913e 0x15ba4bac6a70d7d 0x118c24849778b92) (w 0xbba4bcc561093a 0x219c1cb497b91fa 0x12742b7497d9056 0x260625787a692ff)) (q (w 0x121c4c1c8750761 0x25fe2b0897e930b 0x13be27784f1114d 0x15ca278c52d0909) (w 0x1a9c34b4987894a 0x3fc01f88428d2f 0x1c8c0b080eb0206 0x1a9c35f85a7051a))) (q (q (w 0x8f424387890d06 0x124c39d87a5032a 0x262616487af0aa6 0xa1c145842d114d) (w 0x1694196831709a2 0x1afc28485050b4e 0x1a0c35d86a70d26 0x15e40ca84870cfe)) (q (w 0x1eac143c4e50aa6 0x1e8c39c82c91312 0x124c12286eb0f62 0x110442a87b70af2) (w 0x1ebc2e487b509ca 0x46a196c5c30f72 0xb3c4c043df87be 0x1e8c39c82871303))))))) (q (q (q (q (q (q (w 0x21543db84930f62 0x1ee42e487b50882 0x3ac1e049898b86 0x169414684190e46) (w 0x86411c43c18b4e 0x208a10cc0d501d6 0x8641df81030716 0x1e9c1a986d502ce)) (q (w 0x1424241852f095e 0x1a9c34986250d06 0x1b1435f86bb0c66 0x1e940ca83c10d72) (w 0x154c2bc84930e76 0xf4081421989ca 0x262410c87aa8783 0x1edc3dc87b5065a))) (q (q (w 0x110442a85c30b92 0x86612286eb0f5e 0xf1441f88670761 0xcb61bd8559059e) (w 0x16ba10cc2190ae1 0x10c43da86bf09ca 0x12a42bc86a7051a 0x212c3db86090e46)) (q (w 0x5f4012827b0356 0x3fc11482270096 0x1e940b280bf020a 0x1ae60ca84930e76) (w 0x30c08280250451 0x20a6218882890cf 0x26260b088671095 0x18842d7852b0471)))) (q (q (q (w 0x1a14353869b0d7e 0x260424345af8d06 0x12a43da84e50b5e 0x1c8c14685af8862) (w 0x1cec3d280d51312 0x37c2d749818926 0x1ed22d7c493051a 0xbb41a9898b8952)) (q (w 0x26363d384930c6e 0x4f409c825707bd 0x195c1d5841908b6 0xf14167898d0d76) (w 0x1ea43d386d506f6 0x31c02f80590072 0x3fc02588430166 0x16bc391816110ba))) (q (q (w 0x8f43c486b91302 0x15ac3dc87ab032a 0x14ec2a8855f0ac6 0x1ebc39d87a50432) (w 0xa1a10cc2450dd6 0x1ec43d18739059e 0x1ee422088550f6e 0x17243da84970b86)) (q (w 0xf7e3d782190aea 0x1ec43d18739050d 0x125c22088550f6e 0x170c3dc85c90f6a) (w 0x25c07f42878aea 0x5844c4813b1062 0x1c8c13f84190602 0x20a42d385a50686))))) (q (q (q (q (w 0x1a9c34986bf0a12 0x1e9433f86830d76 0x116204bc5790e76 0xf94391841902c2) (w 0x1afc2c688290b4a 0x89c353825d0d66 0x20c40d580b30c12 0x11bc180817d0096)) (q (w 0x141428484cd0686 0x15ae2bc873b0f4a 0x40c07f80391085 0x10640b08989027a) (w 0x169c2d2872304fe 0x1a6434d86c11052 0x25c241851d0ad6 0xf7c3d382870592))) (q (q (w 0x13942bc873b0f4a 0x8f43c4853b0a6e 0x21543db8573032a 0x170c3dc85530882) (w 0x15d42e487b5092e 0x1ebc12286eb0432 0xe42b187aa8073 0x121201cc2190ae6)) (q (w 0x197c29786750d0e 0x6a60d48484812f 0x120210cc0d50659 0xfdc2c642878a4e) (w 0xec404b862287bf 0xd8422f40978ab2 0x11a4114456b880e 0x1a0a2d7c0c70742)))) (q (q (q (w 0x15e44b9460992ea 0x195e32e83aa8c47 0x1a1232fc22308e5 0x1a446c467f8d36) (w 0x9b41fb88488d0b 0x40c01180fe8d33 0x158424e85728d37 0x20c605f822c8d73)) (q (w 0x40c07f80b31045 0x1ae401c497382ce 0x18ee34b863a8073 0x20aa089c11304b5) (w 0x94116425b91be 0x1141e046978046 0x25d626684728783 0x263640282cf0fd1))) (q (q (w 0x37c218825b1051 0x31c1d0425b8aba 0x2146428850a931f 0xbba4c8c5450449) (w 0x1514114499386a6 0x175e2eb8006932b 0xe4a4cbc3c504b5 0x41231ec63d116a)) (q (w 0x25a45ac8431046 0x12a42ba4999859e 0x267616784869337 0x22d607680e71169) (w 0x9f24cfc2851091 0x22442d641bf837e 0xbb2448c4e5053a 0xd4c27285090c76)))))) (q (q (q (q (q (w 0x74e0e982288c77 0x1ee43d781a71301 0xed24c0c0390f56 0x26024d0c6c3121e) (w 0x14ec45485750482 0x15c42b0855f0aa2 0x1b540fe898a9303 0x15d43d2803912e6)) (q (w 0xa1444849819302 0x9044c0498b8862 0x197e32f85a09303 0x1b724d1c1fd0da9) (w 0x267a36ec1fb03f2 0x269613483f70a96 0xe43da89731345 0x25ce4c085c90f4a))) (q (q (w 0x1ae43d382cf0f5d 0x1e9a4d1c10500de 0x265e4cb808d06d6 0x3ec42187a90082) (w 0x14c41da89a3018e 0x1a9c312865b0472 0x20a436286bf0c66 0x2624391828d0862)) (q (w 0x22d43d5855701aa 0x1c8a07dc1670f4a 0x212c3d48041132e 0x41406180c71086) (w 0x1eac07d82171046 0x7f436a8167116a 0x1edc3da81ed034e 0x1e9401c89730f72)))) (q (q (q (w 0x26042e485c70b86 0xfdc134899e8073 0x3ee31986308083 0xe20d3c6c5053a) (w 0x237c1d740398482 0x139416789848c4b 0x249c37546318aaa 0x208e254856e8cb7)) (q (w 0xe601c81a50cb5 0x139424386090b59 0x20aa32dc555059e 0x1a9c3414843878a) (w 0x1cec12080388d07 0x100c1cf40398482 0x153c05589708d4f 0x22d61bd897c9097))) (q (q (w 0xe8234cc54d0d31 0x7f43da4973804e 0x257a4bec6d503fb 0x15541428579034e) (w 0x17f631985fc834f 0xe44c0c2410f11 0x259c232859a8073 0x8f401c49678806)) (q (w 0x257e2bc895e8073 0x20f42a3846b0451 0x31c201885f074a 0xb8615582e09313) (w 0xb7a27dc4c709f5 0xab41c642df8556 0xb1e15482c6871b 0x13f20bbc1770345))))) (q (q (q (q (w 0x131427041a3898e 0x63e0ba818e898f 0x26a270c5630ad9 0x158c2b9409b84b2) (w 0x13f62e4889484b3 0x134a26ac4bd09a9 0x5bc0cd44d3897a 0x13ce25f84f28337)) (q (w 0x5fa230c4c108c1 0x3c4446416d82da 0x22361e1891282ff 0x207a489c561130d) (w 0x154c41c481f8ab2 0x20862ac8820930f 0x25c2447c557111d 0x15544af49718a96))) (q (q (w 0xa5e1e1829692bf 0x2512478c4c511e1 0x171c4b349458786 0xcbe217832e92cf) (w 0x193a4c2c5591309 0x15644c5464f8a96 0x22462a988909317 0x18c232dc4950cb5)) (q (w 0x12fc2774631892a 0x18ee24a863a89df 0x6e2003c5d5000d 0x183c0dc45d58c1a) (w 0x6e630981b88c1b 0xc12307c6410609 0x191c18246138c8a 0xcce3248332860b)))) (q (q (q (w 0xf5a320c66307ad 0x19941eb46458cce 0x191e33d846087af 0x1182324c67d08c1) (w 0x1a8429944618cf2 0x14ce35185328cc7 0x1902199c6bb0665 0x1ac433146418d62)) (q (w 0x17ee33a85fa8cc7 0x17e2322c6750c89 0x1aa42ea45f98c66 0x1836355860c8bab) (w 0x1182307c6ab0c1d 0x1a942f244618d56 0x17ae35285ea8bcb 0x1812300c6a50c01))) (q (q (w 0x1a9432346058d4a 0x6e634881b88c67 0x1a2fac6690be9 0x19a430940078cd2) (w 0x17de31585f68c27 0x17b2303c62b0c0d 0x18ac2f345ed8c56 0x17fe31585fe8bcf)) (q (w 0x6a186c30d0035 0xaa400d42ad855a 0x18ae39f801a8553 0x6a323c7d10035) (w 0xaac00d429f853e 0xabe157801a8557 0x6a184c3090035 0x1dcc00d43118622)))))))) (q (q (q (q (q (q (q (w 0x199e3de801a8ccb 0x6a334c7c10035 0x1f6400d46758f4a 0x19ee3ee801a8cf3) (w 0x6a33ec7d50035 0x1f3400d46918f8a 0x1a8e377801a8d43 0x6a352c7c90035)) (q (w 0x1b6400d46a98f1a 0x6e388801a8d57 0xc4a00cc0190625 0x3c18946b18e86) (w 0x5600a8312801f 0x26a189c75f0d61 0x5ac315409b82f2 0x18ae3ae864682d7))) (q (q (w 0xaba14fc741053d 0x5cc32442af82f6 0x11860b984608c8f 0x1992319c1730c65) (w 0x1d1c33346498e66 0x199e3a586688ccb 0x19e2334c73b0ce9 0x1dac33d46758ece)) (q (w 0x19ee3b1867c8cf3 0x1a8233ec74f0d21 0x1b9435146918eae 0x1a8e3a986a48d43) (w 0x1aaa352c7370d51 0x1c1c00d46a98d9e 0xcbe2aa832e8037 0x1762355c1491211)))) (q (q (q (w 0x12ac49b45d98962 0x136c13e46b186d2 0x8b4114846f042a 0x136e2568187132a) (w 0x16140e9827d044d 0x85c11441d38a82 0xb3c3cb4585830e 0x13943cb46bb8f1e)) (q (w 0x9a438546cf8f3a 0xe1c15446d984ca 0x1c1e1d2885f0ddf 0x1c461bf837d11d5) (w 0xbba39fc34f05dd 0x160c2dd461b8c36 0x1d0e20e88c48e83 0x1d2e1a4834d0609))) (q (q (w 0x272089c2150225 0x44410b838b01de 0x1a3426a409d816e 0x21b422240ef8c26) (w 0xf9c20e874309ab 0x1d5e04f83988d1b 0x10761f3841d0889 0x16b23aec1950909)) (q (w 0x167a3afc28d0856 0x10344434773864e 0x1e96067839e8f1b 0x3c00a80190cd1) (w 0x1f0626685028f7b 0xb6a144c2890b51 0x189c13840f181e2 0x94612885d504e3))))) (q (q (q (q (w 0x93c14781b90c51 0x162426182508373 0x130c2c442518b22 0xb6e2be858c851f) (w 0x12f4147426384c6 0x97e12f82da851f 0xb6e26184bf0b49 0xaa2313c36d05f9)) (q (w 0xeea314c175005a 0x1ecc3de47c58832 0x1f262c085a68f7b 0x6400780150cf9) (w 0x239c22547cd9006 0x16b429085aa8fa3 0x18522d6c6090b57 0x135441347d58516))) (q (q (w 0x1f662bc88f689ab 0x13d42db853d091d 0x12323eec4a30b82 0x13d424585b70a7a) (w 0x14f62e084a30fba 0xdba3eec5bf1115 0xfcc2224803866a 0x5e40ba82249117)) (q (w 0x239e05d82aa918b 0x124424681e70341 0x7e60fc81fc8343 0xe5a0fec0bb0741) (w 0x21e6222849190f2 0x1f7227dc1e909f5 0xe2c15647738ee6 0x111443685a48fbb)))) (q (q (q (w 0x24262bc85a491d7 0x157c49bc5c10ad9 0xa8417387ba932f 0x122c247499f8546) (w 0x12362af848b891a 0x39407488670c91 0xd3c221448f82c2 0x1de42b387869347)) (q (w 0x263a4d3c4250856 0x20ba4d4c539057a 0x157c3c3828d01be 0x12a43c1482f8aa2) (w 0x35446787749357 0x233e488882b059e 0x15ac037807b011d 0x233c1e2877506d6))) (q (q (w 0x7fc368816710ce 0x1afc44888dd03da 0x25a42d5825d04f2 0x15d43bb89ab09ca) (w 0x1de42a8853b1312 0xa0c2b0877d0ac6 0x1ee29a85c70816 0x1db438480bf044d)) (q (w 0x14ec12e826504d2 0x9e611d876e811f 0x414061840b8eda 0x394074864900d2) (w 0x1924059840a8ad7 0x1a6c07f810300be 0x171c2b8440b8ad6 0x1bc03e808c8ad7)))))) (q (q (q (q (q (w 0xa6c368813306d6 0x1b142fe81ed03fe 0x158c3bc843101be 0xa144c384af0ae6) (w 0x1dbc2bc89130efa 0x13f43c185c70f0a 0x1c7c4b185c30f0e 0x2fc4a5407d8816)) (q (w 0x5040a287090da2 0x1de4218807d1122 0x12bc2b98563011e 0x1e143c3876f050a) (w 0x1df44b185c70b86 0x1e0c13c876d1226 0x1f6205871f09fa 0x1922047c5c3118d))) (q (q (w 0x3fc08180b300be 0x1a406181048283 0x1e120a0c141028b 0x22a44c385c70af2) (w 0x262c3168779108a 0x171c4b4429b853a 0xa6c12e82690f0a 0x7fc3be808f0f0e)) (q (w 0x1db427e87831226 0x1b443b7823b0502 0x5940b3871f0e12 0x1f603e813f02c2) (w 0x140a14dc4030749 0x2444272865d11da 0x143c20c84cd0f06 0x117c22d859b0686)))) (q (q (q (w 0x1b0c2d5440b8926 0xec438f890f0862 0x88c07f80d5091e 0x25a4272859908e6) (w 0x1e1c2a885370f06 0x1ddc1e2837b011e 0x1de42b0877d059e 0x101c16387751152)) (q (w 0x26242b5853b10ce 0xb3c20584a90b8e 0x1df43bb8283078a 0x262429a87870ef2) (w 0x23c2ba88a90ac2 0x8ec3b685c70ad6 0x88e03e87750ede 0x1e1c3bc843100f5))) (q (q (w 0x171c2b5808f1152 0x1c7c3b7823b0eda 0x1ee111813f02c2 0x1e1c0d381ff1355) (w 0x15c4454855f0ef2 0x58438f813f0aea 0x1dbc13481670da2 0x1ec3c281650e12)) (q (w 0x261c35c877c834f 0x7fc14e862d108a 0x1e1c3c18579050a 0x9a40d385c30b92) (w 0x1c7c38486d10ede 0x4fc0b0816502ce 0x223a0d3c07b0f0a 0x40c01f83bb0832))))) (q (q (q (q (w 0x220441f877901da 0x22ac35686b3108a 0x1c24324826907ee 0x2fc05980c30a96) (w 0x15e43b6809f113a 0xf9442442238f0e 0xed43bb851f0e0e 0x1afc16788dd109a)) (q (w 0x10c435c88290efa 0x394073871f0ef2 0xec06a87330c92 0x21442c5440b8aae) (w 0x1e0c1a981ff12ea 0x1ddc2e484930a96 0x9744c785710ae6 0x14ec2a285470da2))) (q (q (w 0x18c34b8025004e 0x4143c3857910ce 0x123e3b6808f0446 0x192420580991205) (w 0x41401d8283091e 0x23c3c3822301fe 0x1f43ba823b0eda 0x1ee0d3807b0f0a)) (q (w 0xb7a03ec2cf0c75 0xac44ba4099807e 0x1ee03d876e834f 0x14b4111c2350909) (w 0xecc46183ab075a 0x57c417871e891f 0xd4424986d10ae6 0x40402582e905d6)))) (q (q (q (w 0x238c16783ad01aa 0x19bc3be83b3108a 0xf2422286b90cd6 0xe7c1f282b1027e) (w 0x39c32442e98742 0x16fc3c3450f81da 0x111443583ae8a8b 0x1564167887e8b37)) (q (w 0x15e447a86bc8c5b 0x1a5e03181048c77 0xeba34dc4a90ae5 0x15741d988451112) (w 0x163410f8396905f 0x15e441786ad0c96 0xf0c1bd854f07de 0x1e62f380789093))) (q (q (w 0x1de22f3c05f0559 0x213620c8425077a 0x166a428c3ef0f09 0x1de449d837b0786) (w 0x184a433c5630abe 0x142430a857b09ce 0x20d4476825f0b1a 0x19b433884d1099e)) (q (w 0xd3c0ff844b124a 0x12a43ba88d70f06 0x219c2b98493095e 0x1e140ed83ef0a96) (w 0x1e0412e827b0ca6 0x1ccc3bf87710e62 0x24ca399c1570eee 0xd3c444c425059e))))))) (q (q (q (q (q (q (w 0x235c3c1871f0ef2 0x12a407480ed0eea 0x85c2b98649095e 0x8b4113818d0a76) (w 0x3543b781570e66 0x2fc35c877d0ab6 0x9e43b6807b0ef6 0x1de406f87329123)) (q (w 0x14ec2a88563044e 0x1dbc35c877d017e 0xfc3e2862e8e67 0x2544113807704ba) (w 0xefc16488e88c5f 0x12c3178547109a 0x37c444462f8eea 0x1dd4140862f0ef2))) (q (q (w 0x235c3c1834f03fe 0x124c25784a90eea 0x1ae43be87330ae6 0x4043b78157010a) (w 0x2fc07f815b0e3e 0x1db403d877b1122 0x21442cd462f84f2 0xdec2ae842504f6)) (q (w 0x1c7c3bc82270292 0x235c07280e7042e 0xec03780630c92 0x58c07f810501aa) (w 0x2fc3b7862f0da2 0x9e43b6807b0ef6 0x7dc305462f8eee 0x8e414e81970332)))) (q (q (q (w 0x2544116820d04ba 0x3b4324801d031a 0x1de4084810701ce 0x1dc439888430262) (w 0xa042ad80d50efe 0x16444ca81a6820f 0x634134854b0d5e 0x3b42df86490f0a)) (q (w 0x10ac3bc878701ce 0x20d41d98107084a 0x19ac07d85df0bfa 0xd3c22586770cda) (w 0x12a43ba88d70f06 0x219c2b98571095e 0x1ddc1f880d50ab6 0x3ee35c877d029e))) (q (q (w 0x269c426838b0ef1 0xcec16f4107884a 0x158c1c583bf077a 0x1de41bd862c8213) (w 0x235c32481070212 0x1bc02c80630eea 0x1ddc1f880fb0202 0x1be35c877d029e)) (q (w 0x39407480630c91 0x1c7c0af80ff020a 0x40a037c06f01f7 0x1640af810781d2) (w 0x156406f859a834f 0x1df41bd83c3084a 0x1aac2a242818d72 0xe5c4b8851b0f0a))))) (q (q (q (q (w 0xb34240429d87e2 0x14b4388838b89ce 0x1dfc3b88731053a 0xe5415a82b3069e) (w 0x148c1cb429d87e2 0x21dc461829d0a32 0xd3c225866d0cd6 0x12a43ba88d70f06)) (q (w 0x22a42b98493095e 0x1c7c14087790ac6 0x2cc3248031034e 0x1df4037809f0186) (w 0x53c3bb83f10d72 0xa7627285aa80df 0x1b42291c2850856 0x1db4317870900de))) (q (q (w 0x1be03d877b04f2 0x24ec14182350cb5 0x219c3ba87830f0e 0x15c425784a90abe) (w 0x1ae43be85190aea 0x139447545458ef2 0x16fc3c187871276 0x1de41e185450b8a)) (q (w 0x152c3c2851b0a32 0x112a2a2c6b90efa 0x1394305c5091246 0x1e1c46b81ff06aa) (w 0x16fc24984af0f06 0x158c45485730d36 0x1e1435c877d0a8a 0x53c3bb83f10a96)))) (q (q (q (w 0x18bc384807b0ef6 0x1064078454580de 0x19cc225844711ae 0xd5427285090d3a) (w 0x22dc4b840f183fe 0x5fc3c2837911ae 0x3c43c385bf1082 0x1e0c1aa86b90efa)) (q (w 0x22a42b984930952 0x53c3bb83f10ac6 0x30c0598649013e 0x24ec3f6878281e3) (w 0x11141a883550846 0xe5c43b866d0896 0x3c43bc837b0786 0x53c3bb83f1013e))) (q (q (w 0x1e1413487d881e3 0x17142b187871276 0x53c2ba8573132e 0x18b606a810082ff) (w 0x5fc2b183c30ef1 0x1ddc1f884a90ae6 0x196e2b1896482ff 0x1ddc1e188d70ef2)) (q (w 0x1e1c16488a08d57 0x1df43ba84e50fa2 0x40402586b9095e 0x18b2357c49301d6) (w 0xb3c3e883b10096 0x12bc3be87750ab2 0x112c33583b30d72 0x1de41bd862d8926)))))) (q (q (q (q (q (w 0x23b424985090d5e 0xd540ff844b0ce2 0x24ec119829c8d5f 0x157c433877d0f0e) (w 0x15cc2a885630ac2 0x112c33588450d5e 0x5fc3c183550d56 0x53c3bb83f101e2)) (q (w 0x18bc384807b0ef6 0x151403782790eda 0x219c06f877881e3 0xa020bfc5510ac6) (w 0x8ce3bb83f1029e 0x133c2c6857b114d 0x1e14134825f09a2 0x148c27487870b7e))) (q (q (w 0x2114476850909ce 0x19b43358671106a 0x1dc4398844b124a 0x143a140c14f0efe) (w 0xa0446b8141028a 0x8cc3bc86b90efa 0x12a43c181ff06aa 0x5fc2b985710926)) (q (w 0x1514078871f02d2 0x9e43b6806f010a 0x1dec0a7877707e2 0x1dbc317870900f6) (w 0x165c234857480df 0x263c42f82270452 0x1bc06385390a76 0x15c4042c2790eda)))) (q (q (q (w 0x506234857281e3 0x89c1168547131e 0x9e43b6806f018e 0x504114417f810a) (w 0x165c42f83a50a8e 0x31c04280f102fe 0x21613c876d00de 0x52407f80e90e3d)) (q (w 0xf241a7862d027e 0x12a43ba86490f06 0xe941f284af12a2 0xe0c114877908d2) (w 0x1dec2a38379070e 0x3fa078c76d018e 0x112c38f813f01d2 0x24ac2478671084a))) (q (q (w 0xf2416782e70c6e 0xac4063807b0ef6 0x1bc42f83e5131e 0x5062ad82790eda) (w 0x3b41df803f0201 0xd3c32481410ef2 0x8a43be8783042e 0x11a435c84a90eea)) (q (w 0x1ec3bd82bd058a 0x263c2b98493018e 0x3c403782790eda 0x1dbc2b9827900f6) (w 0xec08240f180de 0x3ec03b414181fe 0x414205803b051a 0x24ec3c382e901fe))))) (q (q (q (q (w 0x9742b1855f0ef2 0xb44568775044e 0x14ec063898f0452 0x1ec3bd80f10a72) (w 0x1e1413c876d00de 0x3ac07f403b810a 0x1de4ca847080df 0x11c2042c8370b21)) (q (w 0x13c440f40f18a6e 0x168423583a281f7 0x5fe11385410a8e 0x20ba119c4670b39) (w 0x112213cc66b0a36 0xa5a140c149084a 0x170441142e9859e 0x1274231846c8747))) (q (q (w 0x119e2aa88268817 0x208a234c2bd0749 0x241c222446b8b8a 0x1274231848a891f) (w 0xcbc19944f18ac2 0x21141d984eb0596 0x143e43a8480865f 0x11aa2a2c55312dd)) (q (w 0x15ca2cec4d710b6 0x155445a45a18926 0x14e029807c8c5b 0x1b9a03ec63705d9) (w 0x18c201dc03b124e 0x36c1d8462f86f6 0x1aae23185488c63 0x1e8a357c2830fb5)))) (q (q (q (w 0x19c46c46d18482 0x1c2612187a28dcf 0x8b411382170c51 0x170c35787a28e3f) (w 0x1d743b8445b88b6 0x1f4c25184b70f96 0xa8c24982e7069e 0x19fc49582a70542)) (q (w 0x1cce11d87a28d5f 0x26823bbc4e309e1 0xa8c06f895f0862 0x11123bcc55d054a) (w 0xf0c21183f1029e 0x32c15f83a48eff 0x1f160c3822c8f0f 0x1fb600c800f053d))) (q (q (w 0x1d72411c1d5031d 0x4c23aec2a70546 0x12c42ba41318bf6 0xef419d83be8bf7) (w 0xa8c2ae83b08677 0x158c1de4837854a 0x4ae09f812a909b 0x3f2428c4b5132d)) (q (w 0x1dc242dc15f00da 0x1c2437648678962 0xe7c19183a08e13 0x156c24c875c9113) (w 0x22760a484449123 0x223a450c4e30901 0x182424048b78af2 0xa9c15184e5130e))))))))) (q (q (q (q (q (q (q (q (w 0x233e35c87ca8c13 0x235e3eb85790c12 0x20da46cc08f0fb5 0x36c1e684e50a1e) (w 0x22a42b087c30f96 0x155c15382a30ae2 0x23a614187a2906f 0x1f2a481c5c90ae9)) (q (w 0x157c2b74907893a 0x22a43e149278b86 0xee402383bc9277 0x12c436887709297) (w 0x158c1c1894a8da3 0x25a624b86089297 0x139414185ad0901 0x16fc3e987a30fb6))) (q (q (w 0xa0c304496f8b8a 0xa9c151896e92eb 0x2626368825892df 0x11c24c5c4d708dd) (w 0x195a26ec4dd058e 0x12943dd83c90d5e 0x195e2ae82a50546 0x1e8c2bc849512e9)) (q (w 0x17243ed87d70fa6 0x259a357c5c30b8e 0x259e2ba85710a6a 0x119629c84650ad9) (w 0xa6e353883d0536 0x13ee2db84fb0b75 0xf2c31845bb8abe 0x18c62ae82a50546)))) (q (q (q (w 0x22da353c4930add 0x1f6c3d189758846 0x1f5c47d88df0b82 0xa8c2e085c50fb6) (w 0x12c42b949a1854a 0x16aa4d5c55f134f 0x23a621184e511d2 0x12224d6c55f1105)) (q (w 0x237434183b5046a 0xa8c27288e90d7e 0x108c2ae82a7054a 0x122606088ae846b) (w 0x10ea457c3590605 0x83c33148e98a6e 0x26c61c3839e935f 0x1f3e3e780150fd9))) (q (q (w 0x22b23f6c1d9098d 0x118c23849b3870e 0x26de0398300936b 0xbe42b1805f05c1) (w 0x244c25785730606 0x158c3bc87c29373 0x11640b085730e4a 0x1e8c19187db0fae)) (q (w 0x218418185c30b8e 0xe403d84bb00e6 0x15cc24988d69377 0x155c3bc87c30ac6) (w 0x1f5c3e987250506 0x17240b087a30fb6 0x115c22c85c30b8e 0x155c35788ce88af))))) (q (q (q (q (w 0x1c9222cc08f0fb6 0x5843e187a30082 0x1f6c22c845d1152 0x1c3c3eb854b011e) (w 0x100420384090f7e 0x1064dd87bb08ae 0x113401c85fb00f5 0x58421f407b8082)) (q (w 0xc2c183845f1152 0xaec4dc430b811e 0x1ae43e586af0f76 0x1ec1858557060e) (w 0x1c2404787db0082 0x1ee13389188083 0x230c483855b0eb9 0xc2e2ba88670926))) (q (q (w 0xd4e0ff83530a11 0x101e0b386d70f46 0x1f3c06f84330e49 0x117c20c83d9076a) (w 0x20dc376840708ba 0xe43b888610f76 0x1a1c48788a90f86 0x156c46c84e50902)) (q (w 0x10415382a50546 0x15d4249830b0d26 0x1f4a185c575120e 0x131a185c30b1336) (w 0x11bc112840783ae 0x61c2b985370a76 0x18244b484930ee2 0x10263eb85790fa6)))) (q (q (q (w 0x1e2c2ab8283119e 0x172439987db0f46 0x10418585c30b8e 0xc2e2b086aa8083) (w 0x15d2219c44f0ae1 0x1dc221fc5c9096e 0x15ca226c0390bf6 0x10243e58457894e)) (q (w 0x1f6c22d878b0aae 0x171c22884550e66 0x10cc21f844d0b86 0x10ce01c87710082) (w 0x1ccc22d84090f15 0x171c2e4845108aa 0x1f6c2a88041089a 0x10cc2b087cb0abe))) (q (q (w 0x102422785fa8813 0x102602080390ee2 0x155c357840b0f95 0x1eec22685c30fb6) (w 0x10241b0831b063e 0x224448340418082 0xf2449d431b8ee2 0x2244343863f133e)) (q (w 0xd3c249849d0f96 0x1043e384af0f76 0x1f2a204c57510ce 0x1043e38561046a) (w 0x25bc3e542358ae6 0x172c11a84930cae 0x1043e385a30846 0x8d62ae840909fe)))))) (q (q (q (q (q (w 0x2592204c55f0ae5 0x8d43ed84338abe 0x230c258831a889b 0x1eec249899f0c6e) (w 0x1eec1a783c90812 0x1f6c22680410f8e 0x21bc2d54235846a 0x8d44c487c28637)) (q (w 0x113625d8258846b 0x1f4c22cc4b50ae5 0x15ca22dc563046a 0x237431886ed1352) (w 0xa5c45b87bf0d7e 0x1e2c42887db0846 0x1043e382a30476 0x1f0c11a87d3096a))) (q (q (w 0x171444a445b88b6 0x1f5c11a87d308bb 0x268222dc7a308b6 0x1f1c4c487c30792) (w 0x1eec11a87d30082 0x106368857508b6 0x185a11ac3831159 0xe241de445b818e)) (q (w 0x117e2a1846c8713 0x11b2304c0b30b09 0x150c30bc4711046 0x195e05a89b28c63) (w 0x15c2355c05f0205 0x31c11446af8b7e 0x1b5e03981028da3 0x1fac40383c50ff1)))) (q (q (q (w 0x3c00c86668ddb 0x44a384c7f5002a 0x30c33341138522 0xb743ee470f8166) (w 0xb762b483bb077a 0x15a60c382150449 0x23aa392c27b0e19 0xe2a399c3ef0af2)) (q (w 0x2b42eb438b892a 0x64350475d8146 0x1bf637e800f002a 0x197a08dc2570235) (w 0x4e212bc5430a7e 0x9b4395411b8236 0x1004443453f8af2 0x197e25887308803))) (q (q (w 0x23da279c68f09e5 0x1212347c3f304d2 0xd3c3e8472b9306 0x156416784848ee3) (w 0x5aa242c17302de 0x1cc20b5c0b30186 0x12d43b047798482 0x120c24284e50e8a)) (q (w 0x1eee249817302de 0x197e39c82410cbd 0x1f1e2e387bf8aea 0x1c6a3e5c5470451) (w 0x1f3e06a80df10ba 0x1740b0816b01fd 0x35406f87cf0e36 0x1c6e0c3843a82d7))))) (q (q (q (q (w 0x1efa3e7c4b10add 0xc6417347d38b7e 0x1d2c3a282c90a06 0x17c444183bb0c1e) (w 0x1d3407185630bde 0x35420c8423084e 0x8e42d587430a46 0x177c31f86930d82)) (q (w 0x1a2434388c30cfe 0x17143b084e50906 0xa0c12082430e62 0xc0b8816f0e72) (w 0x1d6439e8173000a 0x90422b87308007 0xc3aa87390ac2 0x1f1c3a887d30ed2))) (q (q (w 0x158422b40038f7e 0x38e24988c8800b 0x14ec23785950449 0x1d1444181870a6e) (w 0x1d840718755092a 0x1efc12087310b8a 0xe39c80030926 0x38e3a4871b0e89)) (q (w 0x158c3a683c30792 0x1f1c3a885730a6e 0xc39c87790926 0x148e12087388633) (w 0x139421185ad0905 0x23242b187550e9a 0x5cc0b784bb1106 0x17be25882588b5b)))) (q (q (q (w 0x16b43a283c90e9a 0xc29187310632 0x17143b087c70ea2 0x16fc3b487390506) (w 0x16fc3b440038f7e 0xe3df80030aae 0x156c3aa855108ad 0x24da18cc7390ef2)) (q (w 0xc941634457896e 0x9044d387308b5b 0x27c48f45f18ac6 0x17c62f887388c1f) (w 0x8e4120816b0e61 0x5bc04787690506 0x17c43a6831902e2 0x90c371416b8e72))) (q (q (w 0x5ae39c816b0d13 0x1d543dd808f0ed1 0x23243aa471b893a 0x15d42e4876109ca) (w 0x1da42bc82830b4e 0x19fc362871b124e 0x1ce40b586210bbe 0x1d3418c80030eca)) (q (w 0xdec331416b8be2 0x5ce0b981710a96 0x1d542bc84230a89 0x169e2af85610ed2) (w 0xe4c04f82b100ed 0x1b42ec4077872e 0x1d540ab84630d9a 0x1d141a784850896))))))) (q (q (q (q (q (q (w 0x1ce412186e31106 0x211433685a70ade 0x1dc32588771186 0x152c1e183ef06f6) (w 0x197c2f8874d0eb6 0x5ac3a880030eca 0x14ec3684077830e 0x197c2b946218ae6)) (q (w 0x1d1434184848d9b 0x169c21d87550d7e 0x1d2436685370ac2 0xc3b2818700ee) (w 0x5ac3a885f10e9a 0x148c39840778cbe 0x108c2d2407780ee 0x38c39844858af2))) (q (q (w 0x1af424b849502e6 0x14dc2b085a70eaa 0xc3b285790d9a 0x1d442f8874d0632) (w 0x1de03b865f02d6 0x197c03b84090ed1 0x1cc06a88a280ef 0x5cc39882390e92)) (q (w 0x1b1435e82410bbe 0x15e42118283111e 0x5c40b789970ed2 0x197c2f8874d0632) (w 0x5ac3a880770ec2 0x1ce434480030eca 0x1da4174875481c7 0x223a0b7c55f0ac2)))) (q (q (q (w 0x15e421181730d7a 0x5bc2b785c10ed2 0x197c2f8874d0632 0x38c3a280770ec2) (w 0x1d940b587510e72 0x61c39840038006 0xc3a486210482 0x1ce434487390cbe)) (q (w 0x1de1a8844a8007 0x23c2071c0c71299 0x5ae2378471064a 0xc39a823b0e71) (w 0x5be25889268007 0x18ca0b8c02d058d 0xa9c3234173854e 0xa9e153846085d3))) (q (q (w 0x213218cc3290fd9 0x31c38743298706 0x148e2af86ae88c3 0x122a29ec5650a79) (w 0x17142ce448b8ac2 0x16762ab875e8acb 0x4220e9c58303a5 0x160c3b941098022)) (q (w 0x14fe2a6853e8b4f 0x3ba2f8c0c70e0d 0x108c42440ef897a 0x18be1e2862e8c67) (w 0xdd2197c42f065d 0xe8a1bac377060e 0x16fc2d343778abe 0x12162aa84848747))))) (q (q (q (q (w 0xc12197c347065d 0x5ca1a3c3e707da 0x77c127861109de 0x162423385a5039a) (w 0x198c32086c3051e 0x20ac32c890f106a 0x10410980dd0126 0xc1bd854b0aae)) (q (w 0x77c12786108127 0x162423385a5039a 0x243c41a86c3051e 0xb4407083b10cb2) (w 0x1042f485eb0b9e 0x1f52109c0030aae 0x162423381cd049e 0x243c41a86c3051e))) (q (q (w 0x1842277c0030cb2 0x1ab416d8589039a 0xa2c331869f0d7a 0xc2ab8237049e) (w 0x2bc08f86448b4f 0x198c147821d060a 0x16a435e86c3106a 0xb2c16782e90b4e)) (q (w 0x1c2eb84ef0756 0x10407080db0ba2 0x84e00182130aae 0x184c1eb811f0219) (w 0x175434584d309d6 0x16940e6824f0516 0x17d4147858908ce 0x237427788350d86)))) (q (q (q (w 0x84c4158659121e 0x152c2ab80410126 0xad41e2825b06f6 0x1a7a049c0030566) (w 0x37411b85d705d2 0xebc23382d1059e 0x1041d988450756 0xe5a086c0030aae)) (q (w 0x1ab4325858d0126 0xf142a582b5021a 0xe6c174409386f6 0x93c14581cd0a66) (w 0x16242c682cf046e 0xeac1d7846705b6 0x22e41d988450d6a 0x155c04983930c96))) (q (q (w 0xc1bd83c50a96 0x4364bd83928127 0x16ba08fc003056d 0x84e2b885390a76) (w 0x5c205dc0bb0b09 0x1594236846f0646 0x17144cd417189ae 0x8de1678480843b)) (q (w 0xa2e2ac82cf0761 0xe4a147c0cf11cd 0x175c08f830507d6 0x17a4057411f8006) (w 0x1a5a15bc0030b9e 0xd443f4439b8186 0x21ac415435186aa 0xf5e1f783c30886)))))) (q (q (q (q (q (w 0x36c06e80e1056d 0x14240e380ee8903 0x99c2c640ef8a06 0x99e44f85aa838f) (w 0xc216842f114d 0x112418a844489a7 0x42e001810a862b 0x175a277c0030e21)) (q (w 0xc2e845338006 0x1e00180068aaf 0x18422d3c0030c29 0xc2ea45a98006) (w 0x173e001860c8b5f 0x229a128c00304a1 0xc0dc45d18006 0xe001875c8373))) (q (q (w 0x1a6a292c5251259 0x17143fb45d58ac6 0x12c401d45d78ff2 0x1e00385a68bd3) (w 0x99a2d3c5391271 0xd3c28445f5869e 0x106c1f388788c1b 0x3c00a86a28c23)) (q (w 0xc12309c80d0032 0xb2c17346158a66 0x53c4454345868a 0x191e0c584748c8b) (w 0xb3c168800305d1 0xade04882b685d3 0x197e210841b0c85 0x190a344c2b30c29)))) (q (q (q (w 0x108c049468b82e6 0x25408240938af2 0x15e441c46978206 0x1b3626885d08d5f) (w 0xb9a368c875103d 0xe401d46e3859e 0x132426289048e0f 0x131411d879a898b)) (q (w 0x2fc13e44c58f66 0x1eca264c2250452 0x131626287810482 0x1e0207dc2cf01f5) (w 0x18042d4470f8962 0x180607583ba8b53 0x3ea388c53b0449 0x174207dc3b31186))) (q (q (w 0xf0c222471b89d2 0x2524488473187de 0x1ce621184428e6b 0x105a39ec34f0792) (w 0x1d0e1ce83a10182 0x1ecc120870f0989 0x154c4708544898b 0x14b434182368e1f)) (q (w 0x154c2a2870f0d7e 0x14ca3a2c2cf09ca 0x151206bc0d701b2 0x180c0cd40d98af2) (w 0x32e06589348c07 0x13942a285270905 0x1d3607085568e93 0x155a3a8c1cd0a15))))) (q (q (q (q (w 0xb2c30a4755815a 0x16041444759856a 0xba42bf869e8513 0x28c1bd82b30eb2) (w 0xb2c167868a85d3 0xfd41f586428aff 0x190e0ca84868b03 0x70a26fc4df031d)) (q (w 0x13142ec41c3898a 0x194e26286528bb3 0x9d2345c4c511dd 0x13140074275898a) (w 0x562628014801f 0x1a7a00cc4c50031 0x72c0b644c58422 0x72e2be84c482db))) (q (q (w 0x2461458091015d 0x9c2262c00f0d49 0x2cc33442718b5e 0x6400a84c48b5f) (w 0x5e40ba8228898b 0x1d7614981c28eb7 0x3a4041811b0279 0x46e25089b48107)) (q (w 0xec2250c1651299 0x2ac37442d185a2 0xb42052c0a50dbe 0x57c36442d181c2) (w 0x58c365475f82b6 0x46a365c75f0e0a 0x81c0e1475f830e 0x138c07742078406)))) (q (q (q (w 0x1d860ad872281df 0x1c320aec15d0e45 0x1b5c3d3476582ca 0x1dce25982fe8ed3) (w 0x11243bcc3550da9 0x6a3c0c13f02c6 0x1e6e0078019002a 0x1b7c05b80c90d41)) (q (w 0x3262bd8640816f 0x19e2320c0730ee5 0x13a428446df8c12 0x35c19583048ee7) (w 0x29c224841d062a 0x29e151842301ee 0x35e237825d11e5 0xa8e02e80e901f9))) (q (q (w 0x19d218ac0dd0515 0xcae02e80670c12 0x6b60ce805d0359 0x1a2220ec4ad0369) (w 0x181c0cd4689856a 0x8b44ca80d68c0f 0x1ece033866481af 0x16023ddc07310b9)) (q (w 0xe4c05180ad0aae 0x17433247bf8732 0x128605f84a08f8f 0x14223e9c16501fd) (w 0x29c1d547d59246 0xdec48786731056 0x73413840a78aaa 0x16342c4824f03be)))))))) (q (q (q (q (q (q (q (w 0x15e41f788271212 0x1dfc1f88490839b 0x9a44b5424f86f6 0x170c43042718af2) (w 0x16943bb87968923 0x48c0e645a58a8a 0x20d4361858d116e 0x20ac2cd8659121e)) (q (w 0xdec21183ef116a 0x132c08941238af2 0x55c03b41138386 0x73610181b680ef) (w 0x37c21281490b35 0x8e430383468997 0x149414e84eb09da 0x187c11c44ed8b56))) (q (q (w 0xa2c2bf819b0cc6 0x5ca0cdc2d10762 0x243c33186c30d5e 0x15e4302819b0cb2) (w 0x20ac46f88b682e7 0xa0c0b98581085e 0x5ce1f583f506f6 0xb4414582a70c05)) (q (w 0x177c1d9869f0472 0xa0c45586b70d5a 0xb2c03e419b8af2 0x1394143407d865e) (w 0x135c256846e850f 0x12b613d8830854f 0xb1a292c64d0385 0x264429243238646)))) (q (q (q (w 0x6dc0f182750ad2 0x1cc25985258366 0x3743444569830e 0x174074885c8aff) (w 0x180e10b87b28b03 0x24a0e6c4b70399 0x180c07e409387de 0x19e2301c2290546)) (q (w 0x115c10381b700ba 0x17433a4207896e 0x5cc0cd460580ce 0x85c33481db0cf6) (w 0x8a412e8653041a 0x15743ad837b045a 0x6940c386090cca 0x1b9c36f80d5017e))) (q (q (w 0x5943e9843f0282 0x15ba0b9c0bf011e 0x1a8c29d80670bb2 0x182415189950452) (w 0x22fc39684b1030e 0x56c301419b817e 0x48c39480d5030e 0x2fc12d819b0126)) (q (w 0xc94263419b8aba 0x732106c47108de 0x832103c20700ce 0x14ec10b82070962) (w 0x8a4329827304ee 0x2fc3ad822d132a 0x1040b9819b030e 0x8540eb827c82e7))))) (q (q (q (q (w 0x1f144ca822908de 0x11ba0cdc1870962 0x14dc23882078b5a 0x30c1c784b10ae6) (w 0x5ce0c381730336 0x66e05f86530459 0x8362ba85370bb1 0x181413bc4b10ae6)) (q (w 0x5ce0b982a38c12 0x5ce0b9854b0545 0x12ec44180730419 0x15fa0b9c173041b) (w 0x208414582e70836 0x157416882cf103e 0x21ac47d42d186f6 0x1654237457f8e7a))) (q (q (w 0x61c46085248c07 0x17415784dc8a4b 0x61c304852500ce 0x13760b9838f0962) (w 0x181625d80730a49 0x1f1a0b9c17309ba 0x182413b84dd80ce 0x17ea106c20d078a)) (q (w 0x18143f182778b8e 0xf0c1e2820d0c0f 0x12dc4bb417382e6 0xa2c46f8986841b) (w 0x12dc2e285748c3f 0xc9410684c68c9b 0x11c4237853b03ae 0x12c44ca8229045a)))) (q (q (q (w 0xac2d641d7830e 0x8a4015c47108de 0x15cc106c5370a76 0xe3c25885ad830e) (w 0x8540c081c28d3f 0x194c36fc227045a 0x15542a581228e53 0x11bc15d84068247)) (q (w 0x14dc38884710e5b 0x61c25d888309fa 0xe5c04f80d68eef 0x119c35e8877106a) (w 0xdec14185790846 0x1b3206bc3ef0a96 0x10243814467899e 0x12ec38086f701ae))) (q (q (w 0x35e1218777030e 0x1eda366c3ef0f6d 0x1ee23d9c0db0246 0x1bac3d687b30812) (w 0x12ec0b9877701ae 0x9e412740d78d3e 0x1bac37b84230efe 0x1a842c2809f016e)) (q (w 0x1eb205bc37b0e06 0x18d433442798486 0x16161f887250e1a 0x1c9436486350d51) (w 0x1ee20a9c14b02a6 0x36c0a9859b0846 0x9e412185850aba 0x1ac0388863016e)))))) (q (q (q (q (q (w 0x35c292887100c2 0x5cc1bd869f0976 0x1616431877681af 0xf0c1e286f70de2) (w 0x35e0b980d7078e 0x3fa0b9c0e50d49 0x38434488770eae 0x1af40b080d501ba)) (q (w 0x1c8430f842f085a 0x96c141870f0d5e 0x1e5c35d879d0af2 0x1ae421f87a10f12) (w 0x152c2ae837b011e 0x7c4233461f8f1e 0x13c4271860d0a06 0x110c12f87970836))) (q (q (w 0x19b435a834505a2 0x22e41d9892b11da 0xe4c325865110ee 0xd3c1f7854b06f6) (w 0x2bc000805685a3 0xbb4225814f02ae 0x24ac33585e50bd6 0xcb432e83b30cbe)) (q (w 0x152c1bd828b07ae 0x197c39a405787de 0x15c06e80e10aae 0x1e3c2ae87970d76) (w 0x4ac36c405787de 0x1644225809f04ba 0x21dc41a8673107e 0xc9c28186950d3a)))) (q (q (q (w 0x138c34584cd0632 0x15c27884630816 0xb4415882b3056a 0xddc3ce834f0f12) (w 0x1e541f780930f42 0x1040d286e90c3e 0x12c43c7879f0a96 0x35c3c4824301ae)) (q (w 0x9c405e870a80af 0x1a5c074809f0d4a 0x1c840b087bb129a 0x12443d0878904b6) (w 0x2be039854b06f6 0x22643c486d911ed 0x3540818101027e 0x108c091857904b6))) (q (q (w 0x1e82091c3ef0a96 0x2bc3ca8123135a 0x15c06b879f00e6 0x2be49486e880af) (w 0x9dc02bc0d700ae 0xcbc31b83448247 0x11b40c483228257 0x15942358537054e)) (q (w 0x12c42c3879d10a6 0xf9c07784f084e3 0xb9c39e86bb07da 0xecc49588ed0cd6) (w 0x1e3c095834f0cba 0x57c0ff86d281df 0xd0414182950bea 0x138c0d18789067e))))) (q (q (q (q (w 0x25e42788721033e 0xb2435d80d501be 0x1e3c2ae888d1056 0x108c1c7827109fe) (w 0x1b3c11b412b8f42 0x138c3e0419f8f2e 0x67c153c4f10816 0x1b0c15885a50a4e)) (q (w 0x243c077867f11da 0x1e84211812b0cba 0x13fc2c3855d0082 0x1e3c1c78271069e) (w 0x40c0ad872081df 0x1dfc06a80df0e16 0x1b0c46e86731056 0x1e24141829d0d7e))) (q (q (w 0x244c32687970f3a 0x1e84077842300e6 0x157437484b110e2 0x35c091879500ae) (w 0x1a9202bc0d71252 0x3be0b286850d2e 0x7b4218834304cd 0x11c0da87210602)) (q (w 0x3bc36b83c101d2 0xf7a077c07302ca 0x20d4077870b0db2 0x1e5c36786af0d7a) (w 0x1e242bc82830d72 0x12442a5879d0f42 0x1e3c432843f0976 0xf0c1e289550f2a)))) (q (q (q (w 0xe3c06b855d00ae 0x15ba02bc1a5074e 0x35e2588187041a 0xb82077c55f08ad) (w 0x48e17f8303066a 0x12cc0c482c108e9 0x67e11d80568257 0x99e0c482c101e1)) (q (w 0x20aa138c4251139 0xd1c32f83451066 0x28c05680030aae 0x78c0bb429d87da) (w 0xc660db81b305a3 0x27c495894701f9 0xdec145832d0cba 0xe341854323859e))) (q (q (w 0x4ec04d81150222 0x16cc2d885b502b6 0x19a4058870c8137 0x9b44b6411592c2) (w 0x1b9c082870d013e 0x3a4072866900ce 0x1ee412d872302c2 0x5aa09dc37b0b86)) (q (w 0x4ec3d6416b88c6 0x3fa09dc19f00ae 0x19c02e8769022a 0x96c391887302c2) (w 0x1eb42e187b90af2 0x4560cf80570276 0x1baa09dc21b1251 0x15c185c21b1252))))))) (q (q (q (q (q (w 0x67c42b8115033e 0x12c34482ea822b 0x1ee43198056864f 0xd1608a819f0f6e) (w 0x4fc1a7894d0f4d 0x22d42cd83d7013e 0xc621c6c3ef06f6 0x1b9a0b5c18902d6)) (q (w 0xf5e055870d0ec2 0xcb43d784a702d5 0x1e9c25d816a87bf 0x19a403383d707be) (w 0x109439180e901ca 0xfbc2a780d5071a 0xf5e37587b50f6e 0xc8c3d7809b09e1))) (q (q (w 0x1b544ae83510f4e 0x2ac42d870d0ec2 0x86c1d3838f013e 0x17041f780570a9e) (w 0x98c2e843238e46 0x8e426784d103ba 0x64428185090e1a 0x13c44bc84e30136)) (q (w 0xe3c1a7832d0f5e 0x1ed43d1821b074e 0x19542ef820f0b82 0x22e435a865111da) (w 0x192c1d983b10592 0xdec2a783ef072e 0xd4644187a683bb 0x106c391832303ba)))) (q (q (q (w 0x153c1c684250842 0x17043da855f00ae 0xd3c4a4881e83bb 0x1a2447f87be8647) (w 0xdec210841b0752 0x212c386438d8a9e 0x19b427888770136 0xe3419184430f5e)) (q (w 0xdec1d3838f069e 0x1ed41f787a30436 0x1c8c07080dd0b82 0x1de44a2409b81be) (w 0x40c449813f02be 0xea63d3838d80e6 0x77406f87230136 0x45402b86eb07ae))) (q (q (w 0xd142e087b50f6e 0x26e02b813b033e 0x15e424285010c9d 0x5aa08ac3ef06f6) (w 0x454221416b8962 0x192c43b88450cda 0x4561f7837b072e 0x207c0eec5270a1d)) (q (w 0x13942118745059e 0x11240278158868b 0x21dc495866d0e7e 0xc29983990ca2) (w 0xf9c1a387590bfe 0x153c1bd83f107da 0x13e165834f0082 0x26a08ac4230229))))) (q (q (q (q (w 0x5ac334409b8aba 0x10fc03980e901ca 0x11fc4bc87ae82d7 0x8e41da81910592) (w 0x1afc2ef866311ba 0x10c414686c50d7a 0x3540b587231052 0x15e42aa854f06f6)) (q (w 0xa3434c416b841e 0x5ac08188730eca 0x1e9c2e180730f72 0xf1442b87ad0dd6) (w 0x67c04d83c70786 0x211c4ba409b80ae 0x26c2fd416b9156 0xb2e2af87ce8137))) (q (q (w 0x70a1ebc3550a11 0xb9a1efc2050402 0xce14e82ef0066 0x215a14ec4b304cd) (w 0x26c2c380570476 0x15c211894085df 0xfb6177809b0b0e 0xca224c1571235)) (q (w 0x1e9c1a7873d0722 0x24ac020809f129a 0x17143da87810cba 0x196443b85e30e1a) (w 0xbbc1d9866b06f6 0xfb4415823b0dd6 0xce04d80570aba 0xd140c4811b0f5d)))) (q (q (q (w 0xdec05e894d0f4e 0x39407486688237 0x17dc08781348723 0x13b41a38001006a) (w 0xa3414484eb0472 0x1eba000c3e70b3a 0x1e9c1a78345054e 0x439183910dae)) (q (w 0x18b41cc82b10236 0x1ed438687810066 0x1b0c11d85e30dd6 0x17f443b88ed0cd6) (w 0x19741d9890f0bbe 0xdec41586610cb2 0x26c2e2854f034a 0x157402083ed05de))) (w 0xc057041e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,42704877406282249899361958327736270870),(1,15089819494550180372486),(2,1892521),(3,262463237744553761983627837444),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,8560307180278673342613),(28,1843241),(29,1376296),(32,67),(39,46490827364186416201051002960914616197750704122752474783489867782),(41,2576145825245727513670405222244369),(43,6235476935654773530676),(55,968361891486441620),(59,106389051208817216156344337),(60,15089778950056423038980),(61,114852565098911132782436397),(62,2576145825547958968577912887386120),(65,4503234736435614099234905578946695),(66,2535588435190149223542019976560672),(71,2089185),(72,3813803117797412786468537109240402816371171332),(73,4686035998007800537161),(75,2109625641027444646751467171266582),(76,1035941177416278153),(77,9297920179767735935061),(78,968373436358566035),(82,810733705034899477),(83,71282427402458385694621018403612336149),(87,12080840756),(91,345764106847090064461586180306930701606936),(93,117110136447123),(100,126035128804232467466305562),(101,120960574529669),(107,1153038066262646953),(108,14093884498193834369118),(113,7859218298442515480729),(119,17114734761),(120,135805256892580),(125,8376927351593283010995480424947750),(131,720663361822457991),(132,1035946125218201747),(133,2150128559605231334346751075393563),(134,19275915537287626663686616996913905672),(137,631406246227570903356657623197),(138,2576175539736601658792478325252116),(143,254429624301692743541528703580714569112110030043267076),(145,70126184003803232857030790),(149,129755862343813),(152,129660762420795607546544150),(157,434201),(160,87971199090823),(162,905323041642455173),(169,5131897807544367752985053929676825),(174,1013398437381013534),(181,314474553190431071833931915324),(182,1315111018065862660),(183,17114603689),(184,9335137996365746569416),(185,54407528636407517608443956),(187,126455515504774),(191,76472675617387814373859476),(199,810742502202318980),(205,6678505071188846551193),(207,6235476935654773530689),(208,74357498236005667501834374),(209,1144046262788145326),(211,87421443252359),(212,886400735277397600362400391177),(214,6494042136800291659911),(220,311992928795602618697247981598),(223,1135011021691650204),(225,102266259734690),(227,114852565098911131373150253),(229,124826203092717423957786683),(230,1085463728806461576),(233,1148555905836744852),(235,1135030813303578772),(238,103669927462481820430164038),(252,131944684003345),(254,959382182505652371),(259,70126036420842894237401220),(262,9113736524087724253348),(265,1153049612007153817),(268,373892954513397325449948373012),(270,2072817),(273,108203214755541699262988311),(281,9445872513899606540453),(282,118211795820692),(283,886400735498763035597200875593),(295,2576153251072574496536709065580564),(296,63140865388218693927560816063139905564),(299,76473265944736015861588117),(300,1900759),(301,4686035993059998212127),(303,14020088509750529499195),(305,14020088509750529450013),(307,1112516664799600773),(312,106389051208817217095868447),(314,1139514621721690274),(315,16980385961),(316,15033171993),(320,106389051190802268360810527),(323,886403456061535570322036416582),(325,103366958002694580072947734),(327,7859209291242790887558),(330,76774980683611986398986382),(331,38388006895679902000398401),(333,9445872500154838982804),(334,135803176296581),(335,80273342496835),(337,1135006623242330236),(340,887298196832829572),(341,896305396087570564),(342,950348591616016516),(343,124804368744580),(347,163423802254450953630540414980),(348,959379434061930644),(355,954875284611965060),(357,17181958313),(360,126455716831366),(365,1720444884563615838),(366,8523395679379461947524),(367,1035941177416278150),(368,1035945575865442438),(372,2531777676972782361470447016266904513563188129192325849094),(375,77679719387175579852398677),(386,15053020595190753755202),(388,923326993851793540),(389,10201071669),(390,932334193106534532),(392,986377388634980484),(393,119860593524899),(394,103366958002694580072947731),(396,8560325171035266678918),(397,314470019017617729175188652064),(401,2292167330180651074162833566089289),(403,29962311310626614534918614150320314129826791440390),(404,122060220833942),(405,9297974257601169399932),(406,287233222348656069942127542292),(407,124826276857160326758129737),(409,124825649582289029129879566),(413,1108003719927685270),(418,21103888037224655129730062075719991369),(419,123314344747336099095494722),(424,135251272204352),(425,111225344864159680946511889),(442,1080987069898621072),(443,2089201),(452,1108007568822427798),(453,108203214796074095909396553),(454,273615106171127462943892837677272876449845),(456,716156463525953600),(458,12544200349672429617172),(461,815239503753126021),(465,140204712763580),(468,230057301548550712030439851059073063059509),(470,12617996333166656798742),(473,3383639),(477,122060220711062),(480,91819959591047),(491,111225344864159682556985361),(495,837766848812695697),(496,5152286701149998147341654684778638),(502,77679719387175579785289813),(512,1013427028241260745),(515,1135039063399170237),(516,2089192),(517,15839584452),(526,1085464278562291848),(537,2089161),(541,1044959372659728548),(543,16175079593),(548,106389641527148872540364817),(550,14430052521),(556,16510755017),(557,990910129817165977),(558,16980517065),(559,129757943062724),(560,815235655193903188),(562,140753394884805),(563,2535581007852476998544656895000622),(564,120960574890132),(565,16980558065),(576,26296571781038489540403204),(578,14093884498193632993367),(580,1139527817807241369),(581,130857454854370),(582,1148548762434330850),(583,2576168112700238546999185020272672),(592,8301940156211544694937),(598,1139510222534189209),(610,981897982156111924),(611,1135039063399170220),(612,76169189639766458592690329),(613,292183169117072673797705310239),(617,2576128491667288936085707345477676),(618,2576175540340474259280834415018016),(621,9298244480176955293844),(622,7379458821943284801608),(623,9335119953376042066052),(624,17181769943),(631,262468981064678267941168398340),(632,1949927),(633,14462751817976295047214),(637,633902378359595187678180262094),(638,16175079625),(657,2089213),(658,1139538261221646472),(670,140203907670238),(671,14020097521897922011165),(674,14093884496544566927454),(692,9334957824339279626393),(693,16980558049),(703,2576145823432486362712349627457606),(704,1013402835562471559),(706,123708548489385),(717,2393564522011669832017055712542742),(718,1720444884026662943),(720,2015337),(723,135804451725513),(724,1319612968828518444),(725,1720444884026638398),(726,1044951675205755049),(727,6678410487348455309376),(733,77380661420845722727334094),(742,314466089824209518745889587232),(743,1769972931565568044),(744,262470492037476332793191841836),(745,93394131665628081068408852),(746,1974487),(747,1157541660789178452),(748,9482761485249768923272),(749,15385471817183799189524),(750,3547433),(751,3547447),(752,812122821504678280811744927752),(755,63778253305456582278062212),(756,1908776),(758,3350805),(759,1761449),(760,66498779207020608142491780),(761,3547417),(764,3547421),(765,2097321),(766,3547423),(767,3350817),(768,999917328065093785),(769,9482765992150951239844),(770,1139521218791415961),(771,9334867745748588167240),(772,99517144965267),(773,2292184663456931934276724996833312),(775,4706078626516400827190808117182549),(776,2352999701897524548000900513529876),(777,1008926177124515936),(778,262470492037476332790507159556),(779,8560307171481238175876),(781,2109610786955935926285395390889992),(782,12080021529),(784,1044952223686361241),(785,2576175540341064627155384631164976),(786,115759001083088888255889430),(787,72846340826363998915141768),(788,108312969494662),(789,80273342496875),(791,314470925933311842184455307286),(792,8560239617486827618436),(793,4686035998007800537141),(797,14130777986341454708796),(798,99438428722307900170190916),(799,3514697),(800,905332389907341465),(801,108203214782563847118569513),(802,106390084249006641569603613),(803,1062977068563013765),(804,756685010740740136),(806,16980517033),(809,851279847053607069),(811,117111478493331),(813,1761481),(815,119687567288493311217205314),(817,126035018231867610875183154),(818,900800198816596040),(819,954843394345042004),(820,80273342496832),(825,3514721),(826,1134987379439861884),(828,1143994578694602878),(829,1080944183911415920),(830,963850593599782998),(833,3449191),(834,905311496569036933),(836,2150158272886700121074969509773318),(837,9298240004618700030148),(838,314472436869243447634991497248),(839,2535603292888472296341775363342365),(840,1035908187637710950),(843,87971199082632),(845,2015473),(848,684627416702812184),(849,1008886589873487968),(850,810728206269186100),(851,17181884521),(853,905311496300576903),(855,115457101809206640602046526),(856,1085491219550249096),(860,231),(861,8486403092793753395252),(869,725163654659670032),(870,1134960438653132864),(871,8855473082259450224692),(872,108504892776592999338098761),(875,905316444572688534),(876,810733703222796349),(878,1080943079768596521),(879,6936791018916199809172),(881,812120101642945084477869203524),(886,9298122900031526633561),(887,7859263343234412232836),(894,981897982155882520),(899,1843368),(900,981901280825409620),(903,2576168111189302633407583976308806),(904,135802303979684),(909,18777597050402363529304283675741339692),(910,711649014467035166),(911,887312492832915590),(915,689133764974657566),(916,6678505073937625620628),(917,19608222563471558921442954922405707798),(918,623994323909315710530799247524),(920,106390084249006641502658592),(921,2576175540340953888138649257287712),(924,106390158035981836896362576),(926,106390158108042179981795401),(928,9445881522749001416894),(929,623989487689469876103349305497),(930,2576168111189339567431426643779657),(932,7748766872050815147554488925798438),(933,123314603042287727034376258),(934,14647106643978392584196),(936,111225344837124888237309997),(938,119989023840511190087385094),(941,12148039828),(942,9408699767386824523935),(943,127006747828393),(944,725165861937610782),(946,1013398437112578076),(948,6235720156976914169920),(952,2292169806060655839924442538180616),(953,111225344837137533896097839),(959,106390158035979087915786269),(963,990909029500035205),(966,1139527817807634633),(973,981897982155915292),(978,990909030104211589),(990,119860593524800),(996,14093884494345342009403),(997,116010624778388),(998,981902380337037398),(999,17181884585),(1000,2109610786955935926285395525107720),(1001,1013396238090027156),(1002,13023910283276955811888),(1004,2576175539736011349473519827648544),(1025,8855446076609772716231),(1037,141304357945408),(1042,846776247090651269),(1043,14093884498194169839678),(1044,1720444885033213983),(1045,103367511432038939215175702),(1046,7708157486397560813708492415868996),(1047,124826276897696022006521938),(1050,3416445),(1053,1153061708313116883),(1054,9445872506202152935572),(1055,102762974726247580644745236),(1056,1148536116573626521),(1057,103367511432038389325045782),(1058,3383679),(1059,3137917),(1063,959382182841196677),(1064,17114734793),(1066,141304223498304),(1067,141295566454848),(1068,127551671107648),(1069,6235715653377287422097),(1070,1013397337601654920),(1071,990909030104211609),(1072,17181515945),(1073,139103322054825),(1074,6641386365670622920744),(1076,141295700901952),(1078,3137889),(1080,17114833128),(1081,5645379301272462032926),(1083,3416405),(1084,2352999702804366491168061698342932),(1085,15636889640),(1086,1062973770363863209),(1087,2393564522011669832017055712854048),(1088,3449173),(1089,16510427305),(1090,15790975944126792171580),(1092,117112082899092),(1098,17181843657),(1099,689132662241525788),(1101,16576921686),(1104,108207678930658481849253958),(1106,9297848145814540156980),(1108,2097367),(1109,14020097521899197399100),(1110,117112082866324),(1111,8892375592454497796232),(1112,1044947826982305928),(1113,108203546823956623799140390),(1114,2393611563733162676467502080507924),(1115,1720444885033271361),(1117,9297843613625530097688),(1118,725165861937872960),(1120,127554691555464),(1121,3383655),(1122,12617949347),(1123,2097407),(1125,87971199090697),(1126,84122571907081),(1128,117112082432133),(1129,1044959372391325892),(1130,7822320290747717984280),(1133,10200981528),(1134,3449175),(1137,3449161),(1138,14020088509750529646652),(1140,1112516665605169316),(1141,2576168112700718175857000131002400),(1142,3481969),(1144,76171182140357687318487176),(1146,15385147574505182036028),(1147,2535603292888472296343975930331168),(1148,2535603292888472287334577115463712),(1150,2793801),(1152,1139538264241840324),(1153,16175136993),(1157,10200883224),(1158,14130642861308592717904),(1159,3514711),(1160,12617996333166656921670),(1161,1892553),(1162,14227767349),(1163,14227767321),(1165,106389641527148872540094481),(1166,2535603292888287801877792377241620),(1167,4706078626515515369947978233716756),(1168,7708157486397560741648699153154068),(1170,2292179711696774792755625400336416),(1171,17114661089),(1172,1474585),(1173,3481929),(1175,1044959372659425413),(1176,38388006981251043833643039),(1177,240188780625143531241661005846),(1180,120960574963913),(1182,9297861642867715055701),(1183,86867257589783),(1184,141295700901941),(1185,16912449589),(1186,29319661241973535297241117),(1189,122060220833927),(1190,905316444572688532),(1191,98967321321524),(1192,99517748904069),(1193,117659019165761),(1194,7896161325634938413108),(1195,127558517104804),(1196,139650057355329),(1197,118211795779732),(1198,7416352313389977116820),(1199,14093884498192089227295),(1200,37783433260371048564957213),(1201,2097353),(1202,2015433),(1203,140754468741333),(1208,102763306749625409193877524),(1209,959382179284066437),(1210,14093884498192760496193),(1212,15503769766),(1214,1080943079701487657),(1215,2097383),(1216,12080021545),(1218,2231322579062941979623303044972566),(1219,14093884496544566927422),(1221,1139543212446990500),(1222,8855401035659521876039),(1223,959382182505652377),(1224,124807187701924),(1225,812122821762932697843544236040),(1227,17114734824),(1228,2109625641027444646753116438708246),(1230,886400735498763035596462563366),(1233,106389641527148872808988745),(1234,38388006850642804872568861),(1235,2015401),(1237,2089129),(1238,17114407081),(1239,126035018231867610875183157),(1240,120960574455955),(1241,117111478452371),(1243,8560226109437932544153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2595841,get4 s2595841 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2595841 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc08682e90cd5 0x12c03e83470e7a 0x25741aa80fd0f4e 0x216c38686d50ec2) (w 0xdec04f80ab0006 0x157402082ef0a9e 0x38406a8057041e 0x1c8c2e287b50dd6)) (q (w 0x26c00080df033e 0x2444027873c8007 0x192c43b83b30cda 0xcbc34985028067) (w 0x102c34484e3099a 0xe5c15883e709e2 0xd143d780330732 0x1042a7837b069e))) (q (q (w 0x1c8c00183a90aba 0x3740cf86eb0f6a 0x406a80df01c2 0xbbc04d85c500ae) (w 0x161c02b894107da 0x602b823f0136 0xb3c38781dd0755 0x21c2001c55509ca)) (q (w 0x18942ce40338962 0xd6211855d01be 0xea000c0010bf5 0x1f6000804f847a) (w 0x13e419f83410529 0x7ac1f089788137 0x43e0d181e703d2 0x1eba08dc0551325)))) (q (q (q (w 0x1542f04135893a 0x89c2a082328347 0xd1409a41dd845a 0x8743da837b0aaa) (w 0x15ac3d6856f0f4e 0xc3c1ec85ba826b 0x167c0ee80bf082a 0x77624e85830746)) (q (w 0x138c20c86d10c85 0x15642c185b90e82 0x24fc04b41e7859e 0x6540f3827f0526) (w 0x1ebc16781dd04ea 0x1eb409a87b9093a 0xdec1c7856f0ad6 0x1e9c10e873b0ede))) (q (q (w 0x10bc2168326812f 0x243c39183ab10ba 0x37c07080dd0c7e 0x190c4c2868701aa) (w 0xd1427281950f5a 0x15843dc87af059e 0x1e9c04b85510abe 0x1e2410e87b512c6)) (q (w 0xdec03e86eb0ede 0x43a03ec0410002 0x25943d340978136 0xdec35c87af068a) (w 0x155442a85c50f6a 0x26e2c3807d10d2 0x40c07f805f0b5d 0x246a087c1450722))))) (q (q (q (q (w 0x1b540fc83550faa 0x1e24087813f02be 0xd43d38723047a 0x15843d7834509ca) (w 0x1dbc21185550136 0x215443487b50dd6 0x161c1bd807d0b8a 0xa84344407d8002)) (q (w 0xec122807c8137 0x156411b407d8002 0x5162a789ae826b 0x1a9c03ec7b100f9) (w 0x126c48987a683bb 0x17143da807d0ede 0xd443b741e7800a 0x79c3d78497092a))) (q (q (w 0x1f40ee85c50f6a 0x1ed422e87a683bb 0x1ed20f3c4970932 0x124c3d38171092a) (w 0x1c8c1c8838c83d3 0x1e243da84e5006a 0x15a4133864d10aa 0x79c3b781e912c6)) (q (w 0x124c1bd838f0dd6 0x1ee439d853700fa 0x7742b087af0abe 0x3e20f5c24503cf) (w 0x1c4030809f02a6 0x61c29282290096 0x19842f9823f0f12 0x99c3d684231056)))) (q (q (q (w 0x7ac3b781e910c6 0x1ee43d781e701b6 0x14ec2a8855f0ac2 0x124c1c781dd0a6e) (w 0x137c238407d80fa 0x63423840f988da 0x1cc46041538582 0x1d220eec6e50e8e)) (q (w 0x19920f3c8c3108a 0x7a600c800f002a 0x1d720f5c2bb1201 0x25c27841f98522) (w 0x8ce11d807c812f 0x178211bc24100f9 0x139c38d4267809a 0xa462b1856a8513))) (q (q (w 0x1aba149c2a509dd 0x10415b42958aa6 0xa962ad86428543 0x1ca2089c6530225) (w 0x126c08d42a78eb6 0xade46286de8237 0x93a07dc55901f5 0x44041424f8786)) (q (w 0xba625e84668107 0x79a0b8c4a902e1 0x12fc14441e78aa6 0xbbe1c086108513) (w 0x14a193c4950e89 0x15641a24053879a 0xc8e1e48322865f 0x132a001c4950005)))))) (q (q (q (q (q (w 0xa4c08f433f8aba 0x8b4208817e823f 0x259a0bfc27b019a 0xc3c04143418b8e) (w 0xbbe1e182ee8107 0x47a197c3c9065d 0x8dc01d411f8a96 0x11ac29b8170846f)) (q (w 0xd161bd887882e3 0x5c21a3c1630209 0x14430a4351871e 0x126440940518696) (w 0x1f9c0cf434b8936 0x25621c6c4930976 0x8dc1c6839990e2 0x90c03e43a380fa))) (q (q (w 0x35436586d68753 0x19cc1d7877f0892 0xd435f86c311ba 0x108c3ce86cf0b56) (w 0x1e3c43289130c9a 0xa0c1d482330dd2 0xdec2c383a30aaa 0x8ce11b81a500fa)) (q (w 0x1cc030806b016d 0x11041c688710a4a 0x182426e40b780fa 0xe3405b86f10a4a) (w 0x15a437b40b780fa 0x15d42e387e30ea6 0xe3411983a9016e 0x1f205bc23700fa)))) (q (q (q (w 0x8ce11b84b10732 0x193437c84950dfd 0x8ec3ce438d800a 0xd4603e82e306a2) (w 0x1dfc06a86cb012d 0x237433988430892 0x16ac39086bf0d86 0x1e5c27884e3006a)) (q (w 0xdec1d384230476 0x13fc14185550b46 0xd411d8794806b 0xea41c68351092a) (w 0x8dc05b823300fa 0x108c35e82da806b 0x13043cc880b028a 0xdec01a819f0986))) (q (q (w 0x8dc119855500fa 0xd42e38574806b 0x12c42d682370962 0xe3c11b80b705c6) (w 0x9042578858806b 0xf142c3877b0fc6 0x1f601a87070786 0x25e37888630ded)) (q (w 0x1f8c430823b10a9 0xf1403e81a510ca 0x9dc2c380350786 0x181c04b40b780fa) (w 0xf1c1e1807d016e 0xbaa01ac035078a 0x14624d82e700a2 0x118c24e84f70919))))) (q (q (q (q (w 0x65424c899880fb 0x2de13a82b6812f 0x5400c800f055d 0x5ce0748172828b) (w 0x8ec01d824b0dd1 0x8ce01483a4833f 0x70a11bc2c5125e 0xd8418141e583ca)) (q (w 0x24a446d86e88497 0x5400c82a884eb 0x9de16282c30626 0x1eb20f5c54303d5) (w 0x117c45642b78476 0xb6e26b82bd0956 0xe72109c2130ae9 0x3ea173c3fd070a))) (q (q (w 0x12d42b640fb832a 0xa6e201829a86a3 0x1f92189c3130559 0xd2e1a587e9092e) (w 0x1e0c3ba84950ef9 0x12543d7438d8696 0x4da1ccc7b50f4e 0x14a4001413784aa)) (q (w 0x6540f34003864e 0x956462873683cf 0xaf403984b30605 0xe8e06e874c864f) (w 0xbf625982bd05f9 0xb8400a81eb0f19 0xc9c17382ff066a 0x18c20f5c2bd00e6)))) (q (q (q (w 0xfc17c42e7818a 0xd8c00743a98606 0xb1423943c786b2 0x225c08243e1831a) (w 0xfb61c183b887cf 0xe72205c26d11ed 0x1a2a173c3a505ce 0x90c3d544158a6e)) (q (w 0x5e40bd85488893 0x1e4401a879288af 0x1f3401a870888bb 0x163c28d859088bf) (w 0x11ae24a86e288cf 0x11fe15582ad0771 0x1c1a246c4230005 0x15ec1744491887e))) (q (q (w 0xfcc131858d094f 0x129e2be84a6896b 0x23c225fc3c90919 0x12a430b44c1804e) (w 0x5e40de84c88987 0x1a92264c1c102ea 0x132439b44cb8476 0x5c33485870476)) (q (w 0x95a26ec013001a 0xd3c225866d0bb6 0x115c1e783f1029e 0x118400d87530ec6) (w 0x164c2ca8597013e 0x8a425682910d36 0x5e400b88a9044a 0x158c0ba8013001a))))))) (q (q (q (q (q (q (w 0x12c411e8648844b 0x15cc009800d002e 0x199411286a50ac6 0x1d9c00b800d0026) (w 0x5c334865b09ba 0x1182112c013001a 0x5e411484c9006a 0x8943a781750026)) (q (w 0x5c33486e50996 0x24ca006c013001a 0x4e167834f0792 0xb7a00bc0a30ea9) (w 0x5d44ab4225866a 0x90c006417b82f6 0x133c41642578e76 0x10141d242df8566))) (q (q (w 0x11862fd870688af 0x95411480cd04f9 0x7040ba8179037a 0x269c32441758e6e) (w 0xb7a0dec5670482 0x269c38341c187ea 0xaac1df80eb087a 0x90c37e81bd055a)) (q (w 0x95c188830d0612 0x158c1dc41bd8ac6 0x6f412b82ad0556 0x95612286a0837b) (w 0x1ef20f3c49703cd 0xc24188830d037a 0x13fc34541bd84ae 0x95c18482a9055e)))) (q (q (q (w 0xb7e3af864884fb 0x1a2a0d0c49d0341 0x13fc2c383b9895e 0x95c1548309055e) (w 0x19d425780f887eb 0x86c15482af07ea 0xc440f48257034a 0x3e612b8309061a)) (q (w 0x95c15682a90739 0xbfc038837287eb 0x13fc259837385f2 0xc440f482ab0552) (w 0x192412b8309061a 0x1904068443d81f2 0xaa41d0843d080a 0x86c0f482ad0556))) (q (q (w 0xc341fa80f90c92 0x3e612b83110612 0xaa415784ff0771 0x3e422f83f583d2) (w 0xc341848311037a 0x16141b940f984ae 0x12ec15582a909fe 0xc24186831103d2)) (q (w 0x7a607c86a504ae 0xc24186831107e9 0x9521b9c58704ae 0x19d422f83f5931e) (w 0x6f415682a906e6 0x95c184830d0622 0x7a432480f90d4a 0x126c16f869081f3))))) (q (q (q (q (w 0x3e412b82a9092a 0x9f6258827c83d3 0x160c2df84190b75 0x12340a586790026) (w 0xd040bf86130036 0x1a4427f80db04fa 0x263c35083cd000a 0x86c31580570cce)) (q (w 0x3e415482ad03d2 0xc2418681bd0f9a 0x68200dc2570622 0x95c00d82ab055e) (w 0xaa41fa41a18ac2 0x6c3248257055a 0x1f4c06a862e84fb 0x23c05f82df8cf2))) (q (q (w 0xfbc1fb86130f36 0x1bf40ca845f0cea 0x1a4400d8649048a 0x1f3413e86670342) (w 0xc3418480f9037a 0xb7a1b9c2570622 0x1bf405f8195011e 0x1a4400d8649048a)) (q (w 0x1f3413e86670342 0xc3418480f9037a 0x178216fc2570622 0xa2c32e892b1196) (w 0x12c08643cd859e 0x38406e80fd0136 0x1c740ad83cd01aa 0xc8c21084250836)))) (q (q (q (w 0x2fc16f8613069e 0x19d42a5837b0c56 0xf140f482450dfa 0x1f340d0869106e6) (w 0x3e4333801b0c92 0xc440de827d08be 0x3f612b8309061a 0x37404d863d00a1)) (q (w 0x1461e2837b01c2 0x138c2de809f03a5 0xcb404b898504fe 0x108420d855f00a2) (w 0xcbc19186790832 0x152c1bd829f0c56 0xb3c0ca845f0cea 0x684348801b0c92))) (q (q (w 0x9f433383c503d2 0xc2407c81bd0f9a 0xdcc12b8311061a 0x10b402840dd81fa) (w 0x19e4001862f085e 0xdcc06e8613011e 0x68434882cf032a 0x117c1e286750a96)) (q (w 0x6c324827d0cce 0x6f43e6829f0c56 0x95c1888309061a 0x8ec334400381f2) (w 0xe00186a50037 0x11aa028c4e50269 0xdec1e2839311fa 0x3e6469868a81bb)))))) (q (q (q (q (q (w 0x19f207ec0c50741 0x247209ac05d00ce 0x174c110852b0a62 0x149c2c641a18a96) (w 0xe94232883c837b 0xb411941d3873e 0x22b415e8630805b 0x4e212801283d3)) (q (w 0x7f2119c23b0f71 0x134423341fd870e 0xafc07e426f84de 0x9f61ff839e81fb) (w 0x23c213fc0c108ad 0xb04095830306c2 0x1e7c45281d68257 0xa7e1a087070476))) (q (q (w 0x4141cf80270ddd 0x594202827f0282 0x1edc1c7829e804f 0xc3c20b427f8682) (w 0x108c3ec429f860e 0xcdc18e84c4857f 0x225c1cf42df87b2 0xcbe1c783e507e6)) (q (w 0xd8636c863b116d 0xd7e1b3835f0989 0x14dc20082bd0771 0xc5c26943678a72) (w 0x1424282824d076a 0x40c0f683df01aa 0x59c036807b036a 0x14742968191032e)))) (q (q (q (w 0xd4c02884870da6 0x1e441b3878f0d76 0x1e643c5873700ae 0x13942a984770af2) (w 0x23b446e86bd106a 0x15cc2b187930d82 0x1a0c01c876d0962 0x1e7c14182950d7e)) (q (w 0x170c3d087890b8e 0x14623085c90f3a 0x15e423c822f0cc5 0xa0c14a86bd0aa6) (w 0x1e843c485c70f3e 0x1ee2e4879d0b86 0x35406f885d0e41 0x70c0ed82e882cf))) (q (q (w 0x7fc08b81830a0e 0xf541f1846f01a6 0x23c44a686970da6 0x11441ab836b098a) (w 0x22c41a1844f08aa 0x22cc16482d50602 0x1cdc11c852f0422 0x23b427285530f16)) (q (w 0x1db403981670d82 0x177c35f86830072 0x1e7c14182950d8a 0x152c1bd807b0f3a) (w 0x1e3c14e83670f22 0x158c3c98051092a 0x15cc29a85370a72 0x1e7401c876d0962))))) (q (q (q (q (w 0x1e242e187a10b92 0x14623085c70f3e 0x14602886b90f2d 0x1ee07680e70d49) (w 0x1ba208bc5230f3d 0x196c22e41678486 0x60e3cf878f071e 0x11340c8c94f0f11)) (q (w 0x7ac37441978f1e 0x65c00287890486 0x60c3c881910976 0x1e720c1c79f0f1e) (w 0x143cb848d0c9a 0x60c1e481170f42 0x45e3c4894f0f3e 0x45e08b85ef0f25))) (q (q (w 0x14a42e882b30725 0x21144c387c90a36 0x7c4336866b10ee 0x1254305844b03ee) (w 0xc6c21385530d1a 0x3420c1c34f09ca 0x22a43c941978012 0x45e08b819083b7)) (q (w 0x7ae1ae83650989 0x1e543cf834108b9 0x1e543cf8291022e 0x25fc3cb4117822e) (w 0x11c419284c083e3 0x15ca0fbc18908de 0x152c1a242118a6e 0xb24152422f87de)))) (q (q (q (w 0x126c0fa850a849b 0xa960b980fe83eb 0xb741dd82f30449 0x105a005c0110016) (w 0x5cc09c81190222 0x14f403e836e8223 0x1aec422895f0f42 0x52413887d10cd6)) (q (w 0xc7416f83e50686 0x1e3c1e481170f12 0x444352407d8f2a 0x21c031808900b2) (w 0x1d0a043c31d05be 0x1aec251848b0a86 0x161c30d87d10562 0x1e543c783c9022e))) (q (q (w 0xc3c19c841302ae 0xd0c369837506e2 0x1e543c4831d07ca 0x1c82044c1170b0e) (w 0x12c044808700fa 0x2a03ec1170b0e 0x18c352873700f6 0x257c3d0400b80b2)) (q (w 0x13c43ce884509ea 0x126424d866b0f2e 0x1e4c1e4807d04e2 0xb7c1f287890016) (w 0x1b43b687950f1e 0x2e3cf80870e42 0x20ac01080370541 0xecc1cb83930756)))))))) (q (q (q (q (q (q (q (w 0x110c336866b10ee 0x7c203dc37b0846 0x1b4c3c781ff00a6 0x7ac1af83570f3a) (w 0x1ba4228831d098a 0x2472029c78900a2 0x1b64052854b06f6 0x14c1fc83fb0f22)) (q (w 0x1e242bc805107ca 0x1f622881db022e 0x14a043c4511151 0x21c3c9895507f2) (w 0x1c1a029c05100fa 0x1e8422887950596 0x13ea029c79500a6 0x16dc286836f094a))) (q (q (w 0xb7c2af856f0abe 0xc3c0298441063a 0xba4279407d87ba 0x97c2c481c70b9e) (w 0x14642a9833103c2 0x211409988270b56 0x19b433585fd106a 0x10ac14284470cee)) (q (w 0x25d408b40878af2 0x1c82044c66b108a 0xe2406a80eb010e 0x45c3cc878b0ac6) (w 0x22422340a587aa 0x1ba405287930846 0x158c0758388814b 0x4661e187930223)))) (q (q (q (w 0x4443c9855500f5 0xffc3c8854b0232 0x53c0a4870b0e42 0x1e8430e86e9014a) (w 0xb7c1f2834300fa 0x1ee3c4811700a6 0x1e2404488c70f41 0xbdc3a1407d80a6)) (q (w 0x1e842af883b0ada 0x111c1e484230f1e 0xd0c0ab807d0896 0x104c3c482df07ca) (w 0x45c2c380530882 0xc7403d84c50672 0x2c082407d8dd2 0x1b4c0b1835b0017))) (q (q (w 0x105c06084c500fa 0x110403d84130dd2 0x45c2c3831d00a6 0x2262b183ec80fb) (w 0x104c16f807d0f26 0x45c2c380530882 0xc7403d84c5066a 0x157c4ba87a080fb)) (q (w 0x1f3c0cf40a5822e 0x211405280f50f12 0x1e4c1e5844b0cd6 0xcd403e81550112) (w 0xd0c03d84c50826 0x161c18e82df07ca 0x1e2408b80530882 0x1e441ff870a80f7))))) (q (q (q (q (w 0x110c22383c3029e 0x108c4ba86c30ce6 0x25941b7407d87ca 0x1f43d0855f0b82) (w 0x110418e8343098a 0x1ec3c4811700a6 0x46621985ca80fb 0x161c029844109fe)) (q (w 0x2a099c07b022e 0x90c37481630182 0x1e2427f813306ea 0x1f41878413053e) (w 0x161c18e80530882 0x21b439c400b822e 0x1e3c3d083c912ea 0xf941a183590b82))) (q (q (w 0x1ec3c4811700a6 0x2c3ce407d80fa 0x224209400b80fa 0xdbc401830f00fb) (w 0xcd403e4133863a 0x59a03ec31d061e 0x35404387210222 0x45c1ea87990f16)) (q (w 0xf6c2b183e5077a 0x1ec09985c10f42 0x1e4c18e807d098a 0xd0c16f87890016) (w 0x14c22081170b0e 0x1ba4088872080f7 0x1ea043c1550292 0x1f426280870cb6)))) (q (q (q (w 0x14c220800b0f26 0xc7408b87890b0e 0x1a42f3400b85be 0x18416c82fc80a7) (w 0x1ee062897280d3 0xaaa03ec38311a1 0x2244a58329012a 0x460088196810f)) (q (w 0x15e41f9854d0815 0x94c0e781e48113 0xefc17a8098812b 0x53c34740998676) (w 0x11c449782a88223 0x4e6001867a8267 0x25f2099c133031a 0x9dc23641678dba))) (q (q (w 0xe741ff8010832f 0x3220cfc3850742 0xc32064c37d07d6 0xa0e3c0b5018a) (w 0x8b40c68227042e 0x149c45085bc8007 0x171c14d41db8aee 0x7961e1822e83c3)) (q (w 0x4aa053c3c3014d 0xa9c26d412b80d6 0x7c6007813883d7 0x118c3af8187040d) (w 0x6ee0dd81be83ff 0x6fe215828d0635 0x1afc07b88dd075d 0x1554272854511d6)))))) (q (q (q (q (q (w 0x120207bc3cb0846 0x21dc1c980210476 0x1cc443c859b0cda 0x861f783c306f6) (w 0x1f9c02b85ef0fc1 0x81c24985ac840f 0x75a103c78f0fbe 0x1e3c2e38207018e)) (q (w 0x1bc40ebc4610e0e 0x2e44d842078486 0x205c24a8000844b 0x1eda000c43f1032) (w 0x90c42b422f8486 0x97e2fd878484a7 0x94e12f844104a5 0x1fe437680011029))) (q (q (w 0x94c380827f000a 0x640387850fd6 0x42c2823b0f3d 0x1e14220825f10ae) (w 0x601c87850bde 0x94e3c282410f6d 0x1caa12fc97f1029 0x3862ae82d701c2)) (q (w 0x93c0a7851b091d 0xf0c04f80bf0e32 0x2fc49e80011022 0x1fac24a825e849f) (w 0x7dc0ff425f90c2 0x1fac24a881508c6 0x172a0fbc8190926 0xe3c0fb8001135a)))) (q (q (q (w 0x94c4a18057022e 0x97c02b41f7902e 0x206440b82531286 0xcac38041f783ee) (w 0x94c08b87b70486 0x155412741ff9286 0x90c38082830846 0x45c0fb80ef103a)) (q (w 0x4408894304a6 0x61c0e6424f8f6e 0x7dc0ff824f03d6 0x7361298943022e) (w 0x26a0f5c0011021 0xe541cb837d06fe 0x7fe07686aa83ef 0x4e2127c2a304a5))) (q (q (w 0x40c3428697008e 0x13a40c9848284a7 0x14602880ae8327 0x123a057c15b0dad) (w 0xa1412fc1490856 0x1e242f7894e84e3 0x18c4012843a84ef 0x14e4441427f8a86)) (q (w 0xc0c00582e7073a 0x187437484af057a 0xd82142c04b0017 0x1c842118173015e) (w 0x157c14e833f0f42 0x187437487891106 0xf0c08b83ef0a96 0x1e441bd80510f2a))))) (q (q (q (q (w 0x644057c2770f26 0x27c10c4191850a 0x1ae408281030f2e 0x187437482770f26) (w 0x152c0c8878f0096 0x1443ca811707de 0x1ba402a86d302be 0xdec19f87210c3a)) (q (w 0xfbc0c8878f0792 0x1443ca82770f26 0x15a10cc789022e 0x1e6410c876d0b42) (w 0x1e4c04987a10abe 0x1e540c8878f04ee 0xf9a02bc11700a2 0xcbc247813f029e))) (q (q (w 0x14e42bc84230506 0x3bc2b9855d0f42 0x45c4c0876d096e 0x12c30e86e90f12) (w 0x1e4c0c8878f0792 0x1e44028879504ee 0x26ac3d040ef80ae 0x1db40028797097e)) (q (w 0x3bc3ce82770f26 0x6443c780510f2a 0x1c2c44b8346800b 0x23e428e81a88433) (w 0x13a427384a71186 0x112c30589250cd6 0x8640a7826907e6 0x1ae43cb86bb0ab2)))) (q (q (q (w 0xf2402581170f16 0xd3c02b82770f26 0x1e240fd80510f2a 0x1e3c02a86d30936) (w 0x3bc3ce80050322 0x2ba002c61d0dd2 0x26043b680730016 0x2e30e86e90f1e)) (q (w 0xecc2f68091107d 0xacc15a830510ee 0x108420d86390c6e 0xd3c19185e1021a) (w 0x269c3ce838d0eda 0xa5c3d0855f06ee 0x1e642a583ef06f6 0x18743c481170f16))) (q (q (w 0x1443ca83c9000a 0x1e4c35c86bb0f2e 0x12e00582e304ee 0x5cc145837900f5) (w 0x56c08280ff01aa 0xecc33882810e42 0x125417686371256 0x1c2c0028789069e)) (q (w 0x1e5c02887950792 0x9dc3c986b90d76 0x225c3c8800b05c6 0x15e30e86e90096) (w 0xb14390813f0549 0xcbc1d0825f091e 0x14e42bc84230506 0x12a41bb85730f42))))))) (q (q (q (q (q (q (w 0x1e4444b80570f3a 0x1ae43cb85590096 0x1443ca800b0792 0x9dc3c98789022e) (w 0x292005c61d0dd2 0x124c3358573108a 0x53c00287d10896 0x45c00583f30f12)) (q (w 0x1e5413b87930792 0x14a447a400580a2 0x19cc21186448097 0x2942af86c30f42) (w 0x1443ca8789022e 0x15e00582770f26 0x9dc3c983c90d36 0x1203dc0510f2a))) (q (q (w 0x1e741a786b90d76 0x1443ca82e300f6 0x1e3a002c2770f26 0x15c03dc00512ca) (w 0x904193876c80af 0x19cc21184470686 0x2942af86c30f42 0x15c1e1879100f6)) (q (w 0x9dc3c980050f1e 0x1e240a7861d0dd2 0x1e5408b800b07e6 0xe0443f400580a2) (w 0x13440fa400b8836 0x15e01e817680a3 0x20a03dc0a1000d 0x22c190836f066e)))) (q (q (q (w 0x20e0408059011a 0x41a045c2870a89 0x39409c408d80be 0xe5a046c08d0123) (w 0x108c0f240a187de 0x77c01b8006814b 0x2b4247826b04c2 0xafc399859b0146)) (q (w 0x2942aa85cd0af2 0xfbc1bd854f0846 0xde1bb8702800f 0x256a052c2d905f1) (w 0x12cc09540af8e3e 0x41e127870081df 0x222086c0350ff9 0x152c08a4117829a))) (q (q (w 0x1afc46e83ac822b 0x5ce12187b88257 0x3fa0bbc23b0009 0x8ec3da40918122) (w 0x5ac14c80208323 0x152c2ae80410846 0x4343f8402187de 0x6a612087ac821b)) (q (w 0x9f2057c0af0009 0x89c00241e5870a 0x7ee2bc827083eb 0x57c0d3839b0121) (w 0x3e00783128123 0x1e94067802d0f95 0x6400a81f0805b 0xf441e987de8033))))) (q (q (q (q (w 0x1ea401a87aa83e3 0x3e00a800e8433 0x89e1fe840d0031 0x1e9a12fc23b0f4d) (w 0x220a103c25f040e 0x16341fb87a906ce 0x36413686bd106a 0x15340bb87af0e1a)) (q (w 0x42bc86b9000a 0x98610384190b0a 0x1ee40bbc58502ed 0x81c0b7826104d7) (w 0x9c62c2800484c3 0x81c13081770f69 0x1cc12989b684c3 0x1425081d684ef))) (q (q (w 0x94c227830084fb 0x1bac2fd8073117a 0x98411f84bb0882 0x1e9a130c17704e2) (w 0x75a140c2610486 0x98414086f104be 0x1f7c01a87e083af 0x9860eb83410522)) (q (w 0x982140c23f0de9 0x10fc0eb85c710c2 0x217c22980e283af 0x5de0bb820681c7) (w 0x584093812f0e45 0x3bc0694127827e 0xa54093894d0d2e 0x1ab42fc884501b2)))) (q (q (q (w 0x2ac136858d0d6e 0x1ebc27f870d07ee 0x15e443180730d72 0x15d442b87a90a96) (w 0x34e10d84410976 0x23b428484790471 0x1b040f686630bbe 0x6d41bd86c50d7a)) (q (w 0x1eac1078829051a 0x35432d87230782 0x1a5c1a1808d0272 0x59413b86850ed2) (w 0x13942a984ff01a6 0x15e403986b90f5e 0x15d442b87a90a96 0x9c422082070976))) (q (q (w 0xd9c2b940d3840e 0x5dc375886301a6 0x34e10384bb09fe 0x12077c43f0f69) (w 0x15cc29c823b01c6 0x2012071c8610976 0x1c5c39789a5089a 0x38c3fb816502c2)) (q (w 0x49e4318001087e 0x7fc18c802908fd 0x253425d86b90ac6 0x9f2097c0730d2e) (w 0x44d287170476 0x201407187f710c6 0x75c1038127025e 0xa418c40e3887e)))))) (q (q (q (q (q (w 0x38c3978581011a 0x1cc093894d0dae 0x81c25d86b9087e 0x23421f86fe811b) (w 0x12ec0ee80d301de 0x81c0b7826b040e 0x2342c28928811b 0x3dc08a408d840e)) (q (w 0x15e41f783d106f6 0xf0c1f7839281a7 0x14e42b940e386f6 0x3be15e84af0742) (w 0x191a07bc4110f0d 0x243406c412783a2 0x5961098004825f 0x110a0b7c4e5037d))) (q (q (w 0xcca0bbc3490842 0x33400241bf859a 0x2e1f4800a819b 0x7ea05fc0bf0009) (w 0x85c00241d78aa6 0x364423853e83bb 0x195435b892081b3 0x17e409441fb8a96)) (q (w 0x12094c3f703f6 0x8a400241818302 0x31e063800483f7 0x120ffc22b0009) (w 0x20940024213845a 0x34610d80d0842f 0x12059c0b30009 0x33c00240c38186)))) (q (q (q (w 0x6160c28004819f 0x1210ac2150009 0x61c002422984e6 0x6360c68004830f) (w 0x120c7c21b031d 0x1764002422b84f6 0x9864c78004845b 0x12135c9510009)) (q (w 0x27400242719322 0x9ce2f88004813b 0x18c213bc84f0009 0x116c002427b8436) (w 0xa16304800484fb 0x12143c6210009 0x2ec00242918736 0xa3e14780048177))) (q (q (w 0x1214cc7110009 0x181400241138226 0x66e0cd80048537 0x12106c20d0009) (w 0x35c002429d895a 0x43e087800481af 0x120bfc17f0009 0x2dc002415382a6)) (q (w 0x9d610d8274816f 0x130a150c3e10009 0x7f400242a38436 0x4ce099800483fb) (w 0x420cfc21b033d 0xc00240118436 0x93e12780048007 0x1213fc21b04fd))))) (q (q (q (q (w 0x41c00242a58f96 0x7a610d81e8820f 0x12048c0910009 0x1ae43f94005805a) (w 0xffc2078018805b 0x85411481fe8437 0x4cc2a188ac842b 0xbe4181803f051e)) (q (w 0x10e4300413383fa 0x13442d4816c8453 0x79e0f3866a82db 0x44628f85290221) (w 0x732147c0c30425 0x14ec0fd41cd806a 0x1364255846c854f 0x7540c742bb8576))) (q (q (w 0x3c423683a10052 0xc0a15fc5370a72 0x8b2165c4ab078e 0x8b611d8285026a) (w 0x15cc3d585c70a6e 0xa1638384b10aea 0x12dc10885870459 0x161c3d582850b96)) (q (w 0x59406b422d8b46 0x1eac11688610476 0x35c44d89a681af 0x60e141818281af) (w 0x53c0c180331011 0x1ae43ff87c31002 0x1c540c3829c8067 0x85c39380fe845b)))) (q (q (q (w 0x4fc0a4822b017e 0xf3c01981830e2a 0x1ae43ff87c31002 0x193440282850ffa) (w 0x1f82019c5231012 0x8b2019c0330536 0xa143fe803307e2 0x35c40387ab0476)) (q (w 0x414062867c8067 0x1b40af81a70d2e 0x3cc0c381ac8307 0x4d408081830402) (w 0xa3a079c0c70176 0x1c9c0c280050b2e 0x4040798169025a 0x2ec05b8135020a))) (q (q (w 0x8ec0bf80c702ca 0x1fbc3d582850e9e 0x254c06b88070066 0x166426340058f56) (w 0x11cc0ec802e8067 0xc9c027402f8316 0xa8401981fe816f 0x11a401780b7031a)) (q (w 0xc1c16c81c70556 0x12ac17d85430a8e 0x195c12b80530606 0x31c080402f857a) (w 0xe0c01782e1008e 0xaf417d8303093e 0x13c32b825700a6 0x7bc3b9402f864e))))))))) (q (q (q (q (q (q (q (q (w 0xc7c19a800e8067 0xaf4259887d05fe 0x95c02983850a86 0xbe027802f0cae) (w 0xbe01780c701dd 0xcd4113841512c9 0x24e418e82bd05e2 0x12bc17f4047805e)) (q (w 0x195c09c805f008e 0x11e15e802f01fa 0x17c02384af0605 0x3f415e86570272) (w 0x17c1554047805e 0xa8a029c30305f2 0xaac15782ff00e6 0xaf4130865704ae))) (q (q (w 0x11c255802f01fa 0x218428a841c816f 0x2ec15f85728177 0x195c07e805304c2) (w 0xbfc024802f04ae 0xaf402384ab00be 0x135c0cb402f816e 0x2182023c417028a)) (q (w 0x14e15e887d0a22 0x1d4029853712c9 0x11c1c288ad0046 0xc741b4836d06b2) (w 0xbc15e82ff05f2 0x9fc45640538956 0x17e15e806b0046 0xc0c23a851109c1)))) (q (q (q (w 0x12ac15e80230052 0x8d412b8087046a 0x8c1db84588047 0xafc1a8402380a6) (w 0xaf4171808d0b92 0x171428b40298956 0xcf4014829f09ae 0x1ae409182e105e6)) (q (w 0x12ac15e80530046 0xaec35884168047 0xb6c0f4854300c2 0x24008819f115a) (w 0x12ac01782bd0046 0xe1c11b80d08023 0x441ce83a50a86 0x46255802f057a))) (q (q (w 0xaec03088af0029 0x150c1c2827b055a 0x95c1ce80cb044a 0x8e00884ab057a) (w 0x9ec156835900d1 0xaf412b8387001e 0xd6405240298956 0x144444a4015802a)) (q (w 0xabc17c805388da 0xa445680b90556 0x103c1ff801504ae 0xaf425580110046) (w 0xa402f82ca8053 0xaf4008802307fe 0x54c18640118956 0x7942a1800f002a))))) (q (q (q (q (w 0x95c06682b9115a 0xaf400881fd0956 0xe741b48046801f 0xc2418682ad05f2) (w 0x7f425582570556 0x3e00782bd0022 0x5600a83630751 0x8e0a9854304ed)) (q (w 0x8c15e8015001d 0x842007c4ab0022 0xc441d480530956 0x440fe8023001e) (w 0x3e25582bd04ae 0x732008c0b91365 0x57c04140158042 0x8e04981cc8043))) (q (q (w 0x2022014c9650de1 0xea023c7fb006a 0x141404053830e 0x1422486f480bf) (w 0x1d60db803a80d3 0x7ea041c54703e9 0xefa043c0b303ba 0x3b4080803f0106)) (q (w 0x20e07181cc807f 0x152c137826300f5 0x2364d3803a80f7 0x50408280250271) (w 0x119c0bb84b4804b 0x17401d409387e6 0x13e2f7804e80bb 0x29635c80e70211)))) (q (q (q (w 0x1f7a05bc5ef0075 0x4ac41440b992c6 0x30401340bb81be 0x32e0d9803a804f) (w 0x3460a781490e09 0x35e36381550db5 0x38e0a881570ded 0x6621a84370031)) (q (w 0x7ea073c4910271 0xf4448f809f0152 0x15e41548179001a 0x39c351866707de) (w 0xabc314898b0cea 0x92433440a98272 0x5d2073c2a9001a 0x12a415786291316))) (q (q (w 0x39e07382a90272 0x2a416388510ed5 0x4e4254817b01ce 0x12e401d40a98552) (w 0x3be0f888d481cf 0x73206bc0e301ad 0x25840e640e3852e 0x3f612d81cc81e7)) (q (w 0x732084c6330399 0x125c0c9412b8e62 0x2862a580a0825b 0x3ea019c4970065) (w 0x66407040fb8932 0x4d625e816c81c3 0x702053c423014d 0x14840ed41458a96)))))) (q (q (q (q (q (w 0x1e00381cc8293 0xea045c5530115 0x81401d4151896e 0x5560c0803a82a7) (w 0xea0abc4bb0075 0x80c01d41698412 0x1b6036803a82db 0xea038c0710075)) (q (w 0x19c01d407380e6 0x196032803a80cf 0xea02dc05b0075 0x67401d406180c2) (w 0x5de0c4803a82eb 0xea035c06b0075 0x6d401d4179835e 0xee0d8803a82f7))) (q (q (w 0x11b20bfc1a5031d 0x2a415784d70952 0x11c20c0c6750272 0x7540bf418380a6) (w 0x189a0bfc46d08e2 0x1ea2038c0e700e2 0x60a073c7a7005e 0x544481418382a2)) (q (w 0x54134816a830b 0x152c1f782590cfa 0x1a8c3a186790cce 0x4e42ba85c90b82) (w 0x19a40c085870152 0x341888309055a 0x3609c84a901ea 0x2a409c818304aa)))) (q (q (q (w 0x15d2054c01b055e 0x1ae43d740f582a2 0x1b0c343808a8273 0x3a407280a88117) (w 0x96412085e881d3 0x10220c0c7ad02d7 0x5a403a41838bd2 0x6260ab8572830f)) (q (w 0x2594099853701f1 0x9aa099c2bd095e 0x171407a418b8186 0x63e2f4857481eb) (w 0x11ba0c9c053050d 0x15d20cbc0750a26 0x150c0bf41998b96 0x64e2f4819282ff))) (q (q (w 0x8342b9419d856e 0x6962f4819f80a6 0x6763d6823b033a 0x6b603a82d10195) (w 0x14a0d7c5e90add 0x4342e541b1856e 0xbfc28a8183057a 0x1d40d680490602)) (q (w 0x15d403986b90196 0xe9c0ce81b102ae 0x265a0cec1a90093 0x1940c341b182a2) (w 0xaf40bf839c80cb 0x55403a417f895e 0x5e40ba803d0386 0x174033801a807b))))) (q (q (q (q (w 0x7440ea80748037 0x6ce0ce87fc830f 0x1d420dac4e7037d 0x5540cd41b7838a) (w 0x1d403380a882ab 0x66c10a816d007a 0x14c0438151017e 0x32620f80c8807b)) (q (w 0x44a0dfc52d0715 0x2394050411382aa 0x2861f78877106a 0x6a0aac1b30ded) (w 0x99a072c10501ca 0x6dc0dc41b385a6 0xae138802a836f 0xb9402a81590895))) (q (q (w 0x165c01f80ae82b3 0xea01fc27d018e 0x1d201dc05302a2 0x2be035815702ee) (w 0x2222006c0c50019 0x1c8a062c383018e 0x346068870d0286 0x50e3d486cd0f59)) (q (w 0x6e640c83ef0fed 0x14220e0c8bb0de5 0x55c2ba41c583e6 0x47e43b811e838f) (w 0x2bc23a8127098d 0x95c0e140af82ae 0x70e12b82ac824f 0x7e20cdc2570335)))) (q (q (q (w 0x95c04a41d184ae 0x75612b8272812b 0xf2013c257004d 0x95c089403d84ae) (w 0x4ce12b81328227 0x6d20ecc1e70885 0x1fe1a7842900fe 0x40c07f80b10035)) (q (w 0x1b540b383d68037 0x5e402b80748163 0xb54217870e80af 0x26e04d80dc82f3) (w 0x110c191804b0cd9 0x18c0e1404b869e 0x2d4006405980b2 0x4f40a981d0801b))) (q (q (w 0x860af80810042 0x53c1f9811110fd 0x69c006810480c7 0x5dc12580ae801b) (w 0x23e2040c1570582 0x2be2a6826d07e6 0x1e9a05ac23f02a9 0x4463da87af097e)) (q (w 0x4f6046853708dd 0x1435c823b0221 0x1ee20a9c233009e 0x54c0ce415f8222) (w 0x54e0278275000a 0x13c02f41778a46 0x6d611d813880bf 0xba40c188c30259))))))) (q (q (q (q (q (q (w 0x149c2be84210cd6 0x214005804b0896 0x153413683f3015e 0xb3c1a783c90f6e) (w 0x32025c1b50476 0x1a04111400d80da 0x3cc050832d0a4e 0x153416783c90156)) (q (w 0x32036c3f304da 0x1b5403687a9047a 0x125437580d10f6e 0x52c0a7814d036a) (w 0x1040a9804b027e 0x6440bb805f0aba 0x1b611d870c8097 0x12e15b825f0096))) (q (q (w 0x1baa042c5a70ad9 0x3ce17180af81ce 0x17c11f823b039a 0x3436a412d8096) (w 0x36621180d8801b 0x1d2c00f81c900f1 0x4a40d08355069a 0xf0c055894505de)) (q (w 0x3cc1f9826d0a9a 0x1043da823f0f62 0x17c096804b0476 0x1ee42af8188803f) (w 0x1ed411e813901b2 0x17c025801f029e 0x13c05a806d025a 0xd41a087a8803f)))) (q (q (q (w 0x110402781eb00d2 0x1e600286f48097 0x21144ce82310529 0x2ae27285591186) (w 0x21ec266817d0279 0x1ab430c858b0442 0x153402780790156 0x2ae2bc8139041e)) (q (w 0x41407f80670721 0x48409840b582c2 0x24c406f808b024a 0x2d43918431051a) (w 0x23c3dc80ab013e 0x1e4167826d0a9a 0xe43758139009e 0x8fc3d386b90732))) (q (q (w 0x60c3dc408b803e 0x7c045804a8157 0x22e04787b88097 0x12e11d804b0f69) (w 0x1ea420184af0109 0x171c0278069006a 0x8ec00f844103d6 0x4ec05740858096)) (q (w 0xe44439408f871e 0x1ee449880810e46 0x1bac0e380730b86 0x23c3d483f70276) (w 0x161c220804f0f56 0xe4171826d0a9a 0x8ec042801f0096 0x57c3d6401f80da))))) (q (q (q (q (w 0x15c2025c0690d72 0x13c025855f1036 0x62429c84888097 0x12c3db823f0dd6) (w 0x1a40e687a9003e 0x3040e9404b809e 0x21a420882450dd6 0x1ae43d681110f6e)) (q (w 0x12c0278069003e 0x1b407b817e80db 0x7c3db84110096 0x13c03481cd0f52) (w 0xe742a180f88097 0x12a036c2bd0606 0x39400d404b8476 0xd04000408182b6))) (q (q (w 0x1a40e6804b122a 0x1840544001809e 0xb6410d404b80d6 0x12c03682ff0246) (w 0x55c35c82bd0022 0x12e06080808023 0x1e9c09c84bf0155 0x8fc0aa80790476)) (q (w 0x161c00f8011009e 0x64411e804f0002 0x8fc01386ea8023 0x4611d801f0022) (w 0x38441a821f0379 0xcb41d880170cb2 0xdec167854d0746 0xacc15a865f0ab2)))) (q (q (q (w 0x12541bd80dd0646 0x4e41a783c907de 0x1e43d387a90f62 0x13c11f804102aa) (w 0x8ec00880010a9a 0xd3416b811e802f 0x2b4097870f0d7a 0x108c0bc84850146)) (q (w 0xdec2bc84e5022a 0x4e405583ef0786 0x1e400887a90f62 0x41718041009e) (w 0x13c11f8155047a 0x60c2e54017802e 0x8ec00b4027838e 0x1ea200bc23b0f6a))) (q (q (w 0x2f41c840118022 0x1c8c375801b0102 0x3f4045406182ba 0x4402f8061078a) (w 0x1e9c11f801f002e 0xed423d862280bf 0x177c46e81ed0472 0xf0436286bf02f6)) (q (w 0x10c4414828d0686 0x83c18080a909ca 0x35412986970f72 0x6c34280730b86) (w 0x1bac03085750eca 0x1ebc1bd8559047e 0x13c02f81570f56 0x400f811d0d72)))))) (q (q (q (q (q (w 0x5a000c011002e 0x64411d80010072 0x462e287b68003 0x3200bc0310151) (w 0x1c340448117027e 0x400886eb0096 0x13c11f80790846 0x363d487b9031e)) (q (w 0x108c2ba80bb0021 0x1ee40068723059e 0x13c11f80790272 0x8f411d800102a2) (w 0x23a006c00106ee 0x3648a800d0476 0x8fc0aa81850001 0x340aa8039009e))) (q (q (w 0x552006c04f047e 0x124400040118072 0x1e401182328037 0xddc006804f047e) (w 0x6140aa401f8002 0x411f804f003e 0x13c00f81550072 0xac4041401f847e)) (q (w 0x35c35980711102 0x38c00388ab0592 0x153c020815507de 0x1bac13286f10df6) (w 0x340e68001003e 0x13f4027823f00f2 0x8fc000801f0de2 0x91c11f8001006e)))) (q (q (q (w 0x1ee2003c23f0dd6 0x40ce83770212 0x13c11f8079000e 0x1e00d823b001a) (w 0x361e483c301cd 0x1e418581850092 0x411f8007009e 0x8fc00680788003)) (q (w 0x441858007009e 0x8ec027823f0002 0x17441aa81c48003 0x158c01f40078512) (w 0x412780011152 0x9040008192801b 0x67425f88688023 0x7840b281390f6a))) (q (q (w 0x1400887a7043a 0x31c127802f001a 0x16c01d400d8002 0x46000816d02ea) (w 0x1bc200dc0cf00f9 0x1bfc25f802911d2 0x21c40aa870301ea 0x1be402985e90682)) (q (w 0x62200fc0010d72 0x17a402982bd01e2 0x8bc38040298002 0x7c034402f801a) (w 0x7e017800d016e 0x3600f800d1215 0x1ae412181110f59 0xa4034887102e6))))) (q (q (q (q (w 0xd0405b85e901ea 0x34122800d005e 0x7e138846e801b 0x252a00dc0010035) (w 0x29406280a90032 0x15a00cc6eb0002 0xb0c0dd84070a26 0xa9c078846f019a)) (q (w 0x23414c85750a6e 0x342c380530bd2 0x1eaa014c0010d72 0x3ec335402f816e) (w 0x4cc3d340319346 0xee000800d0b0e 0x400685870265 0xb141528260807f))) (q (q (w 0x9040144049831a 0x22a400c85ca8097 0x1e400d865b0baa 0x12c220800d0b0e) (w 0x66025802f048a 0xac422288cd05d5 0x1bac0638261065e 0x19ac00085730a72)) (q (w 0xb3c21180fb0c6e 0x1e9c3dc83c90932 0x3400784a906ee 0x5040ea400f8272) (w 0x4c018813f07ca 0x31c1e480df084a 0xfcc3e840138002 0x4fc3b080550e1a)))) (q (q (q (w 0x2441c880ff0daa 0xb3c1e480130e46 0x31c3da834f0272 0x31c02480010dd6) (w 0xfc1a5800d0dd6 0x4007803b0d72 0x3600c804b0052 0x3600682450051)) (q (w 0x12c01480390f59 0x19c0d6400d801a 0x5c0fb400f8152 0x404f80c30166) (w 0x540a784d48027 0xfbc1e184230506 0x61c00f4015839a 0x40298075039e))) (q (q (w 0x84c138860e802f 0xd42eb40198002 0x3432d80690aea 0x6e00085e9020e) (w 0x1fdc12c81cd0009 0x17a400d81710dfe 0x6e0008107001a 0x1e200fc5d70ae9)) (q (w 0x12bc00f81cd04b2 0x340b8401f801a 0xa412087b48053 0x400f801b020e) (w 0x14c03981968037 0x14dc120801f8002 0x1bcc3fb857512ca 0xa6257800d0f52)))))))) (q (q (q (q (q (q (w 0x15d400f85370119 0x54381401f895e 0x1e42ae801f0dd6 0x4aa00fc65b06ee) (w 0x1c8c335810f027e 0x15e421180fd105e 0xdec1e182410f72 0x196c1bb80050002)) (q (w 0x242c00d8029003e 0x172a00fc029003e 0x12bc00f85750812 0x7e00d85870882) (w 0x108c01e80630e25 0x1fec12083c9059e 0x3401687a90fbe 0xddc2548259000a))) (q (q (w 0x543d340298002 0x340cf40158046 0x904017c0010952 0xa41bb80150f72) (w 0x1400d801f0aba 0x2a2002c4a904b2 0x15c0dd8011013a 0x1dc363816900ca)) (q (w 0x97445586b50ce6 0x15e42a580530032 0x1e437581d70dc2 0x1be425486f30046) (w 0x161c00681c10d72 0x1bc437582410002 0x34002801f01de 0x1600280370036)))) (q (q (q (w 0x1c5c010841900c5 0x32c0f181130416 0x1cbc0748075002e 0xcfc004805d0b96) (w 0x2634007856f06f6 0x2dc043820d00f2 0x6e422080530bd2 0x1bfc00d87b50b0e)) (q (w 0xf3c35c88130ab6 0x143fb801f0fd2 0x2a2004c001001a 0x2fc0b181410522) (w 0x90400440118002 0x245a002c0050f6a 0xac1094009801a 0x90c10e87b6803f))) (q (q (w 0x29c4424021800a 0x36c00c88b504ba 0x1ee43d585790846 0x12a402981b10cb6) (w 0x1ec41f7854b07a2 0x435c87af0ab6 0x140048243048a 0x91401740098042)) (q (w 0x1ed2004c0050012 0x90c00240198486 0xa62002c0090f6a 0x14dc12080530c06) (w 0x425785750ae6 0x12fc0b587ee8013 0x6ba010c00d005a 0x1fec2af85bf0482))))) (q (q (q (q (w 0x3400487df0042 0x400687a9020e 0x842e580b88013 0x13fc220800d0b46) (w 0x1fec12081828043 0x161c00687a90042 0x7a004c0050012 0x1e200fc001001a)) (q (w 0x92010c1cd016e 0x82011c0bf02b6 0xa72010c0090482 0x9a011c0010046) (w 0x161c00284ff0882 0x9e08c8962804b 0x8601082410049 0x96000800d0349))) (q (q (w 0x7a010c0210482 0x7e00080530bd2 0x66c093813701a1 0x2540f18043008a) (w 0x17403a80170196 0x17a400f8087001e 0x409f86b900a6 0x196c10c8026802f)) (q (w 0x230c0a44027801a 0x25433588f90832 0x1d4225854b10fe 0x7341bd82cf0286) (w 0x86412e805d0b96 0x21c007856f00f2 0x17a405b801f041a 0x4e42ad800d00a6)))) (q (q (q (w 0x241e786b90732 0x13fc01387a7069e 0x400280210882 0x230c12683ba801f) (w 0x112c0ec866b0832 0x3ac011870d07e2 0x1ee4272816f0e46 0x4e427f84410b96)) (q (w 0xa4c0e58134803f 0x1fc23e81ab056a 0x2c402a81a30236 0x4412886d502ce) (w 0x6542ad84ff023a 0xcc1e781b30a96 0x8e000834f00a2 0x1fc003810b0191))) (q (q (w 0xf3c41a8877028a 0x4c0df8970800f 0x262009c54b013e 0xae080802980b2) (w 0x97400e807b0141 0xac07680030152 0x98c00386d50026 0x152c2ad80230e1a)) (q (w 0x20d443b81451186 0x14401983cf0366 0x1b52001c001069e 0x62c0d180a9034e) (w 0x210411485470592 0x238c47680030e46 0x19ac33786710bba 0x50c22586770cda)))))) (q (q (q (q (q (w 0x29400f85bf1036 0x342b182591152 0x1ae41cc81390f62 0x9c3d3834f079e) (w 0xe000844109fe 0x19ac04d83b30629 0x1dc42258421009a 0x50c2a5887f0016)) (q (w 0x8640e6837b059e 0x34007800300f2 0x4e42ad87b10082 0x241e786b90732) (w 0x13fc01387a7069e 0xe00280210882 0x3ac36a80290205 0x4fc38680d1029a))) (q (q (w 0x1b540a38722800f 0x1c05f801100de 0x1ae42b18259014a 0x562003c001027e) (w 0x19ac2f081b70126 0x77c41a892b11da 0x261432c865d0766 0x17fc1d1828b012e)) (q (w 0xad415983050cbe 0x37421084250836 0xb3c0a1854b0646 0x8640e6837b002a) (w 0x5c0ca800700f2 0xe641e7834f0006 0x10400680270f4e 0x1427f86b90882)))) (q (q (q (w 0x4e42ad87b10012 0xe01086eb0042 0xa003c1cd00d1 0x343d440098486) (w 0x1c06987aa8017 0x24055400f8cb6 0x4400787ae8023 0x14004800b0d72)) (q (w 0xc12280250006 0x1600082988007 0x14a004c0010419 0x2dc0aa40018002) (w 0x6a2005c003030a 0xe4005800f8006 0x1cb4078400b8016 0x14dc0048011800a))) (q (q (w 0x400685e90ae6 0x2c00d85870027 0xc005880f0072 0x5600182790017) (w 0x2c00a82450309 0x602005c00b0032 0x13fc0cc40158006 0x4342f485a30016)) (q (w 0x91400680150006 0x56001801502aa 0x5e00a8039016d 0x3c400285c70e59) (w 0x55c04685750a6e 0x16000800d0fbe 0x404685370021 0x1c2c3820702ae))))) (q (q (w 0x2c27f8039000a 0x15ca002c017002a 0xe400085e90012 0x3400a800505c6) (w 0x249c02380128003 0xc00680b702aa 0x162f4800b09fe 0xe001800104f2)) (w 0x14001892702e5 0x3c000c0010bd2 0xc01c80008007 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h91 h96 h108 h114 h122 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2595841 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4127,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1214,Z2366,Z3491⟩,⟨Z331,(R u27 Z1559 27),Z2615,Z3786⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1869 u108 108),Z2862,Z3938⟩,⟨Z920,(R u57 Z2076 57),(R u57 Z3118 57),Z4029⟩⟩,⟨⟨(R u1 Z44 1),Z1313,Z2387,Z3577⟩,⟨Z466,(R u37 (R u1 Z1666 1) 37),(R u114 Z2677 114),Z3835⟩,⟨Z678,(R u101 Z1935 101),(R u57 Z2919 57),Z3964⟩,⟨(R Z983 u91 91),(R (R Z2167 u108 108) u122 122),(R Z3209 u122 122),Z4049⟩⟩,⟨⟨(R u65 Z125 65),(R u28 (R u27 Z1399 27) 28),Z2435,Z3663⟩,⟨Z498,(R u114 Z1754 114),(R u37 (R u21 Z2719 21) 37),Z3884⟩,⟨Z780,(R u101 Z2000 101),(R u121 Z2941 121),Z3991⟩,⟨(R u85 Z1069 85),(R Z2221 u108 108),(R u124 Z3295 124),Z4082⟩⟩,⟨⟨Z177,Z1507,(R Z2511 u50 50),Z3724⟩,⟨(R u27 Z532 27),Z1817,Z2803,Z3919⟩,⟨Z810,Z2048,(R u124 (R u121 Z3027 121) 124),Z4009⟩,⟨(R u21 Z1145 21),(R u101 Z2317 101),Z3339,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1227,Z2370,Z3510⟩,⟨Z397,Z1569,Z2620,Z3792⟩,⟨Z621,(R u101 Z1890 101),(R Z2884 u64 64),Z3943⟩,⟨(R u114 Z925 114),(R u121 Z2102 121),(R Z3179 u64 64),(R Z4035 u96 96)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1338 u92 92) u122 122),Z2391,Z3610⟩,⟨Z475,(R u101 (R u65 Z1692 65) 101),(R u124 (R u114 Z2684 114) 124),Z3866⟩,⟨Z697,(R u101 Z1941 101),(R u57 Z2924 57),Z3969⟩,⟨(R u28 Z997 28),Z2188,(R Z3234 u64 64),(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u28 Z1406 28),(R Z2460 u64 64),Z3680⟩,⟨Z502,Z1765,(R u101 (R u85 Z2745 85) 101),Z3896⟩,⟨Z787,Z2019,(R (R u121 Z2945 121) u122 122),Z3995⟩,⟨(R u21 Z1082 21),Z2228,(R u124 Z3307 124),Z4086⟩⟩,⟨⟨Z182,Z1516,(R u114 Z2583 114),Z3756⟩,⟨Z543,Z1840,Z2813,Z3923⟩,⟨(R Z827 u96 96),Z2054,(R u121 Z3039 121),Z4015⟩,⟨(R u85 Z1170 85),Z2332,Z3412,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4139,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2374,Z3521⟩,⟨(R u1 Z408 1),Z1595,Z2644,Z3823⟩,⟨Z645,(R u101 Z1898 101),Z2899,Z3948⟩,⟨Z936,Z2135,(R Z3184 u64 64),Z4039⟩⟩,⟨⟨Z88,(R u28 (R u27 Z1346 27) 28),Z2401,Z3619⟩,⟨Z486,Z1712,(R u124 (R u114 Z2688 114) 124),Z3875⟩,⟨Z747,(R u37 Z1974 37),(R u57 Z2928 57),Z3981⟩,⟨Z1038,Z2194,Z3239,(R Z4073 u96 96)⟩⟩,⟨⟨Z157,(R u21 Z1456 21),Z2475,Z3712⟩,⟨Z506,Z1774,Z2768,Z3900⟩,⟨Z794,Z2029,Z2999,Z3999⟩,⟨(R u85 Z1106 85),Z2236,Z3321,Z4093⟩⟩,⟨⟨Z186,Z1521,(R (R u114 Z2591 114) u122 122),Z3761⟩,⟨Z556,Z1850,Z2824,Z3928⟩,⟨(R u21 (R u1 Z847 1) 21),Z2059,(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),Z4020⟩,⟨Z1191,Z2342,Z3430,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1282 u91 91),Z2382,Z3563⟩,⟨(R u65 Z446 65),(R u28 Z1618 28),Z2657,Z3829⟩,⟨Z657,(R u37 Z1911 37),(R u57 Z2914 57),Z3959⟩,⟨(R u27 Z956 27),Z2141,Z3204,Z4044⟩⟩,⟨⟨(R u65 Z115 65),(R u27 Z1367 27),Z2427,Z3653⟩,⟨Z492,Z1749,Z2692,Z3880⟩,⟨Z772,(R u101 Z1987 101),(R u121 Z2937 121),(R Z3987 u96 96)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2217 u108 108),Z3259,(R Z4078 u96 96)⟩⟩,⟨⟨Z172,(R u85 Z1490 85),(R Z2483 u108 108),Z3718⟩,⟨Z521,Z1798,(R u114 Z2791 114),Z3905⟩,⟨Z798,Z2043,(R u57 Z3013 57),Z4005⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),Z3328,Z4100⟩⟩,⟨⟨(R Z270 u5 5),Z1544,Z2598,Z3767⟩,⟨Z587,(R Z1865 u108 108),Z2851,Z3933⟩,⟨(R u85 (R u65 Z873 65) 85),Z2064,(R u57 Z3106 57),Z4024⟩,⟨Z1199,Z2356,Z3458,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4128,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1215,Z2367,Z3500⟩,⟨Z344,(R u27 Z1560 27),Z2616,Z3787⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1870 u108 108),(R Z2880 u64 64),Z3939⟩,⟨(R u114 Z922 114),(R u121 Z2093 121),(R u121 Z3132 121),Z4030⟩⟩,⟨⟨(R u65 Z63 65),Z1331,Z2388,Z3578⟩,⟨Z469,(R u37 (R u1 Z1672 1) 37),(R u124 Z2678 124),Z3840⟩,⟨Z683,(R u101 Z1936 101),(R u57 Z2921 57),(R Z3966 u96 96)⟩,⟨(R Z988 u91 91),(R Z2168 u122 122),Z3211,(R Z4065 u96 96)⟩⟩,⟨⟨(R u65 Z126 65),(R u28 (R u27 Z1400 27) 28),(R Z2456 u64 64),Z3665⟩,⟨Z499,(R u114 Z1755 114),(R u37 (R u21 Z2720 21) 37),Z3885⟩,⟨Z781,Z2011,(R u121 Z2942 121),Z3992⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2224,(R u124 Z3296 124),Z4083⟩⟩,⟨⟨Z178,Z1510,(R u121 (R u114 Z2516 114) 121),Z3735⟩,⟨Z534,Z1818,Z2806,Z3920⟩,⟨Z814,Z2049,(R u124 (R u121 Z3028 121) 124),Z4010⟩,⟨(R u85 Z1156 85),Z2325,Z3341,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1232 u96 96),Z2371,Z3515⟩,⟨Z400,(R u27 Z1571 27),Z2630,Z3810⟩,⟨Z622,(R u101 Z1891 101),(R Z2885 u64 64),Z3944⟩,⟨(R u114 Z928 114),(R u121 Z2106 121),(R Z3180 u64 64),Z4036⟩⟩,⟨⟨(R u65 Z70 65),(R Z1339 u122 122),Z2392,Z3613⟩,⟨Z478,(R u101 (R u65 Z1698 65) 101),(R u114 Z2685 114),Z3868⟩,⟨Z723,(R u37 Z1959 37),(R u57 Z2925 57),Z3971⟩,⟨Z1012,Z2191,(R Z3235 u64 64),(R Z4069 u96 96)⟩⟩,⟨⟨Z141,(R u28 Z1411 28),(R Z2461 u64 64),Z3707⟩,⟨Z503,Z1770,(R u101 (R u85 Z2746 85) 101),Z3897⟩,⟨Z790,Z2023,(R u57 Z2952 57),Z3996⟩,⟨(R u21 Z1083 21),Z2230,(R Z3314 u96 96),Z4089⟩⟩,⟨⟨Z183,Z1518,(R u114 Z2586 114),Z3758⟩,⟨Z545,Z1842,Z2814,(R Z3925 u96 96)⟩,⟨Z830,Z2055,(R u124 Z3083 124),Z4016⟩,⟨(R u85 Z1171 85),Z2335,Z3415,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4150,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2376,Z3522⟩,⟨(R u1 Z411 1),Z1599,Z2647,Z3826⟩,⟨Z647,(R u101 (R Z1904 u69 69) 101),Z2900,Z3950⟩,⟨Z943,Z2138,Z3188,Z4040⟩⟩,⟨⟨(R u1 Z92 1),(R u28 (R u27 Z1347 27) 28),Z2417,Z3620⟩,⟨Z488,Z1723,(R u114 Z2689 114),Z3876⟩,⟨Z749,Z1983,(R u57 Z2929 57),Z3982⟩,⟨(R Z1039 u92 92),Z2195,Z3245,(R Z4074 u96 96)⟩⟩,⟨⟨Z159,(R u85 Z1475 85),Z2477,Z3713⟩,⟨Z510,Z1775,(R Z2776 u50 50),Z3901⟩,⟨Z795,Z2030,(R u57 Z3010 57),Z4000⟩,⟨(R u85 Z1107 85),Z2241,Z3322,Z4095⟩⟩,⟨⟨Z187,Z1532,(R (R u114 Z2592 114) u122 122),Z3762⟩,⟨(R Z564 u91 91),Z1851,Z2829,Z3929⟩,⟨(R u21 (R u1 Z849 1) 21),Z2061,(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124),Z4021⟩,⟨Z1192,Z2345,Z3439,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4164,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1288,Z2383,Z3566⟩,⟨(R u65 Z449 65),(R u28 Z1623 28),Z2666,Z3830⟩,⟨(R Z669 u69 69),(R u101 Z1932 101),(R u57 Z2915 57),Z3961⟩,⟨Z959,Z2143,(R Z3205 u122 122),Z4045⟩⟩,⟨⟨(R u65 Z116 65),(R u28 (R u27 Z1395 27) 28),Z2429,Z3654⟩,⟨Z495,(R u114 Z1750 114),(R u124 Z2693 124),Z3881⟩,⟨Z773,(R u101 Z1995 101),(R u121 Z2938 121),(R Z3988 u96 96)⟩,⟨(R u85 Z1060 85),(R Z2218 u108 108),Z3260,Z4079⟩⟩,⟨⟨Z173,Z1496,(R Z2484 u108 108),Z3719⟩,⟨(R u27 Z522 27),Z1800,(R u114 Z2792 114),Z3909⟩,⟨Z804,Z2044,(R u57 (R u27 Z3014 27) 57),Z4006⟩,⟨Z1129,(R u101 Z2307 101),Z3331,Z4101⟩⟩,⟨⟨(R Z298 u69 69),Z1545,Z2604,Z3769⟩,⟨Z593,(R Z1866 u108 108),Z2855,Z3934⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2067 57),(R u57 Z3111 57),Z4025⟩,⟨Z1200,Z2359,Z3465,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4129,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1220,Z2368,Z3501⟩,⟨Z353,Z1563,Z2618,Z3789⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 (R Z1888 u5 5) 37),(R Z2881 u64 64),Z3940⟩,⟨Z923,(R u121 Z2096 121),(R u121 Z3144 121),Z4032⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1336 u92 92) u122 122),Z2389,Z3579⟩,⟨Z472,(R u37 (R u1 Z1677 1) 37),(R u124 Z2681 124),Z3854⟩,⟨Z684,(R u101 Z1937 101),(R u57 Z2922 57),Z3967⟩,⟨Z989,(R (R Z2169 u108 108) u122 122),(R Z3232 u64 64),(R Z4066 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u28 (R u27 Z1402 27) 28),(R Z2458 u64 64),Z3668⟩,⟨Z500,(R u114 Z1758 114),(R u101 (R u85 Z2736 85) 101),Z3886⟩,⟨Z785,Z2016,(R u121 Z2943 121),Z3993⟩,⟨(R u21 Z1078 21),Z2225,(R u124 Z3301 124),Z4084⟩⟩,⟨⟨Z179,Z1513,(R u114 Z2579 114),Z3737⟩,⟨Z539,Z1831,Z2811,Z3921⟩,⟨Z816,Z2051,(R u121 Z3036 121),Z4013⟩,⟨(R u85 Z1157 85),Z2329,Z3353,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1235,Z2372,Z3517⟩,⟨Z404,(R u27 Z1572 27),Z2641,Z3816⟩,⟨(R Z639 u5 5),(R u101 Z1894 101),Z2891,(R Z3946 u96 96)⟩,⟨(R u114 Z929 114),Z2112,(R Z3181 u64 64),Z4037⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1340 u92 92) u122 122),Z2394,Z3614⟩,⟨Z479,(R u101 (R u65 Z1703 65) 101),(R u114 Z2686 114),Z3873⟩,⟨Z724,(R u37 Z1960 37),(R u57 Z2926 57),Z3972⟩,⟨(R Z1036 u92 92),Z2192,(R Z3236 u64 64),(R Z4070 u96 96)⟩⟩,⟨⟨Z151,Z1447,Z2464,Z3708⟩,⟨Z504,Z1771,Z2753,Z3898⟩,⟨Z792,Z2025,(R u57 Z2953 57),Z3997⟩,⟨(R u21 Z1085 21),Z2232,Z3317,Z4090⟩⟩,⟨⟨Z184,Z1519,(R (R u114 Z2588 114) u122 122),Z3759⟩,⟨Z547,Z1843,Z2815,Z3926⟩,⟨(R u21 (R u1 Z836 1) 21),Z2056,(R u124 (R (R Z3099 u108 108) u122 122) 124),Z4017⟩,⟨Z1182,Z2340,Z3420,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4152,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u121 Z1268 121),Z2377,Z3524⟩,⟨(R u65 Z434 65),(R (R Z1601 u91 91) u96 96),Z2653,Z3827⟩,⟨Z648,(R u37 Z1907 37),Z2905,Z3951⟩,⟨(R u27 Z945 27),Z2139,Z3199,Z4041⟩⟩,⟨⟨(R u1 Z100 1),(R u28 (R u27 Z1349 27) 28),Z2420,Z3632⟩,⟨Z489,Z1727,(R u124 Z2690 124),Z3878⟩,⟨Z750,(R u101 Z1985 101),(R u121 Z2935 121),Z3983⟩,⟨(R Z1040 u92 92),Z2196,Z3246,(R Z4075 u96 96)⟩⟩,⟨⟨Z160,(R u85 Z1481 85),Z2481,Z3715⟩,⟨Z512,Z1782,(R Z2778 u50 50),(R Z3903 u96 96)⟩,⟨Z796,Z2031,(R u57 Z3011 57),Z4003⟩,⟨(R u85 Z1109 85),Z2276,Z3325,Z4096⟩⟩,⟨⟨Z188,Z1533,(R (R u114 Z2593 114) u122 122),Z3763⟩,⟨Z565,Z1854,Z2837,Z3930⟩,⟨(R u85 (R u65 Z862 65) 85),Z2062,(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124),Z4022⟩,⟨Z1195,Z2346,Z3447,Z4119⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,Z1294,Z2385,Z3569⟩,⟨Z455,(R Z1630 u64 64),(R u124 (R u114 Z2675 114) 124),Z3831⟩,⟨Z671,(R u101 Z1933 101),(R u57 Z2916 57),Z3962⟩,⟨Z968,(R (R Z2164 u108 108) u122 122),(R Z3206 u122 122),Z4046⟩⟩,⟨⟨(R u65 Z117 65),(R u28 (R u27 Z1396 27) 28),Z2432,Z3656⟩,⟨Z496,(R u114 Z1752 114),(R u37 (R u21 Z2710 21) 37),Z3882⟩,⟨Z775,(R u101 Z1996 101),(R u121 Z2939 121),Z3989⟩,⟨(R u85 Z1061 85),(R Z2219 u108 108),Z3263,Z4080⟩⟩,⟨⟨Z175,Z1500,(R Z2486 u108 108),Z3721⟩,⟨(R u27 Z528 27),Z1811,(R u114 Z2796 114),Z3914⟩,⟨Z807,Z2045,(R u57 (R u27 Z3015 27) 57),Z4007⟩,⟨(R u21 Z1131 21),(R u101 Z2310 101),Z3333,Z4102⟩⟩,⟨⟨Z300,(R Z1550 u96 96),Z2606,Z3774⟩,⟨(R Z612 u92 92),Z1867,Z2856,Z3935⟩,⟨Z883,(R u57 Z2070 57),(R u57 Z3112 57),Z4027⟩,⟨Z1201,Z2361,Z3467,Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4131,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1221,Z2369,Z3506⟩,⟨Z386,(R u27 Z1566 27),Z2619,Z3791⟩,⟨Z619,(R u101 Z1889 101),(R Z2883 u64 64),Z3942⟩,⟨(R u114 Z924 114),(R u121 Z2100 121),Z3158,Z4033⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1337 u92 92) u122 122),Z2390,Z3598⟩,⟨Z474,(R u37 (R u1 Z1678 1) 37),(R u124 Z2682 124),Z3861⟩,⟨Z694,(R u101 Z1939 101),(R u57 Z2923 57),Z3968⟩,⟨(R u28 Z994 28),Z2170,(R Z3233 u64 64),(R Z4067 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u28 Z1405 28),(R Z2459 u64 64),Z3670⟩,⟨Z501,Z1760,(R u101 (R u85 Z2742 85) 101),Z3895⟩,⟨Z786,Z2017,(R u121 Z2944 121),Z3994⟩,⟨(R u21 Z1080 21),Z2227,(R u124 Z3302 124),Z4085⟩⟩,⟨⟨Z181,Z1515,(R u114 Z2580 114),Z3739⟩,⟨Z542,Z1839,Z2812,Z3922⟩,⟨Z821,Z2052,(R u121 Z3037 121),Z4014⟩,⟨(R u85 Z1168 85),Z2330,Z3380,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 (R u27 Z1239 27) 57),Z2373,Z3519⟩,⟨Z405,Z1577,Z2642,Z3820⟩,⟨(R Z643 u5 5),(R u101 Z1895 101),Z2897,Z3947⟩,⟨Z930,Z2117,(R Z3182 u64 64),Z4038⟩⟩,⟨⟨Z87,(R u28 (R u27 Z1343 27) 28),Z2399,Z3618⟩,⟨Z480,(R u101 (R u65 Z1704 65) 101),(R u124 (R u114 Z2687 114) 124),Z3874⟩,⟨Z740,(R u37 Z1971 37),(R u57 Z2927 57),Z3977⟩,⟨(R Z1037 u92 92),Z2193,Z3237,(R Z4072 u96 96)⟩⟩,⟨⟨Z154,(R u21 Z1449 21),Z2469,Z3710⟩,⟨Z505,Z1773,Z2767,Z3899⟩,⟨Z793,Z2028,(R u57 Z2956 57),Z3998⟩,⟨(R u85 Z1104 85),Z2234,Z3318,Z4092⟩⟩,⟨⟨Z185,Z1520,(R (R u114 Z2589 114) u122 122),Z3760⟩,⟨Z551,Z1844,Z2823,Z3927⟩,⟨(R u21 (R u1 Z842 1) 21),Z2058,(R u124 (R (R Z3100 u92 92) u122 122) 124),(R Z4019 u96 96)⟩,⟨Z1189,Z2341,Z3424,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1271 121),Z2379,Z3525⟩,⟨(R u65 Z437 65),Z1609,Z2654,Z3828⟩,⟨Z654,(R u37 Z1908 37),Z2906,Z3957⟩,⟨(R u27 Z954 27),Z2140,Z3200,Z4043⟩⟩,⟨⟨(R u1 Z103 1),(R u27 Z1353 27),Z2425,Z3652⟩,⟨Z491,(R Z1735 u50 50),(R u124 Z2691 124),Z3879⟩,⟨Z771,(R u101 Z1986 101),(R u121 Z2936 121),Z3984⟩,⟨(R Z1041 u92 92),Z2213,Z3258,(R Z4077 u96 96)⟩⟩,⟨⟨Z162,(R u85 Z1487 85),(R Z2482 u108 108),Z3716⟩,⟨Z516,Z1785,(R u114 Z2790 114),Z3904⟩,⟨Z797,Z2042,(R u57 (R u27 Z3012 27) 57),Z4004⟩,⟨(R u85 Z1111 85),Z2299,Z3327,Z4099⟩⟩,⟨⟨Z190,Z1543,Z2594,Z3764⟩,⟨Z566,Z1856,Z2849,Z3931⟩,⟨(R u85 (R u65 Z868 65) 85),Z2063,Z3105,Z4023⟩,⟨Z1197,Z2348,Z3449,Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u28 Z1300 28),Z2386,Z3574⟩,⟨Z459,Z1659,(R u114 Z2676 114),Z3833⟩,⟨Z677,(R u101 Z1934 101),(R u57 Z2917 57),Z3963⟩,⟨Z969,(R (R Z2166 u108 108) u122 122),(R Z3207 u122 122),Z4048⟩⟩,⟨⟨(R u65 Z118 65),(R u28 (R u27 Z1397 27) 28),Z2434,Z3658⟩,⟨Z497,Z1753,(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨Z777,(R u101 Z1998 101),(R u121 Z2940 121),Z3990⟩,⟨(R u85 Z1066 85),(R Z2220 u108 108),(R u124 Z3291 124),Z4081⟩⟩,⟨⟨Z176,Z1504,(R Z2487 u108 108),Z3722⟩,⟨(R u27 Z531 27),Z1814,(R u114 Z2797 114),Z3918⟩,⟨Z808,Z2046,(R u124 (R u121 Z3026 121) 124),Z4008⟩,⟨(R u21 Z1144 21),(R u101 Z2311 101),Z3337,Z4103⟩⟩,⟨⟨Z309,Z1553,Z2610,Z3784⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1868 u108 108),Z2859,Z3936⟩,⟨(R Z908 u50 50),(R u57 Z2074 57),(R u57 Z3117 57),Z4028⟩,⟨Z1202,Z2362,Z3475,Z4126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2514247 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139100906021045) (lf 1099008067021586628) (lf 86871082516496)) (node (lf 12013707411) (lf 127007083520135) (lf 69826572574823) (lf 98967321215016)) (node (lf 123705863954585) (lf 123709085573321) (lf 8121147479) (lf 136353804124246)) (node (lf 11611185293) (lf 16846151899) (lf 17248952545) (lf 11611185293))) (node (node (lf 7231862348606289805445) (lf 17114325179) (lf 1044962122311188646) (lf 10201096216)) (node (lf 117108257235077) (lf 936859236700815496) (lf 9372022478413690945710) (lf 117659824472116)) (node (lf 29139809902597) (lf 14430150867) (lf 16980598971) (lf 16913358972)) (node (lf 1450033) (lf 139103322218709) (lf 3375413) (lf 1450033))) (node (node (lf 92919001325701) (lf 17248428193) (lf 132506789404841) (lf 98966515908636)) (node (lf 17044376608787) (lf 5436448781) (lf 1007715) (lf 15435874371)) (node (lf 15503532199) (lf 122609976631495) (lf 9335178535360133824700) (lf 15503532199)) (node (lf 12550840499) (lf 69825364418591) (lf 3318163) (lf 12550840499))) (node (node (lf 918820095555379332) (lf 11953832472922519257092) (lf 1925347) (lf 136350046027806)) (node (lf 1302559) (lf 16040714439) (lf 8121131061) (lf 131954818023496)) (node (lf 1044931881915957412) (lf 6510256201) (lf 17249067261) (lf 1044931881915957412)) (node (lf 12752142502) (lf 123710025212065) (lf 3449251) (lf 12752142502)))) (node (node (node (lf 1204359) (lf 16980091061) (lf 1099008066618687652) (lf 116557896908816)) (node (lf 29139004497941) (lf 7896134315035445444742) (lf 69826438291503) (lf 116559507521576)) (node (lf 123705863938201) (lf 123709085556937) (lf 2039929) (lf 15033262176)) (node (lf 8707709976289488437388) (lf 68725987057755) (lf 3416479) (lf 8707709976289488437388))) (node (node (lf 13355835527) (lf 12819226783) (lf 66528037642343) (lf 117657945423896)) (node (lf 117110136283269) (lf 1044949476249731208) (lf 13577312605488242360368) (lf 131953475846196)) (node (lf 99517145063557) (lf 14430134419) (lf 68726792364093) (lf 138555109113976)) (node (lf 132503030849705) (lf 139103322218653) (lf 3440955) (lf 132503030849705))) (node (node (lf 110511187435657) (lf 140750240481440) (lf 16175145161) (lf 117658213859356)) (node (lf 981886983952629915) (lf 14832738501) (lf 2056437) (lf 16107724912)) (node (lf 15503515783) (lf 14899929286) (lf 14093884496544902529086) (lf 15503515783)) (node (lf 1482805) (lf 140202833862871) (lf 3514795) (lf 1482805))) (node (node (lf 927837190414786694) (lf 117111478853765) (lf 16980517101) (lf 12080021539)) (node (lf 86441664369572614550765582) (lf 1712209) (lf 16980582645) (lf 117661971955796)) (node (lf 10994736881380318609442) (lf 5704851481) (lf 141304358904033) (lf 10994736881380318609442)) (node (lf 8120508441) (lf 123709890896033) (lf 3416479) (lf 8120508441)))) (node (node (node (lf 10000343173) (lf 139100905971885) (lf 108203214782563847118798886) (lf 131951059927056)) (node (lf 99516071190675) (lf 99135754491495030974873608) (lf 140203907735759) (lf 131952670539816)) (node (lf 123705863905425) (lf 132506252353737) (lf 16712106216) (lf 138553498501216)) (node (lf 91277957943850287122137102) (lf 68725718556701) (lf 3440925) (lf 91277957943850287122137102))) (node (node (lf 40134926082057) (lf 17114325151) (lf 66528037642313) (lf 15771828248)) (node (lf 7822230220957885309060) (lf 1794253) (lf 9445818464107210014928) (lf 13422362691)) (node (lf 11611185285) (lf 121510330785941) (lf 141304224768221) (lf 11611185285)) (node (lf 132503030833321) (lf 139103053652125) (lf 3424585) (lf 132503030833321))) (node (node (lf 7379454313395251101828) (lf 581699) (lf 15638012073) (lf 92369580261406)) (node (lf 33537051025421) (lf 14832738445) (lf 2056419) (lf 16913031292)) (node (lf 3288670247) (lf 8120885333) (lf 115457101795695841518534718) (lf 3288670247)) (node (lf 1098981675319574692) (lf 122610245099679) (lf 3424615) (lf 1098981675319574692))) (node (node (lf 114910844690577) (lf 7822338331541218279556) (lf 139104396091565) (lf 14362001443)) (node (lf 999903581552459918) (lf 62128917192781) (lf 2072821) (lf 131955623329876)) (node (lf 1532079) (lf 8120967193) (lf 141304224751841) (lf 1532079)) (node (lf 16845889723) (lf 1153045214564941984) (lf 3359103) (lf 16845889723)))) (node (node (node (lf 13221601413) (lf 69823216705567) (lf 128108608413863) (lf 86871619387416)) (node (lf 86321931657349) (lf 128106595147913) (lf 140203773452463) (lf 12080144436)) (node (lf 319523) (lf 8855378520966094717072) (lf 8389615675) (lf 136354877866086)) (node (lf 12819226791) (lf 139103053766869) (lf 3522857) (lf 12819226791))) (node (node (lf 110511187370119) (lf 12819243169) (lf 16712016103) (lf 139648178307096)) (node (lf 10268868744) (lf 1925327) (lf 9445818464106941382832) (lf 14362001475)) (node (lf 11745435815) (lf 1098995421161226388) (lf 9445872513900345131228) (lf 11745435815)) (node (lf 16174686377) (lf 69825498701911) (lf 3293515) (lf 16174686377))) (node (node (lf 42333143965709) (lf 1630403) (lf 136904835670185) (lf 116558836432926)) (node (lf 121506840682645) (lf 14966989007) (lf 1859763) (lf 117661166649416)) (node (lf 92919941079177) (lf 6510272537) (lf 1153061709118423230) (lf 92919941079177)) (node (lf 12752142502) (lf 9371954918371161129118) (lf 3457393) (lf 12752142502))) (node (node (lf 7674638256168252850316) (lf 127007486189767) (lf 15906480301) (lf 16107044899)) (node (lf 53328528793629) (lf 53331750363153) (lf 2007221) (lf 123159664394326)) (node (lf 12685025453) (lf 14832853203) (lf 17249050849) (lf 12685025453)) (node (lf 68723570810909) (lf 15235326117) (lf 3473791) (lf 68723570810909))))) (node (node (node (node (lf 1106053) (lf 139100906021021) (lf 1099008067021586596) (lf 92368640737296)) (node (lf 14161191059) (lf 127008023109831) (lf 62129856897071) (lf 11274838056)) (node (lf 15100813471) (lf 132505178595529) (lf 8523800679) (lf 138552827412566)) (node (lf 15906218149) (lf 14967070875) (lf 9482770506747171700960) (lf 15906218149))) (node (node (lf 11208302727) (lf 1564847) (lf 1071984270166769830) (lf 13087473688)) (node (lf 117110136316053) (lf 8560226109437932765320) (lf 1974385) (lf 123157382692916)) (node (lf 99517413531813) (lf 14698586323) (lf 17114816731) (lf 17047576702)) (node (lf 62125695688745) (lf 123709890928797) (lf 3391797) (lf 62125695688745))) (node (node (lf 110511187370117) (lf 104466222547104) (lf 136904835915977) (lf 10469531676)) (node (lf 32437673631771) (lf 14027432133) (lf 1007699) (lf 1925187)) (node (lf 127004935774343) (lf 122060220809414) (lf 9445872510601273245884) (lf 127004935774343)) (node (lf 12148170899) (lf 69825364353055) (lf 3375457) (lf 12148170899))) (node (node (lf 918828892453707908) (lf 117111747322053) (lf 2056427) (lf 138549069316126)) (node (lf 17044242358287) (lf 13893165199) (lf 8389566549) (lf 136352864600136)) (node (lf 1044928033423917192) (lf 8120967253) (lf 141304358969585) (lf 1044928033423917192)) (node (lf 3557105689) (lf 141302345490641) (lf 3187075) (lf 3557105689)))) (node (node (node (lf 1597575) (lf 12684992669) (lf 1099008067021340836) (lf 117657408552976)) (node (lf 46732801155093) (lf 8486430125394151096454) (lf 140203907735783) (lf 117659019165736)) (node (lf 10805813393) (lf 132505178579145) (lf 140754200461544) (lf 15772418144)) (node (lf 1433647) (lf 68725987057749) (lf 3547567) (lf 1433647))) (node (node (lf 13356032135) (lf 17114325167) (lf 62129454243913) (lf 123155503644696)) (node (lf 6641530511650192507012) (lf 12175328519692063703106) (lf 13577312604388730732592) (lf 136351522422836)) (node (lf 12148088997) (lf 14698569875) (lf 14020088513050675347548) (lf 139654620758136)) (node (lf 11879702673) (lf 139103053717709) (lf 3547567) (lf 11879702673))) (node (node (lf 110512261177481) (lf 140750106263712) (lf 16175145129) (lf 123155772080156)) (node (lf 981886983818403986) (lf 15906480325) (lf 2007267) (lf 16643981379)) (node (lf 1035923583082487942) (lf 122060220809414) (lf 14093884496544902398014) (lf 1035923583082487942)) (node (lf 4094074917) (lf 123710025162911) (lf 3539297) (lf 4094074917))) (node (node (lf 927837191354310790) (lf 13490495621) (lf 16175177933) (lf 1597475)) (node (lf 122608365609119) (lf 62128917192783) (lf 2040053) (lf 123159530176596)) (node (lf 1433773) (lf 8120868889) (lf 17249067249) (lf 1433773)) (node (lf 94905178124558541550665754) (lf 141302345474209) (lf 3441021) (lf 94905178124558541550665754)))) (node (node (node (lf 11074084997) (lf 139100905906333) (lf 108203214755541699262988326) (lf 136349106503696)) (node (lf 117108257235091) (lf 128106595147973) (lf 140203907735727) (lf 136350717116456)) (node (lf 15100813465) (lf 123709085524113) (lf 17181909224) (lf 139653010145376)) (node (lf 11879702695) (lf 123709890978005) (lf 3522845) (lf 11879702695))) (node (node (lf 84122371432583) (lf 12819341489) (lf 66528037642281) (lf 131951596797976)) (node (lf 1253401) (lf 1925325) (lf 9445818464107210014896) (lf 13423370312)) (node (lf 12148056197) (lf 1098999269653364932) (lf 141304224653533) (lf 12148056197)) (node (lf 11879686289) (lf 8265136760400524181660) (lf 3490121) (lf 11879686289))) (node (node (lf 1155085) (lf 680003) (lf 136905372803273) (lf 98966650126366)) (node (lf 85837127663781805736280084) (lf 15906480269) (lf 2056403) (lf 17046683715)) (node (lf 3288670245) (lf 5839167513) (lf 141304358756543) (lf 3288670245)) (node (lf 1098981675319574676) (lf 140202699579599) (lf 3457383) (lf 1098981675319574676))) (node (node (lf 6493974569610265067656) (lf 1630279) (lf 132507057627309) (lf 15033172003)) (node (lf 1318945) (lf 53331750395921) (lf 16980549845) (lf 136353669906516)) (node (lf 128655344124076) (lf 8120770585) (lf 17249050873) (lf 128655344124076)) (node (lf 1548349) (lf 1153045214564843680) (lf 3383707) (lf 1548349)))) (node (node (node (lf 11074183301) (lf 69823216607263) (lf 131407143297191) (lf 10200834072)) (node (lf 99516339658901) (lf 128106595131529) (lf 9372026984762366017742) (lf 13087703092)) (node (lf 417827) (lf 8855446076609906966672) (lf 8523833403) (lf 16108052592)) (node (lf 11745419407) (lf 121510733455517) (lf 3244331) (lf 11745419407))) (node (node (lf 110512261111943) (lf 17248542897) (lf 15638257865) (lf 86871887822876)) (node (lf 10738671752) (lf 1794243) (lf 9445818463007429755056) (lf 14362894422)) (node (lf 96218610196615) (lf 9003002017000365523092) (lf 9445872513900345131196) (lf 96218610196615)) (node (lf 8855234388183685070992) (lf 53332690001951) (lf 3178833) (lf 8855234388183685070992))) (node (node (lf 95118293082253) (lf 1728707) (lf 9150666052579047833768) (lf 117658348077086)) (node (lf 121506572181645) (lf 16040730831) (lf 1728691) (lf 123158724870216)) (node (lf 97318121824393) (lf 8120885321) (lf 1153061708313116862) (lf 97318121824393)) (node (lf 1556658) (lf 9371950412022486253726) (lf 3482023) (lf 1556658))) (node (node (lf 7674638256168252850312) (lf 113812943986823) (lf 139104127393965) (lf 16643981347)) (node (lf 53328528793617) (lf 62127843385361) (lf 16443416757) (lf 126458199326806)) (node (lf 11879686285) (lf 16846135515) (lf 141303956250849) (lf 11879686285)) (node (lf 12685107381) (lf 15906709701) (lf 3539327) (lf 12685107381))))) (node (node (node (node (lf 1204357) (lf 12685058221) (lf 1062977070576468132) (lf 9664225296)) (node (lf 945853788618653843) (lf 118211393151111) (lf 69826572574767) (lf 13087604776)) (node (lf 88521223381137) (lf 114912858284177) (lf 8523800663) (lf 139652339056726)) (node (lf 15906349229) (lf 9224371956933029675162) (lf 3187075) (lf 15906349229))) (node (node (lf 13355786375) (lf 1564831) (lf 1071983720075411622) (lf 109961363914776)) (node (lf 117108525670533) (lf 1044945627757707400) (lf 13577312605488510992464) (lf 126455917625396)) (node (lf 95119098552453) (lf 14295916691) (lf 17114816699) (lf 136355548954736)) (node (lf 62125695639569) (lf 139103322218701) (lf 3506485) (lf 62125695639569))) (node (node (lf 110512261111941) (lf 140750240579760) (lf 128108608430249) (lf 109961632350236)) (node (lf 50029859676187) (lf 14832771277) (lf 811059) (lf 1925315)) (node (lf 11745419399) (lf 14899929298) (lf 2089087) (lf 11745419399)) (node (lf 1532083) (lf 123710025195735) (lf 3408225) (lf 1532083))) (node (node (lf 17043571204103) (lf 13758963909) (lf 1941613) (lf 139648580960286)) (node (lf 52231030431771) (lf 16040845519) (lf 8389566517) (lf 138551887888456)) (node (lf 1044931881915957384) (lf 6510256153) (lf 141304358969569) (lf 1044931881915957384)) (node (lf 8120606761) (lf 123710025113761) (lf 3375485) (lf 8120606761)))) (node (node (node (lf 1597587) (lf 16980091053) (lf 1892455) (lf 123154966773776)) (node (lf 46732801187861) (lf 8486466157489704943750) (lf 132507192058063) (lf 123156577386536)) (node (lf 15100813469) (lf 132506252353741) (lf 140754200461544) (lf 131956428636256)) (node (lf 4228259887) (lf 53332555767837) (lf 3375377) (lf 4228259887))) (node (node (lf 1122313) (lf 17114325151) (lf 62129454243881) (lf 126454038577176)) (node (lf 7822230220957885309074) (lf 1695949) (lf 141303419347153) (lf 138550545711156)) (node (lf 11342749829) (lf 1744981) (lf 14020088513050675347516) (lf 139654889193596)) (node (lf 16174686383) (lf 121510330736797) (lf 3178821) (lf 16174686383))) (node (node (lf 110512261243017) (lf 1597507) (lf 16712016073) (lf 131951865233436)) (node (lf 981886983952621714) (lf 13758931085) (lf 2007251) (lf 16644595832)) (node (lf 1384489) (lf 6510272597) (lf 14093884496544365527102) (lf 1384489)) (node (lf 93091568025196665124454420) (lf 140202833862863) (lf 3359079) (lf 93091568025196665124454420))) (node (node (lf 82209907429036952849072136) (lf 14295867589) (lf 16175177901) (lf 13422362659)) (node (lf 855771900802187406) (lf 53331750412305) (lf 16712114389) (lf 126458065109076)) (node (lf 1532077) (lf 8120967241) (lf 17249067233) (lf 1532077)) (node (lf 12819341499) (lf 1153045214564942032) (lf 3473789) (lf 12819341499)))) (node (node (node (lf 13221568645) (lf 9298010295745849426076) (lf 108203214782563847118569510) (lf 139647641436176)) (node (lf 117108525670547) (lf 110514274869385) (lf 132507191861423) (lf 138549740404776)) (node (lf 15100813457) (lf 132505178546321) (lf 2056315) (lf 15772467302)) (node (lf 12819243183) (lf 139103322218715) (lf 3440927) (lf 12819243183))) (node (node (lf 110510650499207) (lf 12819341473) (lf 62129453998121) (lf 136349643374616)) (node (lf 88520954912905) (lf 1695939) (lf 8892402629997261095088) (lf 14227767363)) (node (lf 810742502202318980) (lf 990909030104334484) (lf 141304224522429) (lf 810742502202318980)) (node (lf 16174686381) (lf 9298167940976811278492) (lf 3539273) (lf 16174686381))) (node (node (lf 15944059559941) (lf 811075) (lf 136905372803241) (lf 10603749406)) (node (lf 85837127663781805736230924) (lf 1695823) (lf 2056371) (lf 17047249022)) (node (lf 89464347790445215167578120) (lf 6510272585) (lf 1153061709118554334) (lf 89464347790445215167578120)) (node (lf 1098977826827436180) (lf 122609976598687) (lf 3375473) (lf 1098977826827436180))) (node (node (lf 7674566190327676371080) (lf 56630687899719) (lf 16980484301) (lf 15435874339)) (node (lf 18144022470681) (lf 62127843418129) (lf 16980549813) (lf 138552693194836)) (node (lf 1417261) (lf 1794139) (lf 141304224686305) (lf 1417261)) (node (lf 68723570860085) (lf 1153045214430625952) (lf 3408255) (lf 68723570860085)))) (node (node (node (lf 13221666949) (lf 1564859) (lf 1071984270166999238) (lf 92369177608216)) (node (lf 117108525703317) (lf 128107132035209) (lf 8855513644349823500462) (lf 109963242962996)) (node (lf 811043) (lf 1728595) (lf 17114833147) (lf 16643981419)) (node (lf 16040452263) (lf 139103053766813) (lf 3309867) (lf 16040452263))) (node (node (lf 84122371432581) (lf 17248542881) (lf 15638257833) (lf 10469269532)) (node (lf 87971199090824) (lf 1925339) (lf 1007735) (lf 15033172035)) (node (lf 127005338443943) (lf 1098999269653250196) (lf 9445872513900345000124) (lf 127005338443943)) (node (lf 1466419) (lf 69825498701903) (lf 3391829) (lf 1466419))) (node (node (lf 112711552868493) (lf 1859779) (lf 1941739) (lf 123155906297886)) (node (lf 8117414157133615939724) (lf 14027448463) (lf 1126034062429536434) (lf 126457259802696)) (node (lf 97318121808009) (lf 5839069209) (lf 1148555359906676926) (lf 97318121808009)) (node (lf 1458342) (lf 1843297) (lf 3391859) (lf 1458342))) (node (node (lf 7674638256168252833928) (lf 127008023060679) (lf 9298240007368015970476) (lf 16912449571)) (node (lf 53328528777233) (lf 62128917192721) (lf 8523817079) (lf 15772336214)) (node (lf 15906250925) (lf 14832853147) (lf 17249018097) (lf 15906250925)) (node (lf 12685107357) (lf 15637979301) (lf 83572547584016) (lf 12685107357))))) (node (node (node (node (lf 1597573) (lf 12685058205) (lf 1099005867595432100) (lf 109960827043856)) (node (lf 1220629) (lf 127008023044231) (lf 69826438291535) (lf 109962437656616)) (node (lf 10805813401) (lf 132506252353743) (lf 7986798679) (lf 126458870415456)) (node (lf 15906218125) (lf 1810525) (lf 3227907) (lf 15906218125))) (node (node (lf 11208351879) (lf 2089151) (lf 1908841) (lf 116558433779736)) (node (lf 117110136348821) (lf 1044949476249747592) (lf 13577312605488510992432) (lf 15772057652)) (node (lf 11611218085) (lf 14698602707) (lf 2072701) (lf 139654083887216)) (node (lf 11879702697) (lf 123709890863261) (lf 3522869) (lf 11879702697))) (node (node (lf 92919001391241) (lf 140750240579744) (lf 16712081641) (lf 116558702215196)) (node (lf 120407060603027) (lf 15906513101) (lf 111830139851395718072385586) (lf 16107044931)) (node (lf 15503581351) (lf 14430126278) (lf 14093884496544902529118) (lf 15503581351)) (node (lf 1466515) (lf 123710025162959) (lf 3473761) (lf 1466515))) (node (node (lf 25840603766799) (lf 14295834821) (lf 68727060930605) (lf 11274616867)) (node (lf 86441664369572614550798358) (lf 14966972559) (lf 7852433461) (lf 139651399532616)) (node (lf 1044931881915941000) (lf 8120868937) (lf 17249067257) (lf 1044931881915941000)) (node (lf 8120606745) (lf 141302345490593) (lf 3391869) (lf 8120606745)))) (node (node (node (lf 106662426886276) (lf 16980091037) (lf 108203214782563847118798918) (lf 15771762704)) (node (lf 86321931657363) (lf 1646665) (lf 132507192058031) (lf 15771959336)) (node (lf 10805780625) (lf 123709085556881) (lf 17181909236) (lf 136354475212896)) (node (lf 7449485359) (lf 68725987057693) (lf 3440913) (lf 7449485359))) (node (node (lf 40134926016521) (lf 17114325167) (lf 66527500755017) (lf 10201423896)) (node (lf 7822230220957683957892) (lf 1679555) (lf 132507057660081) (lf 139650057355316)) (node (lf 12148121765) (lf 102762974726246480931749908) (lf 14020088513050675216444) (lf 12148121765)) (node (lf 11879686313) (lf 139103053717661) (lf 3375433) (lf 11879686313))) (node (node (lf 6198790635083801870468) (lf 565315) (lf 16712016041) (lf 136349911810076)) (node (lf 1286173) (lf 15906611405) (lf 2007219) (lf 16912449603)) (node (lf 2751782949) (lf 5839167561) (lf 14093884494345342271550) (lf 2751782949)) (node (lf 846776247694688404) (lf 140202699612375) (lf 3408231) (lf 846776247694688404))) (node (node (lf 82209907429036952849055752) (lf 14295801989) (lf 139104396091597) (lf 14227767331)) (node (lf 999903581619609754) (lf 62127843434513) (lf 16712114357) (lf 15772319828)) (node (lf 1925293) (lf 6510157849) (lf 141304224751857) (lf 1925293)) (node (lf 12685107379) (lf 1013431976714698912) (lf 3539325) (lf 12685107379)))) (node (node (node (lf 10000375941) (lf 1564735) (lf 131407277777063) (lf 85772107743256)) (node (lf 117110136283283) (lf 114912455614601) (lf 140203773452495) (lf 139649252048936)) (node (lf 303139) (lf 8855446076609906966728) (lf 8523849851) (lf 131956831289446)) (node (lf 16040468655) (lf 123709890977949) (lf 3408169) (lf 16040468655))) (node (node (lf 92919001325703) (lf 17248542909) (lf 16175145191) (lf 138548666662936)) (node (lf 10738671764) (lf 1794255) (lf 9445818464107209818288) (lf 14228676692)) (node (lf 1368103) (lf 1098999269653364884) (lf 139104127525053) (lf 1368103)) (node (lf 11879653521) (lf 1826911) (lf 3162443) (lf 11879653521))) (node (node (lf 24740957921293) (lf 1614019) (lf 132506789159081) (lf 109961766567966)) (node (lf 88521223348365) (lf 14027448519) (lf 1859795) (lf 116561655005256)) (node (lf 97318121824421) (lf 8120967255) (lf 1153061709118554302) (lf 97318121824421)) (node (lf 1098981675319459988) (lf 140202699579551) (lf 3408241) (lf 1098981675319459988))) (node (node (lf 7674638247921714299016) (lf 118211393167559) (lf 16980484269) (lf 1925155)) (node (lf 18144022470673) (lf 62128917192777) (lf 2007253) (lf 139652204838996)) (node (lf 11879686309) (lf 14967087323) (lf 17249050865) (lf 11879686309)) (node (lf 68723570810925) (lf 1892579) (lf 3441023) (lf 68723570810925)))) (node (node (node (lf 13221798021) (lf 12819325087) (lf 1071984270166999206) (lf 98966247473176)) (node (lf 99516071190661) (lf 1044949476249747652) (lf 9372026984762365821102) (lf 116560312827956)) (node (lf 1351717) (lf 5839167571) (lf 16980599003) (lf 16644923512)) (node (lf 16040583343) (lf 123709890928845) (lf 3440943) (lf 16040583343))) (node (node (lf 110510650499205) (lf 17248526497) (lf 132506789404873) (lf 92369446043676)) (node (lf 1269787) (lf 1053962173398220994) (lf 974931) (lf 15033983072)) (node (lf 11342766215) (lf 1761367) (lf 9445872513899808129212) (lf 11342766215)) (node (lf 1482931) (lf 69825498701855) (lf 3424597) (lf 1482931))) (node (node (lf 112711552966797) (lf 1613893) (lf 1958123) (lf 131951999451166)) (node (lf 8117414157133615890572) (lf 14966972615) (lf 8389599349) (lf 15772221512)) (node (lf 792726454291169416) (lf 8120885273) (lf 141304359002353) (lf 792726454291169416)) (node (lf 1556646) (lf 12986944728738600452128) (lf 3252619) (lf 1556646))) (node (node (lf 10403094675) (lf 118210990497927) (lf 1957999) (lf 17046683683)) (node (lf 10805829785) (lf 101553901283135817486237712) (lf 8121147495) (lf 131955757547606)) (node (lf 12684992677) (lf 14967070931) (lf 17249018081) (lf 12684992677)) (node (lf 16980091067) (lf 15906414757) (lf 85771570872336) (lf 16980091067))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cbe1b683630dad 0x1cc637483570dd5 0x1cc41b183510df1 0xcc01e800e8e63) (w 0x73c26781d68e67 0x1cd60df81da839f 0x5ca39bc5170a95 0x152a110c2210456)) (q (w 0x3a25fc4bf0986 0x14fa39cc0390086 0x74a29fc5430992 0xf4c1a14543840e) (w 0x1cf62f485e68e77 0x6740f0473f8b8a 0x1014265840a8e83 0x102e26c841e880b))) (q (q (w 0x15523a1c4810a91 0x11a429c474589a6 0xcd23a3c4f30a3e 0x14e219ac33d099a) (w 0x3a19ec4f30a3a 0x17c23a4c091013e 0x1d362f2874b8be6 0xf043a7c52f0a96)) (q (w 0xd223a8c5170a0a 0xce23a9c3c704ee 0x175a3aac0a904d2 0x129429585d78e7a) (w 0x1d6608080ba8eaf 0x87e10f822902e5 0x14f2114c0ff0175 0xcda3adc51d0ac2)))) (q (q (q (w 0x15cc396475d8146 0x3fc32e475f8ace 0x13b428547618226 0x1d8e2b683f08a17) (w 0x1d7c39485610e55 0x1d9611881de8ebf 0x16f23b3c23103b5 0x114420047698bd2)) (q (w 0x1db60a084208ed7 0x9f4210476f84fa 0x1dce13e83468ee3 0x16fa3bac4e90a1d) (w 0x98c19947778bc2 0x1dee28e853a8ef3 0x1d723bec27f0691 0x114c289475d89f6))) (q (q (w 0x190405186468eff 0x1e060d781728c83 0x1a723c1c2630669 0x17523c2c6d70146) (w 0x116428847878be6 0x13a427986f28f13 0x16742e085b88f17 0x7722cec1690556)) (q (w 0x9fc00745b9827e 0x13d4104853c8b83 0x144426683468f1b 0x89c0ed478f84fe) (w 0x1e4e09f81de8f23 0x5ca3cac1c703b5 0x27434f47978a42 0xcda320c6410136))))) (q (q (q (q (w 0x74a3ccc3af09e6 0xb0c153479b837e 0x5dc0b9479d854a 0x168e2f485a28f3f) (w 0x77a3d0c6cd001d 0xe2c31b47a38272 0x1e9e08986a28f4b 0x1baa2e0c2590b81)) (q (w 0x44c37c47a98226 0x1eb61f3853c8f57 0xafa3d7c3c50ef9 0x17323d8c39f0726) (w 0x136c0ee45cd8be6 0x1ed611e81da8f67 0xafa3c3c7870be1 0xfd416f83770592))) (q (q (w 0x31c1c247b787e6 0x6e412440c78656 0x1ee61c780d48657 0x14423ddc38f0a5d) (w 0xeb43c147bd89da 0x1f0613383388f7f 0x14ba3e1c0490175 0xd8437a47c5870e)) (q (w 0xd8434f47c78dca 0x13723e5c69d0f93 0xd8431345318a62 0x13ac28847cd8c4a) (w 0x1a1c1b086888f9f 0x1f4e04c80bc8fa3 0x2ec05b808f0e71 0x1f5e13384068fab)))) (q (q (q (w 0x161a3ecc5e10b61 0x6000859b0bbe 0x1004203818308f9 0x5f40c181668b0f) (w 0x179c297459b88fa 0x6fc0ea45898b12 0x179e23a84008bbf 0x80e101821302e5)) (q (w 0x16dc2c285ad04c1 0x7140b942138556 0x161639a861e84c3 0xafa2d6c21d048d) (w 0x12e425982d708e6 0x14940b947db84b2 0x1f7e27584008fbb 0x1f860cc81930489))) (q (q (w 0x9860a3826103b5 0x16623f1c1bf03a1 0x4f40b945998b16 0x162e2c585a6827b) (w 0x1f8a000c00102d1 0x7ec0b94169825e 0x17662ed85d88b4f 0x5fc0e947e58b8e)) (q (w 0x1fa62b9850c8fcf 0x1fae17b82fd0c0d 0x1f723f6c4770805 0x89439a47dd88c6) (w 0x1fc628e85568fdf 0x1fce0438387066d 0x15723fac26f080d 0x133c0ed47f78462)))))) (q (q (q (q (q (w 0x1fee02d80788ff3 0xcd203cc1b300f1 0x99c15447fd84de 0x200613383328fff) (w 0x200e34583b90d2d 0x14b2402c3210689 0x1a20fbc46703ee 0x13bc28840698336)) (q (w 0x169e10285a688cf 0x129a403c13303a9 0x12140d185470f0e 0x202e19083389013) (w 0x203625c82c70965 0x144a0cdc19b00d5 0x1134288480f889a 0x53c209481189d6))) (q (q (w 0x20562bf850e9027 0x205e2d3816902e5 0x205240cc1bf03b9 0x6ac2d3481b89d6) (w 0x143a40ec249048e 0x5dc0e8481f89de 0x20860be853b09aa 0x762411c4810a8d)) (q (w 0x3142ce4825837e 0x1e1c25448278186 0x20ae09781729053 0x151a416c21d0446) (w 0x2064355482f9052 0x20c60f481e31036 0x143a419c5e10bed 0x20de2bf883589da)))) (q (q (q (w 0x205a41cc3f70841 0x205e39a8199043a 0xd1a2ccc59902a9 0x1c7c40b483b8652) (w 0x105c25d48178d56 0xf242ac4417896e 0x13e440b483d844e 0x7a40f1881b0d56)) (q (w 0xd4c37948179062 0x20fe21c850c9063 0x7f60fe820b02e5 0x82e0ed84cf0a1d) (w 0x772420c2270e69 0x88c39a48438056 0x211e170849e908b 0x1672424c18101bd))) (q (q (w 0x143a244c4870912 0xfdc20f484b89d6 0x213e2218510909b 0x76c428c1990295) (w 0x2ea429c4db0f66 0x210c42848558046 0x21461a381dd03b6 0x2ec05c8109015d)) (q (w 0x52c00480030046 0x215e0ee81db0332 0x924125822303f9 0x5cc0fe85ac90b3) (w 0x16b642c81b5035a 0x77a42dc8450b4d 0xe44297485d8326 0x218622686e690bf))))) (q (q (q (q (w 0x20ba419c8330ba1 0x176c2e9482f8a2e 0x39607280d28ba7 0x176e18383c707e5) (w 0x218e1e2839707e1 0x1d423e9c0430fa5 0x2432c1f90722 0x30c060806500ce)) (q (w 0x607b80e701d2 0x1961a3841903b9 0x30605d8011016d 0x922061c4390f9d) (w 0x6d40b944198326 0x91c125821d0446 0x21a60a381d890cf 0x79430f863110b5))) (q (q (w 0x7942c2486b8c6a 0x13e40b445858446 0x1614318821d02e6 0x3a2c2c1e50c3e) (w 0xd141a480831086 0x18d4435858490db 0x20f62b6883c8b0b 0x79430f85850e69)) (q (w 0x161640d88170c6a 0x7c440bc4690a75 0x1d2642a874883e3 0x5dc0b9886b8d8a) (w 0x44c3cd87e30496 0x1b143a480b690df 0x1d26089886f0b4e 0x21be37884810dd9)))) (q (q (q (w 0x1e6c3f1886b1055 0x66410e8749046e 0x1d2640c81130e6a 0x10823cfc1950f3d) (w 0x7043cf4819804a 0x75e12581d303ae 0x752415c0a30671 0xfd2435c4cb09b2)) (q (w 0x15c4134871858e 0x15e07b80d301aa 0x1022439c3c90691 0x10640ec487582fa) (w 0x13e43a444198446 0x21de0a481dc8e93 0x21e639381a50c29 0x1982403c4f9100d))) (q (q (w 0x21140b9487b8ea2 0x772100c2110402 0xa04153487d8046 0x1f9e3f381d490ff) (w 0x129a440c3c90689 0x85c0ec44a78902 0x22163ee85569107 0x221e30481a50de1)) (q (w 0x2226188843f054d 0x181a445c35d0dc5 0x1612303c6e1034a 0xff419a47498e92) (w 0x17421fec5110bbe 0x217412445d18bc2 0x7140ed45df8446 0x1ce41ad878490bb))))))) (q (q (q (q (q (q (w 0x1a6c05b80bb0126 0x8c007488d8d3e 0x1e9c1a8888c911f 0x22360f2874907ba) (w 0x224610681ff02e5 0x71c1a38025001d 0x304447489389b6 0xc3c03c488f8176)) (q (w 0x9f402ec05100ba 0x20ec0a582bf0336 0x8c1e283c702e6 0x89410e8223111e) (w 0x224c0ed81dd10da 0x1e605b80bb0182 0x1a6c353888d0d42 0x5341ee81e50f4e))) (q (q (w 0x109438c419b8e92 0x5ac0b88214861f 0x8740c28172884b 0x223612484b710db) (w 0x21ea449c3f70839 0x71c0ed8217044a 0x7cc1968391015e 0x1ca427281fd0c9e)) (q (w 0x1aac38f85df1122 0x225608980c1016e 0x169400081210399 0x16cc2f085c90b2a) (w 0x10dc38c41218b62 0x97c148840304ea 0x1b8c1fa833305d2 0xfcc172888c912f)))) (q (q (q (w 0x7ac244488d860e 0x1bc036805901c6 0x16942a881cd02a6 0x17242c785a90bee) (w 0x16c42d981210bc2 0x109c21b88970e32 0xf6c17483750806 0x22343d883f107ea)) (q (w 0x19ec36586cd0e3a 0x7cc2828545067e 0x2244394851709ca 0x193c33080f70782) (w 0x1d24355871f03fa 0x11fc240830e80db 0x694090c2fb105e 0x6140368725086a))) (q (q (w 0x5cc1e0817502fe 0x6f426784d90cc2 0x85c112821d0466 0x1ecc01286130dc6) (w 0x1ccc39c81df03ba 0x1bcc049888f001e 0x304043802d112a 0x141436680b70176)) (q (w 0x44c2ef88910e52 0x1b60cd87490e3e 0x5e60bc81c50429 0x165406a80550001) (w 0xa7a000c0f70b22 0xcbc0f5c25f0876 0x209a119c4e70b7e 0x344033806f05ea))))) (q (q (q (q (w 0x165400080e701d2 0x642000c0f70b1e 0x38c02c8827090a 0x19e07b80d301aa) (w 0x165c0aa84271125 0x7ac19785bd0bd2 0x167c00080670396 0xb9411985e10b22)) (q (w 0x9e4180813707e6 0xb5402881dd10ae 0x139c18f8009038e 0x1bcc057864f057e) (w 0xe841d483a5072a 0x1c740a6853f070e 0x68433d86cb0d9a 0xf044338725042e))) (q (q (w 0x5f40ba82250cc2 0x8740b981b30c26 0x92c38f85df048e 0x2dc04380c100da) (w 0x1aac08980bb005a 0x2192000c19b0e92 0xd3c371406789ca 0x19c32787d501a3)) (q (w 0x439486cd01c7 0x91c10b82250cc2 0x1d24355811300da 0x10d409040e78336) (w 0x77401286e309b2 0x24c447800f0e72 0x439480e70de6 0x1b3405b80bb0182)))) (q (q (q (w 0x219c39281a10a0a 0x184c11286610782 0x91c10e81730366 0x1b4125871f0bbe) (w 0x5e2000c19b0226 0x9240ed81fd1122 0x43958227048e 0x1d24089871f0bbe)) (q (w 0x71c44740018336 0x38a036c1db03be 0x38e366806d042e 0x119408f80530311) (w 0xbec29681cd00de 0x7e407b81bd034a 0x193c0ee86130dc6 0x27444787330e72))) (q (q (w 0x168407186f30126 0x17c42f985e50b1a 0x19840b983c10a96 0x87411182370476) (w 0xb40368217044a 0x1c7c05b80bb010e 0x141428b84e50d9a 0x15b439487250e56)) (q (w 0x44c00085790b02 0x60cd87490d56 0x20ba029c0150671 0x1c02036c1a505f6) (w 0x1b34089800100f2 0x60cd814d0e3e 0x2037c06510a1 0x145c2a440019036)))))) (q (q (q (q (q (w 0x187c0f486aa80f3 0x7940f1863481c7 0x1612071c0e301cf 0xa0444440018002) (w 0x156424987dc81d3 0x117429d41218ab6 0x91c0e981d709aa 0x117c25041558412)) (q (w 0x64622f849a82f3 0x12720cdc2590519 0x96414541cb88be 0x7ae12c828883af) (w 0x127a119c25704e1 0x117423e427188be 0xa2e22f88468513 0x150a146c57b0efd))) (q (q (w 0x13dc3eb430f8136 0xe9627887ec863f 0x20aa1d4c4f70fe9 0x140c3a143db89f6) (w 0x846108882088bf 0x1f6a23ec2570f6d 0x11742cd416f82de 0xaae2db82aa88ff)) (q (w 0x12262f485dd098d 0xaaa24dc5ab0b25 0x1b1400742ab8bc6 0xad615a800e893b) (w 0x3a12dc25b001d 0x19ac007425784ae 0x936126800e893f 0x3a12cc259001d)))) (q (q (q (w 0xabc007425d84ba 0xaee15d800e855f 0x3a250c685001d 0x1adc00744c78d66) (w 0x1546368800e8a87 0x3a2c2c6d5001d 0x1aec007458d8d92 0x1646311800e8b1f)) (q (w 0x3a2c9c6bf001d 0x3415f400f8d36 0x1e00382be801b 0x842005c00b057d) (w 0x9840ef421189ea 0x3a601c80e884c3 0xafe18884490ffd 0x1c005800d0f41))) (q (q (w 0x9ac15445958e3e 0x7522cbc4490622 0x76a2cdc12b0386 0x284250459f8442) (w 0x115c15345a58126 0xd6c36b45a98622 0x120435245ab86a2 0x4fc12d45b18d52)) (q (w 0x88c12445b38f66 0x16f61b286f28b6f 0x14fc29e817d0f2d 0x172628e85588b7f) (w 0x6ae0d981ab02e5 0x2120d9c4d3068d 0x76a2eec1c30652 0xf3c2ca45df844a))))) (q (q (q (q (w 0xf5c11685c88bc3 0x9ec150422d8ac2 0x178e13b873a87af 0x16522f4c3ab0ef1) (w 0x16122f8c3d507a2 0x17ce39180070016 0x1292311c5610b91 0x8642a5466b88ca)) (q (w 0x90c11385828433 0x13ec3aa46858496 0x6340c785488d37 0x63e2b0877a831b) (w 0xaae17f82ab0b75 0x89c12282050241 0x8243cd42ff8ad6 0x8243f1454989ea))) (q (q (w 0xc8419b45bb89ea 0x1ade13e841c8d67 0x95a35dc3210675 0xc843b946bf803e) (w 0x108e24584228d8b 0xed2364c2170a95 0x962366c3390592 0xa4c19c46d1801a)) (q (w 0x123c0a3841e8dab 0xbfc0da8120891f 0x163a17fc56b044e 0x1bf400680070016) (w 0x1ce6268855c8e67 0x1d2627d80970f81 0xd1a3aac27f068d 0x1dee13f87798642)))) (q (q (q (w 0x12f62a784bd0a99 0x17c41a4454d9066 0x15ac11081208a9f 0x6b411088848be3) (w 0xd0a3cbc56b036a 0x9f415347458e8a 0xc2c2ca47b1887e 0x148429d47b78606)) (q (w 0x1f5e238853a8fab 0x17ca3edc00b0d7d 0xc5a2f9c723001a 0x6b40b9431785ae) (w 0x42c12547dd836a 0x1fd614383468fdb 0x1b4613b827f0da1 0xf7a3ffc09704b1))) (q (q (w 0x208625587e58fca 0xa7a413c3210d35 0xce2415c2a7002a 0x67c0e54847812e) (w 0x2216194825a90cb 0x155a444c2e907bd 0xeac19e488d8926 0xdbc371446f88de)) (q (w 0x4e40ec488f86e2 0x225e1e78342912b 0xfca44cc57d0a25 0x145c3ab489b8602) (w 0x15c43ba489d8902 0x15962b2850e8eeb 0x5c16880db00c5 0x5e03a807b02f6)))))))) (q (q (q (q (q (q (q (w 0xce2031c2df0335 0xe4250407589da 0x2dc05d809102f7 0x6ec0f8817285a3) (w 0x82412581950422 0x215a0f8c4f10d1e 0x134426a84030876 0x5dc2df853b0742)) (q (w 0x22440b9824b08ee 0x13c40f88223043a 0x7c634785790f86 0x2dc05d808f02f5) (w 0x9f441d417b8fa6 0x19c34588510fa7 0x16940e380830d12 0x2dc05d80390942))) (q (q (w 0x19e0bd863f0182 0x5ee10b82270d2e 0xb44021809f0179 0x7c434a817b0d02) (w 0x13d40aa417b8ca2 0xe43ca84a082ab 0x5ee0bd80c10176 0x77c07782e700d1)) (q (w 0x128403f822501da 0x2dc05d80390092 0x2142024c17b0182 0xf843d640698ee6) (w 0x126089804881db 0xcd20bdc0230941 0x942d241f18742 0xc8405b80bb068e)))) (q (q (q (w 0x22443ee85b685a3 0x1a2a173c86703fe 0x15fc28944f580de 0x227e08980ba8f5b) (w 0x1a4c02483670d0d 0x122c3cb48a19036 0x7be0f781da8f2f 0xf1c451c02503ad)) (q (w 0x5ea452c345068e 0x3040ed81df038e 0x2066011881882f7 0x1d12453c46b0975) (w 0x1a2a3a2c2d705b6 0x1a4c024868706b6 0x2284344811305a2 0x1264508689106e))) (q (q (w 0x1a1a450c5670a1d 0x2ec01c88a986aa 0x12434682d10d16 0x1ef2168c0b70b4a) (w 0x1a1c05c80750536 0x22ae024868d06aa 0x14bc39fc73f07bd 0x139428b81f905fa)) (q (w 0x18fc30186950d22 0x43c2b9857d0d2e 0x22b607988a1020e 0x22be0ee80230171) (w 0x22ac26d83250942 0xb7c1bb800c9157 0xd1c1a2802504b2 0xc8403a82c90172))))) (q (q (q (q (w 0x1a3c455868b0d66 0xedc40248ab89da 0x1a3422688a89163 0x2e2454c7bd0092) (w 0x1a2c1908075002a 0x20d2454c8ab1152 0x13b4024868d115a 0xadc06548ab85a2)) (q (w 0x5242ae80f10396 0x13540e28027028a 0x158c3b382310eca 0x200c1dd86510a1e) (w 0x1a341db88b10d16 0x24c2d284ed0092 0x143a013c8a9013a 0x3c627680cb8ae6))) (q (q (w 0x1a34455838f0d2a 0x22a404e863f0092 0x169436a4027804e 0x1a2c3438755068e) (w 0x1a2a0a2c35706da 0x514118c32106ae 0x133c1ab84f4828b 0x136c0ed44f5899a)) (q (w 0x51627a81448ac7 0x128227ac4770a75 0x16940e3833904d2 0x1a2c343875503b6) (w 0x1fe42d2c35706da 0x1fe411885a48dab 0x145c2c485f48b4b 0x16261c781f90e6e)))) (q (q (q (w 0xbf434884710975 0x145427a469185d2 0xf7c2e1874b0a96 0x138427e85890d2a) (w 0xe1c23b853e8a97 0x1a5427986910a96 0x1a5c27e83bf0b12 0x88c10e822702e6)) (q (w 0x169410b82350472 0x3fc32881450d1e 0x41c31f810f0c06 0x3cc013869309c2) (w 0x516024868d05a2 0x8c40a2823d0da9 0x1a3416880270d26 0x5ec05d40278092))) (q (q (w 0x1241b1868c828b 0x8c6013817b8d12 0xb9a168c5610fe1 0xedc45642e78aee) (w 0xd343458145068a 0x82c27581db09b6 0x13a406541458716 0x1a4c0a286950197)) (q (w 0x1a24024868d0462 0x110c4284145804e 0x1a241a687d10d16 0x143c26784cd0a26) (w 0x82e024868d004e 0x82c11e80670fa1 0x12434680cb0d2a 0x89c34b8217004e)))))) (q (q (q (q (q (w 0x19e0a282250ca2 0x1a3403383630d25 0x9e01386890092 0xd1a033c4470a21) (w 0x13ac45041458f66 0x8c601c825a8417 0x2da187c4f9061d 0x26e04d8443820e)) (q (w 0xd14270c2df03ad 0x1696194854b868e 0x119a301c4810979 0x5ec34987d1089a) (w 0x9c34080490d1a 0x1a04347820082f7 0xffc1ed4201804e 0x73c26a84db0a76))) (q (q (w 0x13ec051820103a6 0x806013868102f6 0x5ec27d80a30f35 0x1afa31fc0270d02) (w 0x136c19281d5115e 0x18fc29a875d066a 0x5ec27d80a30402 0x2da100c0270d02)) (q (w 0x136c0e9823f847e 0x137229ac4fb0146 0x28c0df81d507f2 0xb241da837b09f6) (w 0x124100809b07b6 0x1a040bd85350eba 0xdb4349409b804e 0x5ec27d809b0a1e)))) (q (q (q (w 0x12434680270d02 0x26e01c80b88093 0x28c34d87490942 0x1a1c013868102f6) (w 0x4c05c42018092 0xc940ea809b0942 0x124343820109b6 0x1a040bd80a309f6)) (q (w 0x13ec0e94027804e 0x26e20581d88093 0x77a0bdc4d503b5 0xfdc20141d3833a) (w 0xfe60cf87408403 0xcd229ac0a9100d 0x159c41a463f84ce 0x1a4641687348ca3))) (q (q (w 0x9c30e83710d25 0x1d0628188228dab 0x1a24343844d0f79 0x9c30e836506de) (w 0x1e1c25246d58daa 0xcca3a4c4810e82 0x136c1a2475d8642 0x1a3c42d476583b6)) (q (w 0x1e1e1d0853e8ecf 0x1f8a3e8c3110975 0x1a3c27c87670d22 0xe440fc874e8ecf) (w 0x1a323a7c4e70a2e 0x79c34986d51036 0x9c30e87670d02 0x18761fb84dc804f))))) (q (q (q (q (w 0x1b56199801d066d 0x1fc126476789da 0x13dc19b407f8142 0x29413483348fe3) (w 0x201e13386b09007 0x125c411c2790839 0x216e09581ce905b 0xd6c35a87830d61)) (q (w 0x13c429c478386a2 0xf342ad48a988d2 0x1c12643cd8922 0x60c09a48ab801a) (w 0x22ce107853e915b 0x14f245ac0ff016d 0x11e40c448b7841e 0xebc2a048b980be))) (q (q (w 0x83429d48bb89e6 0x22f623b84f10a3a 0xd1a45fc44f0a25 0x2da460c34505be) (w 0xb7c1ec48c38226 0xb2419c48c5868e 0x1b3419b48c7866e 0x1cee141873a8d9b)) (q (w 0x103a464c3d30689 0x120422f88339066 0x1d0222fc25504a2 0x95412884811066) (w 0x434148338a2e 0x2336216845e9197 0x20ca2a6c54d081d 0x21942ac48cf8782)))) (q (q (q (w 0x113c3de48658aaa 0x234e22c87bc91a3 0x1f0246ac03702c9 0x13cc2f447c189ee) (w 0xaa246cc32111af 0xa0415248db8606 0x21c6438853e91bb 0xa8246fc30907dd)) (q (w 0x18fa470c30904ca 0x2442ee48e38146 0x1d4c3d7800a8bbb 0x239619283368f5f) (w 0x1f52455c00b1155 0x1b0c45547d588d2 0x165e02185969157 0xe413f88e10f5d))) (q (q (w 0x23860c382888f5f 0x205a473c3250f81 0xf1c455481789e2 0x99c14f48e9878a) (w 0x23b6269853891d7 0x13cc16182c70666 0x23c602182a091df 0x932479c3270689)) (q (w 0x1b5419b88f58126 0x144a47bc3930646 0x1ac2289c57b08aa 0x28447a48f986aa) (w 0x23ee227851091eb 0x23aa47ec3030971 0x23ae13b83030892 0xa8224ac4950965))))))) (q (q (q (q (q (q (w 0x23fe1a4803905b2 0x932480c0390569 0x1d72481c0370082 0x2404152490584ce) (w 0x1b0c36888ab1076 0x1dcc02688509203 0x241c44482a8920f 0x139c19787690b8a)) (q (w 0x190c35a838d01f2 0x1a64043808f0126 0x19540e385dd010a 0x23a41e8824d0d7a) (w 0xd143aa83b70706 0x93c1298901064e 0x49c2cf83d884a7 0x76c05d885101d6))) (q (q (w 0xd1415882ad0d86 0x101412681c70652 0xc24163827f04fa 0x3ae12982a9054a) (w 0x1a60e3832900d1 0x3ac0268039049a 0x22ac47488f281d7 0xd8c35a42538612)) (q (w 0x94c35e80b90142 0x10c15482a505ae 0x3ae3e786cb01d6 0x101c126812d10a5) (w 0x135c19482850506 0x94e1a28349099a 0x23a4142c36d0d79 0x1f3c36582530bbb)))) (q (q (q (w 0xcca129c0eb0d62 0x17741a2488989ee 0x1ac412988ab064e 0x94e3e786cb01d6) (w 0x13dc199839f0509 0x135c20042858642 0x24061b386b48bbb 0x1f3c3658253050a)) (q (w 0x166a075c0eb0d62 0x772129c4f90122 0x504452459b838e 0x240c0e3832903ba) (w 0x101c45684009207 0xaa2483c4cd09ae 0xc0415449098622 0xd5c1ad86bd0d62))) (q (q (w 0x1ae41ab86bc9217 0x16cc483490d81d6 0xcd447183250142 0xad2487c4f71002) (w 0x10c05a803911ce 0xe4c1cf82a91156 0xad21f4c90f07d2 0x10c01c80b70126)) (q (w 0xd6c35883e91216 0x3ac35c83510d6a 0x24c473490b921a 0x244601c80ba921f) (w 0x22ac050839f0f05 0x243c48888f7049a 0x1ac427b83e91216 0x24341a8835b0d6a))))) (q (q (q (q (w 0x1b2a075c0eb0d72 0x1af2075c0eb0f9e 0x214a1f4c77511f2 0x1e0e03a84db115e) (w 0x23de011823d0175 0x23e626d87b303b6 0x76c47bc8f703b9 0xfac1aa86bc9217)) (q (w 0x204c0e643eb8d62 0x16d42d7858b0b9a 0xcc30282fb0522 0x141c1f580bb005a) (w 0x1ac412a824f04a2 0x8f40ef402d89ca 0xac2d7c0bb07d7 0x1de4302c0250b6b))) (q (q (w 0x1b3c0fc802c9027 0x6f440986b907d2 0x190c47c83331216 0x28c04e824d0d32) (w 0x1e0c04380930142 0x1b04341850f084e 0x42608480b6805b 0x75a1f4c34f0d61)) (q (w 0xd1c1a282df0c0a 0x1204281854c8c0b 0x85c2a983b70da6 0x136c42181db0692) (w 0xfa435c860510a6 0x1b1c360802d0d6a 0x113c061850f089a 0x95412884eb088e)))) (q (q (q (w 0x22aa016c0eb084e 0xd1c1a2837705be 0x240419082850666 0x1af2128c02d0d96) (w 0x95622888cb06c6 0xce43aa80a10499 0x95435a8321121e 0x1b2c07582510d62)) (q (w 0xe44294251805a 0x1a6405183db0172 0x10ec228868303ca 0xa1601686cb01d6) (w 0x1ae414283510d69 0xa1601686cb04a2 0x1b2c142835b0d61 0x94612886b9005a))) (q (q (w 0xd14032825509c1 0x1ae41a38843068e 0x133c27b86b506a2 0xb43658251099a) (w 0x89c0ef402d81d6 0x1064448887080cb 0x3ae36181130af2 0x9461d084f30665)) (q (w 0x230a12ac14103b9 0x44c48842858146 0x5400e80b887d3 0x24414a80b88833) (w 0xfa420c824d1076 0xd441b386b90d62 0xa1601682850d6a 0xa54088890300a1)))))) (q (q (q (q (q (w 0x93441d80b9016e 0x1b3a088c02d0832 0x1ad4321874f01d6 0xb2408888f5011e) (w 0x1b4c1db88e909fa 0x76c4408345042e 0x1a6412681c70652 0x3ae0168419050a)) (q (w 0x44601180250289 0xb2075c0eb113e 0xd4435886b504ce 0x3ae07586b906b6) (w 0x1ad2142c2670d69 0x1af41b1836d100e 0xf62075c02d01d6 0xa4c3e743e98562))) (q (q (w 0x11343c7454d9076 0xb420c854d049a 0xa122a6c0eb0d96 0xb42a686b9069a) (w 0x4442da42858d7a 0xc841a3883511ea 0x3ac36583610d6a 0xa1435883550d72)) (q (w 0xddc455454d8d7a 0xb7c2a686b3118e 0x13b41908345068e 0xd541b086b90d6a) (w 0x1b2c35e82850d62 0x30c452428581d6 0xd1c1f382930176 0xa4e288850f068a)))) (q (q (q (w 0x85c36085031199 0x76c12681490d06 0x136c19487b30b66 0x1b4c36385170526) (w 0x1b3c28785650af6 0x1b2c20c82850eea 0x1b2c275802d01d6 0x13ac365424d81d6)) (q (w 0x233c32a429381d6 0x1b4c36087590a0a 0x159442784270536 0x1b3c01682930a22) (w 0x1ac414686c70eea 0x93435c86b5069e 0xb607586cb050a 0x77c05b802300fd))) (q (q (w 0x85c080875901de 0x233c22f83b70caa 0x145c06186c11066 0x109c36986c70a0a) (w 0x20d43de85650af6 0x93435c802d09da 0x1b2c14287750d9e 0x43c028402d81d6)) (q (w 0x2e405b8111052a 0x111c3de407f8832 0x3be051854881d7 0x9360df84f903a9) (w 0x932142c04d0175 0xfc150424d8256 0x1c0068542807f 0x150a149c6ef0016))))) (q (q (q (q (w 0x221214dc091013e 0xf9e1a48345050e 0x117e04780990a85 0x9c22a4c4470f9d) (w 0x7040e8454d832e 0x69c3c041c18256 0xb84012819a8acb 0x4d22dac29f0552)) (q (w 0xfdc3b64605803e 0x2c00685908c87 0x2a32ac631000e 0x14e2341c3010612) (w 0x241234cc53d10da 0xc9c44b46b189ee 0x5562b981548d6b 0x1ae628b81f90f75))) (q (q (w 0x14ea321c43d0c85 0x132e26584d1041e 0x19d2360c44d0cd9 0x88c44a46c38872) (w 0x211433b85a68d8f 0x1ec06b80768d9f 0x74433b869080ef 0x9d4209407b8d9e)) (q (w 0x1b0c08e81190a0e 0x13e40df807a81af 0x104e240841080f7 0x1e8a348c12b0b75) (w 0x51c42646c38446 0x1b4e08880ba8d9f 0x19b23b6c4db03a9 0x3424f478188a2)))) (q (q (q (w 0x14323c1c0070016 0xc843e0478f889e 0x201e051885a8f77 0x58235bc3f70d6d) (w 0x44c12448138246 0x145c1dc85469067 0x13e40fd81c0909f 0x7340fc863c8383)) (q (w 0x45c08d8087013a 0x45e03d866909ca 0x139427b87c5066d 0x45c39e807b0cd2) (w 0x89c19547c58b46 0xc743e2866e8657 0x1ec33484e50912 0x18f208dc11b023a))) (q (q (w 0x45c08d81f90886 0x1ec334866f0b46 0x78c47d86668237 0xc76276807b0cd2) (w 0x110e13384f70675 0x19bc18e81e70cf5 0x46c30d807b0cd2 0x122624888fc8237)) (q (w 0x124628b86510cfd 0x5cc020812502cd 0x4fc09c8565093e 0x76c0ef81c7038a) (w 0x199c30d82270cee 0x1ec33481e503ce 0x124433d85170cfe 0x1e022d1c66f0236))))))))) (q (q (q (q (q (q (q (q (w 0x19a40f2866706b6 0x46c248867b00f6 0xa1208dc5a30cde 0x19cc33684918226) (w 0x199c30d835706b6 0x1ec33481e503ce 0x113406b866c8b47 0x19ec08d85cf0f7a)) (q (w 0x1ef206bc66f0b46 0x1ef433d411b88a6 0x35c213866f0b46 0x168e0e281d881af) (w 0x1eb22e7c35101ad 0xd34339463d88b2 0x173c33d80d70f5a 0x1e041a786c08f03))) (q (q (w 0x35e06b85cf0cf6 0x19ea2bac5751151 0x1dd433945cf86a2 0x35c33e85cf069a) (w 0x35c065867c8b9f 0x124e24988908d83 0x127a3c0c2d907e9 0xcca3d6c0a10126)) (q (w 0xc00585b30732 0xa9415482d70336 0x134133890f08a2 0x19dc206835b0cda) (w 0x173c33784f3067e 0x79433380d70cfa 0x1b0433d81e70c36 0x127a3e2c07b0cd2)))) (q (q (q (w 0x243c140831f025a 0x159224fc43d07ee 0x7ac42188d5038a 0x10f420f82e1093e) (w 0x19dc32183f70282 0x11442ee85e8893f 0xd6c13684750cda 0xcfc24f86750f8a)) (q (w 0x19f42e7866f09e6 0x186c0f2866701ae 0x19a4360867b03ce 0x20fc33a40d780f6) (w 0x140433d85670a0e 0x13ac06b85050cfe 0x35e06b85010cf6 0x127e26684cf10a1))) (q (q (w 0x10e433a85030825 0x47408c85a10b9a 0x46621385490cf2 0xce4227807f068d) (w 0x228433f8119022e 0x13b419080f10cfa 0xc7430d80d70ce2 0xd84336407f8f7a)) (q (w 0x19bc2bf8673089a 0x13ac288884b00fe 0x45e33b878280ff 0xa9208cc3f70edd) (w 0x5e208ec26b0086 0xc7625984bb05b6 0x16ca209c01f0465 0x44c1a280c10652))))) (q (q (q (q (w 0x2e2280c0d70ce2 0x199c02687550f5a 0x35c338832103ca 0x1fc33d81e70c36) (w 0x19b22d0c07b0cd2 0x1fc33d85a106da 0x16841b1866e8b43 0xaba2d0c07f0cf6)) (q (w 0x2ec08b80930222 0x3041e383c5016e 0x199c30d85010226 0x1ec33481e503ce) (w 0x1fc33d80d70ce2 0x199a06bc5a10ce6 0x1ec33481e50922 0x19b430d807f0cf6))) (q (q (w 0x35c337836706d6 0x1684339807f0cf6 0xb6016862080f7 0x1aca03fc2d311c1) (w 0x158445e40d789da 0xa6e051829a822f 0x23ba169c4f71001 0x13c43ea4491858a)) (q (w 0x46621e81188a03 0x16922d0c3990e8d 0x139435c45a58012 0x2b400280b08b67) (w 0x2c6282884e815b 0x1e82282c4e50b11 0x1f6a2c4c6930076 0xb2c29f45cf801a)))) (q (q (q (w 0x103e13a840e8bd3 0x186e0048003015d 0x2f2054c0a90ffd 0x112c03f46218226) (w 0x9bc1d484090042 0x4a40e7886b0412 0x4a605184fb0082 0xaec12b83b50675)) (q (w 0xeec38241cf855e 0xee43324667877e 0x57a332c6670cb6 0xdc2b281730276) (w 0x70c36681cf057a 0x81c09581d509b6 0x201c102820903f6 0x4a609480a309f6))) (q (q (w 0x18ea09dc36d0db1 0x17fa0e1c60101fa 0x70e0e180f901f6 0x1b8209dc3570275) (w 0xfc20e7c2fd05f2 0xac1a441d58f02 0x17fe0128348840f 0xfa300c8290979)) (q (w 0xa14013403f84d2 0x14e2333c0010c77 0x1ec02b466988ee 0x1ee03d859c80af) (w 0x167601b813f02c9 0x1e82336c44f004d 0xf6204cc08f0132 0xd1c16f866f86ee)))))) (q (q (q (q (q (w 0x19ce21d86b68ce3 0x107a33ac3991189 0x19de1fb8141087a 0x12d233cc1790969) (w 0x12a233dc18302ee 0xee425e467d85ee 0x1c00585928cff 0x1952359c70b001a)) (q (w 0xd1235bc3b1073a 0xb242f446b98652 0x14fc28f83b28bd3 0x124c16846c18a76) (w 0x38e07180268927 0x1d1e1b983690de5 0x37a3b7c11307e9 0x10123c0c187030a))) (q (q (w 0x8842ae47838262 0x1b641b386e88f5b 0x28419a47c58b56 0x4415047d584d2) (w 0x1a3a3edc269066a 0x104c20147ff83ca 0x118422e82b30802 0x117601281ea8827)) (q (w 0x1272400c437083d 0xd4437740838106 0x1d0e28b8742900f 0x104a414c3630ddd) (w 0x1882209c4eb0f7a 0xbc2cc483f8142 0xbbe177807a805f 0x1184231832109b9)))) (q (q (q (w 0x1ccc230c4fb037e 0xacc0f3835f0d4e 0x104a159c2bd0572 0x7411944139022) (w 0x16660e3849c88c7 0x181620186050801 0x2da427c001004d 0x24c05c485b8126)) (q (w 0x21b63d9834490d7 0x12723acc04d0eb1 0xac3bc48718066 0xac1a348858296) (w 0x22ae01581d6912f 0x1c6a45ec4390825 0x104a38dc413088e 0x21c430748c5889e))) (q (q (w 0x69406080bb0b4a 0xedc1ec882f01fe 0x1a3c28182bd0572 0xd5437e82f7118a) (w 0x15fc385844d0dbe 0x1c6c2b387230902 0x15cc39088bd0e2a 0xae620984271096)) (q (w 0xd141a4802b10a5 0x1bf415c82bd90da 0x104c22686df06aa 0x212c462857f0e16) (w 0xdbc36f42b9917a 0x1c2c15c8631089a 0xae6209884b0afe 0xf9a209c09d016d))))) (q (q (q (q (w 0x2ea080c1010182 0xa40eb460f8066 0x121e24385468d1f 0x7d429643bd877a) (w 0xbac03d41f58a32 0x145c3a0407b8712 0xdac15986ee85d7 0xace15c871f0c62)) (q (w 0x22921c4c2250491 0x30405b81110106 0x1ff2041c2b30176 0xa542024519814a) (w 0x24c403452d8532 0x30405d8037093a 0x1c7c089884f016e 0x9522a3c2b30572))) (q (q (w 0x2ec04181110b32 0x151c37e86670182 0x1c2c159884f0226 0x1d0426084108107) (w 0xd5c38f44118902 0x2e2260c0830572 0x28424e45478142 0xc8405c886b0eaa)) (q (w 0xd8c36f86ef009a 0x54119449d86da 0x1c7c2308828802b 0x130437e80830572) (w 0x11843ff86a688c3 0x1c7a230c2b90e3e 0xacc04182b9093a 0x20e23084c10dfa)))) (q (q (q (w 0xd2a159c1070825 0x7a401342b989b6 0x108e21d842288c3 0x127610485790495) (w 0x76a260c1490841 0x5ca28ac5150d92 0x20c0ed821d0446 0x1276089849c8b33)) (q (w 0x102210cc51b0431 0x122c449451b88ee 0x11242024631886e 0x89c31146a788d2) (w 0xfdc24588008c47 0x1b7e26884008d93 0x4d2377c4370801 0xfdc37746fd88ee))) (q (q (w 0x88604182208ddf 0x11f20b9c08302e5 0x20c10f447d8106 0x9860418260843f) (w 0x161a101c0830405 0x20c2d345878106 0x7f604181fc8b4f 0x1e7a385c08310b1)) (q (w 0x20c43347158106 0x1c7e04188908e37 0x167a390c0831039 0x20c003459f8106) (w 0x16fe04185be800f 0x2a0d5c0830355 0x20c006400b8106 0x17c604185f0801b))))))) (q (q (q (q (q (q (w 0x1e5a391c0830fb9 0x20c17347978106 0x16b604185ac85cf 0x1eba368c0830da1) (w 0x20c34c479f8106 0x159604185648d33 0x173a341c0830d05 0x20c3d645cf8106)) (q (w 0x4f6041813c8f5b 0x1662041c0830925 0x40c30c44938fce 0x192a3d7c7610c56) (w 0x3a3eec1070226 0x122c20e47e7800e 0x69c0fe47ff8876 0x13422b8908834f))) (q (q (w 0x3400587e69003 0x49c23684028fcf 0x2343ee48078896 0x49c2368404903b) (w 0x89c09048298896 0x214e0ff85648243 0x92c123821d0ac9 0x1c7c2b285b690b3)) (q (w 0x44c2dbc85903fe 0x21c602685a890cf 0x1f8a448c4570fa1 0x79c31548bd8256) (w 0x6a40d88172918b 0x22f627c88bc8353 0xa921c4c8530711 0x115c25c485388a2)))) (q (q (q (w 0x71c12a48cb8622 0x233e10e8172919b 0x762241c4830951 0x6fc2cc48d589b2) (w 0x115c2da88ca91c3 0xe2442c48e98372 0x233a081c5790206 0x93c10943898446)) (q (w 0x93e02084c68427 0x190e321828b0ced 0x16422d6c5810b59 0x21740b948cf83ce) (w 0x219e2bc886690bb 0x112c23484f10dbd 0x4342d648ef9152 0x23d618181788b5b))) (q (q (w 0x69e42c81a70e15 0x82145c28b083d 0x124a03fc40500fe 0x133c3c74493837e) (w 0x1e82385c5670f22 0x93404f80910b72 0x1e8a126c1bf06a2 0x1e3e10285a70712)) (q (w 0x9361a8824d0c69 0xd4c12684ef11f5 0x1a8c31e869c849b 0xd341a7824d0d56) (w 0x1e3c45e424d86a2 0xe9609383a491f3 0x12721cbc3970b29 0x5ca0e0c1c10aca))))) (q (q (q (q (w 0xdc2c248fb88ee 0x2406277878891fb 0xe5a0d3c10d034d 0x9942024397874e) (w 0xb5c0cd490388d6 0x7aa482c2a50552 0x9ac2024497892e 0x1652485c451025a)) (q (w 0x113c3e7490d8612 0x244e42182588f9f 0x1b6a04dc1410135 0x11f440049159022) (w 0x1172438c31110e2 0xc341fa491785c2 0x246e18584ba9233 0x1672183c30702f1))) (q (q (w 0x14e248ec7930476 0x13c423a82650dbe 0x247e1c482448dbf 0x18aa2dfc1950b7d) (w 0x45c11049218002 0x1d6e107875a822f 0x14742ab82e50b91 0x17260f1802685cb)) (q (w 0x103a28ac4d50a29 0x6740e5440f8a0e 0x248e45f884e8a0f 0x4d2492c51f0a79) (w 0xe24130492782fe 0x100437e84069253 0x213c38746fd89e2 0x9ac09984069257)))) (q (q (q (w 0x173c18184ba925b 0x100428f872304ca 0x79401345cf8806 0x24c62808722925f) (w 0x173a499c56502c9 0x13c440b850109a2 0x1264168450188d2 0x24a208bc1170e3e)) (q (w 0x24ca168c3f7074a 0x1d2c208413d827a 0x16402b44998b9a 0x65c367405981aa) (w 0xa2e1458420832f 0x14022e7c38903b1 0x2c26345018892 0x2382367c00d000e))) (q (q (w 0x9942f348e1825e 0x11c623881728bcf 0x12ca411c48d1045 0x15020c9c19d0326) (w 0x8021cec51f073a 0x148447d4201886e 0x11d41d88538926b 0x14f449a853e8a73)) (q (w 0x11ec29f49358406 0x217249bc20302e6 0x27422f421f843e 0x2176224890288bf) (w 0x208a481c4f91259 0x13c429c4823887e 0x129e21484a68a73 0x7da3a1c5030e85)))))) (q (q (q (q (q (w 0x140c1de41f789ca 0xcae2b5832a877b 0x402496c4f11269 0x140c24c41018796) (w 0x104628184108933 0x11c249ac5711069 0x11c629e853f0a42 0x24e61a6834f1229)) (q (w 0x1e2436d493b909e 0xd341a7893b09d2 0x15c62b888be927b 0x78249dc93b127a) (w 0xd3449541e189aa 0xd3c37182851276 0x44c49d83530c6a 0xd4c31a834d0e1e))) (q (q (w 0x11ec00343539276 0x24ee26c81da9257 0xd4a49ec28104b1 0x1c12e435386a2) (w 0x165249fc00b001a 0x6c0f849418646 0x10ec133831f0dfa 0xc943cc41f187ee)) (q (w 0x89c1724799812a 0x1a7c49a86a285cb 0x1e2c21c87e89287 0xebc459443986a6) (w 0x22ce00d83348fd3 0x38a4a2c26f0752 0x10ec18f44398872 0x9b4204494787ee)))) (q (q (q (w 0x92a4a4c4f308ea 0x38a2dfc2470b7e 0x165221cc4390a12 0xaa24a5c3990756) (w 0x8d43d1494d8612 0x4b41d447a38e3e 0x10f4168494f87ee 0x22dc05542d18872)) (q (w 0xb4c19a84d3064a 0x10e613385790742 0x95a445c35f1115 0x9bc136800b001a) (w 0x25460f3870e916f 0x164a4a9c4d70bcd 0x16fa4aac0930142 0x17743e045bf8af2))) (q (q (w 0x13cc23482670892 0xe6419183328bbb 0x24c2c6495789e6 0x256e0f3863292b3) (w 0x742071c1c901c5 0x135440b41238246 0x8341108082902f 0x96c055833a8107)) (q (w 0x22dc00680070016 0x22da19dc4f308ea 0x23be45488ef0a3e 0xcca4aec35b0db5) (w 0x3bc315495f89a6 0x25860f4862a81df 0x1aca238c71f08e1 0x5ca4b1c3990756))))) (q (q (q (q (w 0x14841d281a9092a 0x6a6225846909a2 0x12561af835b0c49 0xe8445481a911dd) (w 0x75608981d48353 0x1e3409584d503a1 0xc041f641d18412 0x942290c2d31282)) (q (w 0x13cc45b833b11da 0x2c12d433b8742 0x1e6428c84d30a72 0xe8445b833b04a2) (w 0xcee089887084a3 0x124a29cc35712b9 0x69441047998146 0x14f2438c46505fa))) (q (q (w 0x1a8a454c4f312be 0x1a3449781e901de 0x43c3e140ef86ae 0x23b605089588f87) (w 0x99c02684510551 0x114413382a291df 0x2566228831e9283 0x243c133893d0549)) (q (w 0x18ca49ec94f009a 0x235a4a7c62d0852 0xb5c0cd800b12a6 0x1344778957054a) (w 0x96a46bc26709e6 0x8742d14953800e 0x4ac16845a39266 0x241a499c947127a)))) (q (q (q (w 0x213c077495d8142 0xaa4012829e92bf 0x2524493854092cb 0xa8413d800b08ea) (w 0x238c00780390d06 0x99c4ab84f30faa 0xb4c19284d709a6 0x8d444a47d58742)) (q (w 0x22a444ac4db0e3e 0x16dc279801d0daa 0x2ec04988fc803b 0xc2c00348fd8182) (w 0x114446b49498606 0xcfc315853912cf 0x6a24b4c95f06ae 0x219c4af41a98aee))) (q (q (w 0x10e400e863e90cf 0x13cc4338579092a 0x257c4b483a10392 0xd6c0e0869c803b) (w 0x257c4b38969003a 0x15e40e841c1867e 0xb4c26b895883a3 0x187c095849510cf)) (q (w 0x744b483a10382 0x209200ec35f12be 0x213c29c41c18282 0x7fc023813c904b) (w 0xfd42df84910632 0x13cc2bc811303aa 0x14e40d482d10742 0x741fb843d074a)))))))) (q (q (q (q (q (q (q (w 0xe840e84047904a 0x14e4412804709e6 0x24cc0f880ee808f 0x4f6023801d0876) (w 0x10ec49987d501dd 0x4f40e48047003a 0xd5c4b0868c81df 0x74023843b1266)) (q (w 0xa0414f40ef81de 0x255c04b825b0d06 0x3bc1d0863f05a6 0x99c21d813d0266) (w 0x7600e8047128e 0x11e38783550dc5 0x3be1aa83590c49 0x72a09ec8ed016d))) (q (q (w 0x5bc0b941a985c2 0x148c292848f083a 0x122c3cb855709a2 0x77a0b7c2270ad6) (w 0x10c2a341d19156 0x85c1db84bc83ab 0x22920f8c1df10da 0x123444941ff8652)) (q (w 0x55e0ab82448503 0x95a1d2c8b70665 0x114c44c441d9056 0xc2c0bc867a88a7) (w 0xcca246c16b055a 0x19f2247c33512ba 0xf540eb4491886a 0x1c8a292c345068e)))) (q (q (q (w 0x168418c41fb83f6 0xe5416982b1056e 0x168637985478646 0xac415b85750631) (w 0x1eaa18cc51f072a 0xe541f883dd11e6 0x16fe0f386a08aeb 0xe5428f86290f1a)) (q (w 0xd4c2ba88f306a6 0xdac1b386248aeb 0x23cc49187008fab 0xc622bac57506a6) (w 0xe541f883ed022a 0x20960f386268633 0x1e34449c1e70d3d 0x212c2d087a90c4e))) (q (q (w 0x151c1f883dd0a3e 0xe541f683190626 0x15e41e283138aea 0x15e41c183128633) (w 0x133444a853c8627 0x1a7c1a986a08707 0x18a40f3870087db 0xd4c41286f28a8f)) (q (w 0x13a427983ed0a8e 0x44c18c878d01da 0x15e44278383070a 0x1e8c18983950a3e) (w 0x20941f64313909e 0x222a18cc353003a 0xd4c2a143838a1e 0x16dc4274385803a))))) (q (q (q (q (w 0xc4e18983958af2 0x1a7c4a1801d0d55 0x1e1c1ff88a887db 0xe842bc85bb0412) (w 0xc0416f87da87ff 0xe842bc85210872 0x9441c182ad09e6 0x13cc189857907fe)) (q (w 0xe0e00e89350c6a 0x1bcc34881e707d9 0x189c2bc83dd117e 0xd0a1c1c84f0706) (w 0xf1c12843ed84ee 0x1c04128c321068a 0x18a434885be87ff 0x15e434883ff04a2))) (q (q (w 0x24d442783830626 0x1dd444986f284a3 0x213c12886270d22 0x21410e80c884a3) (w 0xe0e0e3832903b6 0xf8412c892b0a7d 0xf863a98345068e 0xd1c45583c70689)) (q (w 0x15e42db831307c2 0x134c26684f487c3 0x16640ee823507c2 0x16dc2dc825503b6) (w 0x15e40d381030706 0x3b41a241038626 0x135426784db0f46 0x2b42bc85b70206)))) (q (q (q (w 0xcb42bc81a70d22 0x11dc0c440ed84a2 0xc4e3d185b68207 0xd4c2a386910d41) (w 0x3b607682510ae2 0x60620181810c09 0x96a128c3c707d9 0x9443be86b91056)) (q (w 0x9461e3830104ee 0x213a1c1c3c71135 0xd4c14940ed81da 0x44c1ca42938e66) (w 0xdfc1ec40ed81da 0x10121cac349068e 0x16f21f0c26708a2 0xde41da43ed86e2))) (q (q (w 0xde627d83350672 0x5b60b681710375 0x5c6318802b0d91 0x22dc0ddc39f0665) (w 0x133c26d88c687ff 0xca40e380848807 0x10e62778492810b 0x10e414d88f70e69)) (q (w 0x213214dc1bf103e 0x5ac0a38261033e 0x9860e28722833f 0x144c28784cf10ad) (w 0x114c36b44398af6 0x30c21c86eb06aa 0x127c03344398536 0x19e21c86e90186)))))) (q (q (q (q (q (w 0x19e03384551131 0xedc1e082bd0dd1 0x19f442786ea8873 0xcc22f864688a7) (w 0x1bac05d80b70b66 0x114c443857f021e 0x13ac408850f0dae 0x17d42fc873d0bb2)) (q (w 0x10b414d869f05d6 0x21bc37686f10d12 0x82c37b843900ce 0x1bd2033c0c30f9e) (w 0x150a033c0670196 0x71c06081df0046 0x177c07f82250452 0x19e2033c0670cb2))) (q (q (w 0x1baa14dc2ad0586 0x2442161c353003a 0x24143c9859d0472 0x1342288267127a) (w 0xa7c44b841c8873 0x1f7a20ec27d0fa6 0x111c2758407115a 0x20142708346888f)) (q (w 0xe9c46f44538642 0x117e16b81d688ab 0x124e2b683c907e5 0x164224fc3c91009) (w 0xe4c1f844e183d2 0x9641a343f1878a 0x55c3f144f584b6 0x55e0df878f03b2)))) (q (q (q (w 0x161a289c1e70f41 0x13ec19945218946 0x113427585868a8f 0x15c22bac5950ae3) (w 0xabc12e84a30a4e 0x113437e457184ae 0x95c12e85710aa2 0x1e822b8c14d0392)) (q (w 0xaec367857103ca 0x22222b8c2af056a 0xc6a2bcc25b04ae 0x15ee14f82a50096) (w 0x96412b84a308a2 0xabc15a82bb0d9e 0x214a2cec5710942 0x16741d180ab009a))) (q (q (w 0x96c12c82570672 0x15c425081c90d9e 0xabc15a84f70af2 0xd4439945798576) (w 0xabc15a82bb09ea 0x15e62bc859d8a86 0x165422c863d0af5 0x128c2b884a10af2)) (q (w 0xaec367825904ae 0x1b3a2b8c2af056a 0xabc15a82bb1202 0x14822bcc571001e) (w 0x3c126854309f6 0xe1412e82570ae2 0x15e43d084f50e66 0x114415782b50576))))) (q (q (q (q (w 0xaec15782b50d9e 0x95c1ed84e0849b 0xd442a184a104b6 0x1ccc1268571001e) (w 0xaec15782b509ea 0x95c12e84a30aea 0xabc15a82bb0d9e 0x14c440f424d8a4e)) (q (w 0xa4c2ca8333037e 0x9741268551070a 0x13d4399825b04ae 0x3c15782b50576) (w 0xd442a1424d8ae2 0x93427784fb0f42 0xabc15a84f50e66 0x9362b8800f0576))) (q (q (w 0x1cca149c44f0b0d 0xabc15a84f5069e 0x21221c2c24d0576 0x113e3c0840902fe) (w 0xa4a250c17710e9 0x95c12e84a30a4e 0xe142a184ed055e 0x24d41aa86b28527)) (q (w 0x13d439983850a86 0x93415d82af056a 0xa4e42782930aa2 0x1acc27a83550e65) (w 0xaec15782b50526 0xd6c1264293849a 0x13d439982930f42 0x93615d82af056a)))) (q (q (q (w 0xad427a835b0e65 0x1d8a149c2bb055e 0x4c15143858226 0x10040c182c7026a) (w 0x28419c42a38b0e 0x24404f858e89c3 0x1260518048813f 0xf601e80330b1d)) (q (w 0x148601b80410b1d 0xa02298c38b0e59 0x60c18e42818506 0x1aba0bbc16b02ee) (w 0x7c459431d91c2 0x15d613389068ae3 0x42c03e82dd00e5 0xb762e4863880fb))) (q (q (w 0x4442bcc3550e09 0x2dc05d80930b0a 0x77c44285788af7 0x1ef4430857b047a) (w 0x4d4061816b0a1e 0x72441b871309da 0x172c01788608af3 0x76417e813707be)) (q (w 0x15f411e872710f2 0x20d43328615084e 0x3cc07f810f0f7a 0x2f41c384db0642) (w 0x4c00f85710672 0x20dc38985790142 0x7e34b84ed023e 0x23ca017c5750f81))))))) (q (q (q (q (q (q (w 0x7c16e411f87a2 0x1d200fc8d10e56 0x7c18e42dd8642 0x5ca00fc6f70e56) (w 0x17ca18ec599038a 0xf1c1e288b70376 0x16120ddc4f70642 0x1bdc190890f0eaa)) (q (w 0x1abc09586968ae3 0x18e42bac1e703d2 0x7c3dd801b0ae2 0xdb438945718dee) (w 0x7c37b88050376 0x1b9a0ddc5710dce 0xb7c45b457186da 0xc841f3834706ee))) (q (q (w 0xeb41cd800685bf 0x15ee27d88468af3 0x2da2d0c39f1231 0x15d400f45b791fa) (w 0x15ee192857a8aeb 0x16da2ddc3570e25 0x7c37b85bb0226 0x15d431c81bb0e0a)) (q (w 0x7c1ab87048aeb 0x15d442787130376 0x6ee1e288f2803f 0x13822bac1b902c1) (w 0xe6c19b426984d2 0xaa4184847e89c3 0x96223fc26b1216 0x213a2dbc01b0102)))) (q (q (q (w 0x11cc48d45bb806e 0x11ac22584ba8b7b 0xab415b83b48b7f 0x1b4413b80068be7) (w 0x18f616282a88c2b 0x2aa33cc8110d39 0x32c356467d8006 0x142c1fd87e88d13)) (q (w 0x104409b81f087f7 0x105409b886c8823 0x10441db834904e6 0x1a72208c5cd0e96) (w 0xd7c1ad861f050a 0x142e427881b0d56 0x142c089835f0c3d 0x2ea285c81b0d56))) (q (q (w 0x1f2a2e6c04d0f4e 0x206c351828f11a2 0x20d43e446918d56 0x1a8a34bc81b0d46) (w 0x1f2a364c81b06aa 0x174420a82730ef2 0x1d0441785f702a2 0x30c35285b10a06)) (q (w 0x10d43448517051e 0x187a0a8c6a905ee 0x544350443586de 0x82c35786810d92) (w 0x206c35186970afa 0x206c21a86a282a3 0x3042ff825a886b 0x8a41a280c30b4a))))) (q (q (q (q (w 0x1a84329843501fe 0x5441db83b9077e 0x1a8c348820b0d5e 0x19e4355828f1036) (w 0x159c40741518d56 0x9861308244886b 0x229a2d8c2250ec9 0x24c2329c4490616)) (q (w 0x1f9a0d6c1ad0e3e 0x13721ffc4f707fe 0x137604083450702 0x137419b82df0671) (w 0xb7e1fb84f70642 0x22dc26ec46b0ddd 0x1a061e283fe8cf3 0x256216fc00505bd))) (q (q (w 0x5c40f54689825a 0x1c7c28041718c62 0x15dc0d641eb8aee 0xb962b082e4835b) (w 0xfdc21d819d0841 0x6460c8827104fa 0x8c20cec0390541 0xab41f442318086)) (q (w 0xa0621b828084e3 0x110a1f4c12702bd 0x2502221c325012a 0x1a72348c03b04f6) (w 0x14a34bc3210eaa 0xf1c34040538142 0x2142340c321100a 0x10c3b9800f038e)))) (q (q (q (w 0xc8434e8697009a 0x1a0435146a586da 0xddc45b46818d4a 0x3c04980d705ba) (w 0x14c1a388c1004a 0x1a0435584ed100a 0x41c05e400f8642 0x1a5c1b687a685bb)) (q (w 0x2e405d80a104b2 0xc841a3800f10d6 0x14240a8400f82a2 0x3c1b8861e82a3) (w 0x54435586a30d03 0xac4156832107fe 0x54434086aa8563 0x19f6004867c87ff))) (q (q (w 0x20141e283c70fcd 0xac615883ff0d46 0x11ba1ffc52310c9 0xb34119446f8abe) (w 0x1d1c31340198032 0xd1c14c88a28467 0x110404d455f9182 0x101c1d482568137)) (q (w 0x1636126858c8d03 0x4ce27c86810266 0x1b62260c2870981 0x222c380849506e6) (w 0x1a5e1d585408d03 0x13e41c485a702d1 0x1a9639a8169908a 0x1aa631383530c51)))))) (q (q (q (q (q (w 0x4be27c812f0a35 0x146e27b88b70801 0x1abe37983530e01 0x100c19983ad0cf9) (w 0xe6c33e46c989b6 0x1b4619183390666 0x1e62377c1c50e29 0x10fc152471589f6)) (q (w 0x1c9e12c82570b1a 0x1cb6131830b0551 0xd1a30ec4f70c39 0x9562dc825503ae) (w 0x1cce1c9839f0b29 0x11a3b1c3a112c5 0xf2c40240478a72 0x1a0605986808eeb))) (q (q (w 0x48a2f3c4f10bcd 0x160419d4123840a 0x1e06228893c8677 0x7d2249c1130925) (w 0xf4c3a241f589ca 0x1a5e27986968e8b 0x14021d8c3b1126d 0x15dc23845018aee)) (q (w 0x1e063c088d688e3 0xa6a18cc33f0631 0x13dc247429b8596 0x11fe022847e891f) (w 0x204a02cc0f700b1 0x70410e83890aca 0x99426e40f78282 0x11b40d887d08383)))) (q (q (q (w 0x1e1e003858c89bb 0x1dc23a8c38f0ea1 0x23923b8c3f70876 0x201c0b9478d812a) (w 0x22ea3ccc4d9038a 0x1f3c34a42038406 0x11f448446958002 0xc8c1c982d288fb)) (q (w 0x1a541a887288f47 0x9c47c86ac8f4f 0x1f82356c1e903ce 0xd3438847c9884a) (w 0x8c0ef47a78f4e 0x251c13382a28f97 0x1db2151c4f707ee 0xca4440476d899a))) (q (q (w 0x1f1e40887c68fb7 0x1e622d1c1410b45 0x3c3504799899e 0xd8c1ab861f0d3e) (w 0x4c18f47df86e2 0x8023f1c4d7120e 0x1f7c35547e789ee 0xb3c2c347df82a2)) (q (w 0x106c2ae480f8802 0x640c4441b8696 0x11b441481271122 0x123440081349027) (w 0x112442e82650b2e 0x1e663cc81da9003 0x1e62422c4cf0a81 0x187a3ccc3890d86))))) (q (q (q (q (w 0xac434f484786d6 0x1aac1b9869c8563 0xd6c350484982a2 0x1aac424861f001e) (w 0x1a7a007c69d02a2 0x1aac34e800f06ce 0x1a8c42785cd02a2 0x54435588470fbe)) (q (w 0x142c350400f8562 0x3e3ef86a3001e 0xffa0a8c43b0545 0xb8c34742a3856e) (w 0xf408780ba8563 0x15cc123403d8122 0x7ec12440918412 0x12720fdc57d048e))) (q (q (w 0x207c3804247835a 0x91c37c857706c6 0x1ba440b8048848f 0x91e2bb8209048e) (w 0x23a2171c5a7001d 0x82400743ff8622 0x1b8c00e86d88413 0x142e1e985e0893b)) (q (w 0x16322e6c6a5001d 0x152437045e18fea 0x1e9c37a461f9022 0xf3c151468f8e06) (w 0x29404a858c8547 0x12ec18384b28d3b 0x12ec47a84b2860f 0xf3c06385c08967)))) (q (q (q (w 0x6742c640c78a46 0x23ca0cec7d304fa 0x9ec14f469f879e 0x1a8e34f86cc8d43) (w 0x21443aa81c70b19 0x1a9619086c503aa 0x173430f892f0e49 0x1c341b187248d57)) (q (w 0x7543aa858c8d8b 0x1bc421c832110d6 0x1aac4ad804d0d8a 0x1b8430f87250b9a) (w 0x304034858c8d57 0x4f2034c911050a 0xd44378413d9222 0x4f603486ff027a))) (q (q (w 0xa82142c1e7001d 0x11fa011c02b0046 0x11142d1447f88a2 0x4f6089813c8d8b) (w 0x1b360f388f9001d 0x1aac09e8633109e 0x4f630f87250dc2 0xc72090c3c90241)) (q (w 0xe2439a81df0f92 0x98613081da8d57 0x1b8621f827d1055 0x18a22dec1b50b79) (w 0xfd2378c62706a2 0xffa3e4c3f306ee 0x160422b80f704ce 0x16d413c865481ef)))))))))) (q (q (q (q (w 0x79c13387a3053e 0xcec18880f7001e 0x213c0dc88cb08ae 0x1b3437840f78b02) (w 0x4f4427833b01ee 0x914212817881ef 0x46426e83890242 0x232c0d380ed11f2)) (q (w 0x115c12885810372 0x6ec30a4119909e 0x46407b41219076 0xd4437640f7827a) (w 0x16a442741198df6 0xbfe17f800e834f 0x16fa19dc457109d 0xc442c0884f0372))) (q (q (w 0x189207bc13d01ee 0xe240ab442583ce 0xa140df84fb0246 0x48e3128581109e) (w 0x5fc1c441578226 0x21640a082490aea 0x4f226ec1b90882 0x131a091c0f70246)) (q (w 0x2ec05b80930b76 0x4f40ab81230182 0x1e3c142412381ee 0x914409838882af) (w 0x160442781b902ae 0x3dc091813d0c4a 0xc3420b88a482af 0x6d40c283290b36)))) (q (q (q (w 0x6ec35584f50d9e 0x176c38d80c10176 0x55c08985ad0da6 0x48c36b83510db2) (w 0x4f4076858101ee 0x48e1b186da81ef 0x24a411281b50485 0x48e07b812282af)) (q (w 0x11042d1891d049d 0x4f449784dd119a 0x93c38a800e849f 0x1b92127c1230dae) (w 0x85c11a85050fae 0x21dc0ef84d5099e 0x191426389290292 0x3fc32b83bf020e))) (w 0x50b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1843241),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,1474612),(10,954875284611965065),(11,66800826099900788803485832),(12,116561655931021),(14,139102516093015),(15,139649050722388),(17,936859236566360199),(19,1376296),(22,548888),(23,70125556755946384825417860),(30,7896021699202882084950),(31,7859249834636969386117),(35,136354475868247),(36,959370086871089305),(41,9002970490149880799365),(43,3166850113202627131669033295454382120826470417),(44,386578382959305066761281567924922548912145),(46,37388695770647815472533588209663262852),(49,1035950524204638342),(50,2089126),(51,136903425990740),(52,1080982121559097497),(54,21104030026474001425656910898033664017),(55,1049456924771631272),(58,1121513419298078868),(59,62870636581021727692275848),(60,14093884498194169970750),(61,170159960956085300133604519592278347857964),(62,7637744766371566289032),(63,623994323909180582197724250245),(65,140204713058493),(66,118207835963539),(72,1139547607674560672),(76,9150292209824074612856),(77,1085498367583699113),(79,7896021699202881994838),(84,959376134184804486),(86,954862087519273109),(88,14093884498193632993367),(96,10738671749),(97,2040039),(99,631415919036265033522105000068),(101,2072825),(104,1117002666804437077),(107,1121517267924459668),(113,136350717378613),(114,5760439563852157033776580529463316),(115,136349642825769),(116,8892371098750474723463),(117,16712081621),(118,2072801),(119,109961364119639),(120,16980582613),(123,123703179214920),(128,1040455223410417817),(129,9334899274795613192332),(132,123705595469972),(136,14429528199),(139,140204712976573),(140,1035945576267456614),(141,136905372639433),(142,1044945627757355141),(143,14698602655),(144,1013428127350202515),(145,900786453444468808),(148,1008923426667438233),(151,1139534963693494445),(153,72544109484058577636311174),(157,117661166936161),(158,16107044936),(162,14430027942),(168,623994323872363675588291362984),(170,1139547607070408852),(171,1085494516407074975),(180,1564853),(182,1080966726785761424),(183,140203907678439),(184,9408924972110023606472),(185,12483674284),(187,77380624486820780614983845),(188,1144045712428351662),(189,2056382),(192,73753182904654541010305165),(198,14093884496544902029359),(199,1148557009576886460),(200,9372026984761090752713),(201,9445818463007429484711),(203,127558852419759),(205,1035945575865442438),(206,594281042256102087718092349572),(207,15571148975),(211,1085491218744918152),(212,1080995317645107374),(213,12483698833),(214,16980517041),(217,16846086342),(221,15101288663),(224,1099010815733375177),(225,711654512695975969),(229,1080995317645164718),(231,1080973868241920017),(232,1035941177416278206),(233,16040575151),(234,117111478493317),(235,1035941177416278150),(240,16845881510),(245,139104395796654),(247,12752232635),(248,1720493266296627310),(250,1711436585125765173),(251,14020088513050473570349),(253,1121528811118567584),(254,12685000861),(255,8486515702033475068041),(256,1099010816069132452),(257,9335178530960543432861),(259,122060220457095),(260,16980090932),(261,2089209),(264,1153060604975915181),(265,32039854985043498058162180),(268,14093884494344268242975),(271,11678351519),(272,17114325164),(276,10671562888),(278,140204712845471),(280,950370032562618505),(281,1117009266021662793),(287,141299928998036),(291,9335137986467121537110),(294,80273342496881),(295,69822845501034379799822408),(296,1044958823038181577),(297,99517144965267),(298,7933045820879975891113),(299,108311694327940),(300,109411205955716),(301,116008275722372),(302,124804368744580),(304,140753663148220),(308,9002970490153102155909),(312,1144037465621373086),(320,132506655056079),(322,23386713751545010632036075485096307896598387032117),(324,1135039063399170220),(325,76775645027646455489609894),(326,136905372737737),(329,657599221734514761),(333,628946386297930151885222052014),(337,9445881515601102069975),(341,2271892346101135253292025345753104),(343,112709740839044),(344,126457260597391),(345,14295474329),(346,113809252466820),(348,122060220711091),(349,120406322233476),(350,126458737123496),(351,1085491219550249096),(353,1139533859148005463),(360,1139537711398584407),(361,120960574963913),(366,86321931649160),(367,1040451924875976851),(369,12685000756),(370,17114833103),(371,16980517024),(373,14093884498193834369118),(375,18777495598733614405249227525909217297),(383,140203907596340),(387,5192925804921273141655916256821422),(391,99517748977817),(393,140754468446377),(395,8855446076609772716231),(396,1139509671972773975),(398,1425580),(399,1044959372659728548),(405,140203907162272),(410,120960574849172),(413,132506789355721),(414,9445881522748330311893),(425,16979255381),(444,623989487504961895271482228884),(449,9445746393866841956512),(450,1148541614937571481),(452,1564844),(458,9371954913972309246110),(459,9150598491985956544632),(462,9335151509363181977757),(466,9003002019749346033870),(468,1044959372659425413),(472,9445872489157440684189),(478,14093884496543895789647),(486,9445881516150522241214),(491,7674777890300112208007),(493,959382182505652377),(496,1062966623538061476),(499,127008492937348),(500,792728653515767944),(501,17248338081),(502,136353669718041),(504,9445746396066402181280),(508,16040476847),(509,9445872513348508623005),(510,9187577547977009832084),(511,633898146381262183639914414249),(513,117111747141780),(514,129757942939812),(517,1071984270166614182),(519,108202919607636519910301769),(520,1022603456898532874992862691431),(521,117108727062681),(524,13221699717),(525,631424986422665533904655990951),(526,70126220901799928511668391),(529,9408924972109151125670),(530,900803496478572597),(538,17114800329),(540,963887431735910553),(545,990909029500035219),(547,75264524619575474135564420),(551,604183051597523993776805355668),(553,1035946126091026566),(554,8302034745000006516893),(558,963883583378350217),(559,1035942826683719814),(560,11275280409),(561,954875284611965077),(563,16712007861),(567,1148557009375371469),(568,1139544862318362798),(574,5192893615759762691163895905910920),(575,9298240000768731324549),(577,111225344837137533896097839),(579,115457101795695841048772687),(580,77380661380308926490812592),(582,628946386297930151885490462885),(583,70125815064415409186078873),(584,111225344864155832655675433),(585,1148541614467711129),(586,109961364316247),(587,77077839584549018143350918),(588,124826276857169123925016614),(589,3547421),(590,9335169511666660999240),(591,140202833797333),(592,1099002567047127213),(595,111225861422538290866479152),(601,5192925804921273141655914646208686),(606,1720444884026638398),(607,1720444882952806462),(608,1044962122311327879),(611,900800198816596040),(613,1153060608667312285),(624,9002997513400737833108),(634,118207298977924),(640,139104395796668),(642,314474553264218049226603929629),(643,1080995317645164711),(645,9408956492909435781240),(649,9150242659781671559193),(650,1720513054888607838),(652,120960574529669),(653,8707908162163903733966),(656,7895967656007152246870),(658,8486470663288422391942),(662,1062960026334036105),(664,9372080965826292457557),(666,117110136520837),(668,123158725075031),(671,1153060608667254972),(673,954843394345042004),(675,990909030104334517),(676,2040049),(677,1035946125889699974),(678,1144046262788145329),(679,9150553446643297149048),(680,1134987379439861884),(687,1049465171444646025),(689,1728702),(690,12483698857),(696,1144024264971591777),(700,995412629462950021),(701,117111143178387),(706,1143994578694602878),(707,76171329727821077353693380),(708,74960817064825511073480744),(709,3547445),(710,131951194325124),(711,963850593599782998),(712,684627416702812184),(713,1008886589873487968),(714,1117012568181407864),(715,1085491218744549509),(716,1458348),(717,1360019),(718,954843394345042041),(719,17114218668),(720,9445818456958840709280),(722,126458267238547),(723,12685058222),(725,116561655308375),(726,16175079581),(727,141298385494152),(728,14899929247),(729,14020097521897922011165),(731,896314743211597958),(732,11946762375),(734,9445818460806594502829),(736,968384434159108228),(740,11274723353),(742,52),(743,11946786982),(744,3449191),(745,3481959),(747,3121521),(748,3481969),(749,9445818456958974943392),(750,1139543211171717268),(751,1458335),(752,8855477605106101403780),(753,1148536116574019785),(755,1139538264241840329),(756,1153060606586691772),(760,140203907596460),(761,1135030266232430748),(767,122060220211335),(768,314470926191642825358326612016),(769,14093884491596093440062),(770,73753182904654541010337960),(771,8855337954475728314409),(775,87971199066247),(778,981902929958609095),(781,954862087519248519),(782,1126026914731540658),(783,16711024712),(784,123705326993544),(785,17114833118),(792,140203907670214),(797,110511657263144),(798,8560284658432313163912),(799,120960574890132),(800,689132662241525788),(801,1144046262251012265),(808,17114800341),(809,1153054009516957872),(810,981897982155882520),(818,1144031963700273247),(819,123708548317337),(820,9445872513900345000109),(821,13577871053491706593360),(822,16712015912),(823,9371954918371362455710),(824,76775054691298201841582238),(825,130857387614409),(826,5152358504695476831791538471846046),(827,15973802153),(828,73753367367587282646843597),(829,8892402627796626940069),(830,810733705035423879),(831,14093884489946423287870),(832,136353804779545),(833,1013429776953188487),(834,76171477301769266433228960),(836,1017930627264356485),(839,138552828133500),(840,7859249837935705792647),(842,138555177050236),(843,9335178530960543686844),(844,77380587633871626241040558),(845,959382182841196677),(846,1080981019094589574),(847,17114554583),(848,8560226112736668975239),(849,5172638444463715895993531739898004),(850,8855405546411948048537),(851,1139543210366369956),(852,1139528367697231896),(853,140754401198236),(854,138546787590169),(855,1139547059529613432),(856,120960709206217),(857,1008926177124515936),(858,140202431144134),(859,9335047910074916995096),(860,14899929235),(861,9003002018100078477460),(863,108312969494662),(864,5192923329947888899567644306800796),(865,1433769),(866,127007083274376),(867,11946811561),(868,604179122035207927870266736775),(872,73752555629771149290963079),(873,118208238657671),(874,1098999269653364869),(879,9445872504003129614537),(880,8892371093253386739845),(887,105015374389413),(888,963886878691368984),(894,76473118397796776538341508),(901,17114800297),(911,16980091054),(912,1153025970359500945),(913,16174760113),(915,8523301065852391047300),(918,8892375595753301155976),(919,116561655308385),(920,123159665344633),(921,9150598491986426708088),(922,1556661),(923,14093884498194169839678),(924,1148548762098712766),(925,1148544913002610895),(926,3416445),(927,14056855885013754445856),(928,14093884496544566927454),(929,14093884498193834369086),(930,1153061706769506511),(931,136353669521433),(932,314473646385435442613838397520),(933,3383679),(934,3137917),(935,314474553264204533479919493149),(936,2576175539736011317931827882352669),(937,123709488226505),(938,118211594494087),(939,2535603292889062664220725840937040),(940,1013420428419653785),(941,1148557009576755357),(942,1098999269787607236),(943,141295700902008),(944,88520954478622),(945,1139532216055480416),(946,14899929278),(947,1121517267790217349),(948,3416405),(949,9003074081740625051817),(950,116010624778388),(951,1153045214430625945),(952,127008023060646),(953,127008023134409),(954,123709488275615),(955,3449173),(956,14430150854),(957,118211795820679),(958,122060220735623),(959,140754200436937),(960,76473118343762928268026009),(961,1062977068563013765),(962,7379386762146062336052),(963,8855419053362740609158),(964,136905573867689),(965,139104663568468),(966,1098999269652930707),(968,2089138),(969,12752068743),(970,1556627),(971,140203907670193),(972,16174645417),(973,134153036538004),(974,1044947826982305928),(975,1013428127148482695),(976,1116972980930379896),(977,123709756711113),(978,9297843613625530097688),(979,138546787311701),(980,954851641957023828),(981,963858841211764822),(982,1148555359906676908),(983,88517128732696),(984,8892371093253386739848),(985,1728678),(986,17248436385),(987,9150670547930928717944),(988,703187724824897537175839735820),(989,118211795820692),(990,16712007893),(991,959379434061930644),(992,117112082866324),(993,13490135185),(994,117661972889721),(995,1135044009523118177),(996,1153045214363517088),(997,12751806599),(998,954873082366664728),(999,2039977),(1000,77380144848956865694474416),(1001,127008023060627),(1002,109961364316245),(1004,3449161),(1005,140202833797267),(1006,88520954478620),(1008,140750106255527),(1009,574468561313742256951499489417),(1010,13614134027244725207072),(1011,1085497268072259748),(1012,1153060608667197597),(1013,900799097895395409),(1014,1153024870512304273),(1015,1482911),(1016,120960574963860),(1017,1098995421160382485),(1018,127008023134343),(1019,1148555359906676895),(1020,2007230),(1021,62870636653085369849487502),(1022,120960574455941),(1023,9408924972110828871878),(1024,628946386224120657592515461273),(1025,990909029500035205),(1026,14899929301),(1027,1099010815397568681),(1028,2576168112700828905866535981408297),(1029,1098996520874180756),(1030,9445818464106941358256),(1031,76171329727821077353832644),(1032,2040009),(1034,16712106209),(1036,1044962122310688903),(1037,2040033),(1038,5940540695259726127125),(1040,2292179711696774801765023678332960),(1041,1085494518957596873),(1042,954846692007116853),(1043,968391031363379333),(1044,132504305901737),(1045,1044949476249747589),(1046,9408884439714182586569),(1047,2576175540341064627155384631164976),(1048,1117009263874203673),(1049,1153045212417097881),(1050,17181909205),(1051,16711950549),(1052,127558852591782),(1054,140204511600855),(1055,1013427024415490181),(1056,2089141),(1057,13356122247),(1058,9335178530961013309619),(1061,2097401),(1062,130857454854310),(1063,1843368),(1066,91819959591047),(1069,117108727029907),(1070,132504910110884),(1071,114852565098911130903347229),(1073,9445746396066401747101),(1074,77380661420845722727334094),(1075,990909029500133540),(1076,127006345150639),(1077,117108257218696),(1078,14899929254),(1079,8855473099851636269140),(1080,4807210881949974788137229211664401),(1081,140202833797318),(1083,15503605895),(1085,41209272804524322362035595350922215484),(1086,11946500231),(1087,8560329696077853819015),(1089,11946737727),(1094,9445881521099398168751),(1095,136352864411673),(1099,118211594215559),(1102,2576175539736601708340871393149008),(1103,15100747912),(1104,17114800372),(1106,8486515702034146590857),(1109,1035941177416278183),(1111,97866803740807),(1112,14430150751),(1114,10671562900),(1115,119861063303365),(1116,7564011843719496237213),(1117,9335178530960543547549),(1118,12617949353),(1120,14430126287),(1121,15100747924),(1122,1008889887535661109),(1123,1098995421161300116),(1124,140202162667727),(1126,15503532179),(1127,5608467797629438206005),(1128,16711852201),(1129,136903493492905),(1130,15235268774),(1132,1139528917520589001),(1133,8892375592454497796232),(1134,8560329692229227577479),(1137,990909029500231833),(1139,117111478452371),(1141,1085485721992159433),(1143,959381083329470617),(1144,7674750867053080682629),(1145,14899962071),(1148,1482921),(1149,139104127238318),(1151,64987400661665223802036359),(1153,1044959371854258309),(1154,70126184003803232857030790),(1155,8560239617486827618436),(1156,8892375602350102446216),(1158,74961702832839809687953528),(1159,117111478493331),(1160,110511657263239),(1161,109413353537668),(1162,136904230830152),(1163,1076477972109123721),(1167,140750106263724),(1168,83569326497816),(1170,9445872510600199495868),(1171,851279296895164548),(1172,1892524),(1174,1153060607593136285),(1175,11275280437),(1180,136904230756437),(1181,1859774),(1183,124809201172684),(1184,7859249834636969582728),(1186,1044959373129588869),(1187,127007888842916),(1188,1085487370991116421),(1189,9335169515514951745656),(1190,8560302672830822645896),(1191,8855473066865884733464),(1192,1117015859333079065),(1193,8043730788922128744582),(1194,8265100695865148883040),(1195,139102919499972),(1196,1017930627264356516),(1202,1044949476249731207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514247,get4 s2514247 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514247 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127419080530171 0x202a029c0a109e6 0x85c0ed8419099e 0x14c37285050276) (w 0x14e1df84fd0142 0x131c142814907d5 0x3fc32b84fd00a6 0x4ea142c1070c8a)) (q (w 0x155c26984d500de 0x15ac245816f0136 0x1be14286e7044e 0x1242d3823510d1) (w 0x144435409b837e 0x1bc0028009119a 0x93c087809b001e 0x3dc36d813d0c3e))) (q (q (w 0x2012002c1230dae 0x127423883210cea 0xefc28286e509e6 0x85c11382230dce) (w 0x191407f86570db6 0x1e4c4974051820e 0x14c0ed81c7098e 0x41c32280ff0cae)) (q (w 0x1be44b806480a7 0x1b9c09d832108a6 0x13fc36d805100a6 0x8d439a40518dba) (w 0x14400781bf0092 0x1e1405b40498dae 0x187c024892f00a3 0x4f407b8123000a)))) (q (q (q (w 0x1e4c229813a80a7 0x141420986448137 0x85c1128657077e 0x14c19586e70136) (w 0x12417386e500a2 0x1b5c00286dd09fe 0x1b6c09e861f0246 0x126212800581ee)) (q (w 0x3c0f488f90d0d 0x1600286250092 0x7aa024c7ef001d 0xd8c31340518446) (w 0x1204dc37100a7 0xad2028c13d00a2 0x140400241238022 0x24ec30241eb827a))) (q (q (w 0x1422484f108d2 0x83402885cd0392 0x7ac189813d03d6 0x1c42002c13d0aee) (w 0x5243d940518d2a 0x2da0f5c5e1049a 0x11f2082c09d020a 0x13b43ae420d8622)) (q (w 0x2dc049824c849f 0xc8407f87f50182 0xc4e19184e0850b 0x254a195c81910fd) (w 0xdc618483010d06 0xa9416280350635 0x2c3c343eb853e 0xdbc36b4413801a))))) (q (q (q (q (w 0x73c308436586ca 0x105e0058952839f 0x10661cc83ab0825 0x1fb2212c3090825) (w 0x1e2431241b7836e 0xaa4192837088e3 0x11f613387a305a6 0x119c4828003005d)) (q (w 0x113406180750462 0x1e0a03ac90f04ce 0xddc402417d82fa 0x1276137880a88cf) (w 0x1f0226ec3ad0d61 0x9dc47f44e1813a 0x1cc012845e89ff 0x16e158805b0ff6))) (q (q (w 0x3a039c267091d 0x1cd400740a7814e 0xff627683fc88bf 0x123e175874d0b65) (w 0x12a22bac4f70cf1 0x1d120c6c485031a 0x3a242c4930ada 0x28c0074205840a)) (q (w 0x2ae0e480aa8147 0x2ba27cc4f9001d 0x25c00740af8392 0x13be277800e812f) (w 0x3a27dc4fb001d 0x72410a41bf837e 0x4ae095800e842b 0x3a09ac1c90269)))) (q (q (q (w 0xf6c00745a39082 0x846108800e87b7 0x3a2d3c721001d 0x1a6c00745a98f36) (w 0x16ee471800e8b6b 0x241a0aac155001d 0x209c00745bf8392 0x94e129800e8bc3)) (q (w 0x3a094c129001d 0x72430d40a98152 0x2b60e480ac8c0b 0x3a187c30f001d) (w 0x72437e4611917a 0x19d6481800e8c37 0xc62168c1c905a1 0x72422343198392))) (q (q (w 0x6060e48180888f 0x3a1bcc379001d 0x72449345478a8e 0x15ee2bd800e8cf3) (w 0x1b220b4c169001d 0x4cc00746878392 0x1a560e486d08267 0x3a33ec1c90cf9)) (q (w 0x4bc00745358a6a 0x1a6e0e48800825f 0x1f8a0a8c1c902a1 0x1db400746c98392) (w 0x7ee0fd800e8d9b 0x3a123c247001d 0xf4007409f813e 0x246048800e807b)))))) (q (q (q (q (q (w 0x1ca017c1c9005d 0xff400740738392 0x44c33387c4801f 0x726374836b0c52) (w 0x104a1fec4a301ed 0x163a333c39b075a 0x2dc0ef809310aa 0x24c290884e8d9f)) (q (w 0x1be40e480b70176 0x206c38046d18f56 0x1b4637c86d10dfb 0xfc3d047158c52) (w 0xc042124035806a 0xc061fc81ca807f 0xfd2064c37d0191 0xe0c1cb8863121a))) (q (q (w 0xc8427b83a486fb 0x4cc26b87c0872f 0xa7c15480250152 0x23ec10140a98af6) (w 0x1262099c4d5038a 0x23c40ce42038772 0x45c29f419d84fa 0xfe62a287290ebe)) (q (w 0x1652212c27d0691 0x16ca38dc377058a 0x1ac2390c38f0e7e 0x1cd615282770e36) (w 0x10222f1c3210bc5 0xcd426b80a10cf2 0x2843fe46798666 0x19f400882588e7f)))) (q (q (q (w 0x18fc1928371053e 0x1e8c169826708fa 0xe4c3a9800c88fb 0x48a3a2c6b1073e) (w 0x99c3e082a10bfe 0xfc30a83c70642 0x1ac41cf83930826 0x1d3647581238e8a)) (q (w 0x96412b833b053d 0xc443a6800b000e 0xe4c1cf87450246 0xf3c2aa41238d62) (w 0x14b41a1433b8a46 0xb0e07682c28687 0x230c0a480930aa1 0x30442a814b03be))) (q (q (w 0x1bd4388863703be 0x1c0a0a4c7af0586 0x1bd438886630eea 0xb2c0bd85408727) (w 0x47c3b186b30666 0x13cc190871f1182 0x3b437c865d0dd6 0xb2e1ad817b8726)) (q (w 0x5ec16186ad0291 0x17340f386368293 0xb2c37281490eb2 0x5ec16186630e22) (w 0x5ee1a987a68293 0x198c161c3cb0b61 0xb2e196868f0e22 0x213c34681e508bd))))) (q (q (q (q (w 0x90c0f387ae86a7 0x1c7c22f831d035e 0x86c0a482cb06a6 0x217a0a4c2170316) (w 0x16520c5c4e303f2 0x1664035825500ba 0x71c46088a5028e 0x6ec3d083290b36)) (q (w 0x44c05d86d30182 0xd843a3870f0c6a 0x1ca202ec28f065a 0x38402e406b8aee) (w 0xe1202ec34f0e02 0x51e1e48493058a 0x99423584490801 0x9560e487308487))) (q (q (w 0x94c09485210c41 0x13dc2d441298146 0x213c37c42538146 0x8fc41a42cb8276) (w 0x4a416580a30e02 0x8c405c412984a6 0x28c094890f0f82 0x163c26d88ae8253)) (q (w 0x1c0a11fc90f0f82 0x32c38286650e42 0x192430582f91142 0x3fc08387ab021e) (w 0x94e27b812901e6 0xb2e11f86d9016e 0x1c041a7c13b0da1 0xaa211fc23f0596)))) (q (q (q (w 0x24ba165c4491292 0xce426b813b0d12 0x4a436884f704de 0x4c2044353847e) (w 0xbdc3ab80bd08ca 0x120412984e50df2 0x15fc21386ff0a2e 0x1bec38286d90e06)) (q (w 0x32c41a87bd0a92 0x1c0406188a11022 0xe1c19c84d706a6 0x13dc11f873f04de) (w 0x1f3c380423f8252 0xbf40d2860084a7 0x1c0219cc42d0902 0x1c021a9c7030196))) (q (q (w 0x152437f43858416 0x1924305872105fa 0x3cc3808107021e 0xe14332870506a6) (w 0x173437e86f901c2 0x38407f865a81c3 0x190400786e881c3 0x1be41c3838f0716)) (q (w 0x5ca007c7010dfa 0x92c108819502da 0x2441238209007a 0x38412981550ae6) (w 0x244436c403d8e02 0x27c05186e906c2 0x24607086fd0df2 0x1c0404884ef0b51))))))) (q (q (q (q (q (q (w 0x14bc2eb84a88123 0x228438285170902 0x684305842d05fa 0x7ec12485a70dfe) (w 0x20d437484e30446 0x1bf437c80c30df6 0x13bc07082530d16 0xf4381800f0e02)) (q (w 0x27e04882e303e6 0x1d2c17580490cc9 0x1bf437c852f0bca 0xf43818517001e) (w 0x1c0406186fb0e0a 0x138c09486e8801f 0x159c2be86ff001e 0x1c0c04881f3013e))) (q (q (w 0x1b3a007c701007a 0x1d0c10b823f0142 0x1c1407080c30df6 0x1c0437484ed1142) (w 0xf407586fe807b 0x1be42d985e50e96 0x2284382800f0dfa 0x3e38086e909da)) (q (w 0x1c0400780cb0e05 0x20441b086d8801f 0x1bf437c800f007b 0x27411f400f8e02) (w 0x3e00786490dd2 0x1bf437c803d0e01 0x61c010400f801e 0x962010c1310812)))) (q (q (q (w 0x8c4150827b03aa 0x77201ec267121e 0x10ec01e819b0046 0x136c13382a90542) (w 0xf648782310642 0x139444e87910e55 0x198410b87508093 0x1e4411481db003e)) (q (w 0xe3c02484650812 0x1c6439284e503f2 0x1124394870f0c9e 0xcb405085bf089a) (w 0x135c26d826709ee 0xf41b882e90462 0xc84007890f0646 0x24616283b48093))) (q (q (w 0x18fc039843b0091 0xc8c01e83710122 0xb1c1444049921e 0x1dac09387b7013f) (w 0x99c27b89590f12 0x38601e832309ae 0x8c4024809d05b9 0x1a024c0e1121e)) (q (w 0x16fc162815585ae 0x1242138073054a 0x8c4191826701c2 0x120a024c03d121e) (w 0x24bc02440738346 0xb1c16b84168093 0x13dc228876b054a 0x8c419184d704ce))))) (q (q (q (q (w 0x552070c03d121e 0x135c15285bf0bce 0xb1c33c869682ab 0x134c27b84170832) (w 0x19e42a0416d8646 0x22bc12d418789ee 0x1f94254419589b6 0x1caa0d1c4810772)) (q (w 0x840d181fb8f5a 0x193c07e81a5032a 0x1c3c39287190c26 0xc84497800f0d26) (w 0xcc41c384d709ee 0x862698187075e 0x193c07e81a50345 0x1c3c39287190c26))) (q (q (w 0x220a0c3c00f0d26 0x1204101867f026e 0x17540fd874b09b6 0x1c6430981a50956) (w 0x3c349870f0e4a 0x842328477125e 0x5b416d830505b2 0x109c22684490876)) (q (w 0x134c133804902aa 0xdc417482310642 0x3844878323007a 0xebc0c381fa8043) (w 0x242024c387025e 0xba40248155861e 0x4a400e81548093 0xa94213843b0092)))) (q (q (q (w 0xb6c18282d705b2 0xb1403a84170606 0x38401085bb0146 0xc84118803d06e2) (w 0x134c26d84d70646 0x104a010c90f04ce 0x1e8c1cf868307ae 0x163401c82d304ce)) (q (w 0x13dc0108269121e 0xa840148016807b 0xa621d88dc802f 0xa8420c83770121) (w 0xe413f84ff0692 0x2ec03881648093 0x17cc162802b0636 0x11443c088ef054a))) (q (q (w 0xe41ed892f00e3 0x243c2c6803d0092 0x138416984f704d2 0x1c203ac2670042) (w 0x163401e80490072 0xb4c27b8269121e 0x1c6133802109c2 0xb5c070c7c30635)) (q (w 0x8416982c5007a 0x38616280e08253 0x1cc02c81f3031d 0x171c232849b0bb2) (w 0xeec1ef88210b96 0x1ce07e81a50e3a 0x147403987f70cc1 0xb6c30981870e56)))))) (q (q (q (q (q (w 0xb5418282d90be6 0x1c64327869301c2 0x109c226870f0e4a 0xb41748129054a) (w 0xe1c3e080870166 0x1d400780390052 0x243c2c6803d0092 0x138416984f704d2)) (q (w 0xa603882670042 0x1caa038c0390451 0x1ca4039c72100ca 0x19841dd864f01f2) (w 0x43c00b40e18e1e 0x1c407082fd0c26 0x9ec38787250832 0xaa41508023089a))) (q (q (w 0x12403a800f0052 0x243c2c68039007a 0x9a4270826707b6 0x8416987c109ee) (w 0xa7c01c8258802f 0x13422340238552 0x9643d0825d054a 0x9a413383db121e)) (q (w 0x5c22484f70042 0xf608d80168053 0x3f433083bb00e5 0x8a4327870f0c26) (w 0xac01e8729001e 0x2c152839904fe 0x13841ed80290072 0xc4416982c505d2)))) (q (q (q (w 0x11240118303062a 0x243c27b802104d2 0x10e2014c01704ce 0x5c22482a504fe) (w 0xa449782670072 0xa6133802107b6 0xa941da804d0c35 0xa412c82bb04ba)) (q (w 0x112401182c50622 0x13841698269002e 0x13dc487802107b6 0x11a428d401784ce) (w 0x18a2010c3b5127e 0x11c431a402383ce 0x5c27b828f06b2 0x13dc28887008053))) (q (q (w 0xa43c4870e807b 0xc4422484f7007a 0x23141ab80228053 0x4402783490052) (w 0x8419183770f82 0xb1418883150606 0x5c13382a5053e 0x16dc30e40238892)) (q (w 0xa6191837b0f82 0x99c07188290f31 0x8201ec509002e 0x112413388d912ae) (w 0x16041ff404991d6 0x1f04008804e80e7 0x1cc1f986c9022a 0x112400b826700c6))))) (q (q (q (q (w 0x18e2c082bf0622 0x11400886c90f81 0x57409a407384ce 0x1514246859880eb) (w 0x167a070c85d0892 0x38400f85c91052 0x13dc12184d9065a 0x1241bb83b510ba)) (q (w 0x144200fc2670246 0x7c31a40498892 0x13dc13e88050092 0x7e01e8023002e) (w 0x12615681c10335 0x18e0cd80630be5 0x82070c01f0046 0x38413c87330052))) (q (q (w 0x13dc01180490892 0x12d2014c01f007a 0xb84482867b00ea 0x252c16887b70036) (w 0xa44ab85dd08d2 0x5c011844904ce 0xa600f803d0e02 0xa44a386a700c5)) (q (w 0xa600f802304ce 0x17cc234856f0961 0x66c14b82e1051a 0x7c01480c3120a) (w 0x7e22482670046 0xec12182bf0769 0x1f042ee802f09ae 0x7c001867d0d2a)))) (q (q (q (w 0x112400b826709ee 0xc944a280aa803f 0x7c199833509ae 0x112400b826709ee) (w 0xec46d800a803f 0xc8c2df825b0486 0xccc28c878d09ae 0x7c224826709ee)) (q (w 0x96c18186908047 0x99c19284170b7e 0xc0c35040298892 0x1dfc289402f8016) (w 0x97414f8401095a 0x1f0404a82590b22 0xbc00b84f70052 0x7c01183ad0736))) (q (q (w 0xb2a014c2670892 0x8c1cd802900e6 0x7e2248267003e 0x105c01786750569) (w 0x1efc3e0831309ae 0x15ec22484f7014e 0x82011c267003e 0x96c14f85470622)) (q (w 0x112412c82af056a 0x8c133801f0af6 0xbc18589648043 0x19d426b85b48047) (w 0x99c01180208053 0x86224801f0052 0x8e31483570c55 0x112401484d91225)))))))) (q (q (q (q (q (q (q (w 0xbe133801f0af6 0xa92011c4610045 0xaec26c802f10fa 0x7c2bd80290042) (w 0x18d2017c2670892 0x17fc152403d86b2 0xf4380404984fe 0x124011870f00c7)) (q (w 0x100409584ad0efe 0xddc4b2802f063e 0x1e8c19182bb0a8e 0x7c2bd80290042) (w 0x112400b826709ee 0x148c12186b2803f 0x137c295402189a2 0xa62b5888c8047))) (q (q (w 0x1c02017c09511cd 0x5c31a87bb06b2 0x1622024c3a30e1e 0x1ce05380a501ce) (w 0xbe00b802f0092 0x5c017844300e5 0xbe133802f066a 0x89c112887b0e55)) (q (w 0x13940fc893b042e 0xe7c1d087290b0e 0x1144054847d070e 0x48c01f884f0e02) (w 0x7c13384f70f46 0x126017864f002e 0x12c0cd831b053d 0x242bd80e3100a)))) (q (q (q (w 0x1e8401283ea8013 0x1f2a004c0110012 0x25c3d0807382d2 0xddc004845101c6) (w 0xccc00883b50be6 0x13dc26b83f70f82 0xbc00b801f04ce 0x1f2c02740098092)) (q (w 0xd40088169009f 0xa64071857b06f2 0x242c3829d08a2 0x5c00f826709ee) (w 0x13a004c049005e 0x6fc01a83890a6a 0xa64071857b025e 0x5c133829d08a2))) (q (q (w 0x1e840738072806b 0x247a024c0170b12 0x38c29b853302ba 0x124192857b0666) (w 0xc7c20080130306 0x5c13384f7006a 0x5640ad8102806b 0x1b0c0ee85990e3e)) (q (w 0x15ec071804b00c2 0x135c3e080110092 0x99c004803509b2 0xc72004c02f002e) (w 0x114420286c3024e 0x15ec19980e3059e 0x5c13384f7064a 0x38c36687c0805f))))) (q (q (q (q (w 0x12402280130022 0x2600b8009005e 0x1eec2f080970b19 0x10ec4074011803e) (w 0x38a017c71907ee 0xfc154803588a2 0x7c133870f0f46 0x1262e68009002e)) (q (w 0x99c15487351009 0x72a025c4510012 0x161c26c87390d8e 0x13e11382c50e36) (w 0x25040cd802b00c9 0x1144362804b009e 0x13dc06785f301c6 0x2400b801f04ce))) (q (q (w 0xae02483dd0b9a 0x11442c382271275 0x7c13384f701c6 0x193c1d685cd002e) (w 0x1f4309402b8056 0x542025c1a1034a 0x20ba027c01f04f2 0x153c1748661077e)) (q (w 0x9dc06d82a10096 0x12041ac87010f76 0x13c38c842d0a06 0x18d439282670d26) (w 0x1242e68009002e 0x199c015872b0e52 0xa92025c3ad003e 0x99c1ac870104ee)))) (q (q (q (w 0x12400480170c6a 0x12a027c01f0cce 0x1c02025c04f08a2 0xbc1ac82eb1162) (w 0x193c2d985e50e96 0x13dc015872b0096 0x18d400f872504ce 0x1ca402485cd002e)) (q (w 0xac35880628057 0xa92015c0170092 0x1ac44a58277006a 0x1734004801704ce) (w 0x5c01e40098056 0x2602480090e02 0x231a017c5690799 0xf4c45b403589ee))) (q (q (w 0x1261e28594807b 0x12e28483670465 0x13e02587d50dad 0x1892030c4750825) (w 0x1eec312406386da 0x1ce00e836d0c52 0x18ac03980cb0c69 0x18541a3407381da)) (q (w 0x113c06f8019059a 0x150411e84d109a6 0x11dc278839d0a7e 0x15cc04d863480eb) (w 0x230203ec0ed0c56 0x1aa403a86b709a6 0xe2423b807d0a76 0x1d6111871f09e2)))))) (q (q (q (q (q (w 0x21409889130695 0xb2406482710812 0x1b0426884d309aa 0x13c4076853b0a7e) (w 0x18d203ec6a908ee 0x1d403e857306c6 0x1c7c1c4821d0c4e 0x89c076862b0446)) (q (w 0x602039c073044a 0x21dc06e86b108b6 0x33426886290b72 0x22ec099801d0b22) (w 0xe7405283af012a 0x18d404d863509e2 0x8742b9823d0aee 0x3b431582230e3e))) (q (q (w 0xe2423b8169044a 0x26c315407580e6 0x118c250407d81da 0x1f431a88110496) (w 0x132c49683b101b2 0x1c7c10e80750fd2 0xe2423b84f10446 0x2304314407580e6)) (q (w 0x195406586350632 0x14fc269851f0756 0x2b423b84f10a76 0x1ac4460841880fb) (w 0xdb431486250642 0x15cc2bb8635003a 0x1cc03a80ad00fa 0x88c38f838902d2)))) (q (q (q (w 0x18a039c0ed0c56 0x30c031c635003e 0x1d432180e280eb 0x190c42740758186) (w 0x1f4403884e80fb 0x13dc1fb80750c56 0x213c225830680eb 0x1f62c0872308da)) (q (w 0x230445288ab02bd 0x12543148321068e 0x11941c38022812b 0x49c04a83e110ce) (w 0x17d439e884f0aca 0x18d403e86330e86 0x1d43168517106e 0xe24039863702d2))) (q (q (w 0x18e410b8223043a 0xbf43354023844e 0x6dc31285fd07c2 0x14244a7858306da) (w 0xefc39b85f90bb2 0x120428186370c56 0x1f631686390c66 0x49c03e87cf0c69)) (q (w 0x2024178807a80fb 0x145c3a4852b03ea 0x1ee216850309ca 0x18a204ac8110c49) (w 0xa3c1aa805b0ef2 0x42c3158685012a 0x9c19c85fd0356 0x141430b863300fa))))) (q (q (q (q (w 0x140c31b862b077e 0x18a02dc6390c5a 0x185c0fe805b0a92 0x8c31583bf0a0a) (w 0x5a403a862d0a06 0xe2410e8223042e 0x89430c82270c72 0x14c011c0730c6e)) (q (w 0x18d440887cc80a7 0x1952029c02300a6 0x1014166805b8376 0x49c228818904a2) (w 0x11e402d40638aca 0x213c228806304a2 0x13f43a7861703fa 0x16e31b88110c6a))) (q (q (w 0x1df42c8847f109d 0xff402d83b70d72 0xa3c40886350de2 0x14c315804f0c4e) (w 0x18e4039802302d2 0x88c10e8389044e 0x206c31a4023842e 0x8e029862b0046)) (q (w 0x9a029c677004d 0xe3430b405b8c22 0x107c24b842080c7 0x1d6095802680e7) (w 0x1f615682b70765 0x1b204ac167004d 0x17fc3068027076e 0x2ec36d8033006e)))) (q (q (q (w 0x1fac0e740339222 0x1b8c2e0834680db 0x296087860e812f 0x11a053c7cf004d) (w 0xdc01340a9802e 0x3263858026806f 0x336425857f1271 0x932067c5170315)) (q (w 0x204436985a50182 0x33400780d98186 0x1c8206dc61f0a12 0x82c37380dd877e) (w 0x1b6c322865700da 0x204430f84a30b9a 0x44c08380ff021e 0xd8406dc0db01e6))) (q (q (w 0x15fc2b3871281bf 0x38e06f884b01c3 0x40e1d3830d0edd 0x1c32085c0c30b49) (w 0x36c275881506c2 0x30c15e41158a92 0x30c40d87068237 0x3c06c81148253)) (q (w 0x1f7206cc509019a 0x17d439e80d9019e 0x45407185cd05d6 0x162095c0df0252) (w 0x126c3a585d9031a 0xbec2f785e50bda 0x18340fc8391019e 0x43c3ee881d0e12))))))) (q (q (q (q (q (q (w 0x4ac1e180d90226 0x145c2e680b3005a 0x140c06d81150856 0x36607180df0252) (w 0x15fc01980c10b19 0x140c06c87611096 0x37c094842b0902 0x38c2a4810b022a)) (q (w 0x33400780db051e 0xcb43e340338a12 0xce01980cb00a2 0x336061855f0451) (w 0x16ba06cc3210abd 0xc8422980db912e 0x1ef406c883501bf 0x30c06580330dea))) (q (q (w 0x38c46986a481c7 0x32c37a88350afa 0x5c37240e38066 0x3c3478355022b) (w 0x32c028850901c6 0xce019806680a3 0x139429787f30399 0x32e468803280cf)) (q (w 0x2dc05d87cb12a9 0x3c1e087af106e 0xbac10b83b70236 0x14428480b30e86) (w 0x19a071c0cb0066 0x1ecc32581f9029e 0x105426281370566 0x5c36d8275081e)))) (q (q (q (w 0xcc27685cd00a2 0x10b42408503109e 0x17dc2e885fb0b16 0x17d439e80cb004e) (w 0x38e028851701c6 0x37e352855f01bd 0x3c28783210f7a 0x13b428480c301c6)) (q (w 0x38e06584a30066 0x13b428780c301bd 0x37e01987bd0642 0x20ba08dc0cb0946) (w 0x1914082806d0c0e 0x17d439e85b31022 0x3c05883b906aa 0x9c21680e30236))) (q (q (w 0x173428184810196 0x128c01980510a12 0x38e1aa800e8163 0x1c1c251850901be) (w 0x30c36e8033106e 0xcc00b80cb0162 0xc8406687bc8163 0x33607580328197)) (q (w 0x43c326806d0e41 0x1b62e680f3020e 0x3c06fc6d308a5 0xcc28480c306aa) (w 0x33432f83bf00da 0x144058861f051e 0x38c065803280db 0x2c430f850900da))))) (q (q (q (q (w 0x32e04e810880db 0xcc03688370e19 0x382036c0b1019a 0x1b4019883506aa) (w 0x228403680170dce 0xed2058c03309da 0x2f4463810708ce 0x14429380a10daa)) (q (w 0x1ef406c8321102a 0x13b428480b1001e 0x1612028c0c30066 0x364435805101b6) (w 0x3c28783210f7a 0x13b4450806d0162 0x3e06185090066 0x1cac38987550ae1))) (q (q (w 0x1bc27a4033801e 0x8e41f4892e80a3 0x2ec2e681df0712 0x88c34c872880db) (w 0xbe42d781df0e42 0x193c04b86130e1e 0xf64337838100da 0xd1444b88c1076e)) (q (w 0x144019800f0b9a 0x3cc08982b3014a 0x8a443584f50176 0x14648987788067) (w 0xce4358033099e 0x1c9a036c163004d 0xb5c25c406f8fa6 0x18c424581710f2e)))) (q (q (q (w 0x1aca04bc4370ad6 0xcec1408437101a 0x2963cb856b0916 0x10dc04b882d0041) (w 0x155c26884c9014a 0x862b5848b044e 0x10c438387710db5 0x1aca04bc70d0852)) (q (w 0x8c441180a58f3a 0x2c621f84d706fe 0x2f61ea83d10d65 0x262066c1b50311) (w 0x36600781071222 0x31425f8213065d 0x1ee4069821b00aa 0x126c3a5877700ae))) (q (q (w 0x17942f582f305da 0x16cc0fc87210bde 0x184c07d80d90c9e 0xe2c02e86e30f86) (w 0x3c38e80b3005a 0x17342738087077e 0xf64337892480ab 0x21e22b802680af)) (q (w 0x1f3201fc311007d 0xf2c05e40d986ca 0x36e1568574817b 0xa2071c3d30849) (w 0x6fc2e740298456 0x3ee07f815681d7 0x9a082c4cf0d0d 0x6c40134109835e)))))) (q (q (q (q (q (w 0x46e0928026821f 0x9a092c1b9004d 0x112c013412988b2 0x4be21e80268257) (w 0x9a098c451004d 0x111401341338882 0x1360268026826b 0x9a020c041004d)) (q (w 0x4e4013403b8076 0x50e0a180268273 0x9a0a0c141004d 0x4b40134127824e) (w 0x1160228026825b 0x9a0a7c159004d 0x584013413f827e 0x5560af802682a3))) (q (q (w 0x52a013c165004d 0x1d4203414b829a 0x7c2a1407589f2 0x16341b68363098e) (w 0x55e0928026829b 0x5662c685490f41 0x2520adc1410841 0x89c13040b5816a)) (q (w 0x57e0f6821482bb 0x163400f8293098d 0x1d6095807482c3 0x1e820b0c1610b39) (w 0x77a0b0c161001e 0x58446741638282 0x7a403a416582b2 0x5940b0859102b2)))) (q (q (q (w 0x1d62c6825704ba 0x4e00981618b36 0x13d20b0c04102c1 0x59e2cd806d025a) (w 0x27a0b4c04d004d 0x135420d409f895e 0x5b62b180650f22 0x1fe096826b00fd)) (q (w 0x5c60268087054d 0x12ea024c3c70091 0x11ac09285810256 0x216c2d54181861a) (w 0x61e020883e8307 0x63631b801d0c4d 0x60c0c7c03700e9 0x14e40c381130176))) (q (q (w 0xd6c1a886d70307 0x2ea0cac1e5092a 0x4b40a8418f831e 0x1b4c04780748347) (w 0x6ae08380b70182 0x77c2b188970a95 0x61c4528032835f 0x16cc36b86db0642)) (q (w 0x1e42fa873d019e 0x1b7424081af042e 0x55203cc1ab0c8a 0xa1c03a81610236) (w 0x24a40a2859b0212 0x189403c811b8282 0x1b6437281e703ca 0x2843d4407989fa))))) (q (q (q (q (w 0x55602080c10172 0x7ac0aa802302c5 0x79425181410b36 0x1e41b3836d06e6) (w 0xdc01941b1832a 0xc842298155036f 0x6fe09f81de8373 0xc843bc88c103a1)) (q (w 0x6e40e5c0230383 0x7fc2a141cd83ca 0x1ea40aa86d30176 0x7940e686270dd6) (w 0xd9c1b683730362 0xdb438a819500f2 0x1e60ca807906e6 0x1424340813b0e29))) (q (q (w 0x67c145413b832a 0x67e076862a832b 0xcdc019811112a9 0x3b446087630daa) (w 0xd9c375832109e6 0x1e40cf80ed0db6 0x24c03a419f8276 0x24c088814c8363)) (q (w 0x106436a83370066 0x1cbc19084f31182 0x128c0cf836d0c4a 0x1e60f3813b00f2) (w 0x9f40c882db1055 0x1c1c339814300de 0x10cc2148097009a 0x1d2037c4a3084e)))) (q (q (q (w 0x64416d832b1056 0x9f4339843b07ee 0x4ee3e98545012f 0x4ec21f827d0239) (w 0x1dcc05883e6823b 0x9f43e9813b023a 0x47635a86b28163 0x50e2f0857b0b25)) (q (w 0x1be20a6c5791005 0xdcc36d835f09ba 0x31a0c8c36b0dd6 0x178c0a686b50736) (w 0x31c0c886b2818f 0x1bac37c86db0bc6 0x31e1b5835f06e6 0x53606380170c55))) (q (q (w 0x166c0ed822f0295 0xe403a87d3038e 0xe605c8043009a 0x18ac0a681ab0e61) (w 0x1ad40524043818e 0x1a7c46486b2829b 0xd437586f90642 0x18ac37c809d0642)) (q (w 0x14e436d83670dd6 0x143a021c0c70086 0x210c0ef84cf0aa6 0xd141a381d71156) (w 0x52a063c8c90186 0x19b41178553040e 0x143c28881dd03b6 0x31c26684db0186))))))))) (q (q (q (q (q (q (q (q (w 0x1c3a063c0430e1e 0x10c06381919022 0x1acc1e98348818f 0x1ef20cfc69f0c2a) (w 0x64436d41cd8cda 0x31c37c862b06ba 0x3c38740c78086 0x1c3c00780c68323)) (q (w 0x5c29c40438086 0x17340f28190818f 0xd601a86b28323 0x1cc20e7c13f00c9) (w 0x3c38786f90152 0x5fc0f782148153 0x25411382450106 0x4942e6804d010e))) (q (q (w 0x6e437540838ad6 0x10c04186db06ce 0x2a40c8800f0e1e 0x255401a40218042) (w 0x1a7c19486eb1182 0xdc36d807506ce 0x1c3c0c8804d0082 0xea201ac0a9001e)) (q (w 0x20e09783f7025a 0x5320dcc86b0b26 0xd9c36d813504fa 0x1fd439d81b90dd6) (w 0x2a4007870f0322 0x38c052414d806a 0xd9c36d813504fa 0x53419083270dd6)))) (q (q (q (w 0x2a4007870f0322 0x1e740cf40a5806a 0x6c12080b4829b 0xd0405c80bb10ca) (w 0x134c0a682770b82 0x25205ac1310652 0x16dc18e81090262 0x1941a387910272)) (q (w 0x1b6c05a8039039e 0x3c38786eb06ce 0x2a40108035014a 0x55401940218322) (w 0xd40108321065a 0xa82010c1910152 0x236413185470122 0x178c19086b50d66))) (q (q (w 0xd413f8010806b 0x98c14a811c8023 0x10d44a840358bc6 0x1943bd814280cb) (w 0x1940084035806a 0x19443874011806a 0x4436d8373006b 0x46010862b0086)) (q (w 0x10e0f181290a21 0x4437c835f0069 0x2452008c0210c56 0xd61b5870f06d2) (w 0x8431580110dd6 0x1c3c27680428023 0x173401a86eb03ce 0xd7440286f88043))))) (q (q (q (q (w 0x41429240438db6 0x30c13682710bbe 0x19c412740658642 0x8ec03b40a58642) (w 0xbec055860d0a1e 0xc5c337829101ae 0x157c0e082730562 0x9bc1a388c10216)) (q (w 0x19405e80a504be 0x1f643de866d0062 0x10c1db87410bee 0x2cc00887130a2e) (w 0x1c34215832109da 0x1c1c1ae86f90a92 0x1b6c1b9870f0186 0xc407887108063))) (q (q (w 0x1c3c01a86eb0b9a 0x8601086db06e6 0x173400880790e25 0x84315800f0e1e) (w 0x18ac00b80318e1a 0x1f4c04b40358042 0x19624084108087 0x105409b813102cd)) (q (w 0x19a203bc04d0902 0x158c03e831d047a 0xd1c1ca8139099a 0x3fc0d581450366) (w 0x129417a82ee80f3 0x76c267854108ca 0x8641ba82170292 0x19bc1ec84bd0a2a)))) (q (q (q (w 0x13f438486bd076e 0x14ea03ec7110e26 0x133411e861508f6 0xd143b288f309a6) (w 0xc7438f817500fa 0x174c2fc81f10272 0x1e4139827700ee 0x79402680b90c0a)) (q (w 0x17942ea80cf0e22 0x2c4383848100ca 0x1f0c07f87af0c1a 0x1bac0d580690c96) (w 0x1c34018806f006a 0x3c38784fd0b9a 0x4438980210c56 0x11cc11e84b68063))) (q (q (w 0x2ec0bc81b50616 0x8c411183890c2a 0xd143b288f30d72 0x16201ac27704fa) (w 0x86c24d874b090e 0xe443a785ef0bca 0x5c375808d0316 0x13f438486bd0f5e)) (q (w 0x1c4c28b87c30c1a 0xa3c002871103f2 0x192c251800f0e1e 0x9f438385cd0356) (w 0x18ac0188035076e 0x13201ac0110042 0x1c3c01a80bb03ca 0x8431585cd001e)))))) (q (q (q (q (q (w 0x1bac10b874e806b 0xd1c3bc83b70ac6 0x1438880350692 0x1c3c27e85cd051e) (w 0x128c0088713001e 0x18ac0d5864b0062 0x44401940058042 0x1fc2018c3210006)) (q (w 0xc44aa88b50cde 0x1bac19088051182 0x4400286db06ce 0x84315800f0e1e) (w 0xc19081b6800b 0x1be406387308067 0x18ac007870f000a 0x5043d940058042))) (q (q (w 0x5040b040218ee6 0x76c0cc814a806b 0x9a037c1c70b36 0x1de0ef81dd0dde) (w 0x7140ef813902e5 0x143203cc59f0442 0x4fc0ab407d8cda 0x5040998026812f)) (q (w 0x2a60e38790814b 0x4cc24581411099 0x50409788388163 0x1de03b806c8167) (w 0x3aa05ac13f0076 0x2f610282e30272 0x25e01d8087012d 0xa42ab848b0295)))) (q (q (q (w 0x89c0ef879109aa 0xf3c030833c8053 0x18617286230832 0x1c005800d00e9) (w 0x165c3cf8074818f 0x51c20940eb8fb6 0x92a078c4850546 0x89c0b141058226)) (q (w 0x3400581648217 0x121434f8007800e 0x148c003400b828e 0x1e1e4802f0ab2) (w 0x360e380ab0805 0x63a017c5a1018d 0x2ae089885b030e 0xbe2ed83f1005d))) (q (q (w 0x31a02dc0bd00b5 0x44c2ed88630206 0x49c23687e6817b 0xfd416780c68207) (w 0xc02088c3830f92 0x20f42ad827d09aa 0x4761e4822710e6 0x10601b804102c9)) (q (w 0x622094c72f0021 0x3c4027405f80be 0x1a027c1290ada 0x13c2b682270302) (w 0xf2402782ff0252 0x10bc36d40078252 0x1e00387c4809f 0x1fa008c3630021))))) (q (q (q (q (w 0x9dc08e407f8262 0x44078c56d10e6 0x42403c411d800e 0x722094c12d012a) (w 0x47608e801106a2 0x2a40e7812902c9 0x2094094c131009a 0x16e02d8007023a)) (q (w 0x49c23683430129 0x31c1e783270be2 0x21c09284890ca6 0x5fc03c411d8ad6) (w 0x494043804d012a 0xa3c07b801080f3 0x4602d84a3000e 0x134089820d034d))) (q (q (w 0x1e4313413f810e 0x1c008815d03ce 0x1e2e6805b0ad6 0x1ad4071879d0825) (w 0x4613e8135009a 0x1da003c10b000d 0x4bc41c8073004a 0x1eb2012c14107ee)) (q (w 0x16e0b5822f03a6 0x76c2ae81a90571 0x794003405b80b6 0x1ce113816c800f) (w 0x16a003c0070b99 0x1e4426a822700e6 0xa42b1875480b7 0x1702014c56b044e)))) (q (q (q (w 0x1340ea834710d6 0x201400340738642 0x4c4096809480f3 0x13dc24e4143808a) (w 0x158403040a18142 0x42c0e0414788de 0xa3c0a4c007044e 0x5363fc86ba8297)) (q (w 0x5320aac79502c9 0x114a0a6c6670d3a 0x28c46340b18162 0x52a051c4fb0642) (w 0x18920a5c5a303ca 0x1cb20aec63711b2 0x18920b0c087009a 0x51c08a401f803e))) (q (q (w 0xf3c063800702ba 0x4560a5807907a6 0x13443581d502c9 0x51e00380330292) (w 0x1ac409880910551 0x89c0a68155008a 0x98c29383c9039e 0x52c08a81470c4a)) (q (w 0x1e41e983cf018e 0x5840584091800e 0xf3c06380070066 0x24400f807907a6) (w 0x2460f2814b000e 0x98c2bd85c10ef1 0x24405186250bc2 0xf4c1e780c7000e))))))) (q (q (q (q (q (q (w 0x168c0f3814b00f2 0x18e031862680f3 0x5040ab859b0081 0x49c04a40918266) (w 0x33400c84048147 0x54200cc46d024e 0x4940ab84c10026 0x1354422401387ee)) (q (w 0x33606d85948163 0xc8404987f502b1 0x19f4358845281b7 0x27604e87f0822b) (w 0x3320a3c4eb00f9 0x45406b40cd8502 0x15cc1fd40d78186 0x4561c3824f01ae))) (q (q (w 0x88c29e87e103c1 0x78c03e4149925a 0x5362b9814b89d2 0x15cc10784e90291) (w 0x534313838d0c2e 0x18aa08ac115070e 0x45403e814983c6 0x19a03ec4e90ae6)) (q (w 0x54c2948051037a 0x18940fb849100f6 0x1ac42c5873d0bb2 0xbac2fd85f50bf2) (w 0x18dc31984810a2e 0x78c016862d0c5e 0x1d9c2a4807d0186 0x13b406b878d0642)))) (q (q (q (w 0x141c38805076e 0x1e94313402d814e 0x1440f180a680a3 0xb603e802d000a) (w 0x19e293875f0295 0x18e43ad80d700c5 0x18e1c384e900ce 0x201412783cf0079)) (q (w 0x19e29886f6807b 0x77c26a85070aad 0x324033407b83b6 0x18e2033c1e3039a) (w 0x18c0338051007a 0x51a01ec02d070e 0xb401e80e10292 0xf6004888e805b))) (q (q (w 0x14601686350e1e 0x1c3c02883ed0c69 0x2014379402d805a 0x3b4394864f0722) (w 0xf1c1cb4051805a 0x1bcc1c38063878a 0x14407687290722 0x27a028c02d0c9e)) (q (w 0x9ac0a184050212 0xfbc35c8075025a 0x19e37181310efa 0xa0c03a854d0345) (w 0x56c260859b083e 0x22e203ec3f70282 0xe2411b823b029e 0x1142c481550b36))))) (q (q (q (q (w 0x27e13289650552 0x1f2064c8050e8d 0x32403340d7825e 0x19e08680ed070e) (w 0x3261c380630e8d 0xdf40988309013d 0x12408680c90dc6 0xb431a805100ce)) (q (w 0x34421405181ce 0xe22987790006 0xb400080a700a1 0xb602e8660801b) (w 0x1b54049803102b1 0x1bcc3c58321066e 0x146394800d070e 0x1441c681ab0c9d))) (q (q (w 0x32028c00d0e1e 0xc8404e4067816e 0xe2c1c786f30c9e 0x341c3870f00a2) (w 0xcc0c381b080a3 0x26401b80ba8127 0x24c37983910c9e 0x3b4394811300ce)) (q (w 0x144000800d00a2 0x1462c080bc806f 0x19e25480650ba9 0x36006800f006d) (w 0x1c3c31a803d07d9 0xb0402c82aa806f 0x34c06a83bd018a 0x141424d874b0436)))) (q (q (q (w 0xefc2f785e50e42 0x7e42d985170a06 0x1d0c0728740807b 0x35c330871901ea) (w 0x179424d874b0eea 0x1cac28b852f0bde 0x22439284e5001a 0x3b439481f90c6a)) (q (w 0xdc327849f006e 0x16637186350e8e 0xdc1d180631009 0x1d1c371405980b2) (w 0x166073863500b2 0x18e3a981bb018d 0x50c202817d0511 0x9ac09680898262))) (q (q (w 0x11543be86b902b2 0x11940a7805e8127 0x3c401b405f8712 0x1fe022807e8133) (w 0x4c403f80b500e9 0x126c06980bf010a 0x7e406780f50bde 0x1ca4006864f015a)) (q (w 0x48c379808b01da 0x198404c872b0c6a 0x17a03fc0370586 0x14ac2cd823b046e) (w 0x11439e858902aa 0x99415489650bea 0xedc02483e30e82 0x4c406b80930e32)))))) (q (q (q (q (q (w 0x145c03f810d06fa 0x139400680990e56 0x16439280ed0e52 0x12ea02cc0e7006e) (w 0xf9400184730266 0xbc1a286ab0092 0x3b409285810642 0xe01b80590b5a)) (q (w 0x5fc20280150129 0x4ac355801908da 0x16b409285810302 0xdc02c80ed0006) (w 0x25435f89088007 0x660438075008a 0x6409085bd0d55 0x1f44088810d012e))) (q (q (w 0x4940018311010e 0xdc02c858101da 0x10641d2400381ce 0x6619088c1023e) (w 0x1cfc01bc2df02b1 0x23041a2841907b2 0x6422983210fea 0x1bcc3c585450062)) (q (w 0xd8437140198006 0x1bca00cc70f0032 0x8b4330806100ba 0x149c00c872b0ebe) (w 0x36c35140198dc6 0x1661b086f28093 0xc07f828501bd 0x18607c80dc80bf)))) (q (q (q (w 0x1ca4030805f0cc1 0x193c38786e305ee 0x17e371870f00b2 0xc03fc03108a5) (w 0x2140508048810b 0x1cac001832109ee 0x1b8c00c805900be 0x1d200cc70f0e4a)) (q (w 0xc84019886b04d2 0x12602686f30f16 0x2e449d85b7080d 0xcbc0ed825f068e) (w 0x85c2618563037e 0x8438c86030e82 0xefc024813109e2 0x1da402682290cc2))) (q (q (w 0xf7c2e1874b0b8a 0xefc02484e7001a 0xc02682290cc2 0xbf43e186128043) (w 0x99431e86de80bf 0x21609882e5018e 0x21203dc22700f5 0x1cac3af80110546)) (q (w 0x124046805f0042 0x134114866101f2 0x6438787250c9e 0x19a008c5270006) (w 0xc3e18613034a 0x17c2818481085a 0xf4c03d40218006 0x84395875f0c46))))) (q (q (q (q (w 0x4429387250e32 0x1d2008c70f0032 0x8607f80710182 0x12600c813b0021) (w 0x67416382c507f1 0x45c35a85950bd2 0x124395875f01c6 0x64293801104fa)) (q (w 0x4a400140118006 0x8a433080610e56 0x1c94001804d00be 0xedc10b87648093) (w 0x17943a582eb0e86 0x21c4204405f8b66 0x2bc00d861304ca 0x142c49d84cf01e6))) (q (q (w 0x1a401c87c3076e 0x16c05482270f22 0x10b402f872b002e 0x193c00687190092) (w 0x1dca00dc7250006 0x6c02182270ac6 0x1c3c00c80110e52 0x6609880a28023)) (q (w 0x1d2c3a18217035d 0x1cac28b852f0bca 0x139400687190016 0x2e00180ed0e52) (w 0x17400dc0ab0de5 0x1c9400581010cc2 0x3b439481f90dc6 0x193c00880010006)))) (q (q (q (w 0xc08980688017 0xda005c0110016 0xc843fa80cd0142 0x1b8c03f80588023) (w 0x4400540378006 0x46001870f006e 0x6140bf84cf0401 0x17433080fb0bbe)) (q (w 0xdc49480110de6 0x1b8c00580030e1e 0x1bcc161802c8023 0x440898581005e) (w 0x46371800b0006 0xc7402a806b02ed 0x1cc09c80b90de6 0x49401380950e56))) (q (q (w 0x8a4330800b010e 0x4740018011009a 0x1e82016c0110016 0xc601881d500de) (w 0x12cc11a819303bd 0x11240d684690a02 0x15a01bc2e70aee 0x21b413b8235099e)) (q (w 0xe60a281df03ba 0xde00880370015 0x177c01080811169 0xdc394803d0cc2) (w 0x3f401886f3011a 0x3439587c30c26 0x128c327871d0d96 0xc008828f0016)))))))) (q (q (q (q (q (q (w 0xa4387802d0e32 0x1c3c008800b005a 0x1edc11887b0801b 0x863e9811f0ee6) (w 0x1dcc1ca84d71045 0x44006802104fa 0x1072010c0030016 0x108c35a84d70f6e)) (q (w 0x10fc13e80210ffe 0x36008800b001a 0x2c001869b00c5 0xc0758011001a) (w 0x86008800d0016 0x1f4c07486e10f41 0x4400683110042 0xa005c0030016))) (q (q (w 0x102001c00b0356 0x2e05d80b7011e 0x9dc0b8400d820e 0x29c00140118606) (w 0x78c06181ca8043 0xa6001802101b2 0xa449081e30041 0x2044001800f0042)) (q (w 0x140c03240038006 0x101414d80148043 0x43c2368127012a 0xc340401582d6) (w 0x5040ca40298c6a 0x1aba016c3f7025e 0xc600187290012 0xc380802b1061)))) (q (q (q (w 0xa401886350a4e 0x4cc46a815a8053 0x11c380402b8282 0x1c02018c3dd0006) (w 0x243798003069a 0x6c38740098062 0x1c0406880290012 0x227c387401b8006)) (q (w 0xa400d804d0012 0x4b44a680888037 0x4fa014c13104d6 0x400d40318b02) (w 0x18a2000c0090e1e 0xc07786d906de 0xe000800f000a 0xe00188110001))) (q (q (w 0x6001881b0001 0x1d2001c93b0b0d 0x66a004c0450076 0x2007c29f12ca) (w 0x1514016401b83ce 0x18e201bc01b0c5a 0x6c31680370216 0xdc20681ca806f)) (q (w 0xa3c1ad804b0c52 0x40f2801b0002 0x43978706806f 0x50409980128077) (w 0x4cc0b787050027 0x18b40098628807b 0x102a009c0370036 0x2940ec802b122e))))) (q (q (q (q (w 0x49409981410046 0xdc00d862d067e 0x12a009c013051e 0x103414780230382) (w 0x6c00086290026 0x40f2800106b6 0x20c22180748027 0x4c07b80008057)) (q (w 0x4c00d801e806f 0x18ac31980010136 0x6200fc01b006e 0x4e410f80198212) (w 0x8c0e381df0012 0x6c00986250bbe 0x11407680288013 0x6fc00f84a302aa))) (q (q (w 0x4c00d86250046 0x1e409a807c8053 0x12642ea40378002 0x6842328137094e) (w 0x4b40a1840500da 0x18b44a7813104d6 0xa431583bf006e 0x8c0df8155008a)) (q (w 0x7c25180090c32 0x431480790c72 0x26009801b0c4a 0xe7c4b2802b08f9) (w 0x1e8c27b8587007e 0x1bc400e83f704ce 0x4d40008009067e 0x7e009801b0c4a)))) (q (q (q (w 0x7a014c17b0319 0x400980f70946 0x3c1568002803f 0x99c3d184f7007e) (w 0x3dc251801f0262 0x4c312862b0de2 0xa40118527067e 0xd5c000801b0012)) (q (w 0x40f280010012 0x46c04886fe8007 0x57c08240098006 0x4942c080cb1066) (w 0x1b44001400f8006 0x1b4c01a80ba8027 0x2e00580028037 0x6e00181130035))) (q (q (w 0xbc0f680150429 0x44c0188249020a 0x144092858101da 0x1e400187170256) (w 0x2600480010026 0x2ba00ac01b0025 0x1a405d80c103fe 0x44c00580ab016e)) (q (w 0x2425180150006 0xa004c0050026 0x65c013400b8122 0x2cc14582e108ba) (w 0xfdc097814100a6 0x40c0074013804a 0x14000801d0026 0xc004833f002e)))))) (q (q (q (q (w 0x4c2a68168801f 0x50402982e10016 0x1c09780030166 0x2419f800f0002) (w 0x1c0558118800f 0x4004833f000a 0x420683570006 0xf406b8704800f)) (q (w 0xb2003c0070216 0x1e00385450016 0xa004c00d0005 0xc00b80010306) (w 0x2c1a780028017 0x2e00180170002 0x16aa006c3570001 0x3400281130c76))) (q (q (w 0x36001800b0002 0x3400582550001 0x1c0ff80408017 0x5da006c00b0006) (w 0x16dc18e81db047a 0x55c04a83950272 0x8a409280870022 0x3e02680b90176)) (q (w 0xe2008c3630c8d 0x1ed429f40138b5e 0x4c09c871f0162 0x12941ef8465070e) (w 0xbf42e185d50dea 0x18244378021091e 0xefc00883630dda 0x8a43e181c30176)))) (q (q (q (w 0x2e4302800f027a 0x1e40048073009a 0xc003800b0002 0xd8c32c4009851e) (w 0x13403982290012 0x2600580030002 0x1cbc007c03308a5 0xc00080090023)) (q (w 0x16002800b000e 0x44c05d804d0019 0xd8c37b40098006 0x14389800300e6) (w 0x400580790012 0x2400287130022 0x2c03c80070006 0x6418e40058002))) (q (w 0xc02680770272 0x13a006c005084e 0x34007803b0e5e 0x2c00380030002) (w 0x40f28009000a 0xb9a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h64 h75 h81 h91 h96 h114 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2514247 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1533,(R u114 Z2588 114),Z3897⟩,⟨(R u65 Z440 65),Z1801,Z2811,Z4017⟩,⟨Z810,Z2042,(R u57 Z3002 57),Z4130⟩,⟨(R u85 Z1108 85),(R u101 Z2316 101),(R u96 Z3310 96),(R u85 Z1108 85)⟩⟩,⟨⟨Z87,(R u96 Z1583 96),(R Z2644 u123 123),Z3926⟩,⟨Z500,(R Z1866 u108 108),Z2858,Z4040⟩,⟨Z897,(R u121 Z2093 121),(R u121 Z3138 121),Z4159⟩,⟨Z1182,Z2367,Z3563,Z1182⟩⟩,⟨⟨Z181,(R u96 Z1652 96),Z2680,Z3944⟩,⟨Z619,(R u37 Z1909 37),(R u57 Z2923 57),Z4089⟩,⟨(R u91 Z971 91),Z2207,Z3209,(R u91 Z971 91)⟩,⟨(R u121 Z1268 121),Z2401,Z3756,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z295 u69 69),(R Z1735 u50 50),(R u101 (R u85 Z2745 85) 101),Z3978⟩,⟨Z724,(R u101 Z1996 101),(R u57 Z2950 57),Z4110⟩,⟨(R Z1037 u92 92),(R u44 Z2234 44),(R u96 Z3294 96),(R Z1037 u92 92)⟩,⟨(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2465,Z3861,(R (R u91 (R Z1393 u75 75) 91) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u96 Z1539 96),(R u114 Z2592 114),Z3907⟩,⟨Z471,Z1813,Z2824,Z4023⟩,⟨Z816,Z2048,Z3052,Z4135⟩,⟨Z1128,Z2332,Z3331,Z1128⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1587 96),Z2652,Z3930⟩,⟨Z505,(R Z1870 u108 108),(R Z2884 u64 64),Z4046⟩,⟨Z923,(R u121 Z2106 121),Z3178,Z4165⟩,⟨Z1215,Z2371,Z3593,Z1215⟩⟩,⟨⟨Z185,(R u96 (R Z1657 u92 92) 96),(R u114 Z2685 114),Z3951⟩,⟨(R Z668 u69 69),(R u101 Z1936 101),(R u121 Z2931 121),Z4096⟩,⟨(R u91 Z982 91),(R (R (R Z2221 u75 75) u108 108) u123 123),(R Z3233 u64 64),(R u91 Z982 91)⟩,⟨Z1288,Z2414,Z3763,Z1288⟩⟩,⟨⟨(R Z349 u69 69),Z1753,(R u114 Z2790 114),Z3983⟩,⟨Z749,Z2011,(R u121 Z2973 121),Z4114⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u44 Z2238 44),Z3298,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u28 Z1414 28),Z2476,Z3875,(R u28 Z1414 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1544,Z2616,Z3914⟩,⟨Z488,Z1841,Z2840,Z4030⟩,⟨Z821,Z2054,(R (R (R Z3102 u92 92) u108 108) u123 123),Z4139⟩,⟨Z1154,Z2348,Z3454,Z1154⟩⟩,⟨⟨Z161,(R u91 Z1598 91),Z2664,Z3935⟩,⟨Z511,(R u101 Z1891 101),Z2906,Z4079⟩,⟨(R u114 Z928 114),Z2150,Z3187,(R u114 Z928 114)⟩,⟨Z1221,Z2375,Z3654,Z1221⟩⟩,⟨⟨Z190,(R u37 (R u1 Z1672 1) 37),(R u114 Z2689 114),Z3963⟩,⟨Z679,(R u101 Z1940 101),(R u121 Z2939 121),Z4100⟩,⟨(R u28 Z994 28),(R u44 Z2226 44),Z3237,(R u28 Z994 28)⟩,⟨(R Z1336 u92 92),Z2421,Z3787,(R Z1336 u92 92)⟩⟩,⟨⟨Z399,Z1760,Z2794,Z3997⟩,⟨(R Z776 u75 75),Z2025,(R u121 (R u114 Z2977 114) 121),Z4120⟩,⟨(R u85 Z1066 85),(R u44 Z2242 44),Z3302,(R u85 Z1066 85)⟩,⟨(R u85 Z1488 85),(R Z2484 u108 108),Z3880,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1569,Z2630,Z3919⟩,⟨Z496,Z1854,Z2850,Z4036⟩,⟨(R u21 (R u1 Z842 1) 21),Z2060,(R u57 Z3112 57),Z4151⟩,⟨(R u85 Z1166 85),Z2361,Z3515,(R u85 Z1166 85)⟩⟩,⟨⟨Z176,(R u96 Z1640 96),(R u114 Z2675 114),Z3939⟩,⟨(R (R (R Z615 u75 75) u92 92) u108 108),(R u101 Z1896 101),Z2910,Z4083⟩,⟨(R u91 Z967 91),(R Z2167 u108 108),Z3205,(R u91 Z967 91)⟩,⟨(R u96 Z1226 96),Z2388,Z3668,(R u96 Z1226 96)⟩⟩,⟨⟨Z262,(R u101 (R u65 Z1698 65) 101),Z2693,Z3970⟩,⟨Z710,(R u101 Z1986 101),(R u121 Z2943 121),Z4104⟩,⟨Z1018,(R u44 Z2230 44),(R Z3260 u123 123),Z1018⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),Z2432,Z3829,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨Z403,Z1797,(R u114 Z2798 114),Z4009⟩,⟨Z781,Z2029,(R u121 (R u114 Z2981 114) 121),Z4124⟩,⟨(R u85 Z1104 85),(R u101 Z2307 101),(R u96 Z3306 96),(R u85 Z1104 85)⟩,⟨Z1519,(R u114 Z2577 114),Z3884,Z1519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1536,(R u114 Z2589 114),Z3900⟩,⟨(R u65 Z441 65),Z1808,Z2813,Z4020⟩,⟨(R u96 Z813 96),Z2043,(R u57 Z3010 57),Z4131⟩,⟨(R u85 Z1109 85),(R u101 Z2317 101),Z3311,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 (R u91 Z1584 91) 96),(R Z2645 u123 123),Z3927⟩,⟨Z501,Z1867,Z2859,Z4041⟩,⟨Z920,(R u121 Z2096 121),(R u121 Z3143 121),Z4161⟩,⟨Z1189,Z2368,Z3564,Z1189⟩⟩,⟨⟨Z182,(R u96 (R Z1653 u92 92) 96),Z2681,Z3947⟩,⟨Z621,(R u101 Z1932 101),(R u57 Z2924 57),Z4092⟩,⟨Z972,(R (R Z2217 u108 108) u123 123),Z3210,Z972⟩,⟨(R u121 Z1271 121),Z2402,Z3758,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z298 u69 69),Z1749,(R u101 (R u85 Z2746 85) 101),Z3979⟩,⟨Z735,(R u101 Z1997 101),(R u57 Z2952 57),Z4111⟩,⟨(R Z1039 u92 92),(R u44 Z2235 44),Z3295,(R Z1039 u92 92)⟩,⟨(R u28 Z1408 28),Z2469,Z3866,(R u28 Z1408 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1540 96),(R u114 Z2593 114),Z3908⟩,⟨Z475,Z1814,Z2837,Z4024⟩,⟨(R u96 Z817 96),Z2049,(R (R Z3099 u108 108) u123 123),Z4136⟩,⟨Z1129,Z2341,Z3339,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1588 96),Z2653,Z3931⟩,⟨Z506,(R u37 (R Z1888 u5 5) 37),(R Z2885 u64 64),Z4047⟩,⟨(R u114 Z924 114),(R u121 Z2109 121),(R Z3179 u64 64),Z4166⟩,⟨(R u96 Z1216 96),Z2372,Z3620,(R u96 Z1216 96)⟩⟩,⟨⟨Z186,(R u96 (R Z1658 u92 92) 96),(R u114 Z2686 114),Z3952⟩,⟨(R Z669 u69 69),(R u101 Z1937 101),(R u121 Z2932 121),Z4097⟩,⟨(R Z985 u81 81),(R (R Z2222 u75 75) u123 123),(R Z3234 u64 64),(R Z985 u81 81)⟩,⟨(R u28 Z1299 28),Z2415,Z3764,(R u28 Z1299 28)⟩⟩,⟨⟨(R Z352 u69 69),(R u114 Z1754 114),(R u114 Z2791 114),Z3990⟩,⟨Z760,Z2019,(R u121 (R u114 Z2974 114) 121),Z4115⟩,⟨(R u85 Z1060 85),(R u44 Z2239 44),(R u96 Z3299 96),(R u85 Z1060 85)⟩,⟨Z1470,Z2477,Z3876,Z1470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1546,Z2618,Z3915⟩,⟨Z489,Z1847,Z2841,Z4031⟩,⟨(R u96 Z822 96),Z2055,(R (R (R Z3103 u92 92) u108 108) u123 123),Z4140⟩,⟨(R u85 Z1156 85),Z2356,Z3458,(R u85 Z1156 85)⟩⟩,⟨⟨Z172,(R u96 Z1634 96),Z2665,Z3936⟩,⟨Z565,(R u101 Z1892 101),Z2907,Z4080⟩,⟨(R u114 Z929 114),(R Z2164 u108 108),Z3198,(R u114 Z929 114)⟩,⟨(R u96 Z1222 96),Z2377,Z3658,(R u96 Z1222 96)⟩⟩,⟨⟨Z247,(R u37 (R u1 Z1677 1) 37),Z2690,Z3964⟩,⟨Z694,(R u101 Z1941 101),(R u121 Z2940 121),Z4101⟩,⟨(R u28 Z1000 28),(R u44 Z2227 44),Z3247,(R u28 Z1000 28)⟩,⟨(R Z1337 u92 92),Z2425,Z3789,(R Z1337 u92 92)⟩⟩,⟨⟨Z400,Z1765,Z2795,Z3999⟩,⟨Z777,Z2026,(R u121 Z2978 121),Z4121⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u44 Z2243 44),(R u96 Z3303 96),(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1500,(R Z2486 u108 108),Z3881,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1573,Z2639,Z3920⟩,⟨Z497,Z1860,Z2853,Z4037⟩,⟨(R u21 (R u1 Z847 1) 21),Z2061,(R u57 Z3118 57),Z4155⟩,⟨(R u85 Z1167 85),Z2362,Z3521,(R u85 Z1167 85)⟩⟩,⟨⟨Z177,(R u96 Z1641 96),(R u114 Z2676 114),Z3940⟩,⟨(R (R (R Z616 u75 75) u92 92) u108 108),(R u101 Z1898 101),Z2911,Z4084⟩,⟨Z968,Z2168,Z3206,Z968⟩,⟨Z1231,Z2389,Z3689,Z1231⟩⟩,⟨⟨Z287,(R u101 (R u65 Z1703 65) 101),Z2698,Z3971⟩,⟨Z715,(R u101 Z1987 101),(R u121 Z2944 121),Z4105⟩,⟨Z1021,(R u44 Z2231 44),(R Z3262 u123 123),Z1021⟩,⟨(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),Z2434,Z3830,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z404,Z1798,Z2799,Z4011⟩,⟨Z786,Z2030,(R u121 Z2982 121),Z4126⟩,⟨(R u85 Z1105 85),(R u101 Z2310 101),Z3307,(R u85 Z1105 85)⟩,⟨(R u96 Z1527 96),(R u114 Z2579 114),Z3886,(R u96 Z1527 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 Z1537 96),(R u114 Z2590 114),Z3904⟩,⟨(R Z455 u75 75),Z1809,Z2815,Z4021⟩,⟨Z814,Z2044,(R u57 Z3011 57),Z4132⟩,⟨(R u85 Z1111 85),Z2325,Z3318,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u96 (R u91 Z1585 91) 96),(R Z2646 u123 123),Z3928⟩,⟨Z503,(R Z1868 u108 108),(R Z2880 u64 64),Z4043⟩,⟨Z921,(R u121 Z2100 121),(R u121 Z3144 121),Z4162⟩,⟨Z1201,Z2369,Z3569,Z1201⟩⟩,⟨⟨Z183,(R u96 (R Z1654 u92 92) 96),Z2683,Z3949⟩,⟨Z622,(R u101 Z1933 101),(R u57 Z2927 57),Z4094⟩,⟨(R u91 Z979 91),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3211,(R u91 Z979 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2409,Z3759,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z305,(R u114 Z1750 114),Z2753,Z3980⟩,⟨Z740,(R u101 Z1998 101),(R u57 Z2953 57),Z4112⟩,⟨(R Z1040 u92 92),(R u44 Z2236 44),Z3296,(R Z1040 u92 92)⟩,⟨(R u28 Z1409 28),Z2470,Z3873,(R u28 Z1409 28)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1541 96),Z2594,Z3909⟩,⟨Z478,Z1817,Z2838,Z4025⟩,⟨(R u96 Z819 96),Z2051,(R (R Z3100 u92 92) u123 123),Z4137⟩,⟨(R u21 Z1131 21),Z2342,Z3392,(R u21 Z1131 21)⟩⟩,⟨⟨Z141,(R u96 Z1589 96),Z2654,Z3933⟩,⟨Z508,(R u101 Z1889 101),Z2899,Z4048⟩,⟨(R u114 Z925 114),Z2117,(R Z3180 u64 64),Z4167⟩,⟨(R u96 Z1217 96),Z2373,Z3632,(R u96 Z1217 96)⟩⟩,⟨⟨Z187,Z1659,(R u114 Z2687 114),Z3957⟩,⟨(R Z670 u69 69),(R u101 Z1938 101),(R u121 Z2933 121),Z4098⟩,⟨Z989,(R u44 Z2224 44),(R Z3235 u64 64),Z989⟩,⟨Z1313,Z2416,Z3784,Z1313⟩⟩,⟨⟨Z378,(R u114 Z1755 114),(R u114 Z2792 114),Z3993⟩,⟨(R Z771 u75 75),Z2020,(R u121 Z2975 121),Z4117⟩,⟨(R u85 Z1062 85),(R u44 Z2240 44),(R u96 Z3300 96),(R u85 Z1062 85)⟩,⟨(R u85 Z1475 85),(R Z2482 u108 108),Z3877,(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1551,Z2619,Z3917⟩,⟨Z492,Z1848,Z2842,Z4032⟩,⟨(R u96 Z823 96),Z2056,Z3105,Z4149⟩,⟨(R u85 Z1157 85),Z2358,Z3463,(R u85 Z1157 85)⟩⟩,⟨⟨Z174,(R u96 Z1635 96),Z2666,Z3937⟩,⟨Z602,(R u101 Z1894 101),Z2908,Z4081⟩,⟨(R Z930 u81 81),(R Z2165 u108 108),Z3200,(R Z930 u81 81)⟩,⟨(R u96 Z1223 96),Z2379,Z3660,(R u96 Z1223 96)⟩⟩,⟨⟨Z258,(R u37 (R u1 Z1678 1) 37),Z2691,Z3967⟩,⟨Z697,Z1958,(R u121 Z2941 121),Z4102⟩,⟨Z1012,(R u44 Z2228 44),(R Z3258 u123 123),Z1012⟩,⟨(R Z1338 u92 92),Z2426,Z3826,(R Z1338 u92 92)⟩⟩,⟨⟨Z401,Z1773,(R u114 Z2796 114),Z4003⟩,⟨Z778,Z2027,(R u121 Z2979 121),Z4122⟩,⟨Z1076,Z2276,Z3304,Z1076⟩,⟨Z1507,(R Z2487 u108 108),Z3882,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u96 (R u91 Z1580 91) 96),(R Z2641 u123 123),Z3922⟩,⟨Z498,Z1863,Z2855,Z4038⟩,⟨(R u21 (R u1 Z849 1) 21),Z2064,(R u121 Z3132 121),Z4156⟩,⟨(R u85 Z1168 85),Z2365,Z3524,(R u85 Z1168 85)⟩⟩,⟨⟨Z178,(R u96 Z1642 96),(R u114 Z2677 114),Z3941⟩,⟨(R (R Z617 u92 92) u108 108),(R u101 Z1901 101),(R u57 Z2919 57),Z4085⟩,⟨Z969,(R Z2169 u108 108),Z3207,Z969⟩,⟨Z1235,Z2390,Z3708,Z1235⟩⟩,⟨⟨Z289,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3972⟩,⟨Z721,(R u101 Z1988 101),(R (R u121 Z2945 121) u123 123),Z4107⟩,⟨Z1027,(R u44 Z2232 44),(R Z3263 u123 123),Z1027⟩,⟨(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2435,Z3835,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨Z405,Z1799,Z2803,Z4013⟩,⟨Z792,Z2031,(R u57 Z3000 57),Z4128⟩,⟨(R u85 Z1106 85),(R u101 Z2311 101),(R u96 Z3308 96),(R u85 Z1106 85)⟩,⟨(R u96 Z1529 96),(R u114 Z2583 114),Z3895,(R u96 Z1529 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u96 Z1538 96),(R u114 Z2591 114),Z3906⟩,⟨Z459,Z1811,Z2823,Z4022⟩,⟨(R u96 Z815 96),Z2045,(R u57 Z3013 57),Z4134⟩,⟨(R u85 Z1112 85),Z2329,Z3321,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u91 Z1586 91) 96),Z2647,Z3929⟩,⟨Z504,(R Z1869 u108 108),(R Z2881 u64 64),Z4045⟩,⟨(R u114 Z922 114),(R u121 Z2102 121),Z3158,Z4164⟩,⟨(R u96 Z1213 96),Z2370,Z3570,(R u96 Z1213 96)⟩⟩,⟨⟨Z184,(R u96 (R Z1655 u92 92) 96),(R u114 Z2684 114),Z3950⟩,⟨Z651,(R u101 Z1934 101),(R u57 Z2929 57),Z4095⟩,⟨(R u91 Z980 91),(R (R (R Z2220 u75 75) u108 108) u123 123),(R Z3232 u64 64),(R u91 Z980 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2413,Z3761,(R u121 (R u91 Z1277 91) 121)⟩⟩,⟨⟨Z308,(R u114 Z1752 114),Z2768,Z3981⟩,⟨Z747,(R u101 Z1999 101),(R u57 Z2956 57),Z4113⟩,⟨(R Z1041 u92 92),(R u44 Z2237 44),(R u96 Z3297 96),(R Z1041 u92 92)⟩,⟨(R u28 Z1410 28),Z2471,Z3874,(R u28 Z1410 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u96 Z1542 96),Z2615,Z3913⟩,⟨Z486,Z1818,Z2839,Z4029⟩,⟨(R u96 Z820 96),Z2052,(R (R (R Z3101 u92 92) u108 108) u123 123),Z4138⟩,⟨(R u21 Z1133 21),Z2345,Z3394,(R u21 Z1133 21)⟩⟩,⟨⟨Z160,(R u91 Z1597 91),Z2655,Z3934⟩,⟨Z510,(R u101 Z1890 101),Z2901,Z4049⟩,⟨(R u114 Z927 114),Z2142,(R Z3181 u64 64),(R u114 Z927 114)⟩,⟨(R u96 Z1219 96),Z2374,Z3652,(R u96 Z1219 96)⟩⟩,⟨⟨Z188,(R u37 (R u1 Z1666 1) 37),(R u114 Z2688 114),Z3958⟩,⟨Z671,(R u101 Z1939 101),(R u121 Z2934 121),Z4099⟩,⟨(R u28 Z991 28),(R u44 Z2225 44),(R Z3236 u64 64),(R u28 Z991 28)⟩,⟨(R Z1335 u92 92),Z2420,Z3786,(R Z1335 u92 92)⟩⟩,⟨⟨Z379,(R u114 Z1758 114),Z2793,Z3995⟩,⟨(R Z773 u75 75),Z2021,(R u121 Z2976 121),Z4119⟩,⟨(R u85 Z1064 85),(R u44 Z2241 44),Z3301,(R u85 Z1064 85)⟩,⟨(R u85 Z1478 85),(R Z2483 u108 108),Z3879,(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1553,Z2627,Z3918⟩,⟨Z495,Z1851,Z2849,Z4033⟩,⟨(R u21 (R u1 Z836 1) 21),Z2058,(R u57 Z3106 57),Z4150⟩,⟨(R u85 Z1159 85),Z2359,Z3509,(R u85 Z1159 85)⟩⟩,⟨⟨Z175,(R u96 Z1636 96),(R u114 Z2674 114),Z3938⟩,⟨(R (R (R Z614 u75 75) u92 92) u108 108),(R u101 Z1895 101),Z2909,Z4082⟩,⟨Z936,(R Z2166 u108 108),Z3204,Z936⟩,⟨(R u96 Z1225 96),Z2382,Z3661,(R u96 Z1225 96)⟩⟩,⟨⟨Z261,(R u101 (R u65 Z1692 65) 101),Z2692,Z3969⟩,⟨Z708,(R u101 Z1985 101),(R u121 Z2942 121),Z4103⟩,⟨Z1016,(R u44 Z2229 44),(R Z3259 u123 123),Z1016⟩,⟨(R Z1340 u92 92),Z2427,Z3827,(R Z1340 u92 92)⟩⟩,⟨⟨Z402,Z1796,(R u114 Z2797 114),Z4006⟩,⟨Z779,Z2028,(R u121 (R u114 Z2980 114) 121),Z4123⟩,⟨(R u85 Z1103 85),(R u101 Z2304 101),(R u96 Z3305 96),(R u85 Z1103 85)⟩,⟨Z1518,(R u121 (R u114 Z2516 114) 121),Z3883,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u96 Z1582 96),(R Z2642 u123 123),Z3923⟩,⟨Z499,(R Z1865 u108 108),Z2856,Z4039⟩,⟨Z883,(R u57 Z2067 57),(R u121 Z3137 121),Z4157⟩,⟨(R u85 Z1170 85),Z2366,Z3539,(R u85 Z1170 85)⟩⟩,⟨⟨Z180,(R u96 Z1648 96),Z2679,Z3943⟩,⟨Z618,(R u101 (R Z1904 u69 69) 101),(R u57 Z2921 57),Z4086⟩,⟨(R u91 Z970 91),Z2170,Z3208,(R u91 Z970 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2392,Z3710,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z293,Z1712,(R u101 (R u85 Z2742 85) 101),Z3977⟩,⟨Z723,(R u101 Z1995 101),(R u57 Z2947 57),Z4109⟩,⟨(R Z1036 u92 92),(R u44 Z2233 44),Z3292,(R Z1036 u92 92)⟩,⟨(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),(R Z2459 u64 64),Z3854,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z1800,Z2806,Z4015⟩,⟨(R u96 Z809 96),Z2034,(R u57 Z3001 57),Z4129⟩,⟨(R u85 Z1107 85),(R u101 Z2313 101),(R u96 Z3309 96),(R u85 Z1107 85)⟩,⟨(R u96 Z1530 96),(R u114 Z2586 114),Z3896,(R u96 Z1530 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)

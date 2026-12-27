import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s2691014 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1335403) (lf 286725) (lf 286725)) (lf 16040468655) (lf 102762974726248130400632852) (lf 7852564565)) (node (node (lf 46730922074131) (lf 138552693194836) (lf 46730922074131) (lf 46730922074131)) (lf 12819341499) (lf 121510330736797) (lf 3375385)) (node (lf 121506572181645) (lf 1153027620231151776) (lf 9003074085041038983332) (lf 3375461)) (node (lf 56628003282983) (lf 6241755205) (lf 62129856897071) (lf 10201096216))) (node (node (node (lf 1122439) (lf 15771959336) (lf 1122439) (lf 1122439)) (lf 106114751766697) (lf 1540279456911474758) (lf 1007707)) (node (node (lf 117110136316053) (lf 15772450916) (lf 117110136316053) (lf 117110136316053)) (lf 106115557187741) (lf 6376087639) (lf 3424565)) (node (lf 53328528793629) (lf 55531042021381) (lf 7584161895) (lf 3441009)) (node (lf 3288670247) (lf 6376005711) (lf 62129722695761) (lf 105563585773596))) (node (node (node (lf 11342585993) (lf 13087801408) (lf 11342585993) (lf 11342585993)) (lf 1466515) (lf 14832853203) (lf 139104127525053)) (node (lf 1302663) (lf 9298023808194401632412) (lf 12986944728738600517664) (lf 3211591)) (node (lf 123708011454623) (lf 15503909063) (lf 1080992019110461608) (lf 3375485)) (node (lf 1433763) (lf 53331750395921) (lf 1007733) (lf 13087522846))) (node (node (node (lf 927837191354310790) (lf 15301640259) (lf 927837191354310790) (lf 927837191354310790)) (lf 1098977826827436180) (lf 68725718556701) (lf 141304157438144)) (node (lf 102814874558611) (lf 864796144299262110) (lf 1876069) (lf 3408215)) (node (lf 1351843) (lf 127557309071496) (lf 68726792429613) (lf 86871082516496)) (node (lf 15906250925) (lf 5839167571) (lf 2023603) (lf 548899)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 8781505959783715618958) (lf 134705007206549) (lf 16980549813)) (node (node (lf 46730922074117) (lf 14362173526) (lf 46730922074117) (lf 46730922074117)) (lf 9224227824150620029082) (lf 8265136760400524181660) (lf 3522847)) (node (lf 1302559) (lf 1597507) (lf 13208364209916567371814) (lf 3539301)) (node (lf 127005338443943) (lf 100344827939109294114897932) (lf 7449927727) (lf 123155503644696))) (node (node (node (lf 1368199) (lf 12080144436) (lf 1368199) (lf 1368199)) (lf 132503030833297) (lf 5973401685) (lf 1135045110511911098)) (node (node (lf 954862087519248530) (lf 15772467302) (lf 954862087519248530) (lf 954862087519248530)) (lf 139100906021021) (lf 6376054815) (lf 3326265)) (node (lf 53328528777241) (lf 15369609413) (lf 7047258153) (lf 3359091)) (node (lf 128104984289445) (lf 7449731143) (lf 13577312604388730732592) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 125357211287616) (lf 24740957921293) (lf 24740957921293)) (lf 3557187621) (lf 9224371956933029675162) (lf 9445872513899808129212)) (node (lf 1253401) (lf 4362592303) (lf 141302345474257) (lf 3244363)) (node (lf 123708011454621) (lf 127008023044231) (lf 1007723) (lf 3473789)) (node (lf 1925307) (lf 16174948559) (lf 1007667) (lf 125354929586206))) (node (node (node (lf 7674566190327676371080) (lf 1925315) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 2023615) (lf 123709890978005) (lf 3293443)) (node (lf 981886983952621714) (lf 11806208975238779502624) (lf 107598678076773038304280612) (lf 3391835)) (node (lf 1351717) (lf 1794253) (lf 132507057823917) (lf 98965710602256)) (node (lf 15906349229) (lf 5839151123) (lf 1859795) (lf 14227767331)))) (node (node (node (node (lf 106663500726406) (lf 11274838056) (lf 106663500726406) (lf 106663500726406)) (lf 62126769446929) (lf 1098995421161226388) (lf 16577781975)) (node (node (lf 83418980840616371454885892) (lf 125359358771296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 68723839311925) (lf 9298167940976408625308) (lf 3162411)) (node (lf 10551960982613844549658) (lf 811075) (lf 9076870068535266394278) (lf 3457383)) (node (lf 11745419399) (lf 14832738501) (lf 132507191861423) (lf 15771828248))) (node (node (node (lf 13745036271623) (lf 123157382692916) (lf 13745036271623) (lf 13745036271623)) (lf 132504104607889) (lf 5973401625) (lf 14020088513050675347516)) (node (node (lf 10671562887) (lf 16108052592) (lf 10671562887) (lf 10671562887)) (lf 106115557073053) (lf 123710025162959) (lf 3309887)) (node (lf 53330676293657) (lf 1630279) (lf 128108608659625) (lf 3408249)) (node (lf 1044928033423917192) (lf 14027448463) (lf 141303419347121) (lf 15771861020))) (node (node (node (lf 112161730035853) (lf 131954281152576) (lf 112161730035853) (lf 112161730035853)) (lf 93091568025196665124454420) (lf 68725718605909) (lf 210014909087806)) (node (lf 87971199090824) (lf 11732417495893935505438) (lf 1013431976714698912) (lf 3490125)) (node (lf 7084274890716363292816) (lf 15638077639) (lf 2056427) (lf 3383707)) (node (lf 4094042157) (lf 15101206733) (lf 2023669) (lf 131951999451166))) (node (node (node (lf 10403094675) (lf 16913031292) (lf 10403094675) (lf 10403094675)) (lf 434217) (lf 121510733455517) (lf 3416479)) (node (lf 51131384602653) (lf 106115691323553) (lf 125909316706469) (lf 3318163)) (node (lf 99517413531813) (lf 1925327) (lf 139104127590605) (lf 15771762704)) (node (lf 3288719399) (lf 14698602707) (lf 2007157) (lf 15033172003)))) (node (node (node (node (lf 78582687194285503361908741) (lf 123156577386536) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 97318524493969) (lf 48934106587207) (lf 2056315)) (node (node (lf 117108525670547) (lf 131956428636256) (lf 117108525670547) (lf 117108525670547)) (lf 68723570810909) (lf 6510338135) (lf 3326251)) (node (lf 1318945) (lf 1859779) (lf 1908841) (lf 3285391)) (node (lf 8486285992611741450374) (lf 14832738445) (lf 1076488969238724782) (lf 10469269532))) (node (node (node (lf 92919001325703) (lf 15772057652) (lf 92919001325703) (lf 92919001325703)) (lf 1482931) (lf 6510288921) (lf 14020088509751603462204)) (node (lf 14429659271) (lf 139100905971885) (lf 1843297) (lf 3178821)) (node (lf 123705863954589) (lf 12027736546106338197510) (lf 16175145189) (lf 3506553)) (node (lf 1433773) (lf 1712209) (lf 8892402629997261095088) (lf 10940039198))) (node (node (node (lf 96217938927759) (lf 14362001475) (lf 96217938927759) (lf 96217938927759)) (lf 134702322458773) (lf 68725987057741) (lf 141304224686273)) (node (lf 10404369013426366930962) (lf 12953575583) (lf 1859683) (lf 3391829)) (node (lf 303139) (lf 114362498449544) (lf 62129722662957) (lf 3506559)) (node (lf 7315365933) (lf 16175079633) (lf 2007219) (lf 12080021539))) (node (node (node (lf 1466515) (lf 126458065109076) (lf 1466515) (lf 1466515)) (lf 335897) (lf 123709890928797) (lf 3383707)) (node (lf 88521223397525) (lf 141300197728433) (lf 9003074085041039229092) (lf 3473761)) (node (lf 810742502202319010) (lf 1679437) (lf 9298226494919463764140) (lf 10939990040)) (node (lf 3154436111) (lf 51133264076869) (lf 958517) (lf 15435874339))))) (node (node (node (node (node (lf 286727) (lf 1925283) (lf 286727) (lf 286727)) (lf 12819226791) (lf 102762974708232082422267924) (lf 7852433461)) (node (node (lf 46731190509587) (lf 123159664394326) (lf 46731190509587) (lf 46731190509587)) (lf 12685107355) (lf 139103053717661) (lf 3522841)) (node (lf 6936696433977169445004) (lf 9445602264933595480224) (lf 1892455) (lf 3391845)) (node (lf 10846892702916925472774) (lf 7315497029) (lf 7584211023) (lf 13087473688))) (node (node (node (lf 11208302727) (lf 131952670539816) (lf 11208302727) (lf 11208302727)) (lf 132503030833321) (lf 1540282755513507910) (lf 1007675)) (node (node (lf 117110136348821) (lf 131956697071716) (lf 117110136348821) (lf 117110136348821)) (lf 139101174472891) (lf 52232909938719) (lf 3506485)) (node (lf 53328528793625) (lf 11953868503918561476612) (lf 62129454243881) (lf 3457393)) (node (lf 3288670245) (lf 7449747535) (lf 13577312605488510992464) (lf 13087506460))) (node (node (node (lf 11342651529) (lf 116561118134336) (lf 11342651529) (lf 11342651529)) (lf 12550824083) (lf 16846135515) (lf 9445872513900345131228)) (node (lf 1761439) (lf 9298010295745849426076) (lf 12986944728738332016672) (lf 3227975)) (node (lf 106113677893785) (lf 14430036103) (lf 893035) (lf 3391869)) (node (lf 1532079) (lf 62128917192721) (lf 958547) (lf 116558836432926))) (node (node (node (lf 1187857) (lf 15302418532) (lf 1187857) (lf 1187857)) (lf 9002857884217955877012) (lf 68725718491165) (lf 141303352131776)) (node (lf 102815008776339) (lf 1581121) (lf 59930162520133) (lf 3424599)) (node (lf 1368227) (lf 12175328519692063703106) (lf 110016382146554406048989228) (lf 9663963152)) (node (lf 12684992677) (lf 6107603027) (lf 2056419) (lf 1597475)))) (node (node (node (node (lf 1597575) (lf 16912769148) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 1098999269653364932) (lf 16443547861)) (node (node (lf 46732801155093) (lf 15772336214) (lf 46732801155093) (lf 46732801155093)) (lf 1548349) (lf 9298167940976811344028) (lf 3178789)) (node (lf 34636831121435) (lf 565315) (lf 13208337187768711561254) (lf 3359079)) (node (lf 11342766215) (lf 14027432133) (lf 110620845065368920025317422) (lf 125354526933016))) (node (node (node (lf 1630343) (lf 13087703092) (lf 1630343) (lf 1630343)) (lf 106114751733905) (lf 48934106603545) (lf 2072701)) (node (node (lf 10671562899) (lf 131956831289446) (lf 10671562899) (lf 10671562899)) (lf 106115557138605) (lf 6375989279) (lf 3178813)) (node (lf 53328528777233) (lf 15369674949) (lf 7584161833) (lf 3391859)) (node (lf 792726454291169416) (lf 14027448519) (lf 132507192107217) (lf 125354795368476))) (node (node (node (lf 42333143932933) (lf 126456722931776) (lf 42333143932933) (lf 42333143932933)) (lf 33538661834773) (lf 1810525) (lf 9335178535360133824700)) (node (lf 2214797333) (lf 4362592287) (lf 123709890896033) (lf 3260747)) (node (lf 106113677861009) (lf 8486466157489704943750) (lf 1941739) (lf 3506557)) (node (lf 1053944579064430754) (lf 14027448465) (lf 811091) (lf 126454441230366))) (node (node (node (lf 7674638256168252850312) (lf 16107044931) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2023591) (lf 139103322218715) (lf 3326211)) (node (lf 1286173) (lf 106115691421873) (lf 107598678058756990325784612) (lf 3440987)) (node (lf 55528894308389) (lf 1925325) (lf 139104396091597) (lf 105562780467216)) (node (lf 15906218125) (lf 14430150867) (lf 1859763) (lf 14228414548)))) (node (node (node (node (lf 2483200005) (lf 13087604776) (lf 2483200005) (lf 2483200005)) (lf 91880723694654925561987088) (lf 9003002017000365523092) (lf 2023655)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (lf 68723839311917) (lf 1826911) (lf 3195179)) (node (lf 10551960982613844549646) (lf 1614019) (lf 9076843046387410583718) (lf 3506535)) (node (lf 15503581351) (lf 15906480325) (lf 131407143362735) (lf 131951596797976))) (node (node (node (lf 13745036271621) (lf 125356405981236) (lf 13745036271621) (lf 13745036271621)) (lf 8855234388183685070992) (lf 6510288981) (lf 14020088513050675216444)) (node (node (lf 1302681) (lf 16913358972) (lf 1302681) (lf 1302681)) (lf 139101174472877) (lf 123710025097375) (lf 3350935)) (node (lf 53330676293649) (lf 56630687948871) (lf 16175145191) (lf 3424633)) (node (lf 1044931881915957384) (lf 14966972615) (lf 141303419314353) (lf 131951865233436))) (node (node (node (lf 17043571204103) (lf 138551351017536) (lf 17043571204103) (lf 17043571204103)) (lf 99517816152213) (lf 68725718605853) (lf 210014908956734)) (node (lf 17044376608787) (lf 12953575611) (lf 1153045214564941984) (lf 3178833)) (node (lf 8264866511433774596240) (lf 14027382921) (lf 1941613) (lf 3408255)) (node (lf 7315267629) (lf 16174948557) (lf 2056437) (lf 138549069316126))) (node (node (node (lf 12013707411) (lf 117661971955796) (lf 12013707411) (lf 12013707411)) (lf 434201) (lf 139103053766813) (lf 3449251)) (node (lf 85837127537679366701088780) (lf 141300197744817) (lf 130307766132901) (lf 3375457)) (node (lf 125905692598437) (lf 1794243) (lf 139104127590573) (lf 85772107743256)) (node (lf 4228259887) (lf 14430134419) (lf 1024117) (lf 15033720928)))) (node (node (node (node (lf 1105927) (lf 125355600674856) (lf 1105927) (lf 1105927)) (lf 132503030849705) (lf 52232775721031) (lf 1024123)) (node (node (lf 117110136283283) (lf 138553498501216) (lf 117110136283283) (lf 117110136283283)) (lf 68723570745373) (lf 53332690001951) (lf 3178801)) (node (lf 18144022470681) (lf 1613893) (lf 62129454243941) (lf 3342703)) (node (lf 1384489) (lf 15906480269) (lf 1974385) (lf 10940022812))) (node (node (node (lf 10268778631) (lf 131953475846196) (lf 10268778631) (lf 10268778631)) (lf 12550840499) (lf 1794139) (lf 141304224653533)) (node (lf 1761433) (lf 139100905971869) (lf 53332690051153) (lf 3227973)) (node (lf 106113677910169) (lf 14430101703) (lf 132506789388457) (lf 3539321)) (node (lf 1417379) (lf 62128917192783) (lf 9445818464107209818288) (lf 92369580261406))) (node (node (node (lf 113810124972175) (lf 14362894422) (lf 113810124972175) (lf 113810124972175)) (lf 846776247694688404) (lf 53332555702301) (lf 141304224555201)) (node (lf 87421711769747) (lf 106115691307167) (lf 6913040483) (lf 3424597)) (node (lf 319523) (lf 1044949476048404616) (lf 68727060930637) (lf 3539327)) (node (lf 11879686309) (lf 15101206673) (lf 2056439) (lf 12080930868))) (node (node (node (lf 1728659) (lf 14227955796) (lf 1728659) (lf 1728659)) (lf 1405158271601672216) (lf 139103322218701) (lf 3522833)) (node (lf 103914654638235) (lf 141300197630113) (lf 8707908163813707907236) (lf 3490145)) (node (lf 1026915284316102818) (lf 5436448837) (lf 1957999) (lf 92369177608216)) (node (lf 7449600047) (lf 51132995510293) (lf 8389566565) (lf 15436374118))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044899) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 102762974726248130400518164) (lf 16980549861)) (node (node (lf 15944596496389) (lf 125358687682646) (lf 15944596496389) (lf 15944596496389)) (lf 16845873339) (lf 139103053652125) (lf 3326235)) (node (lf 8117414157133615939732) (lf 1153027620231053472) (lf 61029942616135) (lf 3424613)) (node (lf 11745435815) (lf 7315628109) (lf 7584210991) (lf 116558433779736))) (node (node (node (lf 13355786375) (lf 138549740404776) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 1108007568553951430) (lf 16980599003)) (node (node (lf 810733705035423890) (lf 138553766936676) (lf 810733705035423890) (lf 810733705035423890)) (lf 103916399665309) (lf 6376087583) (lf 3522869)) (node (lf 53328528793617) (lf 11953940561512599404548) (lf 7047274537) (lf 3482023)) (node (lf 7046832169) (lf 5436465167) (lf 13577312605488510992432) (lf 116558702215196))) (node (node (node (lf 756688309946753158) (lf 117660629778496) (lf 756688309946753158) (lf 756688309946753158)) (lf 1482805) (lf 14832853147) (lf 9445872513900345131196)) (node (lf 1761415) (lf 1564735) (lf 12986944727638820388896) (lf 3162443)) (node (lf 123705863938201) (lf 15503777927) (lf 909419) (lf 3416479)) (node (lf 1925295) (lf 12396716465226540220432) (lf 1007715) (lf 117658348077086))) (node (node (node (lf 82209907429036952849072140) (lf 15436636262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1098981675319459988) (lf 105180088500219139439820828) (lf 3227907)) (node (lf 837756402579759250) (lf 35738356260913) (lf 59930430971973) (lf 3473751)) (node (lf 1466531) (lf 1695949) (lf 139104396091621) (lf 10939924496)) (node (lf 11611185293) (lf 5704933395) (lf 2056403) (lf 1335363)))) (node (node (node (node (lf 1335443) (lf 98967321215016) (lf 1335443) (lf 1335443)) (lf 62125695688721) (lf 990909030104334484) (lf 16443547829)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860085) (lf 9298167940976811278492) (lf 3227943)) (node (lf 34636696870927) (lf 581699) (lf 13208364209916567142438) (lf 3408231)) (node (lf 15503532199) (lf 14832771277) (lf 132507192058063) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 132504104607913) (lf 6510288983) (lf 68727732019293)) (node (node (lf 1253523) (lf 138553901154406) (lf 1253523) (lf 1253523)) (lf 106115557138589) (lf 123710025195735) (lf 3309885)) (node (lf 53330676293661) (lf 125908377247941) (lf 132506789404901) (lf 3252619)) (node (lf 1044931881915957412) (lf 14966989007) (lf 132507192107185) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 12885778496) (lf 95118293082253) (lf 95118293082253)) (lf 4094074917) (lf 68725987057755) (lf 9445872510601273245884)) (node (lf 10330573015638421438472) (lf 4228341791) (lf 141302345474209) (lf 3293515)) (node (lf 123708011454617) (lf 14027382981) (lf 1958123) (lf 3539325)) (node (lf 1417261) (lf 132506252353743) (lf 679987) (lf 10604077086))) (node (node (node (lf 3422724115) (lf 16107724912) (lf 3422724115) (lf 3422724115)) (lf 135252682358950) (lf 123709890977949) (lf 3350935)) (node (lf 33537319477275) (lf 106115691421857) (lf 107598678076773038304034852) (lf 3178845)) (node (lf 55528894341157) (lf 1695939) (lf 139104396091565) (lf 13087408144)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 1728691) (lf 14362001443)))) (node (node (node (node (lf 4630683653) (lf 116559507521576) (lf 4630683653) (lf 4630683653)) (lf 91882494649641645491191848) (lf 1098999269653250196) (lf 2023639)) (node (node (lf 117108257235091) (lf 15033262176) (lf 117108257235091) (lf 117108257235091)) (lf 68723839311901) (lf 53332690034775) (lf 3244331)) (node (lf 10805829787) (lf 1630403) (lf 9076870068535266164902) (lf 3178861)) (node (lf 127005338427527) (lf 13758931085) (lf 1080995317913796814) (lf 138548666662936))) (node (node (node (lf 22541129293829) (lf 126455917625396) (lf 22541129293829) (lf 22541129293829)) (lf 3959840787) (lf 53332287332377) (lf 14020088513050138345532)) (node (node (lf 14429708441) (lf 138554572243056) (lf 14429708441) (lf 14429708441)) (lf 139101174472861) (lf 1008928926708908190) (lf 3522881)) (node (lf 88521357631641) (lf 56630687883271) (lf 132506789404841) (lf 3449251)) (node (lf 1044931881915941000) (lf 16040714439) (lf 9445818464107210014928) (lf 138548935098396))) (node (node (node (lf 25840603766799) (lf 14227767363) (lf 25840603766799) (lf 25840603766799)) (lf 103915996881045) (lf 68725987057749) (lf 210014103650366)) (node (lf 32437673631771) (lf 106115691405471) (lf 1153045214564843680) (lf 3293521)) (node (lf 8265006124671624773776) (lf 14027366537) (lf 68727060930661) (lf 3441023)) (node (lf 4094009381) (lf 132506252353741) (lf 2007267) (lf 11274616867))) (node (node (node (lf 14161191059) (lf 123159530176596) (lf 14161191059) (lf 14161191059)) (lf 532521) (lf 123709890928845) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 141300197744801) (lf 128108474179749) (lf 3408225)) (node (lf 125906229469349) (lf 1925339) (lf 8855504637150434525356) (lf 86871619387416)) (node (lf 7449485359) (lf 8043744303020015894674) (lf 958565) (lf 15301640227)))) (node (node (node (node (lf 4764852231) (lf 126455112319016) (lf 4764852231) (lf 4764852231)) (lf 106114751783057) (lf 12617996333166656897094) (lf 8389615707)) (node (node (lf 99516339658901) (lf 126459138850916) (lf 99516339658901) (lf 99516339658901)) (lf 95507501207548606221221916) (lf 6510338127) (lf 3211569)) (node (lf 18144022470673) (lf 55531042086981) (lf 7047274597) (lf 3375473)) (node (lf 26940786663461) (lf 1695823) (lf 62129856946281) (lf 92369446043676))) (node (node (node (lf 11342520455) (lf 138550545711156) (lf 11342520455) (lf 11342520455)) (lf 12148170899) (lf 104576584825608357357961242) (lf 141304224653501)) (node (lf 1302675) (lf 139100905906333) (lf 53332690018385) (lf 3342661)) (node (lf 123705863954585) (lf 15503843527) (lf 15638241449) (lf 3187075)) (node (lf 1532077) (lf 53331750412305) (lf 9445818464106941382832) (lf 98966650126366))) (node (node (node (lf 927828394321764486) (lf 15033172035) (lf 927828394321764486) (lf 927828394321764486)) (lf 1098981675319574692) (lf 68725987057693) (lf 141303419248833)) (node (lf 102815008792731) (lf 12819325087) (lf 15504023779) (lf 3490133)) (node (lf 417827) (lf 127556637982856) (lf 68727060930605) (lf 83572547584016)) (node (lf 12685025453) (lf 16174948497) (lf 2023651) (lf 12885426211))) (node (node (node (lf 14161240211) (lf 15772319828) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 139103322218653) (lf 3227925)) (node (lf 121506840682651) (lf 869299194305052832) (lf 9003056068993060733092) (lf 3514795)) (node (lf 1026919682631049378) (lf 6241787981) (lf 7584211047) (lf 98966247473176)) (node (lf 11879702695) (lf 102762974726248130400632900) (lf 8389566549) (lf 876579))))) (node (node (node (node (node (lf 1204359) (lf 16107462768) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 121510330671253) (lf 16980549845)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (lf 12819325083) (lf 9298167940976811344076) (lf 3522845)) (node (lf 8117414157133615890572) (lf 1153027620096835744) (lf 13208364209916567371846) (lf 3457381)) (node (lf 96218610196615) (lf 7315496973) (lf 7449927759) (lf 117657945423896))) (node (node (node (lf 1171591) (lf 105565196386356) (lf 1171591) (lf 1171591)) (lf 132504104607917) (lf 53332287348821) (lf 16980598971)) (node (node (lf 954848893111279762) (lf 15435915366) (lf 954848893111279762) (lf 954848893111279762)) (lf 139100906021045) (lf 6376054863) (lf 3211577)) (node (lf 53330676293663) (lf 14295867589) (lf 7584161893) (lf 3506545)) (node (lf 97318121824421) (lf 6375989319) (lf 13577312605488242360368) (lf 117658213859356))) (node (node (node (lf 15944059559941) (lf 123158187999296) (lf 15944059559941) (lf 15944059559941)) (lf 4094074931) (lf 14698569883) (lf 9445872513900345000124)) (node (lf 963857191877623942) (lf 4362592315) (lf 141302345490653) (lf 3195211)) (node (lf 106113677893777) (lf 127007486173319) (lf 876643) (lf 3441021)) (node (lf 1532067) (lf 15101206735) (lf 1007699) (lf 123155906297886))) (node (node (node (lf 6493974569610265067656) (lf 1597547) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1564839) (lf 105181121531399715726917660) (lf 3252619)) (node (lf 981871590655615122) (lf 35738356260897) (lf 107598678076773038304280644) (lf 3490135)) (node (lf 1859747) (lf 1679555) (lf 132507057823949) (lf 92368640737296)) (node (lf 15906218149) (lf 6107619411) (lf 2056371) (lf 1597603)))) (node (node (node (node (lf 1597587) (lf 105564391079976) (lf 1597587) (lf 1597587)) (lf 62125695639569) (lf 1098999269653364884) (lf 16443416757)) (node (node (lf 83417800140907063963435012) (lf 138552827412566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 68723570860061) (lf 9298154428528259072156) (lf 3326247)) (node (lf 10551960966121102983182) (lf 680003) (lf 9076870068535266394310) (lf 3424615)) (node (lf 127004935774343) (lf 15906513101) (lf 132507192058031) (lf 10201423896))) (node (node (node (lf 1122313) (lf 117659824472116) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 53332287348761) (lf 14020088513050675347548)) (node (node (lf 14429659283) (lf 16107044971) (lf 14429659283) (lf 14429659283)) (lf 139101174472885) (lf 123710025195679) (lf 3211583)) (node (lf 53328528744465) (lf 1026937276964839618) (lf 15638257893) (lf 3375481)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 141303419363505) (lf 10469859356))) (node (node (node (lf 112161729937549) (lf 15772155968) (lf 112161729937549) (lf 112161729937549)) (lf 4094074901) (lf 53332555816989) (lf 210014909087838)) (node (lf 10805780629) (lf 4228243487) (lf 1153045214564942032) (lf 3342667)) (node (lf 123708011454609) (lf 13356277897) (lf 1925347) (lf 3359103)) (node (lf 3288703013) (lf 123709085573265) (lf 13651140117477859147826) (lf 15771877406))) (node (node (node (lf 1220755) (lf 16912449603) (lf 1220755) (lf 1220755)) (lf 532533) (lf 139103053766869) (lf 3375365)) (node (lf 51131384569883) (lf 141300197744829) (lf 130307497681061) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 1794255) (lf 132507057627309) (lf 117657408552976)) (node (lf 1433647) (lf 14295916691) (lf 9224480056518695862450) (lf 14362632278)))) (node (node (node (node (lf 4630814725) (lf 117659019165736) (lf 4630814725) (lf 4630814725)) (lf 106114751783081) (lf 1761367) (lf 206715971502168)) (node (node (lf 99516339626131) (lf 15772418144) (lf 99516339626131) (lf 99516339626131)) (lf 68723570810925) (lf 6510338139) (lf 3309867)) (node (lf 8191210140627843104910) (lf 1728707) (lf 9076870067985174806694) (lf 3211631)) (node (lf 15503515783) (lf 15906611405) (lf 1080995317913600174) (lf 86871887822876))) (node (node (node (lf 9731907719) (lf 12080472116) (lf 9731907719) (lf 9731907719)) (lf 11289668610479358230546) (lf 5973385241) (lf 114852565098911132447113276)) (node (lf 1253511) (lf 103915996946589) (lf 1004422578034032798) (lf 3547567)) (node (lf 106113677910173) (lf 12027664488512300269574) (lf 15638257833) (lf 3473785)) (node (lf 10994736881380318609442) (lf 16040845519) (lf 9445818464107210014896) (lf 10603487262))) (node (node (node (lf 43432789811215) (lf 14228676692) (lf 43432789811215) (lf 43432789811215)) (lf 134702859460757) (lf 53332555767837) (lf 141304224686305)) (node (lf 50029859676187) (lf 12953575599) (lf 1153045214430625952) (lf 3375445)) (node (lf 1335331) (lf 127557309087940) (lf 62129722662989) (lf 3473791)) (node (lf 7315234853) (lf 123709085556881) (lf 2007251) (lf 11275624488))) (node (node (node (lf 1269907) (lf 125358553464916) (lf 1269907) (lf 1269907)) (lf 532505) (lf 139103322218709) (lf 3547567)) (node (lf 85837127663781805736230924) (lf 106115557105825) (lf 9003074085041039229124) (lf 3440993)) (node (lf 125906229502117) (lf 1053962173398220994) (lf 9298240007368015970476) (lf 10200834072)) (node (lf 4228243495) (lf 1744981) (lf 958549) (lf 15302156388)))) (node (node (node (node (lf 4765048839) (lf 11275165736) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 1540282755513507922) (lf 8389615675)) (node (node (lf 117108525703317) (lf 15301697636) (lf 117108525703317) (lf 117108525703317)) (lf 106115557187765) (lf 6510338079) (lf 3326259)) (node (lf 35736342749213) (lf 55530505150469) (lf 57731273498665) (lf 3408241)) (node (lf 2751782949) (lf 5436465223) (lf 62129856946257) (lf 98966515908636))) (node (node (node (lf 10268844169) (lf 12885450816) (lf 10268844169) (lf 10268844169)) (lf 1532083) (lf 14967087323) (lf 141304224522429)) (node (lf 1761427) (lf 7084401006900703232156) (lf 12986944728738600517712) (lf 3162439)) (node (lf 106113677910161) (lf 13893165191) (lf 16175145129) (lf 3219847)) (node (lf 1925293) (lf 62128917192781) (lf 9445818463007429755056) (lf 105563719991326))) (node (node (node (lf 927837190414786694) (lf 15033983072) (lf 927837190414786694) (lf 927837190414786694)) (lf 1098981675319574676) (lf 68725718556749) (lf 141304157569248)) (node (lf 120407194837147) (lf 12819226783) (lf 8634112179769926238370) (lf 3359063)) (node (lf 811043) (lf 127557309087880) (lf 68726792429645) (lf 85771570872336)) (node (lf 11879686285) (lf 1728595) (lf 2023635) (lf 12886237248))) (node (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 4094124083) (lf 139103053717709) (lf 3326229)) (node (lf 121506840682645) (lf 1153027620231151792) (lf 9003074083391570215076) (lf 3539297)) (node (lf 1368103) (lf 7315529805) (lf 62129856897103) (lf 105563317338136)) (node (lf 12819243183) (lf 102762089264516544363790356) (lf 8389566517) (lf 1925155))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22de439842d10e9 0x22dc21984291105 0x96c2ec8264916f 0x22e630d865284b7) (w 0xff245dc3e1083d 0x194a45ec62f0b8e 0x1d1438148bf8b8e 0x1922461c71f1183)) (q (w 0x108a324c64d0ba6 0x97a326c49b085e 0x1d4436f48c5855a 0x23263a28742918f) (w 0x130431788cb8dea 0x13ec2ea8500919b 0x17842f5851089f7 0x233e2be86508a03))) (q (q (w 0x3e607c807101c9 0x1032468c8c70d01 0x103a206c4150bae 0x105630386430bca) (w 0x1d3a469c0930021 0x235e3a088d58ea2 0x186c25486330ca6 0x2ac058801091b3)) (q (w 0x23762e8825e91b7 0x18bc46fc8c90e3d 0x159441948e18b46 0x1f4a471c83b107a) (w 0x239644d88530282 0x239e16a82db0395 0x1cba474c4db0a0d 0x103a475c74f0ea2)))) (q (q (q (w 0x1d4436b48ed8142 0x4ec3e348ef8dbe 0x1d4437948f1829a 0x130c47ac74f11e7) (w 0x19e439485ce91ef 0x23e629085a68e53 0x1b9638887250dc9 0x1bd447dc7450db1)) (q (w 0x23fe29e84f691fb 0x1074479c8f30dbd 0x18440c685129203 0x1bf437d49038682) (w 0x241630d864e8df7 0x193a36dc7350db5 0x1bd426249078b8e 0x102a484c6d90ce2))) (q (q (w 0x183c476490b864e 0x5d445081ca91db 0xa22486c16102e2 0x1474448490f8c4e) (w 0x244e0a187969223 0x1e9248ac7510e81 0x72a48bc79f0142 0xc9c20649198442)) (q (w 0x247611683069237 0x203248fc3d909ad 0x1c72490c8150142 0x159432449238ea2) (w 0x1824303882c924b 0x1a5c37886cc924f 0x97a494c1b706c6 0x24b604d892b847a))))) (q (q (q (q (w 0xbfa497c09b0021 0xabc3234931845a 0x101249ac6091267 0x1a621ffc3ff0b86) (w 0x6c234cc1b70cda 0x18243234937805a 0x189c0e549398576 0x27404f882c9277)) (q (w 0x181c2074917922e 0x8e412f493d8906 0xd741c5835e927f 0x250e0ed81ca9283) (w 0x25163c985270f15 0x97a4a3c6130a29 0x28c30389498576 0x101648484049297))) (q (q (w 0x1e524a6c6fd0db9 0x534413494f88aa 0x53442149519062 0x534422495390ea) (w 0xf1c1bb49559106 0x51409a87c692af 0x5840b181b092b3 0x257639a873292b7)) (q (w 0x1c2a4afc8fb0e61 0x188432949618ea2 0x2596312844892c7 0x135a34bc697036d) (w 0x248c3a749678896 0x6ca4b4c6511247 0x24e24b5c537031e 0xe441bb496d88fa)))) (q (q (q (w 0x135426b83b3087e 0x25c64af861692df 0x25ce11081710369 0x16fa4bac22d0609) (w 0x107a4bbc56d0446 0x19e436f874f117e 0x25e621684c30de6 0x25ee0a1809d01a1)) (q (w 0x25f63dc87c10021 0x1fbc42d88db0f89 0x8e4304894891b7 0x2dc05680109293) (w 0x25e624c897892ff 0x6ca4c0c42d0845 0xc1a4c1c53f045a 0x1d1a4c2c143056a))) (q (q (w 0x117431949878e6a 0x262e240891a9313 0x18c24c6c61b0c65 0x7f417e498f8c36) (w 0xcac27e49918406 0x265624c841c9327 0x1b8a4cbc06f0021 0x266e3aa89998e6a)) (q (w 0x1cb4332499d883a 0x15da4cfc0050d2a 0x268627b84fd03ce 0x72a4d1c6290bdd) (w 0x18ca4d2c2a70572 0x18ca4d3c6710e86 0x1cb436448cb9196 0x26ae2e284e89353)))))) (q (q (q (q (q (w 0x17ba4d6c57109ed 0x72a4d7c2430c4e 0x194a154c2a9057a 0x19b433542bd91ea) (w 0x19b611f85ee8cd7 0x24aa373c6fd0dcd 0x1864329492b812e 0xb9c45c49b1858a)) (q (w 0x1d043aa84c10c66 0x1b8c33c86730de6 0x186c1f0841d0dbe 0x18ba173c4550bfa) (w 0x8e42f746798c36 0x115c04684008dc7 0xb4c18049b38c06 0x240648084c0936b))) (q (q (w 0x13024dbc8fd0981 0x7842da48cb9196 0x26e62da85790b7a 0x239a341c6770d05) (w 0x4dc18383050562 0x26f61e184c29377 0x1d1a4dfc0870f3d 0x18bc1ff89c18db6)) (q (w 0x13e427e85530636 0x171c20049c38bfa 0x19d43a386dd0c66 0x19ce35086a30ce6) (w 0x199633386650009 0xbfa333c5fd0ce5 0x15e2101c20303fa 0x19ce2db85bd071e)))) (q (q (q (w 0x19d624c849f0f89 0x972350c3830c5d 0x8e441c46a38472 0x27160c481ca8dbb) (w 0x6da33bc6770d49 0x5dc35146a5933e 0x1a5634a81b6933f 0x271e31789c10801)) (q (w 0x72a364c6c906c5 0xab449f49c9853e 0x27360b4825a9397 0xa9615b82a50395) (w 0x18ca15bc84f0f42 0x1b643a183fd0b8e 0x1c9439146718ce2 0x11224e7c6f90e47))) (q (q (w 0xfcc4d740df81be 0x26be0f1825e87e7 0x13e24dfc08b137d 0x4a43d049d18ae6) (w 0xb6417e49d38262 0x275e09484c093ab 0xa22173c49905cd 0xfbc00849d9847e)) (q (w 0x277649789db881e 0x277e21188f30985 0x17ba4f0c499102d 0x203a4f1c3ef0482) (w 0x186c31a49e5831a 0x279e241840e8c6b 0xf8422b89091365 0xa6409088ca9213))))) (q (q (q (q (w 0x155431749e98bfe 0x157414b863093d7 0x27be02180d093db 0xb024e4c2ab1391) (w 0x248c2d249f183c6 0xe4c27c49f38c9e 0xb2c32949f589fa 0x270431949f78952)) (q (w 0xc1c0ed817a93f3 0x27ee0a482ad04ba 0x29a4b4c9690b49 0x1a8c037817713f6) (w 0x8e44e481cb04be 0x3400480c693fb 0x10842e5850693ff 0x280e03780a69403))) (q (q (w 0x19142f381db04b9 0x23440664a0583c2 0x281e4fc840091a3 0x17f4504c61b08c2) (w 0x28362be864e9417 0x24a2507c4610801 0x169a508c0d501ae 0x11a44ab4a139246)) (q (w 0xcac205835908ea 0x84497841092af 0x255e30789570656 0xd641ae83d90a81) (w 0x2856509864e8a83 0xb8250bc7350ea9 0x9b2170c1b9037a 0x261c3824a198bb2)))) (q (q (q (w 0xfc425684248e0b 0x28762e2862e9437 0x23be45d88ef0801 0x287e15788b31391) (w 0xa8615082b10395 0x1c2a158c6830199 0x1424318870b922a 0x24562fd84db0aaa)) (q (w 0x6f411d817b04b9 0x288e1da85969443 0x16262c385891251 0x14424c6c4611319) (w 0x1cd43904a2589ba 0x1554284870f0b4a 0x28a605d8844944f 0x289e26d857d144d))) (q (q (w 0x230e27488c30b49 0xa82515c57d0a0d 0x28b6182830705ae 0x87c0e582a11369) (w 0x16924daca2d044e 0x17142834a2f8afa 0x11ec1e884d69463 0x18de4e086369467)) (q (w 0x17ec2aa819f1185 0x230e2be84db144e 0x28524e0ca170e1d 0x1c943884a158c36) (w 0x285e05b81988e23 0x34c02980550d49 0x474088811301aa 0x34e2aa863080a7))))))) (q (q (q (q (q (q (w 0x28d62bd83310a2d 0x28de44784a90fa5 0x27c2383c7250e0d 0x1c96130825f0502) (w 0x97a4f8c1fd0609 0x89c0e54a398bce 0xc0418382d305ae 0x28f60c9826c9477)) (q (w 0x18cc4c3c9870e65 0x17cc30d8a3f8c2e 0x290e05e80109483 0x291625487750182) (w 0x1422523c8c70e5d 0x1c0438784eb033e 0x1d3c3aa87510e6a 0x87c104857b0c9e))) (q (q (w 0x1e2c26d88c30f26 0x9c3ba84a90656 0x102c497831b0182 0x1df43c18779081e) (w 0x174430d85f304e2 0x149430a87870bbe 0x67e16b86130f1a 0x16f42dd85390af1)) (q (w 0x15f43c9865d043e 0x193a524c7910af6 0xf1c3a98a49148a 0x18cc1bb87430e8a) (w 0x67c225847508d2 0x17cc3c887830ef2 0x18543c387950c36 0x29020cfc6130f1a)))) (q (q (q (w 0x5ea522c42908c2 0x984524c4110656 0x67c0c8892f1497 0x1e1c2928a450f0a) (w 0x177c30986150f1a 0x1e0c3bc819b0ba2 0x1e54138877d0472 0x193c20d850c833f)) (q (w 0x16f429c817a949b 0x15f43c9865d07b2 0x1d143868753149a 0x1de452086330e86) (w 0x137a3a1c61b0be6 0xfac2f7841109e2 0x11a43a186290f0e 0x24bc13089db0896))) (q (q (w 0x1e443c187790c1e 0x4226fc78d0f2a 0x1d0e3c384f1817e 0x137e26f8785148a) (w 0x6440fe878d0a4a 0x9b40bf8193040a 0x8e43c1819b033e 0x1dcc155829f0516)) (q (w 0x1e444e482d7055a 0x1df415787950ef2 0x23ac30b419f84e2 0x97c4ee8a0291d7) (w 0x1e4c461878b0c1a 0x52426685250f2a 0x26443c6865b0cba 0x1de40c981910406))))) (q (q (q (q (w 0x9c43be82390f06 0x185c523841e93b7 0x291e21483e113bb 0x1de42f989570f0a) (w 0x29a4abc7910f06 0xc04323814908ee 0x12a44ab87950cb6 0x1494060802b0eea)) (q (w 0x1e343c3801102f6 0x185446e806f0d46 0x17442ed85df0c26 0x6e416b89db04da) (w 0x8e43c187790336 0x29a4edc2710efa 0x196c323847708fa 0xb4c0e54a4d800e))) (q (q (w 0x27ec1808177149f 0x27ee0a486a30472 0x1dd4528c0dd0511 0x5dc25482c50396) (w 0x15f43c5864f0ca2 0x27ec32e87931186 0x185c39987350eaa 0x66c3c280a70852)) (q (w 0x1c4ed87910ef2 0x18543c386a30a4a 0x29343ca861b0be6 0x9c43be823904be) (w 0x255a399c5d10bb6 0x30401587750952 0x604508811093f7 0x16ec1ce857b0a12)))) (q (q (q (w 0x11d423484cb06ee 0x13ac2af831b0816 0x1c04344870f09d2 0x1d543a886b70e6a) (w 0x12a4329874f0eb6 0x4640a082c50eea 0x1e4c32e830705fe 0x230c0e681db03ce)) (q (w 0x27ec3c5817b09b6 0x186c39980a30ee6 0x5a452687950be6 0x1854351825f0f0e) (w 0x66c2e885db0bbe 0x1e3c3c087830ef2 0x1df411c87770f22 0xd620c0c52504e2))) (q (q (w 0xf6438084eb0636 0x230c3a787930ea2 0x136c2fa85251172 0x192423b89fc8e03) (w 0x1c04399c7950cb6 0x5a40bb81e70f16 0x9c43be819b0d46 0x1de44ed87910396)) (q (w 0x10a44cd88ba8e03 0x1e543c288b91187 0x1c044fdc6090c1e 0x843ba87870952) (w 0xb1416c82d3018a 0x8e40c0826d0056 0x620c0c2710efa 0x284401a8047063e)))))) (q (q (q (q (q (w 0x1d7402b805500a6 0x4640a781110226 0x663bb878f0f02 0x44431780ef0c61) (w 0x1d743c9811d0aaa 0x6418380670cba 0x10a43c280a30ee6 0x19bc39786890c2e)) (q (w 0x1d6c3a886b70e82 0x12a430d88b90e9e 0x662fa852900fe 0x79c0f2878b0e66) (w 0x97c0b4817703b6 0x12a40e689fb0d46 0x843ba81cb0f0e 0xb6416980c5004e))) (q (q (w 0x1e34309826d058a 0x1e443bc819b0302 0x276c138877d0472 0x9b44cb88dc806b) (w 0x23ac45c40478472 0x27ec037825e80a7 0x1dd420b84a9018e 0x11c16282d90e86)) (q (w 0x8e43c18779006a 0x13aa01ac2710efa 0x1e0c27840478636 0x67c01a87790052) (w 0x12a4521877480ab 0x1cbc3a886df1176 0x10a43c187790c2e 0xa429480550f0e)))) (q (q (q (w 0x1834307878b0f0a 0xd4138877d0be2 0x197417f4055833e 0x97c014899680af) (w 0x8e40cf803500aa 0x1e0c3bf82710efa 0x100201ac2790ef2 0x10a402ac61712be)) (q (w 0x11841f0852b0be6 0x21c442b885b0f46 0x65c46980bb10da 0x1fc04e80a1142e) (w 0x19740cd823904be 0x5344c883010cb6 0xc641b989a280cf 0x7144bf811d862e))) (q (q (w 0x25fa0c0c26b0472 0xabc0c089c910d2 0x1912033c067053e 0x191445941818aca) (w 0x76c0e585510a96 0x67e50f86a3060e 0x19a18fc57d0a11 0x7fc4a1406784ce)) (q (w 0x1b7e01285128cdf 0x97c132823b0cdd 0x216c4bf4265860e 0x196c0cf47018176) (w 0x67e16b82d30c56 0x1e5c3a286d9141d 0x14c30b84a90e62 0x1b662fb83e10852))))) (q (q (q (q (w 0x25fc13488690239 0x53411c82d3033e 0x67e0508410823b 0x215c399c5f7148d) (w 0x21942548525033e 0x177c30983130f82 0x47413680b312fe 0x13b208ec2390e02)) (q (w 0x12a45234743939a 0x17542f5825c8e9f 0x982469c4f90ea3 0x145a46ec5d50bd6) (w 0x80418249438c22 0x183c1f5819e92bf 0x14e41ec85bc9323 0x19ae3358004932f))) (q (q (w 0xc024d1c9870c2d 0x27ee14589db858a 0x9b24fec21f1391 0x4724f8c2d713e2) (w 0x19ba508c5d104d6 0xc04183825b05a6 0x53450889f11392 0x19c08e4a118472)) (q (w 0x218c29486d880cf 0xb644bf870110ae 0x1fc04e8301058a 0x183c3068a111392) (w 0x8e403385d113e2 0x1d3c445411d829a 0x14a405980bb0f9e 0x17cc08e887d1142)))) (q (q (q (w 0x476033860f0c1a 0x284629585291145 0x25fc380874f0f81 0x1c060598a110be6) (w 0x1974380885712fd 0x19c306860f023a 0x1824438897e823b 0x2722033c11d00ce)) (q (w 0x476183830505ae 0x2362380c4a90f85 0x118431947c18596 0x290e102826c942f) (w 0x28f2523c4db0a11 0x21044bf4a4d8c26 0x185a033c06704ea 0x25c45074a538e5e))) (q (q (w 0x25c62fb83e10852 0x27324d7c9af04c1 0x133406849cd8516 0xba435b86b4899b) (w 0x136c28542e98eb6 0x154c30c864a8d6b 0x295e4cd841e94ab 0x296630d84a913ee)) (q (w 0x72c23b81e70c91 0xb4c16b806f014e 0xbfc12f825d0292 0x196c30482af023a) (w 0x81426f4a5b8472 0x1e0c13680290326 0x1e4452d87950472 0x29243c244df85ae)))))))) (q (q (q (q (q (q (q (w 0x177c30a8787148a 0xa7c4e4877309be 0x98412f828b055a 0x296c3ca8239135e) (w 0x29143b944df8f22 0xb6417e828b055a 0x17cc3a787750282 0x1e1c06284f09493)) (q (w 0x137c30787851492 0x1e4452d87950f06 0x4226fc20b0336 0x272416b826d0052) (w 0x1e4403782390f06 0x5dc00c878a89e3 0xb5c0e581cd03ca 0x1dd43c382c505a6))) (q (q (w 0x314013802104da 0x97400880290182 0x1e5411c878309e2 0x66037879114b6) (w 0x8243c989c900ad 0x1c34523857b0afa 0xc6c27587030e8a 0x255c3c5854109b6)) (q (w 0xac01087750952 0x1e1449780c1004e 0x9a43c687871492 0x177c309861504d6) (w 0x296c3ca85f30f06 0x31400840578f22 0x183c3c28a490f0e 0x1e0c0cd80570032)))) (q (q (q (w 0x1bc3c88a5b0f2a 0x9e43bf820b09be 0xd40d081a50346 0x14cc1af401980ce) (w 0xf84505403587b2 0xc1202bc0870856 0x62033c14111ce 0xa4136401984ea)) (q (w 0x68e39a870e8343 0x17cc21483e1141d 0x14a44e187f6834b 0x25c421484610a32) (w 0x98403f80a10fd6 0x9a60b3816102ca 0x1fdc3f585291489 0x186c134860d0c1e))) (q (q (w 0xabc156880b0f36 0x9a605d87ef0516 0xb1429480b30db1 0x9b440587f70fd6) (w 0x1834307807f013a 0x1a8c12d85d10c12 0x58c0b2816104d2 0x643ef80bb0fde)) (q (w 0x9a413c877884d3 0x103a00cc2750032 0x20ac4bf426988ee 0x72a26fc01904e2) (w 0x20ba278c2b30546 0x17cc02945418176 0x180c0468a0e80a7 0x6e40e182c28db3))))) (q (q (q (q (w 0x1c0e1f088ee8587 0xb2c30d82e913ed 0x1a2635b868885d3 0x1df2387c0b30f79) (w 0x137c39ac27104f2 0x9c43ed44df8032 0xd200cc01909be 0x186c4fb4035868a)) (q (w 0xd8c4d486ba89bf 0x4744fe8a3a8d77 0xaac1138306823b 0x179c2a5864491df) (w 0xabc180825f04ca 0x1ecc50788b484cb 0x255e25488b8925f 0x25fe0b081e502f5))) (q (q (w 0x1662314c5510c51 0x15342ca45998a9a 0xd2e18a834a8b2b 0xcba1fac31707e9) (w 0x58c0cc432f8626 0x165e2a685968333 0x15da2bac54b0ae9 0x152c2bc45778a96)) (q (w 0x5ee0b0817a8af3 0x5f20bcc16102f1 0x584337417d82c2 0x26a62a68a228cdf) (w 0x158a462c09d1189 0x56c0c145638a86 0x8de0ae82368307 0xcda192c30b0649)))) (q (q (q (w 0xc3419c4337861a 0x5be0ac816e8673 0x162a191c30b0645 0xf44b5458b8a8a) (w 0xade3ef82b692d7 0x27424c9c60b1325 0x183c0cf49c38c0a 0x27462e88a18833f)) (q (w 0x28124fec5fd141d 0xc4c4b74a058572 0xb9e21382e692df 0x2422505c1c71441) (w 0x146c5134909884e 0x1d3e2fb874e941f 0x271a4f4c45d13d1 0x15142c449c78bfa))) (q (q (w 0x245628d89148b13 0x6da002c6690009 0x1a4c0db46698d22 0x8de34f8236836f) (w 0xd8a348c6c506c5 0x1b2c1b146938d8e 0x1b1636683628d3f 0xe221b1c6cf06c5)) (q (w 0x1ba421e43898da2 0x10f6375843c8d8f 0x1b1a2e7c72b0b9d 0x1d142e746c78e8a) (w 0xe2637e83888b9f 0x19ea343c6b70d0d 0x1cf435f467b8d6e 0x19a639e86688d6f)))))) (q (q (q (q (q (w 0x6da348c73d0d21 0x1cfc34941b78e7e 0x19f6396867c8d27 0x1b0a346c72d0d19) (w 0x1c6434f46bf8e5a 0x1b0e37886d48d3f 0x1b12002c6f10009 0x1acc34246c58de2)) (q (w 0x1a3e359868e8d0b 0x1aa233fc6b30cfd 0x1acc11b46a98d66 0x1ace4348010846f) (w 0x421b6c36d0021 0xc4c0084317862e 0x1b2e3f180108627 0x42366c8670021))) (q (q (w 0xc5400843098612 0xc6618c8010862b 0x421b3c3670021 0x204c008437386e6) (w 0x1b4643180108d9f 0x4236ac8570021 0x21c400846e99082 0x1bc643680108dd7)) (q (w 0x4237ec85b0021 0x1e0c008471990ca 0x1cb642f80108e57 0x4239ec82b0021) (w 0x1e8c008473f8eda 0x3e00783768023 0xdda3a2c7e706ed 0x200c3a2400b8016)))) (q (q (q (w 0x1ace40186b286ef 0x1b32365c1570d95 0x1f9418446cd9002 0xc660b383188613) (w 0x1b42367c7d70d9d 0x1fac36a46d18fee 0x1ba63ef86e88dab 0x1bc2375c80b0dd5)) (q (w 0x1fbc37e46f1900e 0x1c663fd87188dfb 0x1cb2395c7790e55 0x1f6c39e472d8fe6) (w 0x1cfe3b2873e8e7b 0x2812008c79b0021 0x2b437447458c12 0xfbc18b4765816e))) (q (q (w 0x1db63038477081e 0xf6429c832b06c1 0x1e8e4d7817a8f07 0x230427447e384c2) (w 0x2dc05683128fcb 0x34e2fd80d28fcf 0x634401c6130a25 0x15d40f486469027)) (q (w 0x10341c985e51057 0x11dc20a8607081e 0x6c40ed817c882b 0x21060c7853712d6) (w 0x215e0ba823d04c1 0x216e1ec853f06bd 0x217e2fb85f510ed 0x218e41d857d1069))))) (q (q (q (q (w 0x2dc3f3831506b9 0x149c4194865815a 0x149c45a48679076 0x10a445d4869914a) (w 0x21dc293887e90db 0x147429388aa90e3 0xa4414a879e940b 0x20ae41586429433)) (q (w 0x28862f985f51149 0x23b4511c3ef0625 0x17e44194a27881a 0x2b43674a498bea) (w 0x2b439e4a5b816e 0x6342884a5d816e 0x8741128a4e94bf 0xc12530c3070602))) (q (q (w 0xc6c2094a6385ae 0x7fc50581ca94cb 0x299e18383010e8a 0x41a534c6b90645) (w 0x13a2535c25b12fe 0x17ec46088c9143a 0x115c0438404943b 0x29b60f38574880b)) (q (w 0x192432381e11275 0xabc3048a6683c3 0x9740f3817a9277 0x299e32486470bce) (w 0x896112821d0395 0x258a537c2c505f9 0xefc1b14a71892e 0x15142d24a738776)))) (q (q (q (w 0x4641804a758a86 0x29e624b84c094ef 0x23ec46a88bf0801 0x29ee26086f50de6) (w 0x191a53ec4e30e51 0x113c53c4a7f8c4e 0x2a060ed817a94f3 0x103a1cac39500a1)) (q (w 0x11fc4854a838146 0x2c00786e8950b 0x295652a864e950f 0x28aa544c5530b45) (w 0xb343294a2b89b6 0x57c27487f49517 0x5a43514a8d82b2 0x2a4606187be951f))) (q (q (w 0x21bc549c55509cd 0xc46185831110c2 0xa72437c61b01a5 0x1a645394a958d56) (w 0x2a6632f8306952f 0x2a6e147861f0c65 0x2a762fd85550cf1 0x7d60f981f50ca1)) (q (w 0x2a7e328857b0b75 0x1b4e1e286910da5 0x2a8630883410849 0x54191866b0d79) (w 0x151c27446bd8616 0x153410289a48a8f 0x2fc3754aa382c6 0x9fc2e74aa5818a))))))) (q (q (q (q (q (q (w 0x2a9e383873684ff 0x2aa615782ad0f69 0x2aae30482af127d 0x139a556c37b0645) (w 0xabc3514aaf89b6 0x179c3234ab18c12 0x18241578ab384c6 0x15242a2864e956b)) (q (w 0x1af61fd86bc956f 0x2aca1c2c38509cd 0x183c4404ab38c12 0x2aee1a0850e9573) (w 0x127426183a30c9d 0x151e2a18546957b 0x2afe30783eb1505 0x2b06007800b0da1))) (q (q (w 0x287a55cc6091571 0x14a50fc2af1016 0x5841894ac38926 0x2a1e4278a86958b) (w 0x2902563c16909d9 0x188c3284ac98516 0x10441c8848c9597 0x2b3e3888736959b)) (q (w 0x144238dc71b0b15 0x1bf2568c58f0326 0x2b4e445800f0016 0xbfa56ac2d705fd) (w 0x26bc5254ad785b2 0x183c11e809b15b3 0x2b76193835895b7 0x24fa56fc9c10ca9)))) (q (q (q (w 0x183c570c2ad0146 0x18bc38284e695c7 0x1c162fd855f06f6 0x1912550c3eb1541) (w 0xb1417f4ae58b5a 0x14cc1a0835e95cf 0x2bae1428a0a95d3 0x1452576c6270c89)) (q (w 0x186c4654aef8b1e 0x2b12579c49f15e3 0x125c3644af58016 0x11542604af7893a) (w 0x89c10f81ca95f3 0x5940b0825c95f7 0x2bfe0a3830695fb 0x42580c0a704c1))) (q (q (w 0xab412d4b038146 0x1e6c1568afc960b 0x2c2630e862e960f 0x25064a0832f06b9) (w 0x1042581c09b1605 0x23f42004b0b8136 0x1302587c4c1161b 0x23d43274b118df6)) (q (w 0xb7c51e48f58982 0x28c152825e9627 0x2c5e2038262962b 0x9b258cc01f066d) (w 0x17dc3814b1b830a 0x28fe2e38a3e963b 0x1bdc58fc95d0c2d 0x1dc0744b218982))))) (q (q (q (q (w 0x12441b4848a9647 0x17443eb8ad88917 0x124605085e10bbe 0x97a56cc6fb0e71) (w 0xcac0bd4b258142 0x984594c9af164f 0x1dec40a8921033e 0x177c2e8842f084e)) (q (w 0x2052490c2450bc2 0x2522248c3e10922 0xcac2084b2b813a 0x4a422e88cc965b) (w 0x15944f0879d104a 0x203c27b8ae10aa6 0x206c41182770656 0x124428e85210ef6))) (q (q (w 0x171c20b85dd0ba2 0x185c28c83e1102a 0x2072248c9210b86 0x107c4ae84910c26) (w 0x105c4f089211332 0x12cc1e384d48923 0x15f430d88e09243 0x186c4f948e18aaa)) (q (w 0x4040284ae18afa 0x1a403581df0732 0x2cbe1d9834a80a3 0x25a62aa861b12d1) (w 0x15621483e100a9 0x196c132c60904c9 0x2cce32b86429663 0x190a59ac4770819)))) (q (q (q (w 0x2bec5314b378aca 0x2ce651d82a309e2 0x1b7a59dc2d90601 0x159c2df46df8046) (w 0x2cfe463841e967b 0x171c20f4b418de6 0x2d065a084c09687 0x2d162fc845d1641)) (q (w 0x2d1e30b8ad90985 0x2d2640d85271045 0x27a624f861b13d1 0x22e430d89a70ea5) (w 0x2ce24d3c45d0532 0xec18b4b398cb2 0x2d3601086ce9697 0x24fa5a7c57d0ca9))) (q (q (w 0x28449f4b5180fe 0x5ea5aac60f16a7 0x8406844f589ea 0x2d662e38b4096af) (w 0xea42c286231251 0x235420e86550ca6 0x183c12f4b5b918e 0x2d7e26e84f896bb)) (q (w 0x1dea57cc43515f1 0x290a5b0ca5b04ee 0xb144ab4a43840e 0x2d96593840c96c7) (w 0x20325b3c09b0d9d 0x296c3bd827315c6 0x2dae014819896d3 0x117440a8b690f39)))))) (q (q (q (q (q (w 0xa43674b6d88aa 0x1bda5b7c26d00de 0x205c22584c10922 0x2dbc2ed86150c8e) (w 0x203c555843914ee 0x203411c860916c2 0x29de52d877b04e6 0x18645b8c2bd0981)) (q (w 0x79c32486450896 0xb4c3dd81cb0246 0x208416282d905ae 0x2ac421c8a770fae) (w 0x20343048b61101e 0x29de52d877b04e6 0x193c2e085c713b9 0x14842be84910eaa))) (q (q (w 0x18543098817103a 0x2a5a248c23916de 0x194c26185850c46 0x235437d865514e2) (w 0x149c30b872f0e72 0x7340bb881b0bea 0xb4c3dd81cb0246 0x124416282d905ae)) (q (w 0x2ac453b86591046 0x20443ea88211556 0x2d8440787d7103e 0x1dec139880d0872) (w 0x48c588449194b6 0xb6445c87bb0eb2 0x8c44114a77858a 0x4bc2d082fd0ece)))) (q (q (q (w 0x185c26084bf0232 0x23244ae86fb0c5e 0x186c3a987550eb2 0x20945b68a770be6) (w 0x2d8440784390922 0x197a2d0ca5b0ef6 0xc0417e87670462 0x29dc25c8119025e)) (q (w 0x10e4248882516da 0x296c3bd8b61101e 0x158c28e858a952f 0xef62ce83c1077a) (w 0x282c202860f1029 0x296c3bd84e109ca 0x1fc08680f28783 0x18341c3893f00ca))) (q (q (w 0xef41e0881b0ac6 0x20841188afb0ece 0x9cc40684390fae 0x208c0fd8a5b0ef6) (w 0xf740a940658b3a 0x194079c2fd0b72 0x4240758823042a 0xb4414e85190b3a)) (q (w 0x1c5c35587150c2e 0x19ec4ae869d0d5e 0x1bdc0db86690d0e 0x154c0ec827d0dfe) (w 0x2a5c46688cb0982 0x22e432781fb0af6 0x17cc5b68a770b42 0x1f5424888250c36))))) (q (q (q (q (w 0x2d8440784b9103e 0x296c3bd843904e6 0x2db409488ca80cb 0x20943ce861b0be6) (w 0x19414582af055a 0x1dec1398439101a 0x1965b0880f14b6 0x141a086c5830c9d)) (q (w 0x2a4a10ac4230dca 0x168a1c3c4db0bf6 0xef62be8a0d1246 0x1eea1e0c3eb0815) (w 0x10164f0849f0186 0x89417e406580ca 0x2dbc49f4491827e 0x261c31744e58472))) (q (q (w 0x10dc2f8861b0c2e 0x296c3bd860f102a 0x149c30488250aaa 0x205a2b1c60d1036) (w 0x14c254858b818a 0x1b3c16282d90f76 0x524535809716de 0x158c22584610f3a)) (q (w 0x174403288190a4e 0x2094306881b0bb2 0x183c40a84370c12 0x2a7a2b1ca5b0ef6) (w 0x6622cec2c505e2 0x2fc5a6820315d2 0xf64062859d04da 0x232446a862f0aa6)))) (q (q (q (w 0x17642e887310e5e 0x5243ce84610be2 0x158c411865d1476 0x183c40a87d71042) (w 0x209403288190c36 0x31402241998c12 0x147440e83d915d2 0x206c2f881990c2e)) (q (w 0x183c40a84370c1a 0x208c32e8a3b029e 0x208452d877b0ac6 0x66603288190fae) (w 0x66440b84a91639 0x1e743dd8461010e 0x197451d81490282 0x1f5c41085631046))) (q (q (w 0x182441280651032 0x1dec3078815086e 0x1474520419994b6 0x11841368193103a) (w 0xab44e4879d05ae 0x209421b81990516 0x183c304881b102a 0x20842e885d90c1a)) (q (w 0x66652d877b0fae 0xc402480d50d49 0x3dc07a87670066 0x27c408d814f019a) (w 0xf9406186150f76 0x21c0d289fd102e 0x206440f88110faa 0x7bc156879d00ca))))))))) (q (q (q (q (q (q (q (q (w 0x272452d877b0472 0x1a1c34187d71042 0x18cc3a386db0e9a 0xabc41285f30c36) (w 0x265c40d40318516 0x2074290851d1046 0x290c136819303fa 0x206a024c0651032)) (q (w 0x292c28e82551326 0x17742ef8613103a 0x146401888150092 0xaac14581991482) (w 0xb5c11c82af104a 0xc63eb88211392 0x1622024c32b0815 0x139c32782cd03ae))) (q (q (w 0x2354254895709d6 0x1cc439787bb1182 0x136c28e86170182 0x102c367881b0636) (w 0x205c40e8adb0092 0x1f542ef86150c26 0x1f5c2f981991022 0x114c231844b0c36)) (q (w 0x20940188461102a 0x3d6156879d055e 0x2d9c07bcb6504c1 0x205407a826d0322) (w 0x664018844b08c2 0x8e4156879d0556 0x1f5c41089c905ae 0x34a018c2af104a)))) (q (q (q (w 0x207440d85211346 0x2dbc2ef86130092 0x3d611c85f301ee 0x206c26e832b1341) (w 0x14642908527103a 0x3d422584751482 0x186c03288191042 0x207207ac823104a)) (q (w 0x205c2908615147a 0x205423080571482 0xc432e882301ea 0xa2c0cc80651032) (w 0x2094156879d0556 0x1dec16b8239055e 0x1f5c41089c914b6 0x3d606286ce8063))) (q (q (w 0xc42188817017e 0x2802018ca5b0ef6 0x19ba07bc8c712c2 0x1d3c3dd419185a6) (w 0x1c429080a701ba 0x184c1448817103a 0xb4c27285db0c2a 0x24fc32e8823102a)) (q (w 0x296c03288190472 0x169a0ebc1990062 0x124c10584d10772 0x1c8c0a4864f05fa) (w 0x1cdc3ce844b11aa 0x185c4b880550e5e 0x205c40e85210afa 0x208c27286150c26))))) (q (q (q (q (w 0x209430d85fd0cba 0x1fc40a84370cb6 0x1dec0328819127e 0xf96018819914b6) (w 0x11843ce809701e9 0x1cc42548a1d102e 0x149c2aa861700a6 0x72c3dd81771036)) (q (w 0xf9416282d705b2 0x1a8c49f816903ae 0x209441185fd086e 0x1f5c410865b0cba) (w 0x19440c8a5b0ef6 0x3d640a80310332 0xc1c0ebc1491405 0x3d441082d30cde))) (q (q (w 0xc40cc893f0d46 0xf96032881914b6 0x24fc1f281d70601 0x664032881914b6) (w 0x1a8a07ac0f50062 0xc0418381918322 0x75e01881991042 0x16fa1f2c4770c91)) (q (w 0x149c411856387b2 0xac212459d8a32 0x205c30a83eb0b43 0x162a33dc4930952) (w 0x167433d80530862 0x79c40d83e5104a 0xb4c5b381cb02ee 0xbc4351893f05ae)))) (q (q (q (w 0x1dec3eb8821058a 0x3d4018819914b6 0x20640eb81410f76 0x2d341ac458b80ca) (w 0x11d4265800b067e 0x5ec0248b2708d2 0x76c5b3809b0bbe 0x2084351893f09ca)) (q (w 0x20640eb80f50332 0xc42c582ff00ca 0x12a406087ba83af 0x185c39788d50c9e) (w 0x207421885210afa 0x208c30a8613102e 0x20942f9861b0cba 0x75c49f8b670cb6))) (q (q (w 0x296c3bd80651032 0x162e07a80310332 0x18c4077c0ef0221 0x155434488c9143a) (w 0x206c3ad87530a4e 0x46c33d81771172 0xb6416987bb0396 0x162c27282c505ae)) (q (w 0x1a8c49f816916ce 0x186c2f98b690f3a 0x196c32e88251046 0x66401880f503ae) (w 0x296c3bd87d71042 0x2832018c0651032 0x2032032c41f1336 0x296c3bd803104e6)))))) (q (q (q (q (q (w 0x3d61458a8e8063 0x1dec0188277101d 0x146c274403194b6 0xf9c5a0411b89b6) (w 0x185a0ccc44d092a 0x149c18881d7954e 0x2b54527431190c2 0xa1c337449585fe)) (q (w 0x17ba143c3070602 0x8f456244e589ba 0x13022c5c25b04be 0x109c24c8457025a) (w 0x19ee09289bc8b3b 0x96a343c3d9099d 0xf1c268469d82ea 0x184455d46a58962))) (q (q (w 0x1b6e0d385108d57 0x39e0a1813b01cd 0x1922372c1e702f1 0x1dc07346ff856a) (w 0x191a073c04301a2 0xa1c12d4715856a 0x181c241864a850f 0x9a630382688e2f)) (q (w 0x165a3a7cacd081d 0x159427c43b7876e 0x204619584f68ecf 0xc3e187830d1329) (w 0x10342f6863f04bd 0x2cb231fc0a1033e 0x181c542481f8c16 0x181c04f89e69247)))) (q (q (q (w 0x266e1e48360930f 0x27862238445081d 0x279e22581190981 0x1302073c9e101cd) (w 0x181459b49e18246 0x196c0a684d293e3 0x28061e884d093fb 0x103251ec22d0b7d)) (q (w 0x293e0508a4b8656 0x103a53bc51d0c2d 0x15945764a8587de 0x2a4e1f7881e951f) (w 0x259254bc4dd09f9 0x196c4994965895a 0x60630281809267 0x190a2d0c5a10629))) (q (q (w 0xe3c2058a9f8bca 0x14521c5c6070716 0x145629b86110682 0x28aa553c13d096d) (w 0x76c4e14a2b8a36 0x2aee47b865483b7 0x2b362df83af0b6d 0x412574c49b0981)) (q (w 0xf02576c143013a 0x17a427b43c18656 0x183404988569623 0x13f437284f690af) (w 0xd82372c5d70bd2 0x2b41844b2787b2 0x10c52d4309816e 0x2cb604a8a9294b7))))) (q (q (q (q (w 0x2cde4098a431351 0x2d3623b86070815 0x2d86050860f04c1 0x192a5b3c0a11555) (w 0x18341304b698896 0x38c1444b6d8472 0x2dce0ba8b6c81c7 0x1b525bac03d0361)) (q (w 0x2dde43e800b001e 0x165a5bcc0930da9 0x8ec12e4b7b8402 0x85c48c4b7d82ea) (w 0x62410d81b29233 0x2e06309826c96ff 0xd841da80250695 0x101c1974b8386ae))) (q (q (w 0x26cc09089b6970b 0x184c33649b788ae 0x2e1e15d87a08cdb 0x139a5c4c4dd1025) (w 0x75e2fa855503ae 0x2e2e22a861b11e9 0x1caa338c4550ce1 0x2e363c8800b001e)) (q (w 0x259623583f112c9 0x2e3e1e383d10015 0xf025c8c42d0981 0xa644c443c18c16) (w 0x14c45c449898c36 0x178c15a86449713 0x11d44854b938baa 0x2e561cf83389217)))) (q (q (q (w 0x2e5e22e82951195 0x2e6605b80ad0d95 0x1f5258dc2d71635 0x2ec3f64b9b8032) (w 0x2e7e3f3840c973b 0x201418fc31f0ff1 0x9e43ea85310a76 0x258428c815f02b6)) (q (w 0x9e43ea4ba18e5e 0x2a342aa88050a7e 0x1cc44608ba10fea 0x17cc28c84370c2e) (w 0x1a441f383369747 0x1fe4284850b0b0e 0x201435c85330d6e 0x13ac2af85550646))) (q (q (w 0x173c4b087f5151a 0x1cc43978ba11182 0xc000815d02b6 0x1ff43f0815f02b2) (w 0xe30d85f30a32 0x57605f80c50d95 0xc30b84310fda 0x1ddc5d185f30a32)) (q (w 0x62c36540039732 0xc7e29b831e8647 0x10cc30b872f12c2 0x14640af815b066f) (w 0x1aec556450b8bea 0x29e426185570776 0x230437d8a8d09d6 0x1edc3988739093e))))))) (q (q (q (q (q (q (w 0x4a421c80c10c2e 0x26c3cc87770d96 0x142c3f4894b16ce 0x1f840af81590002) (w 0x17d455585190ffa 0x202455881750fea 0x1252000c2390006 0x6a400088050cb2)) (q (w 0x55c1578ab102e2 0x600188090ffe 0x14640af815b063d 0x185c39b8711100a) (w 0x1dda0acc53f0a32 0xc7e21c842d173a 0x5d45b082770eed 0xc7c0ac85f50fea))) (q (q (w 0x600087dd0472 0x43f485f7066d 0x57c0ad853f100a 0x9d43ea40018a32) (w 0x2dc36541598002 0x5643ee8aab0126 0x9e43bb80031012 0x1252000c0010faa)) (q (w 0x1ffc0ab81710352 0x43f8865b055e 0x2e6c00188091562 0x1422000c0010fe2) (w 0x2e643bb4003959e 0x1f7418fc27702b3 0x9dc3ee40018002 0x6cc12c82550322)))) (q (q (q (w 0x99c36580210362 0x2e643bb80010ffe 0xa4365419180de 0x8e4037819104da) (w 0x15f400186168323 0x17d428e822d100a 0x5d413b87f50fba 0x1b2c01081b10366)) (q (w 0x57c0ad806f04d6 0x10c430987f90002 0x1ddc0c886150fda 0x4bc26140039732) (w 0xf643b187f10932 0x8b42dc83b907ba 0x154c2bd857d100a 0x258437d8a8d0a12))) (q (q (w 0x1cc439787391182 0x10c40af815b0c2e 0x56e3fa851d0bea 0xc8a0afc1ff0359) (w 0xb4c144826d00ee 0x17442e981710396 0x55c4e4825f04b6 0x1f7400182390ffe)) (q (w 0x56c3fc4157863e 0x6140ae8b810fda 0xc7c3ee815705ae 0x2e643bb800316e6) (w 0x562000c0010472 0x600087d504f2 0x107a001c1931449 0x15d43224157920e))))) (q (q (q (q (w 0x5dc4e1415988f6 0x57609d830082b7 0x234a0c8c3eb103d 0x6b212cc1750a7a) (w 0x2b7c284431f82e2 0x186c24c8a0c8647 0x186c24c864e866f 0x142e0c48aee892b)) (q (w 0x2b6a35bc0a113dd 0xa7c5be46bb87de 0xcac20946cb8c1a 0x9cc3ec47638c16) (w 0x65cc87770002 0x144a3bbc12315d1 0x13da3ccc18f068a 0x8fc13647b7871e))) (q (q (w 0xe6c0f585748fab 0xe6e24c84be83d7 0x135a3ecc14b0609 0x184c00147dd875a) (w 0x260451a81568007 0x184c216826d0bd6 0x112c32447e18932 0x1fb626e89028fd3)) (q (w 0x16dc2df83af0b31 0x15ac1ea85be8fe3 0x1fe61cb85768feb 0x1e023fec9c11419) (w 0xe445c243098612 0x1ffe0508b788f03 0x291a35ac51d0d69 0x184c58948058a3a)))) (q (q (q (w 0x234e30580489013 0x2a3a1c5c38d0715 0x182449949038c0a 0x24ce29a8b7e920f) (w 0x2df24a5c2ad15d9 0x14d428549818c1a 0x1fb629887ec8a17 0x96235dc00d0d75)) (q (w 0x17fc4c442598c1a 0x27060508a269313 0x2c52382c37d0e09 0x170c51f4a258c1e) (w 0x28d63048a66944f 0x18fa188ca210621 0x149c0eb463f8c1e 0x28fe2f98b2083af))) (q (q (w 0x2102533c2750061 0x17dc02a4841807a 0x2a362148b1c80ab 0x22724d3c5ff134d) (w 0x2ac2547c5250a52 0x3c57a4aad82e2 0xaec51c8938959f 0x2b6e30384830146)) (q (w 0x16fa083c1eb020d 0x19220f5c56d0452 0x2d9c3c542298726 0x2284560439384f2) (w 0x15b415c86489583 0x185c56c84c495bf 0x117c35083fc95d3 0x2d82576c8c911f6)))))) (q (q (q (q (q (w 0x1e8e050860f0f46 0x104a577c14d01a1 0xd9c1b98313091a 0x2c4e2e5841e95eb) (w 0x6aa58ac64b0cbd 0x26ac0694b1d830e 0x2de602181b29357 0xe448c8b1d0395)) (q (w 0x8f43a78af506ea 0xa7c15681650bda 0x96c13082ab055e 0x2bd23a7c0a10c1e) (w 0x10b44ee4af5862e 0x2dc0568af493bb 0x5845aa82af055a 0x1d3e050860f0e9e))) (q (q (w 0x1d863b0812b0f2d 0x1d8409081250ebd 0x2c007873e8ebf 0x1f7426947618ee2) (w 0x12fc47988ba8fbb 0x4362e3810c91e7 0x195247bc8f71419 0x15644944a139426)) (q (w 0x427584e90706 0x18441a08a1a8707 0x1884250864e9437 0x2c76254815695eb) (w 0x24a25aac4a3083d 0x2df600084a1094e 0x2dfe41585730c85 0x2e16261837d0981)))) (q (q (q (w 0x19aa2c4c0010b11 0x4332466b8002 0x1600080048ccb 0x1a6234bc0010d2d) (w 0x434a46998002 0x19a600086688d2b 0x24a20dbc001036d 0x435e49298002)) (q (w 0x60008b5a8d7b 0x13740c685310a21 0x14560c6851496b7 0xc8a5ccc0410eb9) (w 0xc8e26d857d0a36 0x1a5634a868d0305 0x225c007800b0e59 0x15ac1e985b49737))) (q (q (w 0x2e863358362973b 0x2e8e24284731719 0x2e9612e823d0e55 0x2c7a4cac42d1329) (w 0x16fa5d3c6f70b86 0x8a25d4c3d90aca 0x189424442298722 0xd621c8c6450c92)) (q (w 0x25ac3954bab871a 0x1cd639a8030975b 0x251c4e2c1631389 0x2ec621588ba975f) (w 0x160c32783a10b45 0x1cdc391872f11aa 0x63c1a485128743 0x17ac1444bb38c22))))) (q (q (q (q (w 0x12a420f4bb58bc6 0x231c16c87cf176f 0x6444b4bb98dae 0x153429b8a5e9777) (w 0x9c44104bbd8a9e 0x2b4a5decbbd177f 0x2f0e3c88bc18176 0xdc41b584370852)) (q (w 0x8b44104bc586ea 0x149c2948bc79162 0x184402a888a9793 0x13c0814bbd977a) (w 0x344359803f00ee 0x2343c887b116ae 0xdac0df807f0116 0x134c56188b29797))) (q (q (w 0x152c5de844b0c92 0x2f2c5e482f3058a 0x145a561c2f105d6 0x2b4c1a0861104ce) (w 0xdac2a68ac30852 0x2b0e2a7837506e2 0x10a4569852f0d55 0xdd41b8836b0a9a)) (q (w 0x8ac5df4bcd8a9e 0x15341ec85b4979f 0x2ee44454bd18a96 0x15342a7852f0d56) (w 0x69c2e885109773 0x100c18d84fb09ee 0x2f3c5e882331772 0x2f2c355888b07c2)))) (q (q (q (w 0x7142a681bf0a5e 0xbcc178854f0a96 0x22845e685f905d6 0x181432246ab9586) (w 0x2d6a561c54b0aa2 0x9c44108bb98c26 0x2f362a68bc91142 0x112c22a86491165)) (q (w 0x2f345de8bcf8a96 0xdac3558b9b1796 0xbcc178837506e2 0x14bc40846ab85d6) (w 0x20462a7854b0c16 0x1cbc46a84991171 0x17e4162842d0c2e 0xb6425a8aa0977b))) (q (q (w 0x2ef4569837506e2 0xdc45cd86ab10fa 0x19125dec37506d6 0x2f2e2a585510c0e) (w 0x21f45e58bbd1165 0x2ef617982eb0d56 0x2f3613980bb0f21 0x232431982990f61)) (q (w 0x134c3a9844b08f2 0x1f3c25b861b12ae 0xb141ba837105b2 0x2ef42fc8bcd1116) (w 0x21f45e588b305e2 0x2ef617982eb0d56 0x2ef45e488111141 0x297a355c6ab10fa)))))))) (q (q (q (q (q (q (q (w 0x20462a7854d0c26 0x183c13c8b530f21 0x162c2f6819e94bf 0x183c0508b5704be) (w 0x15340d486da8b17 0xb428741a98a9e 0x2b140d484f50a22 0x17842f6823d0822)) (q (w 0x15340df825b04be 0x145a016c60f0a9e 0x184c0d4c1970056 0x1534016809b0d66) (w 0x1aac41c82eb0a9e 0x153c2a681a8805b 0x17bc03a86b28353 0x1d62a7855104be))) (q (q (w 0x135421283510a21 0x12a444b8ad304ce 0x2f140298493093e 0x22cc5e482d90f9e) (w 0x175c30686091582 0xdac2a681a900ea 0xb142a7837506e2 0x20e417582f305e2)) (q (w 0xb6016887d0d56 0x6a636486bf0671 0x1ec2016c6130059 0x99e03f809d12e2) (w 0x1aac41c82390059 0x15443048644805b 0x99c43e43398a96 0x2e435942678142)))) (q (q (q (w 0x2dc05686b286a3 0x1aae03780d089eb 0x2f1a36dc2d90f9d 0x2e325dec5210a4a) (w 0x9e44104bc584f2 0xdd427a8b8d178f 0x233a5e4c36b06e2 0x8b45e44bcb8c36)) (q (w 0x22a41628bcb1162 0x183c3714bc9805a 0x2b4c41c83eb0c2a 0x10dc218827310fa) (w 0x2f243aa895d0c2e 0x2e342a785510be6 0xdac1b8837509ea 0x9cc41c4bc98a32))) (q (q (w 0x22cc5e9c339179b 0x2e3417582f31792 0xdac1b8837509ea 0xbac1798bd29793) (w 0xdc41ba84f5171a 0x8b45e342eb86d6 0x1cbc46a8bcb1162 0x13d45c682c50c2e)) (q (w 0x22a41b5837106ea 0xbac45985f3005a 0xcac30584f697a7 0x25a25eac54f0a96) (w 0x2f545608bd78afa 0x21f444b8bd11162 0x2ef45e984370872 0x82c5e482eb1166))))) (q (q (q (q (w 0xb445482f3058a 0xdc41ba84f5171a 0x115c574402d86d6 0x2e6c21987b10256) (w 0x17dc1ba836b06e2 0x4bc57442eb90fa 0xab45c68bcf1793 0x10cc2fb82eb12f6)) (q (w 0x2f541aa8b9b10fa 0x16d40bc83b917a2 0x15340df84f709f2 0x8c43b0854f0a96) (w 0xbae1b5837506e2 0x19124bdc2711071 0x17e44598839055e 0x2f3e2a585510be6))) (q (q (w 0xbae5de853905d5 0x10cc3c8858b10f9 0x2d441ff458b8872 0x23ec195887d08aa) (w 0x5e42c586170e62 0x13dc27c85f30636 0xbe417d8b9b1166 0xbac32e86590b66)) (q (w 0xdc42a7854b037e 0xbae5de836b06ea 0x2084175860d12f5 0xd46355835085d7) (w 0x8e446284891629 0x20e43c8860d14be 0xbe400c827104f2 0x152c1ba836b0aa2)))) (q (q (q (w 0x162e45082eb1042 0x127c180813f0f9d 0x186c520864f0516 0x235422a85b38afa) (w 0x17dc21986170e5e 0x12243214a5f90fa 0x22cc5618605056a 0xdac2a884b914be)) (q (w 0x148c5dd854b06ea 0x7140df8233005a 0x208445082eb1162 0xabc4bd44898b16) (w 0x16ca4bdc8211586 0x193c2d384bd0976 0x1cbc39b88d50e46 0x12ee30d857d0a46))) (q (q (w 0x2f0a25ec0191041 0x12ec30b8279085a 0x25ec45984bd1736 0x82c244860b179e) (w 0xb41ba837106d6 0x148c0e281bf0466 0x208445082eb1162 0x157449442338b16)) (q (w 0x208405d8bc485d7 0xdac1b8837515a6 0x12ee5b5826c8913 0x2ac413082671165) (w 0x8e425d42678472 0x6fc0bd8266897b 0x71425e8bc50ba2 0xb41ba837106d6)))))) (q (q (q (q (q (w 0x8cc28f84e10a06 0x20e20dfc4891042 0x2f520dfc1bf177e 0x287c5e642338a7a) (w 0x152c0e285510c8a 0x18245e642679166 0x13142f88b688913 0x1c9c4ae86fb0c2e)) (q (w 0x10e409788f90e42 0xbe432d8b9b0786 0x1d842a585510416 0xdac1ba83710456) (w 0x8b44588bbd0afa 0x1224133458b837e 0x1e42133c8b30b16 0x99e133848989ea))) (q (q (w 0x133c26a8149091d 0x228444b853d17aa 0x124c2aa83b90786 0x1c8c5068a2f11f2) (w 0xdac397873711aa 0x186c315857d06ea 0x10c0a683508b17 0x10cc3c88ad3112e)) (q (w 0xdc41b584370852 0x18542f7435186ea 0x16ce2a7855107d6 0x8e42d984311115) (w 0xdac30786b7171a 0x122235bc37506e2 0x185c35b883904e6 0x183c11c85b28d6f)))) (q (q (q (w 0x10c441c8ad30b67 0xdd41b8836b04e6 0xd4443e84890e43 0x17cc5de858b0c2e) (w 0x8ac3b0822d1162 0x6fc1b5837506e2 0x2f321a8c2670416 0x28bc2aa88a104b2)) (q (w 0x17cc30b87370e46 0x966458854b0a42 0x28bc2aa82331141 0x21f435b87370e46) (w 0x22c410585f3086e 0x13d45c682590a42 0x99c1a882f905f6 0x82c0df822d1162))) (q (q (w 0x6fe1ba837106d6 0x108a119c6dd1701 0x9cc11942598662 0x8ce13c8821031a) (w 0xdd41b8836b171a 0xb60df88a9005a 0x22cc0e28a1f0671 0x99e0bc84f8837f)) (q (w 0xb217cc8111151 0x64018402d89ea 0xa2c4c68a1e85f7 0xd4611c87a28673) (w 0x13e21b5c4991115 0x7240e288a1121a 0x2d321b8c54f0a96 0x9dc244437587d6))))) (q (q (q (q (w 0x1e42016c02d109e 0x11c209448984ee 0x153e015834a808f 0xdc22c5c23904d9) (w 0x13a21b8c8a10c1a 0x2f5a0eac1d503b2 0x114431746b78a36 0x178412e46dd8c3a)) (q (w 0x2fc35947278ba2 0x16062c089288ec3 0x16223d1c5550235 0x11743d848f9889a) (w 0x169417288ce92f7 0x232438e875701a6 0x155438689610e22 0x23d2172c61b0afa))) (q (q (w 0x155c49448cf96b2 0x267450645578ab2 0x267629f8bc6931b 0xb42a5854d0b6e) (w 0x222a52fc7911162 0x126443e87b1157e 0x130c225845508ba 0xf743b8812f15d2)) (q (w 0x1dc61dc85f30872 0x1dc2408c811178d 0x17cc21c861715b2 0x14741b888208ee3) (w 0xb42dc87710a4a 0x22a45e6854b0a9a 0x225c32c88b31022 0xdc6458884f0cba)))) (q (q (q (w 0xa2c156897b1481 0x297c4ce83708a9b 0x1e4413b88b10f22 0x1ec415a871686e3) (w 0x15440988129109e 0x2f1c3c847718a96 0x187c14686309023 0x146429082f88c3f)) (q (w 0x196c0df8bcc85f3 0x225c3c88489109e 0xbe41b844899166 0x186c50642f99022) (w 0x283411988a89043 0x1e4430b872f11aa 0x186c17c83710be6 0x21f2119c489058a))) (q (q (w 0x8cc390c4370e42 0x14c24442338f22 0x1e44390823305f2 0x12263b8887c8467) (w 0x17d422581191641 0x287c486864b05fa 0x213c41c86091562 0x154417c827704e6)) (q (w 0xb42a581c9038a 0x1e4411984391022 0x1222390c2c51166 0x1bec45f84c10802) (w 0x1cbc39c88fb11aa 0x112c2fa86170e62 0x287c325890d00fe 0x20e43048ab11556))))))) (q (q (q (q (q (q (w 0xbe413b8273109e 0x7142a888b30e42 0x10e4408854b0392 0x275a0e4c7910466) (w 0x2b8c3d8848988ba 0x1ce437d873310fa 0x152e2f984390c2e 0x21f40918455147d)) (q (w 0x222c06185b30f9e 0x9cc42788390a96 0x10e40e482f904ee 0x1d20e4c7910466) (w 0x18543048239018a 0x1d41b5889680eb 0x20e40df8a1f0cb6 0x71413b8273109e))) (q (q (w 0x1d645981c90f22 0x156c317837d0b45 0x1cdc39187311192 0xab419c87b0837f) (w 0x71603a85f3038a 0x1a5a119c0c50ec1 0xc12164c2c9058e 0x26c359433985b2)) (q (w 0x34c43e88a116e6 0x232417e828b038a 0x1f3c39880c10282 0xb421884a90c2e) (w 0xbe41b885f31022 0x213c30d82731072 0x1d40e4879104ee 0x8cc44584a90db6)))) (q (q (q (w 0x7243c88277109e 0x153456b87ce838b 0x225c32f8439093e 0x213c41c82f9038a) (w 0x1d4315827704e6 0x1e441b8859b0392 0xf84576402d805a 0xb627a802c80eb)) (q (w 0x15f450685c50a11 0x72629b81b2838b 0x8ce0fb81fb0a11 0x108217cc1a90841) (w 0xff21b5c66b066a 0x241218ec31d070a 0x129c20e83718752 0x1a7c377846686fb))) (q (q (w 0x28bc1998af50aaa 0x23544b08a2b0afa 0xe1639b87230e5e 0x2e1a1d4c5610c61) (w 0x29c5554467855e 0xabc32d8a3489eb 0x153613c80308a97 0x1f1a2a8c6190c9d)) (q (w 0xabc4ea83070cb6 0x4dc0a487c68b67 0x1ace55588a48d3f 0x129c30d807506c5) (w 0xa4c1d446db8942 0x1c860ce8a468ddf 0x1d8629983d906ad 0x1dc604e82ad14d5))))) (q (q (q (q (w 0x1e462b285390b7d 0x1ec6157865b060d 0x23123b8c1430ee1 0x2dc39647cf8472) (w 0x20e655580931023 0x1eaa427c1970a25 0x26c4180487d8ee2 0x154c563488b8c8e)) (q (w 0x2a2a44bc6491566 0x2aac3be48a18c46 0x188c13e86529153 0x11f40a2891e9163) (w 0x243609e87969167 0x25ee32b8659108d 0x26760b2816304d9 0x226c4238ab11061))) (q (q (w 0x275e24c87329363 0x226c42388391061 0x9c42a689d70f12 0x13da41cca670032) (w 0x14b427b4a1f8bc6 0x291e2b98178947f 0x72a51fc4dd147d 0xb44b741cb805a)) (q (w 0x239e01688e692df 0x19ca4ddc02d1375 0xb41544673805a 0xa9601682a48553) (w 0x27224d0c02d1341 0xb415049c9805a 0x26e601689b88543 0x472516c02d1459)))) (q (q (q (w 0xb4337411d805a 0x28ee0168a3a8cdf 0x13c2033c02d00cd 0xb44d244f1805a) (w 0x24ee016893a934b 0x78252fc02d14c1 0xb411241e1805a 0x2e016800a844b)) (q (w 0x2892007c02d001d 0xb457d4a25805a 0x29ae0168b3894c3 0x12424dac02d1369) (w 0xb41434491805a 0x24660168918850f 0x2b3a545c02d171d 0xb45d74ab3805a))) (q (q (w 0xb601689c49587 0x96a408c0ad1021 0x29143d449c59392 0x8e449f88c50516) (w 0x224441888470c1a 0x9c42a680190f12 0x29164eb807f0336 0x23c43c481410ee9)) (q (w 0x272e4e587a891e3 0x20e2563c65d0239 0x211a522c19b148a 0x1ccc24c8acf85f6) (w 0x82c17e4ad98336 0x1f3c059879695db 0x1f3e225887d0c1a 0x66c3e782fb0f11)))))) (q (q (q (q (w 0x1c3e387877c8f9f 0x183446247cf8f9e 0x1544b887ce90fb 0x2b6452282710a9a) (w 0x66c39984a90932 0x66c533819b1072 0x28744e686388f9f 0x19e411b8a7c9073)) (q (w 0xff454d861b0db6 0x1cc439788fb1192 0x10a42fb83e10c2e 0x153418482710e66) (w 0x20e04187cf0336 0x1ca211bc1d50539 0x19fc271808f00da 0xc8430d86db0cf2))) (q (q (w 0x1cbc47d88c907fa 0x17dc1f086170e62 0xc2413887330852 0x20c3e7819b0a9a) (w 0x1dc43d4406d80aa 0x20e3c48831108e 0x2a52047c62d14f9 0xbec041462d8cd2)) (q (w 0x1b4225845508c2 0x13840cd854d04e2 0xbec44a406d8f9e 0x66c399806d0932) (w 0x20c2036c19b14ce 0x152041c89b1556 0x275c423808300fe 0x20e03682710032)))) (q (q (w 0x182433fcafd1275 0x2a042d9493b855e 0x1f4a2a5c54b1362 0x23c42a587950166) (w 0x12642548acf0e1e 0x66c39982710a9a 0x112c03687cf09c2 0x3c375406d8106)) (q (w 0x66c533806c8107 0x152e29b835680db 0x2472387c8c91071 0x1cc23e7c2ad0292) (w 0x1c3e2aa86170e1e 0x197411688ef00cd 0xcf 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4605257708740599656421296491122517505015791660),(1,1071984270167023791),(2,1823994134176776196),(5,119860593524871),(7,119860593524883),(8,85771705958428),(12,1843241),(22,1040433780048076967),(24,1376296),(26,1085494518889906311),(35,484602636411945350640138360852266651238436),(36,1099004217925476562),(40,66800826099900788803485832),(41,563007134334910526),(42,468424944620576788),(43,4612077878328240087065),(50,36876406926329292759162962),(51,596755108134165072296501575839),(54,57180443811881),(58,1032479776197398126353835532365),(65,9298140911131769749628),(71,8376944686380831844105949469515826),(105,14020088513050473963580),(111,75566055071195379098968221),(113,75564874335441879278280851),(115,73752334178755427144245396),(119,708130115659372115452030607389),(121,2687563784453180771310811903937357165066682520),(122,134152565792805),(123,124825649627337670391423046),(124,837758051981418645),(131,594282856124500891624589729940),(134,1720437186371412047),(141,107598678099293235598630948),(142,9445818439364506828960),(171,14094852763866106626135),(172,42540427933790804778689814218281549996),(173,9335097462319832539309),(174,9445602264933595340953),(175,8560149533948669903012),(183,10773132750418941878276),(188,98967590600869),(189,125355869667493),(190,125356406571173),(192,9445872513900143747260),(193,1324083581899038726),(200,125908511531156),(204,4612122917624928198688),(207,959382182505652377),(208,135252682358919),(209,3449191),(210,12544348967910376710164),(212,262474119257666047147430658054),(219,1769972931565568044),(223,933444573054567718107344601165),(226,115465624150917801633890342),(228,1040428282288586888),(229,102266259734690),(234,107598678058756990325727277),(235,4612194980717195362372),(237,9335097462319832506541),(240,633901773675207329297907171490),(245,77380587593332631719485585),(250,210014908588079),(257,1153027620096827559),(266,272378244514564324466952429638),(274,869296994543485073),(276,1153060606586691772),(281,13208337187768711503919),(283,484614597354266912229583065008528056287260),(300,1540340480276627543),(301,103366241058964),(306,77380587377131808972079252),(307,604186074354943536044875022504),(308,1139534415078768788),(319,126035018222850514941878331),(323,77378373745324965554774164),(336,869298643609600157),(338,851279847053607069),(340,1139514621251829917),(344,15975276702193544232968),(347,7084401004151520624668),(350,194071990353982),(353,1135011022027219100),(356,1819512527936544812),(368,105565935476894),(370,108505704505395335228334145),(371,4612122915425703477313),(372,37782141889192951520952351),(373,20771479616327491572077834781940203566),(380,465523892287816603532332324431031905566726),(381,1843368),(388,548888),(391,1540284404780949571),(392,1135032458006954051),(393,108312768168070),(394,109412279795846),(395,116009349562502),(396,15234908294),(398,59157542118927522824365464420080042061),(399,8560104498502420471974),(401,4169428086951623770150),(402,1459221259950268420),(407,125358554316997),(411,14093875484396838723671),(412,1153027619291398303),(421,1035945575865442438),(424,1026937825176912025),(433,15053020595190753755202),(435,112710814679174),(437,8296352310013491277394382894022660),(438,113810326306950),(440,1720443783441145927),(441,120407396073606),(442,1139534415213011140),(443,119860593524899),(446,115465033909141841289822287),(449,32519705027659348935003224510071125509804759826468),(450,34437892466010122618143215135487263811781492342812),(451,107599010140684363347304516),(452,129661279064764051601522700),(453,1153060607123661005),(456,5192923329947888899567644306800796),(457,76472970765295742505222185),(458,108313439338637),(461,12986944727638820446288),(464,13909394532861196697679),(468,114852565098911131977089069),(475,131957436178606),(478,36876406948852789460844624),(480,125908847091925),(498,9445872506202488479932),(505,76473634987712128721838227),(506,981902380739747986),(511,12544200349672429617172),(514,92365487071272),(518,120960574849172),(522,77380587588826834210037908),(542,126941712488478997090025498),(563,1139514621720789020),(580,106390084249006641569308697),(581,1135030266232471708),(584,58337681405932862709162129),(586,1720443784515035223),(605,9076834016644946051240),(606,9076834016645147377832),(614,9482639885309171630216),(623,1720443782971269151),(626,75566940623003906559590578),(632,1139516821281816738),(634,76472380379406792505098386),(637,1062977070777794724),(640,1071984270166614182),(645,9076883578782177681577),(650,130857387614377),(672,98966314860596),(675,13134604256868827963428),(677,1040445876421034153),(678,1376281),(679,126458200178887),(680,210023566131294),(683,2292182188181463838263381710028846),(689,9445818463007429894320),(698,1080994217999302828),(699,1135039063399170220),(700,1135037413527748780),(704,18777597050402363529304283675741339692),(708,33551491928950896100589612),(709,135252682383526),(714,131957436235982),(715,131957436039342),(716,131407076245678),(718,12986944724889839869981),(720,74357129229057803246911634),(729,76471679349086047502598174),(743,15385134060406556999730),(783,14020088509751603191861),(788,138555311210682),(790,262462633392378466706752110620),(794,1711436585126035516),(795,103065538357668497993728060),(799,9482765981703577444505),(804,1153060608667254972),(806,12618009843414641926169),(818,1787965337157812228),(819,93394131665628081068408852),(820,1751958533056086060),(821,1842008532686258180),(822,9224471042172615540923),(823,105015844151461),(824,1032479775975951629076266516540),(825,633901471333153050184327233708),(826,117658348167263),(827,3547445),(828,1711436585663037532),(829,106389641527148872540086289),(830,3252501),(831,5192923329947593612037680822288544),(833,3547417),(834,3350811),(835,1153054010859307228),(836,3547423),(838,3252519),(839,3350823),(840,14352044320389790793794),(841,14499618272979467206722),(842,32038674249289998237229062),(843,1819512527466643500),(844,1842030525603495980),(846,1031427680908943508),(847,869283249305419806),(848,114852565098911131373248581),(849,134153036538020),(850,1013430876867518624),(852,3350841),(853,87971199082632),(857,8412584591855373484132),(858,1612345298226036774),(859,4612194981816908103728),(861,117110136438931),(862,3431436709216217350150),(863,3252551),(865,3318097),(866,14942340130748496445506),(867,126035018123768025208995866),(868,14610298737421724516418),(869,1031430430090764457),(870,9798991979),(871,92368775725096),(872,125354124558436),(873,277330608654923736974124138512),(874,116558031536212),(876,102763306749625409194074141),(877,69294284812927102337895440441861120066),(878,14020088509751603454037),(879,9076843046387410083975),(881,9224480056518695862453),(882,8560320690527531335848),(883,3514711),(884,105562915258432),(885,138548264091772),(887,114852565098911131977130029),(888,131951194325104),(893,3514721),(894,117657543163990),(895,9445872506202152771741),(896,954849988797194324),(897,35062317171089653531058196),(898,37783433336941040001228877),(899,3481957),(901,3121511),(903,3671482606295792835842024225341528),(904,3481959),(906,77380587633871626241056925),(907,9335178530960543547549),(908,126453636186214),(909,15053047628335000698926),(912,886398317425758372751909134373),(913,3481969),(914,623995531359238162279860240532),(915,135802303979684),(916,15237560107816880586802),(917,83572682702872),(918,123155101302880),(921,57180913590357),(922,12080971928),(926,98965845491764),(927,80274013601808),(929,7221003339064120070193309094289476),(930,1153060604975915181),(935,8265100717857529208985),(936,124807187701924),(943,711654512695975969),(944,1085494518890414276),(945,1031445275242807444),(946,12886155328),(947,76473561187228334476247204),(950,9335065928322052685958),(952,68916889154720540321357977),(955,106389051208817217095589913),(960,125359158239381),(961,1085493419378909320),(968,9445872508951535943856),(972,9076843046387410346119),(977,107599010154200110031740964),(984,9335065917328211706016),(987,73753035317191154398240964),(992,37783211921961261162004511),(999,77380144799395826363605149),(1002,135252682432678),(1004,9445602264932789985425),(1006,1153045214430617760),(1008,115465034386579482185834583),(1009,9003038028203050729620),(1010,126034796825896133218549796),(1011,13221773465),(1012,1153060608666992733),(1014,127008962699433),(1016,77380144848956866029813934),(1018,77380587593332632860598448),(1020,1135039063399309484),(1022,1616859344019447902),(1023,815235655193903188),(1025,1044962122311188646),(1026,1612349146651205670),(1028,127005539819679),(1032,15033639008),(1033,1044962122311188649),(1039,125908377288852),(1040,1720443784716410974),(1045,633901773896676373164203933900),(1056,1040456870329131143),(1063,9076843046387410583687),(1067,1031423831812808851),(1069,1085491218543353992),(1071,15302557813),(1073,1080990366486618164),(1074,127554221711496),(1075,1080989266974941236),(1076,1135039062794535017),(1078,188022797295701),(1079,1711436585461653564),(1080,1080989269122424916),(1086,8449478080004806123673),(1093,7748514370368613309279897415581790),(1099,484604630923275869447128457227154668429380),(1104,210013029621791),(1108,9334921779597931872280),(1112,210013029638203),(1113,9445872508951267090585),(1115,123159665344601),(1116,210015110283326),(1117,1540282755513507925),(1118,7708157486397560813708492415868996),(1119,210013029818430),(1120,3416421),(1121,210562785665109),(1122,9002880402216092672153),(1123,3383639),(1124,3416445),(1125,2535603292888472296343975930331168),(1126,2535603292888878138225496202870816),(1127,33249039131141550371430432),(1128,12654862768925824942088),(1129,125908847075538),(1130,3383679),(1131,3137917),(1132,37783211921961260960677919),(1133,117658012532766),(1134,124806717800596),(1135,3121521),(1136,309520072839546484622080311376),(1137,8744567407048492089396),(1138,9297884160865784561694),(1139,869299742987010207),(1140,13208364209916567396422),(1141,210564262199384),(1142,990909030104211609),(1144,869283245211238424),(1145,29319919527920164951203920),(1146,36876296218843253006073888),(1147,302091525540503080380547072032),(1148,2535576054278599099717986134999084),(1149,3416405),(1150,2892117),(1151,9003074083391570215081),(1152,240188780772721991280061104160),(1153,9445872508951535780027),(1154,210015110414430),(1155,9335178524913699397813),(1156,29319661241973535297241117),(1157,1099002018432434381),(1158,8301759998481479745564),(1159,9334908288592877338778),(1160,1026943867390058592),(1161,7121168378863580069916),(1162,309521886228302928163606331430),(1163,689132662241525788),(1164,869296994543542434),(1165,120960574922900),(1166,9445818439364976648352),(1167,1153054010859290784),(1168,1153045213557817503),(1169,139102516822221),(1170,9445872508951536042172),(1171,139104663273524),(1172,262470492037476332793191841836),(1173,1098981675319402643),(1174,1098995419684708499),(1175,56497301582337416063455213901729906708),(1176,9445818439365111021737),(1177,1085494515534733448),(1178,9445872513898734166197),(1179,8560185559446818193543),(1180,9445872513898734067869),(1181,77380587534764394274947232),(1182,1139527817807241364),(1183,134153036538004),(1184,1044960472104222856),(1185,8781690634858913120422),(1186,1080989265095893016),(1187,1071984270166769830),(1188,139100368904340),(1189,8117436686676624883865),(1190,3514709),(1191,9297843613625530097688),(1192,6641553030194527731764),(1193,7822144650911939199040),(1194,7895931627206777421888),(1195,1720443782971244575),(1196,725165861937872926),(1197,127554691555464),(1198,3449209),(1199,9445809432165856174240),(1200,3383655),(1201,210013029883966),(1202,1139534415481462938),(1203,1153045213624926301),(1204,37783101322570960462135344),(1205,127005405552775),(1206,9445872513899069612189),(1207,9445746390018014355616),(1208,4612154440623094734868),(1209,8560158544446727987336),(1210,9445818439365110866080),(1211,77380587593332631719485609),(1212,436896997979963424),(1213,1157564208629153856),(1214,86871217586206),(1215,125355601207437),(1216,1031427681311695017),(1217,1085473624411127944),(1218,9445872482559699689625),(1219,1139527817807241369),(1220,1711436584387518493),(1221,117111746961556),(1222,302091525540489566283062984774),(1223,1711436585663037500),(1224,968391031027835033),(1225,1044961022799683748),(1226,1540284404713799750),(1227,9445818464106740195504),(1228,3449175),(1229,1085495067438252168),(1230,16510337187),(1231,1099004215777730733),(1232,623995533130310267332200071364),(1233,209464750571608),(1234,1139514621721690274),(1235,4612122919272450531357),(1236,131957435981998),(1237,63145550647122476797166260155119534116),(1238,76473561146694288360972484),(1239,1098977826827509908),(1240,8264880003536931782708),(1241,102762273731957281459183645),(1242,9445818439363231744157),(1243,240188780625134525140777033757),(1244,633901471333153050184327495884),(1245,9445602257235269116061),(1246,106389641527148872540094481),(1247,810733700538114069),(1248,8117526758669507829894),(1249,9335097462319832473764),(1250,7121258459652959781012),(1251,309521886043754414385807376404),(1252,869298644079460514),(1253,73752740007131645353918492),(1255,3023201),(1256,16443228326),(1257,864776896871931929),(1258,869298093987987615),(1259,57181114916949),(1260,1126004373065261210),(1261,1153027620096704575),(1262,4280113052794485399634),(1263,29319919509905216216023072),(1264,106389051217826615440695321),(1265,9224480056518695886995),(1266,1040437078246555688),(1267,12987503211926369583192),(1268,4612122915973311488029),(1269,114852565098911132782731356),(1270,114852565098911132782338093),(1271,92919471218836),(1272,9445872513900143747292),(1273,36876406957862187805950000),(1274,9003056068993060806820),(1275,1720442133703827487),(1276,12581242475301330190396),(1277,1153027618216861757),(1278,9335065933273747693721),(1279,117658684211352),(1280,1013431976714674336),(1281,116558702772373),(1282,131956831232101),(1283,2535603292888287801877792377241620),(1284,309520071917123700996058619924),(1285,9003038032051945513128),(1286,1720442135448969310),(1287,4612194981816907989030),(1288,131956697014313),(1289,34156213156235533949059120),(1290,37783101322570959992520752),(1291,114852565098911130903347229),(1292,810733703222796349),(1293,127008694296791),(1294,126035128867289459990429732),(1295,9261364533069216522436),(1296,16913301621),(1297,959382732328419462),(1298,7859128224801036189853),(1299,4612154443372075573308),(1300,105563384627264),(1301,1612350795918647366),(1302,9445602257235269124253),(1303,13577312604388730921008),(1304,13208422760010325221446),(1305,1153060607928934560),(1306,77380587534779238151790760),(1307,1135024764445753439),(1308,1130537659506532500),(1309,9445818439364976591008),(1310,77380144848956864553558185),(1311,9003096605238333579460),(1312,563007134200692796),(1313,135255970693295),(1315,9335119980314882277541),(1316,15302295669),(1317,125908847075476),(1318,127006345150639),(1319,1031445275242569881),(1320,75564874335441879278280861),(1321,226507180802136),(1322,945862663575123158567989649502),(1323,1724930340235698258),(1324,4612082383028855775263),(1325,10268778536),(1326,12080848948),(1327,9445602263832338890897),(1328,1085473625552068770),(1329,1153027619291521184),(1330,9003002017000365129797),(1331,1376321),(1332,1747442840008957956),(1333,1139543209829220512),(1334,1080994217999302821),(1335,869298093987987519),(1336,210013231210558),(1337,123314603042287727034376258),(1338,1657386792460812336),(1339,1693417238478757976),(1340,12986944727089064181789),(1341,2352999702804366491168060356165652),(1343,9445872510600199241915),(1345,9003002017000365400221),(1346,1098999269652856979),(1347,981897982156210240),(1348,13577871053491706593360),(1349,123709689569415),(1350,423388948346871828),(1351,126459138875433),(1352,118210385412126),(1353,125908376780947),(1355,9003056070092773687460),(1356,76171182081789450612244640),(1357,14020088509750529450013),(1358,1711436585461653596),(1359,9445872510601273245907),(1360,127008492937429),(1361,1139542110049312935),(1362,16913195132),(1363,68010305583082145873928345),(1364,869298644079050780),(1365,139101174407316),(1366,1139516820744937641),(1367,107598678076773038438522948),(1368,139101174407332),(1369,981897982156251301),(1370,77380587498735597255950484),(1371,25636462686),(1372,134702322122836),(1373,33249039131139350811099168),(1374,115465402830517464468152352),(1375,990910129817165981),(1376,1026940575633997924),(1377,71939646596761015184359593),(1378,108312969494662),(1379,8892344059559182352544),(1380,851249056029835352),(1381,210014103388219),(1382,9445818463007429746864),(1384,9076883579334148505775),(1385,981902380337037398),(1386,1153027620096835759),(1387,1153027620096835743),(1389,1153060607123431581),(1390,959381083598143624),(1391,9445872508950931742893),(1392,37783101313563761341874224),(1393,117110941851805),(1394,633901773896676373714697683121),(1395,1153027620096835647),(1396,35062686128491324949266464),(1397,9261364528668149719208),(1398,869299194304921649),(1399,1013416029299310728),(1400,309520072249205632218914324512),(1401,309520072249196622818757050399),(1402,210014103625815),(1403,14610298741271156064322),(1404,106390084249006641368006681),(1406,134153036538019),(1407,9445602263833278390417),(1408,604178818918228235083985387666),(1409,959366236432547868),(1410,869294244891959444),(1411,1098984424098521116),(1412,14020088509751603462235),(1413,9002970490152766840979),(1414,106691983639995675218427924),(1415,2352999702804366491168061698342932),(1416,9003074085041039106244),(1417,1540285504695238743),(1419,604181540181999570305777287332),(1420,1468220762757849127),(1421,1107991623152033961),(1422,14094852763865703964703),(1423,231454983127128),(1425,119859250970779),(1426,9002970478057132277913),(1427,1085495068646211720),(1428,604179121739992467596253634708),(1429,139100368904345),(1430,125908376821907),(1431,1035950524204638342),(1432,76472859994752709356159124),(1433,76473782561672966145056988),(1434,1139534415078654100),(1435,609139043696172602356328186025),(1437,1153027620096704671),(1438,77380144830940816776732848),(1439,1860038329056813138),(1440,29319919527920164951179296),(1441,1540298698834772055),(1442,309516445471746786130017910813),(1443,35062686128492424460894240),(1444,1080989266169634856),(1445,950348592085876873),(1446,1139534415078768836),(1447,1720437186975481918),(1449,1098995419684708505),(1450,12617982822367774785567),(1451,87971199090823),(1453,1108016365720871081),(1454,959370086871089300),(1455,9003074085041173471396),(1456,959366238378950809),(1457,1720480069405302815),(1458,8117526753722108256404),(1459,1139527816666587289),(1462,125906229428372),(1463,9076653866062110171176),(1464,36875816589985437895344160),(1465,125906229469332),(1466,1044928033423917191),(1467,981901280825409620),(1468,1044931881915957401),(1469,131957436039345),(1470,262472003526792244406432153644),(1471,633901773896676373163666931885),(1472,127006345150630),(1473,8818588628804915822788),(1474,12986944728738331992096),(1476,127008962560169),(1477,37782990583554224618643488),(1478,981897982155882520),(1480,12986944728738600509472),(1481,9445872506202622533789),(1482,1468229559052197894),(1483,2535603292888472296341775363342365),(1484,761191909103435792),(1485,1008926177124515936),(1486,9445872508952140120269),(1487,990909026882756756),(1488,262470492037476332790507159556),(1489,9335047910074916995096),(1490,73751411787505797157666840),(1491,194070782345299),(1492,77380587593332633129197744),(1493,995408230879887496),(1494,8523188488507164344344),(1496,1540282755446382617),(1497,8560329705974398263431),(1498,1022421581635739802),(1499,1540279456911474719),(1500,130857387729065),(1504,981897982155890774),(1508,287233524764600933984390815761),(1509,1720443784716410942)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691014,get4 s2691014 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691014 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e6021853f164d 0x1a7c3d481410f2d 0x27360c289c891df 0x2916007800b0e79) (w 0x14ec0b9856909f1 0x2a0629d81ac94fb 0x14ec0b9856909f5 0x2b3e1518918952b)) (q (w 0x562489c13b1225 0x24640f086cb0c4e 0x1ec448e82170e8a 0x24620acc609055e) (w 0x1d16183830105a6 0xa8c278891914c5 0x136c27447b18e8a 0x2b6602181aa94c7))) (q (q (w 0x2a5a31cc2910c71 0x2c04145318a62 0x2a5e0a289ee8107 0x13ea57dc04310b5) (w 0x98258ac53b0aca 0x20ea590c16502c2 0x1df259cc7930116 0x2d464df8773011a)) (q (w 0x2d66419808b0f15 0x24364ac890d0f51 0x6ca4acc53f0ac5 0x13b2117c22f0a7e) (w 0x5d429844ed8aaa 0x88c0e545318c1a 0x14fc0d78b698436 0x244c09a87be96d7)))) (q (q (q (w 0x244e06086ea826b 0x5243df4b878fa6 0x5d435141398272 0xb740e54b8f8c1a) (w 0x2b3c19c42dd85be 0xce62398a8685bf 0x19142df82011349 0x18242b583d3173a)) (q (w 0x3c0058010959f 0x20c45b98890973b 0x1dcc04b872a975f 0x187630e86c69777) (w 0x20ca363c2410e79 0x14fc2de4bbd8a7a 0xb4c0e54bbf87b2 0x69604381a49787))) (q (q (w 0x1e525e2c06d0061 0x1d0a5e3c77f1152 0x34c4f5828b07f6 0x19c3c587930aaa) (w 0x1de43ba88f116e6 0xfee03f85f70f12 0x1584271827f0539 0xff433c8a41064a)) (q (w 0x1cc446488fb0c36 0x204a13fc5f70c2e 0x1dc14ec7190a6e 0xab4082893f0baa) (w 0x138e0c68b80864b 0x1d0e3cb87ad05b2 0x8e413f844b064a 0x1ae41b586650036))))) (q (q (q (q (w 0x1a4436d86c90d5a 0xf8418683310d8a 0x231c03a84a70942 0x224040807f0e5e) (w 0x23241fd81a511de 0x23ec5e2861b1182 0x10a42fb86170e62 0xf8421084a913ae)) (q (w 0x17dc30b872f118e 0x2f4374427f8852 0x224335801b064b 0x1dfc3df86db0102) (w 0x1cc4254827f107e 0x20621485f70c2e 0xab406e891913a9 0x1f443d181a88113))) (q (q (w 0x1f244be8ac70036 0x5a403b80890f8e 0x1a7412d810502c2 0x129c25084a9055a) (w 0x185c39880751182 0xc2c2fb861b0852 0x2f2c13e82368113 0x1eac06980dd89b6)) (q (w 0x8e45b9892f0e86 0x18ac3d4879b158e 0x108211bc8ef0c36 0x23045e282370112) (w 0x1cbc46a88c71192 0x1b1435684010896 0x23ec1f084030616 0x185c3988075094e)))) (q (q (q (w 0x12842fb861b0852 0x2264b884a911de 0x1bc41c284e30e31 0x2754368820b045a) (w 0x2e3c11c80c105b2 0x34c06e82f8846f 0x25f4563801b0fa2 0x8dc3e387b90f92)) (q (w 0xf841568097171e 0x231c46488c1178a 0x1b14356872f11aa 0x1cc403a84a70616) (w 0x17dc30d84290c2e 0x37625488ef0942 0x1e5c060806f0021 0x100c200808901ba))) (q (q (w 0x185c39888fb07c2 0x12a44eb85f70852 0x1ba2044c08112e2 0x41406d80dd8182) (w 0x212c11a836a81b7 0x2024047856116fa 0xa2c15b863103de 0x2dcc424832101b6)) (q (w 0x186c21485f707c2 0x1efc225830b118e 0x23e11c87a10952 0x4e4047809701b9) (w 0x22442387bf0f42 0x10044b8830b0db6 0x2f141f080810806 0x232447d84a913ae)))))) (q (q (q (q (q (w 0x1cbc30d873100ea 0x1d621485f70c2e 0x20606080bd0e79 0x1ef2044c06f0e79) (w 0x12a403a80818102 0x23e55588e480eb 0x226a06dc65b02b1 0x2f45c341399556)) (q (w 0x58459881598fa6 0xabc0ac423584b6 0x23e0478139046a 0x8b429f8b83177d) (w 0x8d603784f48273 0x8de472869f07ee 0x1cb448c8071121d 0xb6411c85b3055e))) (q (q (w 0x1fcc3e3889b0182 0x584558880a80e3 0x36c0378b8684ff 0x23c11b807104fe) (w 0x2f144eb84a900ea 0x23e060832480e3 0xaec50142378f7e 0x12a4038823685f3)) (q (w 0x50416f874480e3 0xc863de830b8cb6 0x1f6c4188827107a 0x12a44eb8bc500e2) (w 0x24d2038c73300ea 0x1d630482af1472 0xc9601781190199 0x25f21b5c2890395)))) (q (q (q (w 0x12a405b80b3015a 0xfee32e87ce870b 0x1b2c29e89190369 0x182457e440382ea) (w 0x1c61c280708843 0xc1c2d9c22111cd 0x30439e415d82ba 0x19ae0c589828ccb)) (q (w 0x1cca34ec2d71785 0x2bf406d407180e2 0x14ec0be469f8c12 0x1cb2356c1ab0366) (w 0xa7235cc0bd0182 0x9dc395429d8632 0x1b6e06080bd00e2 0x1b6c3ba827700e1))) (q (q (w 0x2f439540718952 0x25243d546db8182 0x1b6c3ba4743914a 0x1e8e2c286508db7) (w 0x1c23e7c90d13dd 0x7fc0d54071870a 0x1c43994385934a 0x239613b877c80e3)) (q (w 0x184c5c489a916b5 0x12bc2598a4491e3 0x1fc04687ce921f 0x24be13987888f9f) (w 0x25d24b8c65d1369 0x25f24bac2d90cba 0x24344f780b700de 0x2436254849908c2))))) (q (q (q (q (w 0x1f4c4fe826f0f7d 0x1c422580b3121a 0x152486c4a90926 0x1264038890d0f9e) (w 0x2cc3e340558952 0x156254849900aa 0x2f43e7c2730e55 0x1692486c0710182)) (q (w 0x15448649b58b0a 0x24341398774921b 0xc403880550952 0x1dfa02ac73300da) (w 0x181450f406d84de 0x1c64f8853b0aca 0x5fc0c688050f19 0x24360be81ac8e67))) (q (q (w 0x8b44ebc65905fd 0x280e1dc84c293fb 0x1b3250fc2c515d9 0x12a43e680c1017a) (w 0x185c39788d50c9e 0x15142a484290bee 0x27454b405580aa 0x28b410b82a08a93)) (q (w 0x2a5e0a18a398e8a 0x1b6423082990c6d 0x2bb64d485108c6f 0x2962598c9cf0b4d) (w 0x21c3c44a5987c2 0x1ae43e34b5b8f52 0x1e5c0438774970f 0x2f160a689ee9787)))) (q (q (q (w 0x18b25e6c14313dd 0x2f3e0fd862d83b2 0x2c3258dcb1b1391 0x16761f0859d08ae) (w 0x29a12ac2550709 0x9b21c2c06f016e 0x2c1c3ef4b0d96c6 0x2c6e11c8b1a96c7)) (q (w 0x34a5e8c1731385 0x10411748df91be 0x2f4e2c78510845f 0x2f5624d81271681) (w 0x61e10d81870365 0x86c5ebc5910b75 0x27c25ecc9a50c82 0x15f45184bdb8cae))) (q (q (w 0x159429d84f89463 0x2f7e2b981ca97bb 0x24da4e1c9c30395 0x24de0218afb0a7e) (w 0x12da06dc14d01b5 0xcbc1d98be186d2 0x20e457d83d9099e 0x11ec1974be38cae)) (q (w 0x2502197c83917c6 0x270a4a0c537068a 0x7f44d289810ea2 0x14f43a8c1b1036a) (w 0xbf24c0c1750086 0x2a9c26749c3828e 0xd941b4838f09ae 0x1d42553c82b0c86))))))) (q (q (q (q (q (q (w 0x26d23a8c17512b6 0x5c40e549b583ea 0x2f8e12f825b0476 0xbaa5f2c1231681) (w 0x126c5f242eb8ab6 0x2f9e2e2838297cb 0x2fa63cf82b5104d 0x2f6251cc1491471)) (q (w 0x9fc3ef4bd9879a 0x5341ec896e97d7 0xc625f6c83915f6 0x14ec3a88bdd0072) (w 0x2f725f7c17510ae 0x11ec5224bf189ba 0xeac1a54bf388d6 0x8525fac35d06c2))) (q (q (w 0x13f210ac4a70666 0xf125fbc5d10bba 0xac18a43c58266 0x2fee05e891297f3) (w 0x2ff60c685011701 0x271a537c28b14dd 0xf8430d84950b3e 0x235437a84bf08aa)) (q (w 0xf8420086d711f6 0x131237ac49908aa 0x1f524e3c12f0786 0x20e23eac91905e6) (w 0x20e61ec8afb12de 0x24a24b7c3d30b7d 0x58c0d64bff82da 0xf342cc4c0182c2)))) (q (q (q (w 0xcd41998ba09807 0x30164d488129743 0x6ca603c05b00d5 0x8ac4ea4c098faa) (w 0x4ec16f815c9817 0x2f6c2f18bdc82bb 0xb2c5a742df8c0a 0x3be07880ee981b)) (q (w 0x15b4078c69d05fd 0x4cc4de4c0f845a 0x4ce1e182111662 0x8462d189cf0985) (w 0x201a19cc4850671 0x13c24e7c16117ba 0xc1c18285bd040e 0x2c3c25f81190772))) (q (q (w 0xc1c2d983009823 0x7fc0f045b38282 0x25364a689b29827 0x112c3ac85510c8d) (w 0x154645d87030dce 0x297c18282a30449 0x12ea09fc2d9027e 0x251a101c26d0406)) (q (w 0x189432344bb8b1a 0x5e219cc339150e 0x16342de41e383c6 0x2cee09d8b3a8e07) (w 0x9920edc1db0d39 0xe42132c143013a 0x305630284f70652 0x76e18081db060d))))) (q (q (q (q (w 0x13c434e895f0005 0x76e26e81db0566 0x194c2c2858317cd 0x251a4afc8a10caa) (w 0x65428941fd83fa 0x13f25f3c1cb068a 0x3022523c4f7148e 0x30260218613031a)) (q (w 0x3052523c605148d 0x2aca60ac4dd0aca 0x6042db86250b1a 0xca40bc82b3044e) (w 0x13742b284f909ee 0x14ac3c587930c0a 0x305e28c877b0a52 0x25da60cc77914d5))) (q (q (w 0xb1434e89790772 0x6345d6824104da 0x306408c87790c26 0x13c46074979845a) (w 0x1e242b18bbf0b1e 0x25e63bc822d12f2 0x1a7460dc21705fd 0x307e3bc8c1d91e2)) (q (w 0x2eb434e82411701 0x307c1518919005a 0x149c3c584dd17a2 0x1de428c89790f26) (w 0x154122878d182e 0xca45668ab292f3 0x13e427b862514c2 0x206429488909567)))) (q (q (q (w 0x305e1388030959b 0x26140a68c151599 0x1d9a60ac519060e 0x14a43fb87678c0a) (w 0x14640b081670fae 0x28465088b48983f 0x2d263ce852b0f65 0x2e025bcc18d16f1)) (q (w 0x24641788c21847e 0x256c3a2818d0366 0x25e460b80430a32 0x24640d9474580aa) (w 0x5340ed4c2392b6 0x309e0218c22984b 0xacc1518c29805a 0x15428c8c170e8a))) (q (q (w 0x178c559474592f2 0x159430281811206 0x1eb44db88929567 0x12a43d88a97029a) (w 0x1fec60b815d0f96 0x1d164bc83e10e8a 0x25e644c85271121 0x1e2a4adc04312b5)) (q (w 0x1dec5598c2b8a52 0x2032616cc1f0a32 0x2d02617c8330a52 0x3054618c3e10932) (w 0x28d408c8a610896 0x30bc304867f1416 0x30b45598c1f07ee 0x1d1402a8519183e)))))) (q (q (q (q (q (w 0x1dec29587928cff 0x20ec295880c982b 0x2c3c03f8aaa983f 0xf840ed8119185b) (w 0x14ac01841db8932 0x146422b81da9867 0x9945a48a110bee 0x30cc612889883b7)) (q (w 0x2bf4508851903b6 0x28443028c15183e 0x76e3a280550cfe 0x1594530858f0b6d) (w 0x1f6c6178c1f09e2 0x14640ed82a3055e 0x1df20edc74500aa 0x1d233fc22d16f2))) (q (q (w 0x30c422584571776 0x189c235893480eb 0x16342c781cb171a 0xf643fa8bbf12ee) (w 0x4644b580750f12 0x19fc5bc822d123a 0x8b43a280550a32 0x5d45f8407583b6)) (q (w 0x300403a467f8c1a 0x76c02a8519045a 0x13745e88c1c80eb 0x6b23fac51910ce) (w 0x5d45e88919005a 0x30b248ec4dd0d96 0x1f443d984570242 0x1fc3594b4987c2)))) (q (q (q (w 0x115c0908b0f16f3 0x2d2429387c90f56 0x17dc31583e10932 0x36c0ae826512f2) (w 0x14643fa891d128a 0x24764ad87788feb 0x24743a280750fe9 0x1d602a851903b6)) (q (w 0xabc0168c270ef9 0x76c03a82b30546 0x1d63a280550a32 0x2a3c2958ab31155) (w 0x30c20edc7fb0a32 0x1f2c22b87f58242 0x207406d815d1126 0x99415787ad03b6))) (q (q (w 0x1d43c687fb106a 0x1bc203ac74500aa 0x24ac2f0823b17ce 0x2cc5a440db918a) (w 0x17dc44c849901b6 0x181426e815b0cb6 0x14ac28c86591422 0x305c60f803115fa)) (q (w 0x36e32c8a110c0a 0x76e40e852b1155 0xacc157863d04cd 0x18140ed84dd01b6) (w 0x15428c8a11182a 0x2eb206dc0750cb2 0x1a7413687d500f2 0x2f4448e8613031a))))) (q (q (q (q (w 0x19644a2851909ba 0x1e606d805500ea 0x1d403c85191811 0x15428c80db123a) (w 0x2dc056871880eb 0x13fa03ac0750f1a 0x15cc32285e30fce 0xc1c169869d0cde)) (q (w 0x23540e240798602 0x2acc3c540db92c2 0x206a0e2c7790f26 0x9963eb88231566) (w 0x16fa133cab30f91 0x15944928391071a 0x2de441947458c0a 0x224422b89b7161e))) (q (q (w 0x99c25487450f56 0x26141838119029a 0x18ac1f083f7045a 0x57402a85190bee) (w 0x1ecc4db889884cf 0x20ec3d88a97029a 0x228c3e889810952 0x24740ae83e104ce)) (q (w 0x15428c81c504ca 0x2dc05686f082bb 0x14740ae86590f26 0x1d402a85250a42) (w 0x7160c28c2282bb 0xee448442658086 0x158c2df81190f12 0x1dcc48c85651832)))) (q (q (q (w 0x1de43bd87930f16 0x16da133c0550a32 0x15943a2cc23040a 0x1eac48c804309e2) (w 0xa8c3ce87b30f36 0x23f460848c5856a 0xf8424c84571366 0x23402a85190bee)) (q (w 0x206c5d4881891fb 0x16dc2b288909213 0x10c6118205177e 0x146453088fd1212) (w 0x99441148fd80aa 0x146415184f111fa 0x256c3eb426580aa 0xa8c13388c504ca))) (q (q (w 0x149428c815d056a 0x1d402a851d0a42 0x13c448c874484cb 0x203441d88e30086) (w 0x18ac132877d0fb6 0x14640ae82af0546 0x15428e85210a4a 0x714278426580ea)) (q (w 0x208c3c988070086 0x149429082650cb2 0x57415180550a32 0x804001407580ea) (w 0x57657685128007 0x634556869d1701 0x14e455941c58472 0x99e556869c84cb)))))))) (q (q (q (q (q (q (q (w 0x1e423a2c22d05fe 0x303c3f4479187b2 0x2ce440680cb1682 0x231606483e10116) (w 0x46460787e9161d 0x203441d822d060e 0x17dc1f088c504e6 0x8b460785628fd3)) (q (w 0x9cc406883b1062 0x9e402a85190fd2 0x1d163a280308fd3 0x2e3c0e28a051145) (w 0x1fa402a87451046 0x8b4600474584f2 0x1d143eb88070fd3 0x1d1613c80550a32))) (q (q (w 0x20d447882d71835 0x2316064808b16b2 0x18145dc857b0aa1 0x1541398867106a) (w 0x166c01888c50bee 0x154602a85270a42 0x8e40ad869d16dd 0x76c26e86131556)) (q (w 0x22720edc5191036 0x15440ed8b8f038a 0x15429385210b36 0x1fec47887f68aa3) (w 0x149c2a881c10fae 0x1543a2859b0a42 0x132c3e3455184f2 0xbfc32485bf05b2)))) (q (q (q (w 0xc41168c0f1476 0x12a413c80550a32 0x1f423a2c5510932 0x1d1441188990b66) (w 0x154424c84a904f2 0x224418587c88e8b 0x1ef40a088308617 0x9e401887b104e6)) (q (w 0x23162a884990952 0x23140ed8b8f0615 0x1d142cd85210a4e 0x1264254827900aa) (w 0xb644ce430b8aa2 0x1d1613987da8aa3 0xc2e03a830b0842 0x2c3a210c1851219))) (q (q (w 0x234443648c588ae 0x29ac0d98119005e 0x10842b285b7040a 0x21b64df80550a32) (w 0x12642108791170d 0x15428c886d0952 0x843638b808f23 0x61441a81b310db)) (q (w 0x9cc41d85210d3a 0x24643c880550a32 0xa8c15984f10062 0x9e43a282af056a) (w 0xc2e03a830b055e 0xc543c8c24104d9 0x184c0c682d7068a 0x148441a88f11712))))) (q (q (q (q (w 0x15413988671076 0x196403a87450a9a 0x201c0e248d18616 0x13842938a051422) (w 0x2344185865900aa 0x208c29081da91c7 0x148444e41db8fae 0x2e3c0e288fd9146)) (q (w 0x9e447181db15fa 0x15403a88d10c12 0x2344157830b0cb2 0x76e4818a6080eb) (w 0x1dfa185c33d0975 0x9cc03a84bb8eca 0x26b2468c075104e 0xf2438148e38652))) (q (q (w 0xf4c2b585be8e07 0x189c5b48703150e 0xdca381c7df0c4a 0x2a1c19c806f070a) (w 0xfdc4f2893f0616 0x212c3818acf0c12 0x1f7c294880f0a3a 0x1d402a88d10a32)) (q (w 0x1c0e1a989328673 0x163c10d8ac30b7a 0xce44d282a70572 0x203c46885190fbe) (w 0x15428e884b0a52 0xf242da433980ea 0x18940e58a870b1e 0x15943ef81811206)))) (q (q (q (w 0x16dc1a681fc9213 0x24244d2858f0b6a 0x13740ad84f70652 0x14643ef85251096) (w 0x2daa0fec5650c12 0x16dc2df8aa306aa 0x6044d282a70436 0x5d458a84f90bc6)) (q (w 0x21242b281fd101e 0x15428c87df0672 0x7f6468860900ea 0x203c3ef89810efd) (w 0x62400181ac8673 0x212c0ba8b8f134a 0x149c290880f1092 0x23440fe88510a56))) (q (q (w 0x1d402a85190fbe 0x7f613c84ba8007 0xf44a0434d80ea 0xfdc49f806f0dd2) (w 0x212428e884b101e 0x1c0c2dc435580aa 0xae42c7821b1586 0xd544d282a70c7a)) (q (w 0x1f7c424851d1096 0x234430480550a32 0x1d4001834d101e 0x1fc4e988c486ab) (w 0x1a8c5b982bb08ce 0xf841aa81750672 0x203c46886090bee 0x25ec24c8075069a)))))) (q (q (q (q (q (w 0x18f45c743398006 0x212c0ba84dd09f2 0x214429385211092 0x18241a6880f0672) (w 0x15428c800311a2 0x15b40e5400380ea 0x189c568864900eb 0x298a19cc6470bc6)) (q (w 0x11cc325434d8a3e 0x2b440e543558c4a 0x2d7a28fc5e30c4e 0x18644f945b58a5a) (w 0x16e632486470aa6 0x12ce1e384b3099d 0x190a381c62717bd 0x243a242c571090a))) (q (q (w 0x24845f984d31466 0x23461c7882a918b 0xaa432387030c91 0x1c0e46886428553) (w 0xfd22c0c57f0b01 0x19b4144807d088e 0x3ac09a407d847e 0xc2e299830a826b)) (q (w 0x19e21fac3810d79 0x195c459466d8be6 0x1af63028bdc8cf3 0x2b42459c167139d) (w 0x181424248d18c26 0x1dde2178776890b 0x28ba484c3e716a9 0x146c172490d8a42)))) (q (q (q (w 0x243e2ff89ec85cb 0x25c2276c5fb09d9 0x17fc31c49218292 0x24ae2fd89ea8c73) (w 0x19ea4a0c5371851 0x2bf45f14971893e 0xaa630282a892f3 0x6a2338c5fd0ce1)) (q (w 0x2aac04741a9861a 0x1676213859c811f 0xbaa31bc5ff0c6d 0x150c2ab42eb8a86) (w 0xc361868ba08aaf 0x16024c2c659181d 0x180418e45818a8a 0x26b62fc8616863b))) (q (q (w 0x2f924d9c65717b1 0x17d438749b7885e 0xe0e2a383828e1f 0x120c12f85ed081d) (w 0xaee15d80a30c12 0x1a7a459c6051165 0x18145f7469f855e 0x19e0a08066937f)) (q (w 0xd5a387c5270e1d 0x18042ce49cf8662 0x27ae449889d0f5a 0x12be257846b099d) (w 0x1d24f6c9a50c95 0x1d632386490c4e 0x16461e485910b79 0x2a9a4f9c4a91819))))) (q (q (q (q (w 0xd7a517c62508d6 0x181403c4a3b8076 0x10ac213878880f3 0x1e3404387ac8857) (w 0x2da40c281b294c7 0x182449f82a7134a 0x25e64d289789547 0x2ace3dd85290f91)) (q (w 0x2a3c40d851d1039 0x20642928892903b 0x1dec292878c951f 0x1dee615877a9587) (w 0xa568c3450629 0x20d2576c42914ce 0x224a59cc8330a3a 0x4f441c49119222))) (q (q (w 0x2d2624c8b3e9073 0x2d56214826f0005 0x10725acc26f1671 0x29743be441d8a0a) (w 0xc5b5c27716bf 0x25e25aacb550852 0x14743c649798c12 0x2eec4a44b6f8f16)) (q (w 0x2b418a4b798ee6 0x251c0b3802b16f2 0x9dc32a857b0a22 0x167420f86e70eb2) (w 0x14642fb83e10932 0xb14214800300aa 0x8e4309818d04da 0x20443c446e795da)))) (q (q (q (w 0x1b9c5d4c2771743 0x1b9e5aa84290006 0x9dc5ea845716f1 0xc640568b5b1786) (w 0xb74468850b004a 0x2c844d789791546 0x9b4373807f1292 0xf8411c8613031a)) (q (w 0x182457680550a32 0x1b9e214800316aa 0x24ce021893312f1 0x2cac4f5851d0f55) (w 0x17dc2ce827716de 0x15448884290006 0x21c28e87428b3b 0x10c03f8b6f14c6))) (q (q (w 0x1fc4a48b211546 0x2bb428c862b0b3a 0x1543738b550c12 0x2e3c17c8b728b3b) (w 0x2bb41fb859d137e 0x11ac26b42f996aa 0x25b45678151171a 0x8bc4bb851f05ba)) (q (w 0x14643bc83d90616 0x8e45c086130cae 0xb8c02a8277031a 0xc5768b5505f2) (w 0x29fc0e5459d8852 0x1fea373c609134a 0x2dba3a1c7f70a3a 0x1542ce894984ee))))))) (q (q (q (q (q (q (w 0xcba2cec4290006 0xfdc20b859d0166 0x256a197c2f915da 0x3c18c459d8a32) (w 0x6044d9896d8016 0x1af4235847b0bc6 0xcbc0ba88b305be 0x166c5aa82f90cae)) (q (w 0x281447e42df95da 0x178c2ea864685f3 0x11ee13b8944865f 0x15416f84290006) (w 0x23f613788668bab 0x2b405b83150539 0xbe42818aed0b3a 0x17562ea805505be))) (q (q (w 0x26ce40385270fed 0x23924dfc20711e1 0x148441a49eb84de 0xd3c5c44a059076) (w 0x15428c85310ea2 0x14c657685d516aa 0x1b9c0c2815f04d9 0x2fdc0b3863d0c82)) (q (w 0x5d430284fd09f6 0x57e5c782b90472 0x1e3231ec0430f25 0x9dc31e85210086) (w 0x146421480030ea2 0x1545aa85d515da 0xe418942df85be 0xb7e29882de8bab)))) (q (q (q (w 0x1374297832b148d 0x18f659884c28a63 0x190604c83ef1279 0x1d7415a812b0ee5) (w 0x1de416c813f0602 0xad452f413f8232 0x48409287730eba 0x1de408c813f0eea)) (q (w 0x1bfe24186fe827f 0xbdc49ec58f0b79 0x247c299833909e2 0x196c23b861307b2) (w 0xc0c10e81e08673 0x2af42e389948607 0x14bc4c94995873e 0xcb427f4a6389ba))) (q (q (w 0xc1a53fc6070ae2 0x5f2567c3011826 0x72a576c1ad03ce 0x15ec0ab41ff83fe) (w 0x1bcc4a388c711aa 0x12644ef84c30662 0x90456888129657 0x26142df4b318bd6)) (q (w 0x2cdc2884b55845a 0x184c323832f0bce 0x9cc413432f831a 0x9644a34b3793d6) (w 0x2d242e3864f0af6 0x96646a88c70932 0x204a5adcc050a21 0x2d6a5bcc319062a))))) (q (q (q (q (w 0x63430981670382 0x30405e8b7896b7 0x26fe4df8bb89787 0x12841f386210879) (w 0x15462a889fe887b 0xa8c176886d1845 0x249c23b8339065e 0x196c3d88273105a)) (q (w 0x260a436c18d05be 0xc964338a6b064a 0x1a745c0802b0d8d 0x63426e8b8917a2) (w 0xc960c683248d8f 0x1b1c1928a490c2d 0x20c412c86810e5e 0x154429b886d04e6))) (q (q (w 0x105c309818d166e 0x2cca192c4310e6a 0x15462b589230bca 0x15ae4fb84a91685) (w 0x1a0619289eb0efd 0x1ec459882ed04d9 0xce432d8477065e 0x10b43c48537065f)) (q (w 0x181c0c686130ef2 0x2e02436c2df0f0a 0x15ec16285170bd6 0x108c0ab88bf0662) (w 0x184c46388d5083e 0x634309832e82af 0x1caa197c5370c0e 0x23c41a28a430482)))) (q (q (q (w 0x184c4a28b891772 0x9b44bb869c93ef 0x2eb459582410772 0x27dc32c822d027e) (w 0x1e2412c872f135a 0x1de43be8537065e 0x63430982df0f0a 0xc94340886d90da)) (q (w 0x1c5405243258e6a 0x234c20685e507de 0x1a06195865b08ee 0x2f8238ac0990e79) (w 0x3c18949f786ca 0xcb619683770016 0x14d44ffc18d04b1 0x2d0e0a48ace9667))) (q (q (w 0x20c25ecc9eb104d 0x1f6c24c84a90642 0xcbe3ed832e8643 0x1da411580410391) (w 0x1bcc1978831137a 0x10c416f882d02ae 0x1cd40658321031a 0x9cc41d8b37064a)) (q (w 0x16fc3798a028197 0x4644188aed1666 0xc843d883390d8e 0x20b40c68535045a) (w 0x196416f89270fb6 0x10c459b80cb0e6a 0x196c5a140cb84e6 0x11fc52241c9856a)))))) (q (q (q (q (q (w 0x14dc4ff432188de 0x1dfc4368734864b 0x1cb2197c0cb13d6 0x11dc48f4339812a) (w 0x1a6438d46c78cae 0x21b6137882c8e37 0x254a501c6050b69 0x15b434e4b3384de)) (q (w 0x207a59bc2ff0b7e 0x159419585391622 0xfb42054b118c0e 0x1f5a5a1c60708de) (w 0xc6c5574bdd923a 0x10c4c14bdf8aa6 0x1ab404a85d497c3 0x1cd22eac40b081e))) (q (q (w 0x17b413646ad848a 0x1040d94be38bbe 0x11a5f2c18502a6 0x972023c3df0b96) (w 0x2c5c27f4be782e2 0xc5c0528412962f 0xcb41bb800f0016 0xcb25f7c6070ae2)) (q (w 0x1c64f880710c4a 0x102a5f8c14d0d8d 0x305c4184c018bca 0x30260bc84fe980b) (w 0xa8c2788a6117ad 0x30360bd8ab097af 0x2c94607c2790f11 0x181c15781810bce)))) (q (q (q (w 0x181c5328896964b 0x225e49a85e5055e 0x1d2023c5c3008d 0xf2459b407589e2) (w 0x2e6a532c22d0a7e 0x108259bc46f08fe 0x30460dc822d0a7e 0xabc12e4c1380ea)) (q (w 0x209a60cc16102ca 0xc5260ec27304ee 0xfb42078095126e 0x4f457d84b702fa) (w 0x309660e877e926f 0xddc00583130815 0x28bc2f280950716 0x534553841509ae))) (q (q (w 0x1f721c5c4770c0e 0xd1c28b44d7829a 0x9720cac593032a 0xabc49a81750bce) (w 0x145e03780a4868f 0xe2e23b84d70715 0xabc5f3857507c9 0x181c23b882b0bce)) (q (w 0x135e1e884ce87cb 0x212a2c9c18509e1 0x16ea415c78d17e2 0x2a7c5a64a2f8b32) (w 0x11dc303832d17de 0x2c1bb8316953f 0x19042f28485154f 0x12161968a9f169a))))) (q (q (q (q (w 0x24ea320cadf0dcd 0x225e050889713ce 0x13043bb81210ee5 0x130408c893a93cf) (w 0x211c5b38c0e953f 0x2e140d44adf9062 0x8c401f8c0697df 0x301e08c8a6a8463)) (q (w 0x1dd2613c1290f2d 0xc12614c7bd112e 0x1f6c03a821f05b6 0x4ee30388970276) (w 0x1ef46148adb184d 0x4ac118876885b7 0x12fc3cf8a450772 0x112c241846f08fe))) (q (q (w 0x4ee08c88970276 0x301a118c89714b9 0x1dca44bc8970fb6 0x225c5e3877d0146) (w 0x18ac16d81210246 0x1cd41578a3485b7 0x8c6260844b0462 0xb6c49d813b0ef9)) (q (w 0x1dfa09dc2310232 0x4ec413823186a2 0x1bec24c8c1704f2 0x185c39887391182) (w 0x4ee2fa80310a52 0x212460b83931065 0x20c209dc13b1036 0xb6e60b878916ce)))) (q (q (q (w 0x4ec40c884704f2 0xd340ce88048277 0x299c09d419d8bea 0x10b421882da8277) (w 0x299c423434d8276 0x4ec216834d0727 0x1f6c5eb8a448277 0x1f6c3f3434d855e)) (q (w 0xacc1578c090e6a 0x24942f184bb0c0e 0x291240dc56513e2 0x15941a682af0792) (w 0xb1415e434d982e 0x298408c82ff0982 0x3c215ec7db14d6 0x2c5c57e817714c2))) (q (q (w 0x179c30c8499057a 0xd340c089030bc6 0x112c21685650c0e 0x9e440d847f08de) (w 0x2402078cc170062 0x60621684c1174e 0xc413c80f10975 0x3012078ca670276)) (q (w 0x3c440c813b164a 0x672078c0f10726 0x1cc4460890d0afa 0x1cdc391872f12c2) (w 0x1da411287d88277 0x2cc37d87bd12e2 0xa8c15987390d3a 0x20ec41387db0c2e))))))))) (q (q (q (q (q (q (q (q (w 0x305c5088a490e6a 0x6741578230833b 0x3c4216803104f2 0x1da40a58302833b) (w 0x1f6c43189bd065e 0x1ce437d8c171076 0x235432982c50c9e 0x10b452486170e5e)) (q (w 0x191c30c84991422 0x46444542318c0e 0x185c39788d50462 0x1264508842d1492) (w 0x3c40ce8a350c0e 0xdec000883a8463 0x22fc27484e702d6 0xefc000416b91aa))) (q (q (w 0x15d40e6816b1146 0x18642e286450aa6 0xc3c3298a71117e 0x126446a8ab7118e) (w 0x130425f811913b6 0x1cbc39c88c10df6 0x10b452486170e62 0x2843c5416b8932)) (q (w 0x185c13c85f50d66 0x1ce437d8a9e857b 0x112c23f816b057a 0x10b4303862b0462) (w 0x67424c80311422 0x28d4413416b81e2 0x17943224231982e 0x77c1ca85750822)))) (q (q (q (w 0x16c034806b00a2 0x1dfc3b587bf007e 0x274c09581210772 0x12fc3d08a870232) (w 0x120c237847f0982 0x1ce437d82310896 0x5ac42485f50c2e 0x10b4303819d0932)) (q (w 0x14653380f11422 0x1f6202dc46717d1 0x64c3f04069843a 0x18f446388d510c6) (w 0x26f41e1820f0de6 0x1a7427880690ed2 0x1cd441d87db183e 0xc424c842d182e))) (q (q (w 0x1da20b5c2af0566 0x1a7409584f100d2 0x305c39a805b0fb6 0x3c415982af02d6) (w 0x28342e38b3e80d3 0x6761ef841e82d7 0x1a6018806903f9 0x1e4a0efc6fb1379)) (q (w 0x13da0fec83b16ce 0x16a426e852f0aa6 0x1be431e872310c6 0x1da44de83c3041e) (w 0x1f6c19580790296 0x14ac24c842d0c0e 0x1e65b3827903fa 0x6020a5c1971701))))) (q (q (q (q (w 0x101c1dc84f3139e 0x16e431e86450896 0x1e34101857d0bb6 0x1a7417f820b0296) (w 0x2ac411c872b02ee 0x1cd43bc8bc70136 0x9e40fe852b00f2 0x181c3158c170062)) (q (w 0x1264028842d01e2 0x120c3af405180d2 0x181c5678a5f1676 0x300432340798232) (w 0x65400540f18c0e 0x65657e87da8303 0x9e409f860700f2 0x1a40288c170062))) (q (q (w 0x209c5a9877e80a3 0x1444078c1704f2 0x146533860700d2 0x206460b827515bd) (w 0x23540b5405180a2 0x1c5c2f2898680d3 0x120c04f8143020e 0x116c25f4079856a)) (q (w 0xccc4744107877e 0x265426142038afe 0x1cbc46a88c7085a 0x4ea10ec7390df6) (w 0xcbc3c6857d14aa 0x1dcc24182b50576 0x4ee39788d50c0e 0x8c61958a4f148d)))) (q (q (q (w 0x251a181c09f0819 0xf7c4ee430f832e 0x28458883508667 0x209c01882790efe) (w 0x299c25c80510cb2 0x305c52e434d982e 0x12e4028866316ce 0x22fc000437b869a)) (q (w 0x41c0a582c514e2 0x235403486fb0f1a 0x1cbc39c81cd0e56 0x303409d82530136) (w 0x2f1c3c98ab1057a 0x1cd43c5877f0f1e 0x305c216862b06f6 0xc413c830914ce))) (q (q (w 0xee41084001869a 0x13cc010802b06b6 0x682083c57d0aa6 0x233a09dc2390bb6) (w 0x10b4083864b0896 0x3043ba41078afa 0xcac09d81070242 0x5dc34e814b0f1a)) (q (w 0x8e455887730e56 0x1e4c15d82af0136 0x1cd43bf8779178e 0x181c315800106f6) (w 0xc413c8499069a 0x2142000cc1714ce 0xd34000852b03fa 0x305c533803104f2)))))) (q (q (q (q (q (w 0x41e0b18be08003 0x10c39f822b0355 0x5840b188070786 0x29ca0d0c00d0012) (w 0x94e26184c1089e 0x2a8a15ec2cf0ca9 0x2dc4e0434d8142 0xe56403883b06f7)) (q (w 0xd82203c6591479 0x116e19580430a7a 0x29242fa874f1091 0x1d3c03c879e89cf) (w 0x209c15d87a080f3 0x17e4522407980f2 0x112c237847f15d2 0x16dc1dc83af00e2))) (q (q (w 0x14ec32c822d080e 0x6742ea40718aca 0x1d40dc822d030a 0x67608386070cb2) (w 0x2e7c04a80b70de1 0x2dc0348718875f 0xebc5cf8095064a 0x914000819d0342)) (q (w 0x112c261872f118e 0x185c39c86fb0982 0x6863b2842d0bf2 0x20dc1ca825300f1) (w 0xc2425c874f033a 0x1d94260844b0192 0x1cbc39c88c70df6 0x10b425c84e70c2e)))) (q (q (q (w 0x40cd827b0d52 0xcc44ef40798192 0xcac29e83b906ba 0x10c03c819d88b6) (w 0x1e60d08001085a 0x29720d0c5c3083d 0xccc476425384de 0x10b446381a104a6)) (q (w 0x1fdc1bd407980f2 0x1cbc30b85f51492 0x185a03cc42d00f2 0x1bdc463895d0342) (w 0x112c5c881a18de6 0x67203cc42d00f2 0x421680790086 0x44090897c80f3))) (q (q (w 0x1aac04f80b3016e 0x1e408c804313de 0x17a447140798002 0x1e624c8078833b) (w 0x14fc03a89770841 0x181c0388659045a 0x5ae0b5879284a7 0x13041dc844b04a6)) (q (w 0x1e3446a86fb0986 0x26b4197872f0e72 0x12643bc842d048a 0xc9603c80010efe) (w 0x1cbc034898303f9 0x62c2fa86170042 0x1e345c7872b0f16 0x22a40e282af0136))))) (q (q (q (q (w 0x12643bc842d0efa 0x7f603c80010efe 0x1e3446a8a6b02d5 0xc94197872f0232) (w 0x12640fe8245135a 0x1e43bc842d0efe 0x14f4195835a82d7 0xc96137816a83fb)) (q (w 0x1b6a199c53d0ea1 0x10b446a88c70ad6 0x2c521adc07902d6 0x17d43c581750656) (w 0x10b41ad872f0c2e 0x1e4c00083250efa 0x295c329435b80f2 0xe5630b85c10b86))) (q (q (w 0x17d41d7c06914a5 0x1d7402083330f16 0x4ce216857d0266 0x1cbc199c5f50c2d) (w 0x26fc0ab878b080f 0x4cc3c6818d1702 0x1df411c835b0b36 0x1e4000842d064a)) (q (w 0x9cc099c49902d6 0xee4225825282d7 0x1ce437d84c30982 0x10b40388a490c2e) (w 0x7f2038c7db0002 0x2924020898d0662 0xee43b485c10b86 0x1cbc26189bd0c2e)))) (q (q (q (w 0x1c441d80690de6 0x4216816b104e 0xcbc0b5883480d3 0x1bc2034c06900f2) (w 0x9dc0344071807a 0x27f2034c4990266 0x33203cc2af04ce 0x6cc186802f010a)) (q (w 0x1a0c463853f0846 0x277439d872f07d2 0x2a02042c42d0c2e 0x2142fa884902ea) (w 0xa9c4d28b69030a 0x5ae3158beb00f2 0x78431385b10c95 0x62c042821b16d2))) (q (q (w 0x26c42486e90bea 0x29e40b5893f171e 0x4cc30380790f42 0x1a415d862b17d6) (w 0x13042258b850002 0x154c3f24085885a 0x4ec30b864b0e62 0x228c37885f509b6)) (q (w 0x2ac45c7809b02d2 0x21441578aab04ce 0x181c260844b010a 0x18ac5f58001085a) (w 0x21621681a100d2 0x19209dc42d075d 0x10b409d85c10b86 0x22ba042c08500cb))))))) (q (q (q (q (q (q (w 0x2004426807900ca 0x9dc0348001010a 0x14f44c940658266 0x19624c8064810b) (w 0x22aa09dc1751561 0x18ac5f5884b00f2 0x55c397839482d7 0x5ac0c68b81058a)) (q (w 0x8e40008065085a 0x24245f7416b80d2 0x87446386fb0846 0x185c3e5872f0e72) (w 0x1c642fa801b0182 0x2aac5c7809b113a 0x10b4453884b055e 0x196000806900ca))) (q (q (w 0x26fc0ab84071091 0x1940c681c51702 0x18ac5f5816b0b36 0x1a411c8001085a) (w 0x19624c813304ee 0x1da202dc27300b5 0x16c13987bd1816 0x4c408c8001183a)) (q (w 0x19409781230252 0x304581405b8266 0x119c15d893f0f2e 0x4c4094812300b6) (w 0x16e303813300ca 0x2cb41958ad106b9 0x149c42480658086 0x192034c7df0a32)))) (q (q (q (w 0x24ca099ca6302c2 0x21420b5c0a112b6 0x2ac18a406980d2 0x8644a38155068a) (w 0x25e40c481b30402 0x28402189ef0576 0x1e34290879282ab 0x212c28e88488313)) (q (w 0x2c0ce89228343 0x2d0c1ae83ab0696 0xcac303804308b6 0x146417c8189033b) (w 0x29942cc85b683c3 0x19640c284f1130a 0x6840218983045a 0x402d85190e86))) (q (q (w 0x14640008417033a 0x9cc59c420180b6 0x1d0c0d08b6f00f2 0x866100805b0002) (w 0x1a74136859304c9 0x30942cd88b30cb2 0x57c27b85dd0bd6 0x8642b2832b152a)) (q (w 0x146400086070402 0x2104374420180b6 0x1464056816b17c2 0x86c49e416b831a) (w 0x26c20742198c82 0x25ac063821d87de 0x86c2d889ec84a7 0x181c170851f04a6))))) (q (q (q (q (w 0x63411c826d00f2 0x112c10c8bc30c26 0x2cac37983b90982 0x1dfc094849913fe) (w 0xaec5f580790f42 0x105c315816b065e 0x63402d8519085a 0xcba0b5c0010402)) (q (w 0x19fc45984f70fce 0x5ac129c56509ba 0x146400086070402 0x2d640b5c59b00b6) (w 0x4021834d00b6 0x252402d87430a32 0x27aa100c16b00b6 0x16c28c8417033a))) (q (q (w 0xc96000820102d6 0x2da41a6c1850359 0x5d45c782a7134a 0x410088b3064a) (w 0x8062cd805b0a32 0x2b42ce884116f1 0x80402d8519065e 0x2dc5bc43258002)) (q (w 0xd6e28c80ad0b3a 0x95428f85af15c9 0xb844a381b31546 0x2de4060802b0042) (w 0x63411c8b810c26 0x142c1a7841084ab 0xfbc04d8aa312f2 0x956309860704aa)))) (q (q (q (w 0xd6c12a82770ef1 0xb8c02d8519064a 0x94c000820102d6 0x4303859b0402) (w 0x212a0b5c05b0a32 0x2812100c8510a42 0x784195815f04e6 0x1464000841705f2)) (q (w 0x30820afc16b00b6 0x10c0f0cc2305a6 0x63428c894500d2 0x2144293884880d3) (w 0x1a406480cb038a 0x16c4d9815f0002 0x55447e406982d6 0x57c28c80010972))) (q (q (w 0xb8c0b5805b1366 0x16c034847b00d2 0x5d4197406982d6 0x1a4099ca630266) (w 0x402d851902be 0x28ec19f84b68003 0x23b409e876d07da 0x1a1c48f83d90142)) (q (w 0x18fa02dc65708ee 0x181c0508b611652 0x181c2a840698472 0x12bc5c6415588ee) (w 0x305c034883082bf 0x9e400080510f12 0x196c1c540698062 0x1ef40a088c482d7)))))) (q (q (q (q (q (w 0x94e4138863163a 0x961b0802506ad 0x15c453f81e30c95 0x2a2c1ac833f0016) (w 0x181c527873d0076 0x17a42f2832b1686 0x78e23b88d307de 0x2042034c2fb00d1)) (q (w 0x95600087890002 0x16c4bb83b3126d 0x14fc1ec868715f6 0x105c5f886c70fbe) (w 0x44bd84770c0e 0x181c3bc8c1285c3 0x44bd807908ee 0x1a4170877f0ef2))) (q (q (w 0x2dc374432584aa 0x1f7c23b8b9f012a 0xc9412a841702d6 0x9140e48516812b) (w 0x105423b86070ef2 0xc9c07841c98cb6 0x1df4078c3e5055e 0x2543bf865b0392)) (q (w 0x1a412a8477064a 0x7263f98078812b 0x211c0e482731061 0x726000809500d2) (w 0x304212acc190fb5 0x9cc12a807500f2 0x11dc3038069012a 0x1d6000897b0392)))) (q (q (q (w 0x2efc2df8bdf1705 0x9cc41386410436 0x1cc4460853f07b2 0x21240d085f50c2e) (w 0x72423b80750fbe 0x1a4000841712f6 0x2e1a03ac0950862 0x231c46a857d163a)) (q (w 0x22642fa86170e5e 0x25421880011122 0x3c20e4c07505f2 0x94a078c65b08ee) (w 0x1cbc46388d504e6 0x196c0788a490c2e 0x25421880690392 0x3720e4c07505f2))) (q (q (w 0x9cc413808f0136 0x23542be8b1d0f7e 0x17d430b872f118e 0xbe40e488511092) (w 0x1d604a843100ea 0x2cda047c26f1061 0x2e7c05b80ad06da 0x1e2404787f30142)) (q (w 0x57a047c0750002 0x2560aa83d90966 0x3763438b2f15f5 0xcfc004805b126d) (w 0x1a1c57d80dd12ee 0x11dc303853f07b2 0x105c02dc6c70cae 0x11dc04a40dd80d2))))) (q (q (q (q (w 0x61411740958cae 0x27ac15d864102a2 0x3743bc891f012a 0x1d417180690cae) (w 0x243204ac08f08ee 0x155c1c18695039e 0x2845908b9e81bb 0x11dc303826f14ba)) (q (w 0x35c06a80dc82ab 0x47c089811103f2 0x27ac19a82bb0ee6 0x68c3918a2b0406) (w 0x1d543ab86891182 0x27cc191875b0ea6 0xc240cd82cb0952 0x136c2fa87930f1e))) (q (q (w 0x2540aa878b0db6 0x256047807500d2 0x25417c805b16dd 0x16e0348417011e) (w 0x107a047c3350845 0xcd407b409587d2 0x1d413b805a81ab 0x1d629e819c80b7)) (q (w 0x1a400084170f12 0x105c03a40dd80b6 0x1dfa07bc06900b6 0x91430380f70d02) (w 0x446137805b01ba 0x2120aac65b068d 0x5d40afc8d30bd2 0x11dc07b877d033b)))) (q (q (q (w 0x16c034811101ba 0x20c40ba89b081bb 0x9dc000862b04e6 0x4460ce882681ef) (w 0x9cc08881550d01 0x3dc23b80c90c0e 0x9dc034805b01ba 0x1d40b5405b81ba)) (q (w 0x1a420b884b1056 0x16c3c680011126 0xdec41a407584de 0x1e3423b87fb00ea) (w 0x1d6000805b1126 0x2f9c48c8ad50395 0xabc48385e70c4e 0x181c32d8273106a))) (q (q (w 0x224c23b87fb00d2 0x1a603a805b0002 0x16c03482771095 0x416d405b80ea) (w 0x4423881904f2 0xa8c16989d880d3 0x39c0c68c230c4e 0x14dc02188410672)) (q (w 0x16c30387890e9e 0x1d60348001108e 0x1d406481c50195 0x1fcc02d884700d2) (w 0x1a60008ba90002 0x14dc432407585f6 0x5ac3ef80cb8086 0x16c197841705c2)))))))) (q (q (q (q (q (q (w 0xafa06ec07500d2 0x189449b8647038e 0x2bec1d984b712ee 0x1a1c41c867907b2) (w 0x11dc30386570d8e 0x177c29b879881cf 0x2d6c06540f78bd2 0x14dc07380cb8a6e)) (q (w 0xcbc03a80dd05c6 0x376034805b082e 0x39e3258a6d04c5 0x4463b681811349) (w 0x17942ba82290825 0x2ad4483864903ce 0x11dc303865b055e 0x1f7c08880e682ab))) (q (q (w 0x17b42f483ed064e 0x2cd40aa85df0bca 0x39e23b860704d2 0x862088cc190fbd) (w 0x55629b865707b2 0xd7c1e38b7b12d5 0xd140c7803d128e 0x39c04d86e902d7)) (q (w 0x14dc088815501e2 0x1a423b805b0c0e 0x162a073c07501ba 0x1db2078c18d0c26) (w 0x181c13480f71642 0x1cac0aa816a8223 0x444050809b0ef2 0x39c13b853708ee)))) (q (q (q (w 0x1a402d80dd00ea 0x8c431d805080d3 0x14bc099853080a3 0x14203ac06900b6) (w 0x181c19584f703c6 0x16c297813309ba 0x14603a824500d2 0x4cc0008c0f1031)) (q (w 0x144034805b0a5e 0x2a2c1a283568003 0x234c5a1809b062e 0x1d4000847716ca) (w 0x58427b81330ae6 0x1374531832b0a5e 0x6303805b00d2 0x257a028c6690d35))) (q (q (w 0x14dc289405b92c6 0xfac21240698682 0x3762eb842480eb 0x222405f80c50d99) (w 0x4460d382fe81cf 0x232a099c0bf0625 0x178452841558532 0x3ec072416b8bb6)) (q (w 0x3ee08a80770506 0x191c2e885a10849 0x1c0a07dc07701f6 0x11ac31283d911a6) (w 0x9dc421418187da 0xb7c0008785031f 0x6063038180833b 0x69e42282770f0d))))) (q (q (q (q (w 0x456235811509a5 0x67408a8965034d 0x11ac2698141027a 0x189449c89ea822b) (w 0xb8c26783db02a2 0x4f608a846b09a6 0x1dc07d81c701c9 0x18941f88965033b)) (q (w 0x11ac2698145022a 0xafc42b82fa834f 0x1c0c5bf828301ca 0x71617185d10c8e) (w 0x17bc15f84ef11b9 0x191c321870316fe 0x20ba0e4c62506d2 0xb7c30481e384de))) (q (q (w 0x39411e81c883f3 0x2dfc14182bf01f2 0x111c31283690c8e 0x18941b481c503f2) (w 0xf640a282e308d6 0xb7c15381e281cb 0x7164c082fa81f3 0x1c0c5bf80f9057e)) (q (w 0x39422485d70c8e 0x4f40a281a70fde 0x134c312836905c6 0x133c1ec82df022a) (w 0x69c4aa40e588d6 0x3e623584d30972 0x24d409ec273105d 0x11ac31288450f0e)))) (q (q (q (w 0x67426941a785be 0x5243ef80fa833b 0x69c1f88965033a 0x134c31280e501f2) (w 0x39623582df022a 0x3e642180011089 0x20b207dc2730f09 0x54449a819d84e6)) (q (w 0x24e460e41518f0a 0x5463c281510292 0x5444a981c510d9 0x134c25c86250e06) (w 0xf6c0c087eb022a 0x39423584cf07b2 0x12e45998150834f 0x1894493811509a6))) (q (q (w 0x133c1ed8181034e 0x1e1a072c0e508d6 0x59c2f7411584e6 0x12b4072415182ca) (w 0xb7c41740e58cb6 0xb7c07d4181905a 0x3ee3038181022a 0x6cc0d584f302f9)) (q (w 0x7163a28778834f 0x8242ca8bdb1821 0x6140d3803d00ba 0xacc17682f709e2) (w 0x174430986470c86 0x1894235893506de 0x1760a781410cb6 0x9040d3803d018d)))))) (q (q (q (q (q (w 0xbdc278818504da 0x191c32182b305da 0x71402e80fb126a 0x1894235893505f6) (w 0x5340a080e50cb6 0x416f86d480bb 0x69e3d882fa81f7 0x174072865b0fde)) (q (w 0x43f581a681cb 0x196c02e80e505be 0x396000882c80bb 0x1faa0d3c65b034d) (w 0x8d455541c58002 0x7140d381490393 0x9cc07241a78002 0x3960008785034e))) (q (q (w 0x9a20d3c33b0849 0xdda0e2c3eb014a 0xad40a482290fba 0x1fac1ba81c508ee) (w 0x78e32d800d0fde 0x12c403a80bf0b41 0x7e630a83eb090a 0x7e43c3813b0279)) (q (w 0x17432d813b03c6 0x45209dc2fb01ca 0x4f6072882f01ca 0x2ab41338c1b0dcd) (w 0x196c3f7813d055e 0x4f623b82fb01ca 0xabc03c822907c9 0x7e632d862b04fe)))) (q (q (q (w 0x78c51c80bf0389 0x4ec09e837503f2 0xbec072805d0cb6 0x4f605f84f48277) (w 0x1fac3c28a39033a 0x39417d813b10e6 0x9cc52240e58cb6 0x2fc062836d06ce)) (q (w 0x17432d8a39027a 0x1d1209dc0e507ee 0xb8c315813b17d6 0x4f6062872a8277) (w 0x4ee09d819d817e 0x28e40e48115105d 0xb7c32d83f70fde 0x69a072c13b01ca))) (q (q (w 0x2fc18b413b8962 0x69e30a813b018a 0xbea0e2c2cf0f45 0x2ec3f740e581ca) (w 0x205c29488848393 0x1a7c35580a883c7 0x11f417d804313de 0x2a6072814d08ee)) (q (w 0x2d345bb82df1781 0xddc0078313062e 0x2dc51980a90fba 0x3940a6805d0cb6) (w 0x2b4c16f8b7680bb 0x3762e880dc8153 0x3962fb85f91059 0x7e6195853d09f5))))) (q (q (q (q (w 0x13a2099c0c50265 0x1d5446081a30e42 0x20842be8ae10ea6 0x8262aa85fb09b6) (w 0x103420884410919 0xa8c07142198c1e 0xc5c21240e38c4e 0x1544224229862a)) (q (w 0xa5448b825e8463 0x25d211ac2450516 0x443a42538282 0xac5fa425585be) (w 0xcac032826786ba 0x144a032c0430a7a 0xd04134c16302ce 0x602153c7ef0c22))) (q (q (w 0x1c620c0c82f0002 0x41c4a088070afa 0x71c004800d0376 0x59c0b189428567) (w 0xafe2b28a028577 0x1f6a16dc0bb0df9 0x5840b2826f16c2 0xaee1a082ba85c3)) (q (w 0x1674191c0550fd5 0x243748a6705c2 0x5945b042e1801a 0xb843bc432582c2) (w 0x58428c899285c3 0xb840e4433582ce 0xe9c49441c98ef2 0x140c19a874285c3)))) (q (q (w 0x58429c8992866b 0x14945ee433982ce 0x25a219dc0550a32 0x201c36881ab0416) (w 0x41c04280430566 0x5844ce82c5182e 0x3ec405816702c6 0x240e480bb0fde)) (w 0x2b62159c00d0ef2 0x82457087d70416 0x8260b181610aaa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980287575),(1,1139459090075525184),(2,1823994134176776196),(5,119860593524871),(7,119860593524883),(8,85771705958428),(12,1843241),(18,127557309071495),(22,1040433780048076967),(24,1376296),(26,1085494518889906311),(35,7221142000137944994869303342424100),(36,1099004217925476562),(40,1373656164356964396),(41,563007134334910526),(42,6980034645),(43,4612077878328240087065),(45,4259926914285942550046510957856204478539399199),(46,16980385985),(50,8449572673188563009689),(51,72846082535908822301819039),(52,9076838540038265708710),(54,105563317248024),(56,1080956829100482672),(58,1108007568553976006),(60,9335137974922249576610),(62,5071206585475893846513996392792251),(64,12080021534),(65,1135026966690889852),(66,1031448573777354916),(68,98966046818356),(71,12618036868861905264647),(74,1540282755513507859),(84,9335034403677772824780),(101,131956898865305),(105,14020088513050473963580),(106,124825649627337670391422983),(109,15237519568823500128294),(110,134705074331846),(111,75566055071195379098968221),(113,76471679389624492671361171),(114,14228553845),(115,876630),(119,86441664509200697687007261),(120,127006345175209),(121,2687563784453180771310811903937357165066682520),(122,134152565792805),(123,127007754363015),(124,1139528366354497600),(125,139098019905623),(131,1085473624411103385),(134,1720437186371412047),(136,77378373754336013704290469),(138,117657945423925),(141,107598678099293235598630948),(142,9445818439364506828960),(153,14430019746),(154,725165861937610782),(156,5192893615155299808382027172421801),(157,1108009217821393103),(158,118207701729304),(159,77380587377115861690359832),(165,127006345150599),(168,1126035163149123747),(170,20771662175342365051649850820803166237),(171,15238051027663786278999),(172,16912449566),(173,9335097462319832539309),(174,74357793388417197140197542),(175,1031445275242471588),(181,9113547359708362563741),(183,10773132750418941878276),(188,98967590600869),(189,125355869667493),(190,125356406571173),(192,139102583685172),(193,1324083581899038726),(195,8892375574860163776647),(196,1080990364607520792),(199,116561118134297),(200,125908511531156),(202,134153036390452),(204,4612122917624928198688),(206,14429650968),(207,959382182505652377),(208,1035953271506542656),(209,3449191),(210,12544348967910376710169),(211,123709488226466),(212,32040297760945562395926534),(219,1769972931565568044),(223,933444573054567718107344601165),(226,1720442135448510495),(228,12886237208),(229,102266259734690),(234,107598678058756990325727277),(235,4612194980717195362372),(237,633901773564567400001813487778),(239,129661463554730484153188369),(240,8560329687829369372808),(241,1026938374059794518),(245,77380587593332631719485585),(250,210014908588079),(252,1062975420436390052),(254,8449568166842102784136),(255,860289795288826018),(256,1080990367291875392),(257,108203030288100962368938063),(260,403614698831829211549845463134),(264,2292184664666116030829683314130976),(266,33249297426094277486370895),(268,623989487504961895271482228884),(270,1098999269653127315),(274,869296994543485073),(276,9076798001590748463238),(279,132502493905041),(280,963875880353570880),(281,13208337187768711503919),(282,604169449632333145829630550077),(283,12885426206),(297,1085491218207809695),(298,139103254085719),(300,124830151204883443418333271),(301,103366241058964),(306,77380587593330981445533858),(307,1044961571750051976),(308,1108013067185733795),(319,106115020120188),(323,77378373745324965554774164),(334,891805644750897254),(336,869298643609600157),(338,851279847053607069),(339,127558852304982),(340,77380587539282836839481501),(344,15975276702193544232968),(345,9076757440602906730520),(347,7084401004151520624668),(349,130857387614371),(350,1720435537103675423),(351,1139543212379906212),(353,1135011022027219100),(356,1819512527936544812),(365,84122438516822),(366,105014904504479),(367,16979255381),(368,2150170653798176453410861072367660),(370,13245325257006199382081),(371,4612122915425703477313),(372,37782141889192951520952351),(373,309519165997544756919495245870),(380,131956832239721),(381,1843368),(385,990909029164490905),(388,548888),(389,132506654990502),(390,262474421489161483201370275844),(391,1071984270166769799),(392,1135032458006954051),(393,108312768168070),(394,109412279795846),(395,116009349562502),(396,15234908294),(398,7221379649562506723196548432937037),(399,8560104498502420471974),(400,9335047913926496256052),(401,116559172141143),(402,117110136397977),(406,1031444175731146949),(407,1139537711398584407),(409,206715166171224),(410,117108927963239),(411,14093875484396838723671),(412,132506520821923),(413,734143369949388824),(421,1035945575865442438),(422,1044931882318635172),(424,1026937825176912025),(426,9335151509363181977757),(433,15053020595190753755202),(435,112710814679174),(437,619027450555899340452879679642),(438,113810326306950),(440,1720443783441145927),(441,120407396073606),(446,115465033909141841289822287),(450,116558702747783),(451,107599010140684363347304516),(452,129661279064764051601522700),(456,5192923329947888899567644306800796),(457,123158188589152),(461,12986944727638820446288),(464,13909394532861196697679),(468,114852565098911131977089069),(471,35063018201415896829460567),(475,131957436178606),(478,36876406948852789460844624),(480,125908847091925),(482,831929559901757939104627564577),(505,76473634987712128721838227),(506,418872699906048006),(509,8892344059559182409885),(511,12544200349672429617172),(513,8449478080004202184840),(514,92365487071272),(518,120960574849172),(526,846784538436974591914176864338),(528,70126110063690805383889065),(533,1008889885388103765),(542,1891562427138105370),(557,1031441426616230041),(580,106390084249006641569308697),(581,1135030266232471708),(584,58337681405932862709162129),(586,1720443784515035223),(605,12885426200),(606,9076834016645147377832),(614,9482639885309171630216),(619,1153045214564942029),(623,1720443782971269151),(625,127006345150633),(626,75566940623003906559590578),(630,107599010140684363212816420),(632,1139516821281816738),(640,1071984270166614182),(650,130857387614377),(651,98966516727957),(655,626473529050466816413817733282),(672,98966314860596),(675,13134604256868827963428),(676,1013409433303359641),(677,1040445876421034153),(678,1376281),(679,126458200178887),(689,9445818463007429894320),(699,1135039063399170220),(700,1135037413527748780),(704,279808000370424893023302664236),(708,33551491928950896100589612),(709,135252682383526),(712,9445818460806728515759),(715,131957436039342),(716,131407076245678),(729,77379554359467529997664415),(730,9003096605238333579428),(743,15385134060406556999730),(782,126035128804232467466305562),(783,14020088509751603191861),(788,138555311210682),(790,269902967459890680502558244892),(794,1711436585126035516),(795,309521886043736398337828888605),(796,14020088505352482988085),(798,2292184663456931943283924251574304),(800,77380587593326032837787810),(804,1153060608667254972),(806,12618009843414641926169),(818,98966718005300),(819,93394131665628081068408852),(820,1751958533056086060),(821,1085473624410882183),(822,208915598770268),(823,105015844151461),(824,126035128817741066922393660),(825,633901471333153050184327233708),(826,117658348167263),(827,3547445),(829,106389641527148872540086289),(830,3252501),(833,3547417),(834,3350811),(835,1153054010859307228),(836,3547423),(838,3252519),(839,3350823),(840,14352044320389790793794),(841,14499618272979467206722),(842,32038674249289998237229062),(843,1819512527466643500),(844,1842030525603495980),(846,106115691282594),(848,114852565098911131373248581),(849,134153036538020),(850,1013430876867518624),(853,87971199082632),(854,11275534389),(858,1612345298226036774),(859,4612194981816908103728),(860,15033688160),(861,117110136438931),(862,9335137994716478775460),(863,3252551),(865,3318097),(866,14942340130748496445506),(868,14610298737421724516418),(869,1031430430090764457),(871,92368775725096),(872,125354124558436),(873,277330608654923736974124138512),(874,116558031536212),(876,102763306749625409194074141),(878,14020088509751603454037),(879,9076843046387410083975),(881,9224480056518695862453),(882,8560320690527531335848),(884,105562915258432),(885,138548264091772),(887,114852565098911131977130029),(888,131951194325104),(890,309520072839514951177411928084),(893,3514721),(894,117657543163990),(895,9445872506201683009693),(896,954849988797194324),(898,37783433336941040001228877),(899,3481957),(901,3121511),(903,54709354136819870789763160),(904,3481959),(906,7859123709654858776628),(908,126453636186214),(909,277332120402588641210264829996),(913,3481969),(914,623995531359238162279860240532),(915,135802303979684),(916,15237560107816880586802),(917,83572682702872),(918,123155101302880),(921,108205096607190933002035224),(922,12080971928),(926,98965845491764),(935,8265100717857529208985),(943,711654512695975969),(944,1085494518890414276),(945,1031445275242807444),(946,12886155328),(947,9335137996365948010660),(952,68916889154720540321357977),(955,12986944727638752878617),(957,1026913084218613784),(960,125359158239381),(961,1085493419378909320),(968,135252682260627),(984,9445872482559229968544),(987,73753035317191154398240964),(992,37783211921961261162004511),(999,83572682702901),(1002,77682560577616235778588834),(1009,9003038028203050729620),(1011,13221773465),(1012,1085495066498506915),(1014,127008962699433),(1016,77380144848956866029813934),(1018,29319845722928921713041437),(1020,1135039063399309484),(1022,1616859344019447902),(1023,815235655193903188),(1025,1044962122311188646),(1026,1612349146651205670),(1028,127005539819679),(1032,15033639008),(1033,1044962122311188649),(1038,126459139391593),(1039,125908377288852),(1040,1720443784716410974),(1056,1040456870329131143),(1063,9076843046387410583687),(1069,1085491218543353992),(1071,15302557813),(1073,1080990366486618164),(1074,127554221711496),(1075,1080989266974941236),(1076,1135039062794535017),(1079,1711436585461653564),(1080,1080989269122424916),(1086,8449478080004806123673),(1104,210013029621791),(1112,210013029638203),(1115,123159665344601),(1116,210015110283326),(1117,1540282755513507925),(1118,7708157486397560813708492415868996),(1119,210013029818430),(1120,3416421),(1121,210562785665109),(1123,3383639),(1124,3416445),(1125,2535603292888472296343975930331168),(1126,2535603292888878138225496202870816),(1128,1085495069049110703),(1129,125908847075538),(1130,3383679),(1131,3137917),(1132,37783211921961260960677919),(1133,117658012532766),(1135,13614260143428863828028),(1136,309520072839546484622080311376),(1138,98966247579700),(1139,869299742987010207),(1140,13208364209916567396422),(1141,210564262199384),(1142,990909030104211609),(1143,869283245211238428),(1144,1080990919531282601),(1145,29319919527920164951203920),(1146,36876296218843253006073888),(1147,302091525540503080380547072032),(1148,2535576054278599099717986134999084),(1149,3416405),(1151,9003074083391570215081),(1154,210015110414430),(1156,1540281106246066207),(1157,1099002018432434381),(1158,1657386792527913008),(1159,14020088513050473570349),(1160,1035953273654026336),(1161,138549136605308),(1162,309521886228302928163606331430),(1164,869296994543542434),(1165,120960574922900),(1166,127554691555352),(1167,1153054010859290784),(1168,1085491218207752349),(1170,9445872508951536042172),(1172,262470492037476332793191841836),(1173,14020088513050473963612),(1174,1098995419684708499),(1175,123155503644725),(1176,9445818439365111021737),(1183,134153036538004),(1184,8523265059048020844697),(1186,1080989265095893016),(1189,8117436686676624883865),(1190,129660873218382780596396061),(1191,9297843613625530097688),(1192,6641553030194527731764),(1195,1720443782971244575),(1196,9445818463006959730857),(1198,3449209),(1200,3383655),(1203,1153045213624926301),(1206,124809201172684),(1207,9445818463007429730480),(1208,12987016787981636984849),(1209,8560158544446727987336),(1214,86871217586206),(1215,125355601207437),(1217,1085473624411127944),(1220,1711436584387518493),(1221,117111746961556),(1223,1711436585663037500),(1224,968391031027835033),(1227,9445818464106740195504),(1228,3449175),(1229,1085495067438252168),(1230,16510337187),(1231,1099004215777730733),(1232,623995533130310267332200071364),(1233,209464750571608),(1234,1139514621721690274),(1235,4612122919272450531357),(1236,131957435981998),(1237,63145550647122476797166260155119534116),(1239,1098977826827509908),(1241,131956697489513),(1242,115465993126336620609208367),(1243,3579082729299630088217),(1244,633901471333153050184327495884),(1245,9445602257235269116061),(1247,1080990919531421865),(1249,7121298999746992775313),(1250,7121258459652959781012),(1251,106389641527147773028409361),(1252,869298644079460514),(1253,73752740007131645353918492),(1254,7121294492298605027490),(1256,16443228326),(1257,864776896871931929),(1258,869298093987987615),(1259,9335137974922853712048),(1262,4280113052794485399634),(1263,29319919509905216216023072),(1264,106389051217826615440695321),(1265,9224480056518695886995),(1266,1040437078246555688),(1267,7139794463720405264970357685280799),(1268,4612122915973311488029),(1269,12080840769),(1274,9003056068993060806820),(1275,122609909473438),(1276,12581242475301330190396),(1277,1153027618216861757),(1279,124830151204885092685774935),(1280,1013431976714674336),(1282,1080990366486569012),(1283,2535603292888287801877792377241620),(1284,309520071917123700996058619924),(1285,9003038032051945513128),(1286,1720442135448969310),(1287,4612194981816907989030),(1288,131956697530473),(1289,34156213156235533949059120),(1290,37783101322570959992520752),(1291,114852565098911130903347229),(1292,810733703222796349),(1293,127008694296791),(1294,126035128867289459990429732),(1295,869298092913451057),(1296,16913301621),(1297,959382732328419462),(1298,7859128224801036189853),(1299,4612154443372075573308),(1300,105563384627264),(1301,1612350795918647366),(1302,9445602257235269124253),(1303,633898146602645627224366383278),(1304,13208422761659592663110),(1306,77380587534779238151790760),(1307,1135024764445753439),(1308,9445746381769663594653),(1311,9003096605238333579460),(1312,563007134200692796),(1313,135255970693295),(1314,981897982156111924),(1315,76473118411324069168709800),(1316,15302295669),(1317,125908847075476),(1318,127006345150639),(1319,1031445275242569881),(1320,75564874335441879278280861),(1324,4612082383029057101855),(1325,10268778536),(1326,12080848948),(1328,1085473625552068770),(1329,127008962683044),(1331,1376321),(1332,1747442840008957956),(1333,1139543209829220512),(1335,869291495843684413),(1336,210013231210558),(1337,123314603042287727034376258),(1338,1657386792460812336),(1339,1693417238478757976),(1341,2352999702804366491168060356165652),(1342,9003096601389706879145),(1345,9003002017000365400221),(1346,1098999269652856979),(1347,981897982156210240),(1348,13577871053491706593360),(1349,123709689569415),(1350,423388948346871828),(1351,1035951070872674400),(1352,118210385412126),(1353,125908376780947),(1354,1085493417432424617),(1355,9445602253386978402457),(1356,76171182081789450612244640),(1357,14020088509750529450013),(1358,1711436585461653596),(1360,127008492937429),(1362,16913195132),(1363,981900731069595794),(1364,869298644079050780),(1365,139101174407316),(1367,107598678076773038438522948),(1368,139101174407332),(1369,1026913084621266974),(1371,25636462686),(1372,134702322122836),(1373,33249039131139350811099168),(1374,115465402830517464468152352),(1375,990910129817165981),(1376,1026940575633997924),(1377,1035920283473354776),(1378,108312969494662),(1379,8892344059559182352544),(1380,851249056029835352),(1381,210014103388219),(1382,1026943871617933408),(1385,981902380337037398),(1386,1153027620096835759),(1387,1153027620096835743),(1390,959381083598143624),(1393,117110941851805),(1395,1153027620096835647),(1396,35062686128491324949266464),(1397,9261364528668149719208),(1398,71637415128336662732808358),(1399,1013416029299310728),(1400,309520072249205632218914324512),(1401,309520072249196622818757050399),(1402,210014103625815),(1403,14610298741271156064322),(1404,106390084249006641368006681),(1407,9445602263833278390417),(1408,604178818918228235083985387666),(1409,959366236432547868),(1410,869294244891959444),(1411,1098984424098521116),(1412,14020088509751603462235),(1413,9002970490152766840979),(1414,115461492373013352810209311),(1415,2352999702804366491168061698342932),(1416,1139543212245557396),(1417,1540285504695238743),(1420,1468220762757849127),(1421,9076667382909178814626),(1422,14094852763865703964703),(1423,231454983127128),(1425,119859250970779),(1427,1085495068646211720),(1430,125908376821907),(1431,1035950524204638342),(1432,1044962119156834466),(1436,1035953270701236276),(1438,77380144830940816776732848),(1440,29319919527920164951179296),(1442,309516445471746786130017910813),(1443,35062686128492424460894240),(1444,1860039978324254802),(1445,950348592085876873),(1446,1139534415078768836),(1447,1720437186975481918),(1448,810733705034899477),(1450,5192923329041046888836042277068962),(1451,87971199090823),(1454,959370086871089300),(1455,12080021528),(1456,959366238378950809),(1457,1098977825819983900),(1459,1139527816666587289),(1461,12080128052),(1462,125906229428372),(1463,1035953268822188056),(1464,36875816589985437895344160),(1465,125906229469332),(1466,1044928033423917191),(1468,8560329674634759913606),(1469,131957436039345),(1470,262472003526792244406432153644),(1472,127006345150630),(1473,8818588628804915822788),(1474,12986944728738331992096),(1476,127008962560169),(1477,37782990583554224618643488),(1478,981897982155882520),(1479,125906699329705),(1480,12986944728738600509472),(1481,9445872506202622533789),(1482,1468229559052197894),(1483,2535603292888472296341775363342365),(1484,761191909103435792),(1485,1008926177124515936),(1486,981897982155915292),(1487,990909026882756756),(1488,15033171992),(1489,9335047910074916995096),(1490,73751411787505797157666840),(1492,15033172033),(1493,995408230879887496),(1494,8523188488507164344344),(1495,8264902534729476866100),(1496,1540282755446382617),(1497,8560329705974398263431),(1498,1022421581635739802),(1499,1540279456911474719),(1500,130857387729065),(1501,6678405983748827086872),(1502,1049437680566042676),(1503,9445818464106471358633),(1505,1044962118485688479),(1506,1013416030373093524),(1508,287233524764600933984390815761),(1509,1720443784716410942),(1510,869287647352397972),(1511,2251617368972795316747496375877660),(1512,9335097462319832473769),(1513,74357830281905344559308966),(1514,29319845722928921511993375),(1516,105565197107252),(1520,1085473624411127961),(1521,14161526950),(1522,4706073678383980573385257452273816),(1523,9002857884217955950761),(1526,9445818456957498237081),(1529,9335065932723052249140),(1531,1112516666678870180),(1532,13355991186),(1533,16912736380),(1534,1071984270166704297),(1535,17614319690372888063741565640496234533),(1537,8892407130297883828398),(1546,1080956279747059736),(1547,1376309),(1550,12886376473),(1551,1080962877890568244),(1553,8560158547195238596744),(1554,105565197107264),(1559,1026919682362122292),(1560,3579082729849721888800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691014 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82425480b30f71 0x202c60b8107100e 0xcec36a833501f6 0x2400680bb0fde) (w 0x13fa083c1c90ef2 0xce419580490ff2 0x17442ef81070fee 0x59c0b081bb0566)) (q (w 0xcec36a833501f6 0x343bc80bb0fde 0x24ac36840498012 0x1fac19d82da820f) (w 0x1f6c0b2816116c2 0x82600680090ef2 0x822159ca270801 0x18240ca40498092))) (q (q (w 0x2412104c7db055e 0x5844fa433591d6 0xcee27c857702ce 0x240b28b0304c1) (w 0x6ec19d434782c2 0x84a19dc16702c2 0xedc550405180a2 0x1bf436a87fb0576)) (q (w 0x10e421684330092 0x166c0e08009001a 0x1bdc2e08b1e8427 0x10921adc4c111ea) (w 0x9cc39e43758c2a 0x142458c850686ef 0xe0e10487de86f7 0x1de21c5c27704e6)))) (q (q (q (w 0x3ec37e838b0176 0xa9a1cac009001a 0x5842978a630646 0xece2268b088647) (w 0x14f41dbc2790d9d 0xe542cd860d0676 0x341bb8009001a 0x1b3a1bbc7f70012)) (q (w 0x1fec4a083230a56 0xddc3bc81c90092 0x340e381bb0fee 0x15416d43778012) (w 0x305c3ed8b610fd6 0x72402487fb1282 0x59400681bb0ef2 0xb6e0e381610012))) (q (q (w 0xf6e1bb852704ee 0x117436a860f16c5 0x1cc4464866d08aa 0xb6c13987db0666) (w 0x202c1bb85270aaa 0x84c004800d072a 0x914104421387b6 0xdde249882085b7)) (q (w 0x16921cac4790819 0x146c2be861b11be 0xe2c0e443db8aaa 0x9e439543e585c6) (w 0x9141f2838287e3 0x5940648b008707 0x26ca1f2c00d02c2 0x165a19dc5190676))))) (q (q (q (q (w 0x5340e082bb0d4a 0x101e02487fb0ef2 0x101c24783650b2d 0x1243fd82bb1436) (w 0x1fcc0e0859b07ca 0x6ec0e382c10426 0x165c15d43e58706 0x175c2e8813b0382)) (q (w 0x12421b870e8277 0xaee09d87fa8383 0x183412b86d10382 0x166c3f5846107ca) (w 0x202c00882130fe6 0x706004800d0706 0xbb4256846909a5 0x5444ce862905de))) (q (q (w 0x183c1f581c70c2a 0xb0410987f30382 0x5460dd81c70706 0x1fdc2a9832b09fd) (w 0x59c0b080d30c62 0x185c39888c90516 0x1fbc192872b0862 0xcec40585f302a2)) (q (w 0x341c1859b0c1e 0xe0c405861b0012 0x26cc306833a8383 0x183c0e08194838f) (w 0x71c12280550daa 0x166c004800d0706 0x96c30780a68383 0x9140b0800d032a)))) (q (q (q (w 0x70437e81510192 0x65212bc009001a 0x95c02487fb0276 0x166c12282130fe6) (w 0x340e086fd02a2 0x17dc159413b8012 0x183443786d082a3 0x1cc4464886e8383)) (q (w 0x9140e0819484af 0x4ec1568009001a 0x1f7c30b87311192 0x1fac21b85f704ee) (w 0x23545e582ba8383 0x185c4e8872f058a 0x166c0e0828b032a 0x91410987f302c6))) (q (q (w 0x6563f584370bee 0x6560ca838b1015 0x1fec3eb861100d1 0x59c0b185210a56) (w 0x72404e8b0482cf 0x2afa0e0c1610ef2 0x1fcc0b3819508f2 0x59e09d81c10426)) (q (w 0x15436a860f068d 0x59c3f780fb038e 0x342cd813b01d6 0x32c3fd413b8012) (w 0xbec13987790092 0x1cf410987f30b36 0x32e004800d0276 0x4ee5e586110e31)))))) (q (q (q (q (q (w 0x2e320b3c4b50451 0xd9c13b81958176 0x706065837306da 0x144c28782050b2d) (w 0x1b3c05d83f0838f 0x1f3a159c18d0427 0x162c39e42bb8176 0xb1430a82b30576)) (q (w 0x235424989048567 0x131c20542c1884a 0x124c114407580ea 0x185c39788d5120a) (w 0xc4c03a86d5086e 0x2ec3958317062a 0x1c64290857d0c2a 0x196c37585f30566))) (q (q (w 0xdcc1b681c1150e 0x1cba03ac0cb06ce 0xb0621b86170582 0x17cc03a860f0daa) (w 0xc5c18a865b0dd6 0x15f430a80bb0e56 0xdb40e08a870a42 0x1c64065836706e6)) (q (w 0xb0437540758566 0x17c430786090daa 0x2ec3958317062a 0x32c290857d0c2a) (w 0x1a8a159c2b30e32 0x8e458d826d0222 0x2a1c17d80750566 0xd9c1b9836d0382)))) (q (q (q (w 0x1d630a82c50196 0x1d430a80c302cd 0x1d6065837306da 0x1cf2088c6bf06f5) (w 0xa8203ac0750576 0xab45ce405980b2 0x59e03f808704be 0xace180866f060d)) (q (w 0x124c38c86110451 0x1d0446a88b91796 0x186c03a80cb0c66 0x183c20542298be6) (w 0x112c23086d50577 0xab437580110452 0xc5c189828b055e 0xdcc1b681c1150e))) (q (q (w 0x2e32114c0cb06ce 0x14c21b82fb0a92 0x1b4424985270583 0x1d418a860d01ba) (w 0xaec36a8461173a 0xd9c18983170896 0x376065836d06e6 0x146429389a11581)) (q (w 0x124c1ba42ed8b36 0x2e7406e82ed0582 0x112c15d86d508c2 0xc5c18a83130632) (w 0x32c1b3837306da 0x41a06ec6eb00ea 0xbec464872702ea 0x184438c8bcb0ea6))))) (q (q (q (q (w 0x32c18b8315084a 0x1bac30d822900ea 0x5d417d410781ba 0x154c560860d09fe) (w 0x1d4c464862f1256 0x37408384931172 0xdb418983730632 0x186c03a80cb06ce)) (q (w 0x1b5206ec6eb0be6 0x10e42198b8d1322 0xbb43068ac0820f 0x235409d42c18a4e) (w 0x185c249872f084a 0x3745cd810700a6 0x17cc03a8317062a 0xdb41b382c10dd6))) (q (q (w 0xc6406583730626 0x70402e8a8681bb 0x32c1b3837306da 0x1844371413b81ba) (w 0x194c5a786190e32 0x37430483170632 0x25f203ac0cb00ea 0x2e6c03a849f0186)) (q (w 0xdcc1b3836d0276 0x71c38c40758196 0xc642cd85190a42 0x376065836d062a) (w 0x1cac13c8b8f0d9d 0x17dc56086d51322 0x185406e86170666 0x4ec5cd81070452)))) (q (q (q (w 0xdcc189836d06ce 0x1d43aa895d0196 0x1cf4139819480eb 0xd9c1b6837300ea) (w 0x2c6c5c740758196 0x9cc367873d01bb 0x182c205410784f2 0x186c25483bc8277)) (q (w 0x14dc38c80b312fa 0x10c1ac835d0772 0x149c2aa8273171a 0x1b4420586070dd6) (w 0xc5c18a83130276 0xdb41b9807515a6 0x9c436780cb06ce 0x2a1c5e28b8c8277))) (q (q (w 0x2e320cac26f04e6 0x18e41398a87179a 0x10b430b87311192 0x15540ca8b9b091a) (w 0x102436886eb0a4e 0x2b4c2f8860b0c0e 0xd9c1b6837300ea 0x112c13886cf0196)) (q (w 0x27c3e741958276 0x1d456980fb091a 0x32c1b3836d06e6 0x238436841c18276) (w 0xd741dc85190a7a 0x2942ff804306b2 0x7045a684790dd6 0xc5c18a83130822))))))) (q (q (q (q (q (q (w 0x112c13886cf048a 0x4ee06581950276 0xa720cac53d1341 0x1b3c06583150276) (w 0x148414e413b84e2 0x1d4569831500aa 0x32c1b3836d06e6 0x4ec36a82710d9e)) (q (w 0x287407a86348277 0x2b0207ac8c90aaa 0x185c39880f5032a 0x102c395844b0862) (w 0x17cc36a860f033e 0x3ec16086eb00aa 0xc5c18983190b36 0xdb41b9807515a6))) (q (q (w 0x4ec39e80cb06ce 0xc4c0cf83f081eb 0x15436a86cf062e 0x2b4c07a813b0e7a) (w 0xdcc1b3836d00ea 0x3d4367852b0196 0xa6c4da892880eb 0x3d62318453051e)) (q (w 0x3ee1ab87b71341 0x1a64175829b0c61 0x65621c89c68277 0x19b41d080f501a5) (w 0x1cc446485550c36 0x1cdc391872f11aa 0x1e1c05686fc81eb 0x9dc3c380b704ee)))) (q (q (q (w 0x2b405b86fc8383 0xa760508b5c8453 0x281a160c2290f0d 0x199c12885c90b9a) (w 0x14a430b42ed8bfa 0x207c19586e48677 0xdd62e480d2868f 0x25621c1c02b06b9)) (q (w 0x183c585438b8af2 0xf9632e8930877b 0x138a1f8c4dd1005 0x101e0c68c23047e) (w 0x1de03780770205 0xef2074c44501d1 0x157431a43bd87de 0xdd412844098536))) (q (q (w 0x1c2438386770e92 0x9462aa85ff0236 0x103a1bac22d0359 0x27c1ca441588e2) (w 0x876307821c872b 0x103a20fc0730629 0x11e41ca8b571446 0x15bc4b74447828a)) (q (w 0x159c29d85be8893 0xd941b7848c88cf 0x11ae24c8af086df 0x1a439e83f30059) (w 0x13745d9861117a2 0x219c60f8a050c0a 0xe3452240698a32 0x1ada1f9c43f075a))))) (q (q (q (q (w 0x2f2a1edc3db13f6 0xa2c162863111ae 0xf6c1058307060a 0xf6e30d85fb0aaa) (w 0xf3e1eb83cf1489 0x2be05c80af0e79 0x1ef205cc2070395 0xf5452242078186)) (q (w 0x2fc39e43cd879a 0x2e21ebc0c507ab 0xa042df85bd03d2 0x8b4182830707b2) (w 0x99a05cc2fb0fb6 0x10c43be80430656 0x25741ed86171066 0x17cc41a8bcb0eaa))) (q (q (w 0x20b420b8181107a 0xec402f426780aa 0x12a43de8117004e 0x24641418a150926) (w 0xc0410582170456 0x9e1dc87db060a 0x1d4c46489670c65 0xa2c26a8493120a)) (q (w 0x99c1628301004e 0x2e441d8863140a 0x60441e85f30c36 0xeba013c2fb082e) (w 0x17cc41a883b140a 0x10c420b8181107a 0x2b9c077405f8952 0x2324318862f0516)))) (q (q (q (w 0x24143ad87530d12 0x25645df85530af6 0x1ef4254805f045a 0x5240a0877d0f3e) (w 0x186c17d8027029a 0x105c0c0883d0be6 0xcac110817c804f 0xa41ae81b30362)) (q (w 0x2544355873d0056 0xb8c218877d0086 0xcac07d405f8972 0x1434284833109b2) (w 0xee42d381f50306 0x124c431861b09a2 0x20ec41e88351042 0x2904419844b0c16))) (q (q (w 0x232402a882d01a6 0x1cdc39189610e62 0x208425386c90d1a 0x1cbc46a8af5106e) (w 0x20d430b81bf1052 0x17cc50288631076 0x105c0c0883d0c36 0x182c26c84f68173)) (q (w 0xbac41982330656 0x82c2d285530aaa 0x2e4145827d05fa 0x129c3de814101aa) (w 0x194441082c50952 0x258446a872315ea 0x17c30b872f0e6e 0x186c41a88290336)))))) (q (q (q (q (q (w 0x105c0c0883d0be6 0x15441688631076 0xbec013865d140a 0xbac232862e804f) (w 0x73c08d405f8276 0x2e62fa8559121a 0x11542fe83e1161d 0x3be2c7867281ab)) (q (w 0x76a07dc3d31679 0x28fa09dc21f09e2 0xfcc1ab41cf8ace 0x2220edcaa10682) (w 0xdca044c35d007a 0xd0c1ea41f5817e 0x203419581910112 0xf040ed88350a4a))) (q (q (w 0x152a0edc5190656 0x99e1a087db0266 0x291442087db03e9 0x2a8413383d3075a) (w 0x76c4338b39185e 0x13f42b4817883b7 0x14b426e860b147e 0x7d61ec8a0482f3)) (q (w 0x4943be80b50f79 0x2240c840b5825e 0x2924072832b0a7a 0x112c05d873515d2) (w 0x2bc3be40898302 0x1da405a80890872 0xf241e5883100d2 0xeac0c083b9078e)))) (q (q (q (w 0x2be05d81808113 0x54a05ac12915d1 0xf7460e8a6b0186 0x2bc3be80b500d2) (w 0x394418879f0866 0xc845f98473105a 0x1f6c0c08089148a 0x1a61c6844b0772)) (q (w 0x1f6c05f80c506e5 0x226034838d090e 0x22441784991761 0xee426286f3118e) (w 0x20b441884330896 0x16408b40898efa 0x1cd411582d905fa 0x209c09187bd0fb6))) (q (q (w 0x1df409787690262 0x121c22280890232 0x1a41f9848b071a 0x126447940599062) (w 0x10cc22583b90a82 0x16641680591062 0x2394044c04310c9 0x14643ed83d9183e)) (q (w 0x2dec18240af80b2 0x307c43389bf1772 0x2bc41383c707b2 0x1640fa84cb0992) (w 0xf1c50d8a4480b3 0x11a41e38a44815f 0x39602c80b5871a 0x268208bc9ff0de5))))) (q (q (q (q (w 0x219c195860b09ba 0x45c262412f8a32 0x11c43cf87690256 0xf74418842d0896) (w 0x76c41780e5025e 0xe34034851900b2 0xcac0bc41178772 0xe340978117185e)) (q (w 0x277a08bc05900d2 0x235424c84950a0a 0x20c421684c50de6 0x1da409581db105e) (w 0x45c41a8a0507ba 0x112c1dc84710f3e 0x3944188069107a 0x4bc50240e580b2))) (q (q (w 0x1640728a450792 0xe6a02cc069071a 0x10b430b87390df6 0xf1c08bc83101cb) (w 0xe3422583b9148a 0x164034883d0be6 0x4ae1f98aa1105e 0x20bc0958469022d)) (q (w 0xfcc22583b91542 0x1a441e80590be6 0x121c2208424822f 0x20bc30880af0682) (w 0xfcc08b882d00aa 0x2be02c8069071a 0x10b408bc5410ef9 0x2d4418412b8872)))) (q (q (q (w 0x10dc08b40b58256 0x16405a882d00aa 0x2ba40918206816b 0x2ec3be844b0772) (w 0x20f42f980b500b2 0x82c183411780d2 0x209c2ad85810b4e 0x171c1458a190c5e)) (q (w 0x2a6c204840102a2 0x11b4416879f16a2 0xf1c522843b08d2 0x45c41884c90996) (w 0x1cdc47d88c90e46 0x20a441d86170e62 0x17cc1c6844b0772 0x20d402c8069107a))) (q (q (w 0x45e05d80b5015e 0xf643b48bc91061 0x2ec3be811707ba 0x20f42f9844b0772) (w 0x45e05a805900d2 0x2df2097c4690799 0x28342ad85a7041a 0x20ec4318a9b0ed2)) (q (w 0x11a4097879f079e 0x7641cd883108f2 0x235437d87230cda 0x1cbc39c87371192) (w 0x186c52086170e62 0x45c4178055105a 0x1640578835016a 0x20a4034883d0be6)))))))) (q (q (q (q (q (q (q (w 0x16622583b9106e 0xd6a034c6590275 0x130a057c49f0242 0x1d205ac49f0246) (w 0x60208bc0c5017e 0x2f3c482412f87ae 0x9f446488d50c5e 0x14c52087310e5e)) (q (w 0x2ff209dc61b0c2e 0x241445c857b058a 0x20ca0a8c6f311aa 0x4c0bcc76309d6) (w 0x1cf4066809907ea 0x20d4047830d0066 0x154416818b031a 0x4e2258423106e))) (q (q (w 0x264048801502f1 0xf40b4873d019a 0x4c4c181ad005e 0x112c364853f0cfa) (w 0x130c2608b85073e 0x230446386fb0846 0xf7c2e583e90d06 0x1cc43978739105a)) (q (w 0x185c02a89dd0e76 0x3ac11688371052 0x4e3ed89211062 0x2bb427182f50b7d) (w 0xfbc04c87631672 0x112c01e873d0482 0x46426184c10772 0x6cc3ed89211062)))) (q (q (q (w 0x2ce200ac519045a 0xfbc04c876313fe 0x1cf40ed882f0a32 0x260c1818bd88067) (w 0x27fc502803d0656 0x23e0ed882f0a32 0xcc04788411671 0xf419f81fc8067)) (q (w 0x20d42828b1c811f 0x1ef4326833107e2 0x24628c8c1d026e 0x20bc048845b0ef9) (w 0xc2c433409183b6 0x11c452280911672 0x235401980590902 0xf8441686f3118e))) (q (q (w 0xce21c89b70eee 0xcac1f780990825 0x115441680598c16 0x2fc41780330896) (w 0xce097883d0e7a 0x54457c80151059 0x46459c8867093e 0x20c421c81370f7a)) (q (w 0x281200ac5190292 0x6cc4c182f1080e 0x20c400a8033007a 0x146409b87bd0292) (w 0x26da00ac12f107a 0x2332019c45507c2 0x1d8c27b844b0aa6 0x20bc019882d0656))))) (q (q (q (q (w 0x186424f80bf00de 0xa245da85d30bca 0x1a740e5824101c2 0x4bc41e81730e7a) (w 0x1f6c0c282a10316 0x178c34e836a8123 0x1d8c0428a9501fa 0xa8419583ef0132)) (q (w 0x2fc41740858482 0x1cf4042882d0066 0x63459c8a050122 0x20f400a818b030a) (w 0x1ef408c87db025e 0x5244188439026e 0x77c41d40158a32 0x66430b80130e72))) (q (q (w 0x60424d883d0be6 0x2912042c439105e 0x4a409d409188ea 0x3f624f89e081c3) (w 0x1bec260813101c1 0x10e42f986170e72 0x24a414982d081c3 0x194c48281fb1162)) (q (w 0x4be36286b10c36 0x37a098c45d01c1 0x1c05240df88e2 0x5e615082fc800f) (w 0x2420edc5f3131d 0x17fc0aa409188d2 0x1b520aac61b08ba 0x1b520efc06f0042)))) (q (q (q (w 0x29da0fac0b7015a 0x7fa103c87710be 0x2e5a0eec28103ba 0x17ec1d9412d825a) (w 0x836463842283ff 0x99e3098345109d 0x5dc27c81e904b9 0x183411c84dd0503)) (q (w 0x1bc49f42838a5e 0x184c03d85ef050a 0x1ee306823909ba 0x13740c982810395) (w 0x1ec006860d0472 0x13e40f482628503 0x72a0bbc60d02ee 0x144403781771486))) (q (q (w 0x184c006807b0502 0xdb203dc23909ba 0x2fe428981c7032e 0x5de03d84dd0c26) (w 0x1ba437582e70e59 0x240e3c6d50dfa 0x2fe442781c68503 0x1ec14084dd0c26)) (q (w 0xa0626e8266838f 0x58406582bf100d 0x159418984f6850b 0x137414281770502) (w 0x71c144c07b0c1a 0x1ba413a86ce8527 0xafe2898b89032e 0x137430982930662)))))) (q (q (q (q (q (w 0x1a740a5429380f6 0x1ec13f82830dd6 0x1154546427f8472 0x1cb44be807f0952) (w 0x65c49f86d50dfa 0x2fe446885131392 0x1ec306861302ee 0xa0e144827f09ba)) (q (w 0x12a445b81211715 0x1fbc58387eb0fe6 0xa4c13f82830f72 0x2a3213fc60d0512) (w 0x20c24c845502ce 0x1cb4395842b0006 0x1b541b386fd06e6 0x52c4ce80b306da))) (q (q (w 0x8e430982e305b2 0xafa001c07b0c1a 0x1ec26e861317f2 0x9a2041c27f0006) (w 0x18ac0e380830662 0xe13f80030c26 0x1f2041c2851015 0x5dc4d281cb0a3e)) (q (w 0x183411c86131012 0x244c26e815b05ba 0x1ec13f80030106 0x1f60cb83148007) (w 0x184c288850f02c6 0xa0adc07b09ba 0xa045bc800385f6 0x59e0ad857b00f6)))) (q (q (q (w 0x16b41a781af0005 0x201c13484fd09f2 0x59c0b081630196 0x1374309815b0af6) (w 0xce440340038c1a 0x1f4287415b8196 0x56c03d84dd0a22 0x1bc203ec6130006)) (q (w 0x1374133816780ea 0x16ac1ab417780f6 0x99c195831509ee 0xc0ad807d02ee) (w 0xe03d860d09ba 0x1f63098349109d 0x1f403d8b890425 0xc1a084dd0006))) (q (q (w 0x1ee06588068007 0xa03ec2790f25 0xa543b940038a5e 0x1a744e4899e8197) (w 0x299c3bf41778c1a 0x1e1416f8786832f 0x71e19684f6835f 0x84e4168055105d)) (q (w 0x1e7a0e3c60b038d 0x20f4416877d034a 0x102c238800684d3 0x18a213fc3ed0822) (w 0x18720e1c9a90386 0x1caa140c3e308a2 0xf4c1b042838136 0x9f43164285864e))))) (q (q (q (q (w 0x20ec0eb883c8513 0x182c27242939066 0x22e40fd8904857f 0xc0e3f4807a85e3) (w 0x24b2114c0bb0451 0x58420f430b8c1e 0xc860518714861b 0x2f9a141c0a10505)) (q (w 0x11d426b432d8556 0xd0632e8bec8673 0x187a03cc2db00f1 0xb5407142db8bfe) (w 0x3ee29c80fa81c7 0x37a16ac5d315d5 0xb5c0bb40df87da 0xd0e2fe86dc82ef))) (q (q (w 0xd42132c65904c9 0x149c1994349949e 0xcee2fa833a8667 0x1c6a144c5430511) (w 0x161c10a434f8a8a 0xd460dc8420842b 0x2d5206ac42701a9 0x126c4f3435b8cb2)) (q (w 0xe6e0b28b3086d7 0x4ba07ac52701e9 0x151c02d412f956e 0xa9401e818680b7) (w 0x10a452c42a59776 0x21921cfc2df0f2a 0x1f221d6c0430a32 0x22921d8c7cb0a3a)))) (q (q (q (w 0xeb21d9c8ad0a3a 0xbec13b82e30392 0xa943b943ad80aa 0x1fc0c4828b1412) (w 0x14645b98003171e 0x9dc17181c905f6 0x2f0c3ba42a593d6 0x1e541528b6f073e)) (q (w 0xb8c13b81c9075a 0x10a41f085f705be 0xa9617d80550a32 0x15ec33688d71209) (w 0x12a44ac8bbf0aa6 0x19c3b9877508c2 0x25141fd865d045a 0xb7c3ca877900aa))) (q (q (w 0x62432e8996873f 0xaac4e4802d040a 0xb63bc86cb1232 0x6d401680231749) (w 0x18340ba8919035a 0x1de43bf839f0d96 0xa9417d80550a32 0x1c9c0398106805b)) (q (w 0x2734306825b04ba 0x24640d681b50046 0xbec0ba85190d96 0x11844fc81a48047) (w 0x86c1a640738bee 0x8041458073056e 0x214c30d8003171e 0x5d402a851905be))))))) (q (q (q (q (q (q (w 0x1cc181802280e7 0xa9417d80550a32 0x147430987ac8047 0x1ce15687ab1636) (w 0x15c1d986131635 0xb7c02a828b00e6 0x1a740b8837480e7 0x21a41d983e5031a)) (q (w 0x246418f41078a32 0x63407882d30d3a 0x230c4ab41a58606 0xec416282018952) (w 0x69417c806707ca 0xb7c1818073020e 0x8c02a82fb0a32 0x2f0c3df4067805a))) (q (q (w 0x68407882c50402 0x8c03387df10a6 0xbec28c82df005a 0x18da011c2a500aa) (w 0x24843b989590aa6 0x62430d865d045a 0xb7c01382730f2a 0xc0c011842907c2)) (q (w 0xb617d80550a32 0x1b64230829913f1 0x9cc3ca87730c36 0x1ce58e87bc80cf) (w 0xa2c46388d50b66 0x1e7c13480570dae 0x28e4033877d107a 0xf842fb82df07ee)))) (q (q (q (w 0x146418180230852 0x138a083c2fb00aa 0x8418a82018482 0x1f5432e81b3137e) (w 0x204c5dc857b020e 0xb426e818d0c26 0xbec02a85190606 0x8b457685be820f)) (q (w 0x146443383d90cba 0x24844a2420585f6 0x634102827300ce 0xb7c181802d020e) (w 0x146421483e10bee 0x3094011805505f6 0x1d94011c2a50046 0xc0c044402d854a))) (q (q (w 0xbec011802d00cf 0x22b2011c0550a32 0x22c41e402d8a42 0xb445a40898f2a) (w 0x41e34e84e2805b 0x24120e7c329039d 0x2dcc0444269883a 0x88c2b142a580fe)) (q (w 0xf8413442b78ad2 0xd360e881da863f 0xd8c30d85f300bd 0x236202fc6910dda) (w 0x149440a439f88ba 0xb7c43b43ad90f2 0xf3634e826c8797 0xf3e42180231089))))) (q (q (q (q (w 0x7ec2cf83a3069d 0x14c48284bf0b12 0xe8e04c8a84869f 0xf5616f800110f1) (w 0x72a1b8c3a706e1 0xe9e2f5823f14fa 0xfe01f80a101a1 0xf0c092849b168d)) (q (w 0x235441043db885a 0xfb423488d287c7 0x1b2c48c81ac87cb 0x5d441e43e982ea) (w 0xeca1f8c5f91442 0x5621f9c519034a 0x14ec1f441598246 0x202c2fc8a21107a))) (q (q (w 0xdac225804687eb 0x220415688c10df6 0x277449f87310e72 0x1f4c037861700aa) (w 0x2fec37588a50766 0x2f840d683e902d2 0x126429f8983007a 0x3c41e68615111e)) (q (w 0xfd4116880b0472 0x11e32e889b13a2 0x11a1fac2731079 0x10e44e88239065a) (w 0x197444d8be10f2a 0x11e5f0879507ea 0x1baa1fdc27710a5 0x6ac130802100de)))) (q (q (q (w 0xebc11788b4880f 0x5d41d98bfb146e 0x8ac4e8840707e2 0x185444784e3115a) (w 0x10c41fd83f504da 0xece1368615111e 0xc442982a507e5 0x154044827904ee)) (q (w 0x2e3c1f940898192 0xc43da883d055a 0x214c22b827904e6 0x12640448277161e) (w 0x8c44d842707c2 0x226c0ac80550bee 0x2b437540898046 0xa963ca8159816e))) (q (q (w 0x9e43ca40898112 0x11a447643f1904a 0x6340f043f387da 0x34604f80d083c3) (w 0x23042b081d503b5 0x3b409d41d59192 0x113421e84c11482 0x10b439c86fb12ba)) (q (w 0x281430b40ed8932 0x218c1a2830e87eb 0x297439a430f8af6 0xfdc05d8212868b) (w 0x101e3488a6887f7 0x2e2a1dac3b51371 0xb9e24c82e70a0a 0x364087801d1729)))))) (q (q (q (q (q (w 0xd8c36486850d7e 0x2543268abd016a 0x1a2446388d50df6 0x126439d872f0e72) (w 0x90436f80c6816b 0x146427181e10bd6 0xb3405a86170e6a 0x140c16280810212)) (q (w 0x17cc21884170c26 0x20a413b88270c36 0x117422c844d106e 0x2d6064832f107a) (w 0x19341d2801d0351 0x1bec26180810226 0x1d543ac86891332 0x116405a86530eb6))) (q (q (w 0x186c2188503089a 0x324197883d0932 0x54439a401d906e 0x7407084c10a32) (w 0xcbc41e8431106e 0x1cd200ec4990192 0x2d616c86650402 0x1ef206cc3710845)) (q (w 0x209c00e8123016a 0x247a00ec0c904ee 0x36205ac65d0282 0x10c439788c711aa) (w 0x129c064832f107a 0x5cc1cd810681b3 0x30740c68375040a 0x36430b851905f6)))) (q (q (q (w 0x20f42f984310fb6 0xe9a06cc0c9065e 0x182c26e810717a6 0x30741ba820502e6) (w 0x17cc30987db0c2e 0x2862087c18d0a6a 0x157c52281db01be 0x209c16486c506f2)) (q (w 0x20cc24987bd04a6 0x2bd458e8651039a 0x16340e583a7120a 0x8fc2808bd30af6) (w 0x1f6c2f385d90bd6 0x186c3098829106e 0x23240c6853501b2 0x1cbc46a88c70e62))) (q (q (w 0x20f4011882d021e 0x36621880c9065e 0x30741298b0d0f79 0x43c39788d501b2) (w 0x20f42188613031a 0x8c41680c9065e 0x36641882fb1076 0x99c0e189e30e79)) (q (w 0x13745dc8b8907ca 0x37e29b86130c16 0x14dc060830f00e5 0x185c39788d5118e) (w 0x20b41a280df10ce 0x3642cd88310046 0xcbc41e85f3003a 0x2c4a039c4310192))))) (q (q (q (q (w 0x1ef4149810f8952 0x1cf420680bd0636 0x1e7c23c80730642 0x185c39780f5118e) (w 0xd1406f883310ce 0x8c41680d90b36 0x20f42f9801d1062 0x20a441b8431065e)) (q (w 0xf5c417401d8192 0x765af801d00e7 0x116425f837f0c5d 0x6141ce806081b3) (w 0x8bc369806b0316 0x166c1dc80630082 0x31c1f7876280c3 0x6144c180210642))) (q (q (w 0x2a5434e82fd0542 0x1da40098b390656 0x20dc3ed822d00c2 0x4245b588271052) (w 0x20f42f9801d0efa 0x20ca009c4170302 0x2a640fe828b01a6 0x83411580410662)) (q (w 0x1cbc3b485c71192 0xfd41ed89dd0e62 0x209c009883b140a 0x2e1439a84b916d6) (w 0x112c019882d0332 0x4ac09184c30772 0x1e7c2f9849b003a 0x29743be877708ba)))) (q (q (q (w 0x4e20b8181107a 0x51c3b480150109 0x1ddc22e879f0026 0x29743be87350246) (w 0x20f42f98b6b104e 0x20b2009c4170302 0x4ac3ed8065063e 0x2ce420b8181107a)) (q (w 0x7441a8525101a 0x19342828494802b 0x257430b80150efa 0x1bcc37b88c711aa) (w 0x60441e85f30026 0x7441a84170936 0x4e04080730256 0x209c00e853f004d))) (q (q (w 0xbec009883116d6 0x5603980131062 0x10652280911401 0xbac494834d0b49) (w 0x129425582cd059e 0x2f2c0df80c30f7a 0x20a441b861b10c6 0x17441e85f3106a)) (q (w 0x281441d8b6b104e 0x4c418801d002a 0x1cbc46a87311192 0xfea030c7370e46) (w 0x18e00e8015140a 0x185c397806107c5 0x84c031877d086e 0x20f42f9883507ee))))))))) (q (q (q (q (q (q (q (q (w 0x209c009883100ba 0x54502883b16d6 0x6fc2034061803a 0x5c30d886315ea) (w 0x258446a811b0406 0x75c398872f1182 0x17cc41488370c2e 0x136c1eb882f140a)) (q (w 0x20f42aa801d106a 0x20cc5b5882700ba 0x20c4030882d11a6 0x18e00a883b0026) (w 0x20bc031843116bd 0x23bc020406387ae 0xebc07a84930952 0x29743be84310c2e))) (q (q (w 0x20dc013853d1066 0x20f42f988351052 0x20ec5b5882700ba 0x20bc00e8015140a) (w 0x24403183ed07ae 0x18441680131062 0xddc2684041868a 0x17441e801d106a)) (q (w 0x5441d8b6b104e 0x4c4188041078e 0x5045db87bc8083 0x231c03183df0082) (w 0x10c430b872f11aa 0x5450283d7105e 0x17441e85f3003a 0x2dac41380131062)))) (q (q (q (w 0x9c07a8bbc8083 0x185c02084790f3e 0x20dc52e877d0862 0x17441e85f31052) (w 0x2dac41380131062 0x7400a8a051076 0xf5c4178061105a 0x4e009883105f6)) (q (w 0x168c2d381d300a1 0x48446d8786802b 0x10cc37d84c10252 0x7644187a708ae) (w 0x18240348a0b14c1 0x28d2013c22d055e 0x27240094041924a 0x1861ec813880a3))) (q (q (w 0x1a82031c2af0025 0xc2c37540658702 0xe2a035c80b1392 0xfa418281531216) (w 0x2b8c29f822d008e 0x177c0ac87950766 0xcb434e8bfb079a 0x11e405860f0472)) (q (w 0x11c45a802d075d 0x10c420b8bfb146e 0x445681590f2a 0x288429e83e8805b) (w 0xb6000880b005a 0x11e11c832d020d 0x1ce000860f1016 0xb40c2818b00d5))))) (q (q (q (q (w 0xfc2016c00100e6 0x1154554406b82b2 0x115c44040738f4a 0x1ce039845d0103) (w 0x2e02042c0010795 0x2832048c18d137e 0x8e45b040c79462 0x223c044888081bf)) (q (w 0xabc01383068227 0x4e622a84008257 0x5462df8c030b6d 0x30c206ac49901a9) (w 0x170c5a0418188aa 0xa2c156807308d6 0x1ce24c84170226 0x66600082df10fd))) (q (q (w 0x2840d4c4751235 0x70e19f8356837f 0xfa203ec07d1045 0x1f45c7853d139a) (w 0xbdc5f2407d80f6 0x59a0e6c2ad1392 0x2a5c60b41d38482 0x1ec32f89e90f66)) (q (w 0x66445a8899085a 0x9cc3c980bb111a 0x28440d282f883af 0x11741b541fd8a32) (w 0x2fc555888d116a 0x80657187b30136 0x66424d84891169 0x3140b342038872)))) (q (q (q (w 0x10e41008203111a 0x80657187b30f26 0x80e06280bf02cd 0x21fc02a8205911a) (w 0x185c39c86fb0402 0x1f445185f503fa 0x59a03ec7930872 0x83605b8201815a)) (q (w 0x22640eb801300fa 0x6660cc88b480fb 0x59a0ebc2730025 0x1f43e880c1017a) (w 0x112c17c8ac880fb 0xa4e29b81e08427 0x157c382804b0711 0xd8c002846300ca))) (q (q (w 0x1a6434b8909012a 0xb3c46481d5118e 0x1cbc39c8215059a 0x185c26d80530e62) (w 0x228c17c861b0952 0x6c06084030fa2 0x22bc03d816700e2 0x10c445a85f310d6)) (q (w 0x84a002c8ab0f26 0x1bc185821d1526 0x1e4c21888b5000a 0x183c0238ae30f66) (w 0x174011887f00f6 0x9cc0098205041a 0x1f4106879305f6 0x6e46481da800b)))))) (q (q (q (q (q (w 0x1dca023c3970af1 0x89c224404b8532 0x1e14011878680e3 0x10c421b887280f7) (w 0x11d405a84b680fb 0xcf43b040958672 0x1fac01187ee816b 0x1e9c01187a4840b)) (q (w 0x16640c683748427 0x25642bc81b903ce 0x174116853f177e 0xcac03041b98cba) (w 0x183c19681a50af2 0x256429f805d0472 0x2e32113c65d045a 0xf941ab8b83067a))) (q (q (w 0x6c38642eb8656 0xbac576878b0e66 0x9cc3ca87730532 0xf6402e82270026) (w 0x14fc1818a390682 0x25642a98bbf0af6 0x6e32e82fb045a 0x186c32882b10eb5)) (q (w 0x24c4017807f058a 0x79c0f4897304b6 0x1f432e805d0226 0x79e1818ac70232) (w 0x7a606e826b07d1 0x9cc00981e70af2 0x25642bd801b00f6 0x14fc1a08303177e)))) (q (q (q (w 0x197402e82fb045a 0xb0c2cc401b800a 0x1fb415b869d05fe 0x28e430a805d01ba) (w 0x69c32e822d177e 0x6e417d853f0606 0xbec29f8303034e 0x4cc18a835681bb)) (q (w 0x6a099c0c5017e 0xa9a00dc00501ba 0x14fc18140dd8a66 0x28ba0dcc2fb034f) (w 0x1a7416b8a610ade 0xd9a0f3c36505a6 0x6e60dc80c5017e 0x89e443802310f1))) (q (q (w 0x14cc038810705f5 0x90403781a9044e 0xa4c17d41078cba 0x6a456e82268353) (w 0x41c1b3802b0042 0x197404a410787b2 0xbea04ac36906ca 0x4740eb41a990b6)) (q (w 0xac01081a8823b 0x47632e811c83af 0x140c1b2834b0351 0x33404382068353) (w 0x1d343a3868312ba 0x1a7417f828b03b6 0x1c410981190aa6 0x28e4233811d12b2))))) (q (q (q (q (w 0xbc17d822d0a7e 0x2b403d807d0352 0x197408381d706ce 0x17404a811307b2) (w 0x6c0dc8095040a 0x754494401b800a 0x1c612982fa805f 0x1cc42318453005d)) (q (w 0xa02017c215059a 0x130406c834f0216 0x186c24f80531162 0x1ce437d872f11aa) (w 0x1cc4464866d03b2 0x115421985f70c2e 0x25616d8928810f 0x102066cae30025))) (q (q (w 0x10632c8079055e 0xc4084822d01e5 0x1464357827905a2 0xb140fd80e1036e) (w 0xa2c14d828f0aa6 0x23345b8857b0a8a 0x32417188f51196 0x3ac30d85f30872)) (q (w 0x258408840f38252 0x1cbc2c48af7020f 0x185c382829b051e 0x136c28e8ae91482) (w 0x17cc42c8887110a 0x127424b84990c36 0x42e05f897c8213 0x7a408480c50186)))) (q (q (q (w 0x10e429f81a7034a 0x1264073849f0252 0x42613c840481cf 0x6c00280f301ce) (w 0xab43d340e78026 0x42a079c0c313aa 0x1e9a085c675018a 0x42c06180f3026e)) (q (w 0x127c24c8109045a 0x4dc4ea40f3800a 0x14740704109855a 0x42e3d687af0f56) (w 0x23345b881fb0511 0x186c0918af311ea 0xec43e6813a8223 0x6940f4810b0212))) (q (q (w 0x4c116853f034e 0xb8c21c85f30222 0x149400187ca823b 0x1eec3e680e11566) (w 0x5ac25e41238026 0xab4084821f14c2 0x1ebc09d416b85b2 0x5ac3d6879d0a4a)) (q (w 0xb8c001860d160e 0x5aa0d4c5f30026 0x2074085813b1002 0x44409181a90026) (w 0x42e21c82e30be6 0x42453082d514a1 0x3820dcc2d90472 0x1ebc3ce87ab0a52))))))) (q (q (q (q (q (q (w 0x20244ce89c90372 0xb640d4810b0c26 0x3cc088811d0246 0x8e400282e301ce) (w 0x3862f984390026 0x1174073c2790f39 0x1fac0dc40f381c2 0x140798ae3055a)) (q (w 0x3ce07084550026 0x30408480bd0021 0x5ac0734109845a 0x3cc001860d160e) (w 0x4c070845d0212 0x9e440a40e7800a 0xb3c49440f3971e 0x1cc402981d5059a))) (q (q (w 0x136c103851d042a 0x205429f81a510f2 0x10e4079887704f2 0x127c42a887b0be6) (w 0x31405f86d481e7 0x1f0c0798ae310e6 0xc5a079cae3055a 0x426307840f043a)) (q (w 0x42e225845d1606 0x9e43ce803d0cd5 0x3cc3cd87a50216 0x115422e844d01ce) (w 0x4c00280e108b2 0x44c016806a81c3 0x384552802d911e 0x6945b7406b8026)))) (q (q (q (w 0x1dd2070c5190ef6 0x127c073c7870186 0x17cc171813b00aa 0x1e1422a84330f1e) (w 0x3ce009877315c6 0x3840018b8f1585 0x4c3b982ad01e6 0x127c24c80e681e7)) (q (w 0x19b406c834e81cf 0x3b446488d50df6 0xa3c398872f0e72 0x10b452086170536) (w 0x3b622e861b0be6 0x3b4085c19d0f0d 0xc0f48ac30223 0x1de418482e30a72))) (q (q (w 0x4c07380f30f1e 0x4740708110823b 0xb8c3c780f301ce 0x2902070c3090026) (w 0x19a073c05314de 0x11543fa40678a7e 0x8a40fa897d0022 0x3ce05680b70166)) (q (w 0x21dc40a895d0675 0x2d0426083e10dee 0x115422e87a48223 0x78c0438872823b) (w 0x47446581110f8a 0xa7449f88b70c1a 0x19d430d85f30472 0x1cc22583488223))))) (q (q (q (q (w 0xa2c2f9842d08d6 0x33c08886fd00e7 0x2cc05d81190286 0x3ca067c0ad016e) (w 0x10b4039875f007e 0x2b405b82ad0dfa 0x22dc079403f8166 0x5ea039c239053a)) (q (w 0x25fc08180e9037a 0x21f404e877104b6 0x19c067803f00e6 0x38405d80b3015a) (w 0x140358309054a 0xfe00982390036 0x2442033c2791031 0x15428c8acd034a))) (q (q (w 0x1ae306860f10ea 0x2c6c02b86bb10e9 0x1bc4e5825f0516 0x1ac3f982390e5a) (w 0x1fcc1e680290f12 0x2fc39640738472 0xf3401480731106 0x1cb2014c7f30472)) (q (w 0x5c401e825b00de 0x1ce155853f12e6 0x1bc441806b04bd 0x19a035c239017e) (w 0xa63c4802900e6 0x19e010898300cd 0x1ae135806b0e5a 0x1f8c520844b0ec5)))) (q (q (q (w 0xbc0294073951e 0x244426d80e70c2e 0x14fc0f48baf039a 0x19c396806f00e6) (w 0x8e435c87c70952 0x224c2f9889510ba 0x7bc14f8a610862 0x15c43a87f31392)) (q (w 0xa2c00982ad0f52 0x9ac441806b0f12 0x17442ef86150c26 0x20443c480130052) (w 0x6c002803f1136 0x112429981e68053 0xdb42cc402f87a6 0x7ac1ac8533006e))) (q (q (w 0x54c5fc83dd0b76 0xbc1c88b670616 0x3fc3c0817b0ada 0x99417f8ad515ae) (w 0x2aac09580270082 0x182403c82af1562 0x4c01482090cb2 0x1e12013c01b000a)) (q (w 0x9a014c4390866 0x2e4c0a9402f982e 0x63402183531006 0xd6c3f883dd03c2) (w 0x15b4017853f0f62 0x196400d869d14c2 0xb5c16c82d3000a 0xfe0d38c16806f)))))) (q (q (q (q (q (w 0xb5c01f84f1006d 0x221a01bc027000a 0x954441404187aa 0x9c4988c1680af) (w 0xde01b80050cb2 0x2a2033c0851109 0x2c4406180bd06e6 0xf407d81530a2e)) (q (w 0x16441a88be1045e 0x14fc3d881851846 0x13c4151821f005e 0x91400d8037056a) (w 0xfc0028659004e 0x23e2017c027000a 0x1abc168403f88b2 0xb5c526406b836e))) (q (q (w 0x1dd409b877280e7 0x130c262849b08ba 0x17f437a40798232 0x230446489aa810b) (w 0x4e2054c5550bf6 0x2242fe83e1084e 0x243c04a40cf85be 0x3861f68414812b)) (q (w 0x59a073ca8b062d 0x2112074c00f0016 0x3a2079c84305be 0x8ac57f40e987a2) (w 0x208446b886e81f7 0x44623c83a281ff 0x48e46388d504d1 0xf84213845507f9)))) (q (q (q (w 0x4e615680128257 0x290209dc51b070d 0x21e2198455010e 0x4a051c0a30025) (w 0x8f4009409d813a 0x5ae0b8801282a7 0x4a0b8c25d0025 0x97c00941a784c2)) (q (w 0x6e615580128353 0x4a050c0a10025 0x96c00941cd84c6 0x29612280a483af) (w 0x4a04bc0970025 0x26c00940938126 0x76630480128137 0x4a0f1c60f0025))) (q (q (w 0x8e400941e78c1a 0x7be11d801283d7 0x5f20bac1750025 0xae4009417d848a) (w 0x81e4768012840b 0x4a104c6a30025 0x26bc009419f833e 0x87e3928012842b)) (q (w 0x4a117c9a50025 0x2ae400942398fc6 0x8f655580128477 0x4a120cab10025) (w 0x28940094253927e 0x976527801284b7 0x4a12fc2870025 0x252c00942618ffe))))) (q (q (q (q (w 0x99612286e484c7 0x4a134cb730025 0x1d3c009426b96da 0xa1e38780128503) (w 0x2d42144c87d0025 0x2eec0094293848a 0xa8e4e28012853f 0x4a153cb8f0025)) (q (w 0x272c00942ab958e 0xabe1228a46855b 0x4a14ec29d0025 0x91457642b1865a) (w 0x3c60788012856b 0x4a15bc6410025 0xc940094235846a 0xb0e12285168573))) (q (q (w 0x4a10cc2190025 0xaec009421d843a 0xb461de80128577 0x4a16ac30b0025) (w 0x694009417782ee 0x9fe122827e834b 0x1a141c2830025 0xc0094007848a)) (q (w 0xb6e1f980128007 0x4a06fc0df0025 0xb400941e983d2 0x7f60fe8012805b) (w 0xd1a084c1090025 0x6fc0094245848a 0x4e5418012837f 0x3de1f780f7062d)))) (q (q (q (w 0xbae43984370581 0x2ffa17bc59b0035 0x17dc293805b063a 0x22fc39888c111f6) (w 0x16142c186530b8a 0xc1639788d50caa 0x147400d80f50c2d 0x1464564430b8bee)) (q (w 0x692187c1e9054e 0xc2c0d2c8870a6e 0xbec08a830f110a 0x5340a4821308c2) (w 0x21cc42c87ef1112 0xc2e02e811305d6 0x22140fe89a31539 0xc3e44687ef061e))) (q (q (w 0xc7626d857d06f5 0x258436486bf034a 0x155430b872f0742 0x4e4153888503fa) (w 0x1184228845f0426 0xaac446861b061e 0x17dc42c87ef1112 0x17408982eb10e6)) (q (w 0x2520d2c2fb0616 0x15541d08343136a 0x235439888c90c36 0x25639b87230e5e) (w 0x6960d282290229 0xbae06080bd0df9 0xc2e29b818d02b9 0x3fc2be841b11d1)))))))) (q (q (q (q (q (q (w 0x3a61e380e8861f 0x39c1ab80070629 0x234c1958a4b07de 0x1d400d431f87ca) (w 0x1caa190c0bf018a 0x31437482770176 0x2562192c0bf0642 0x2142196c65d045a)) (q (w 0xb7c044432f800a 0x17f414c8a168113 0x159c29c84f685bf 0x69444143298652) (w 0x94a19cc3f708aa 0x86219ec0a10c16 0x2d2c577802b1756 0x974596881f0dfa))) (q (q (w 0xcf409c80630656 0x86642287ef0142 0x15f41e1820f1425 0x70410c420f8a46) (w 0xac60f182b08433 0xc5219ec09f103d 0x56c5a58359067e 0x14bc2a7832b165a)) (q (w 0xfac195836106b2 0xd06596815b1696 0x2a9a1a1c38d0919 0x23fc1ae838f0756) (w 0x17a4195860b0a7a 0x2cb40ad8b4b07da 0xd1e60b83458682 0x17cc14480e50725)))) (q (q (q (w 0xee400081590686 0xd7428c82190896 0x9741c68aa70756 0xd040738345068e) (w 0x17b41f683eb1696 0x396596832b02b6 0x67c60b853d0705 0x2cb40b380e78076)) (q (w 0xc5210cc32b01ca 0xee1b083570076 0x39a12ec26f1089 0xaba073c32b01ca) (w 0xc641ae848d0086 0xf64073831506e6 0x86429c803b071a 0x3940cf833d11a6))) (q (q (w 0xee195815b165a 0x12344b68565038d 0xfb4161881e8087 0xe341ec83c90086) (w 0x14e401d832b06ae 0xc3430982be81cb 0x12341f68443103e 0xdbc1a58a63039e)) (q (w 0x39430584170002 0xec16140e78972 0xec07381150322 0x39c01d892e81cf) (w 0x18632e8060822b 0x18426a814f0089 0xf6401d832b165e 0x2d4036865d0f06))))) (q (q (q (q (w 0x11d418a8273001e 0xcac0ad811507ca 0x24ba022c0e50076 0xec0738045064a) (w 0xca43c1848c808b 0x2c4412285e9007a 0x114003827f103e 0x14e401d832b0c16)) (q (w 0x10341f780a4800f 0xcac30580070816 0x266c00540078076 0x99418b8329007a) (w 0x102c1d185e907da 0x14e4195860b02b6 0xf240474045800e 0xfbc5538265062e))) (q (q (w 0x18629c832b02b6 0x1b600583c90385 0x18440f80990f9d 0x1204238806d0076) (w 0xcac29c8007008a 0x2a9c036836c800f 0x28c4c5881f01c2 0xb4429c860b02b6)) (q (w 0x10a022c32b000e 0xc5c1ab82bb07b2 0x56c18a836706da 0xcac00382d10a72) (w 0xf4c0124043808a 0x14e4195804300da 0xb440ad8bf88087 0xd72022c32b000e)))) (q (q (q (w 0x10c1b980450042 0x14e400382d102b6 0xfb455340078656 0x15340cb404387de) (w 0x1862f9862e808b 0x2a4a036c09b034d 0x235419b408f80de 0x29624c80ec8133)) (q (w 0x1a5205ac49f1141 0x1fc0e640e1803e 0x39e0508b9e81cb 0x4a076c7fd1455) (w 0xb743ba87c10896 0x43ca8779043e 0x1e140f181eb042a 0x4e3bf826f00aa))) (q (q (w 0xb2c1cf885b0f11 0xac01087730eea 0xa0c05187950182 0x1dfc13780450002) (w 0x2f543ba402b8bea 0x14645b784551786 0x10a402a83e10f12 0x4563bc80890046)) (q (w 0x9bc05180cb0055 0xae00087950efe 0x4543c281e30352 0x114153878b03d6) (w 0x702065c77f04de 0x1dfc065814f833a 0x11408a814e8197 0x40a741158efe)))))) (q (q (q (w 0x1f042258108832f 0x1e542fa828b0ef2 0x1e1c01580cb032e 0x2f43ba878b033a) (w 0x9bc08a87850e56 0x14fc0c341098efe 0x61e0f5877904b6 0x2f8c3e0844b081d)) (q (w 0x843ba8187043e 0xac08480c10316 0x65c3ca819d0f0e 0x17d408a878503c6) (w 0x9bc0f580450f16 0xae065828b0efe 0x1bc395818b16e9 0xac13481750a76))) (w 0xae3bf826f008a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980287575),(1,15504023604),(2,16107708528),(3,16175112405),(5,119860593524871),(7,119860593524883),(8,85771705958428),(9,34896129584936982433365674679956111384),(10,500914421684389411279827512961182669799440),(12,1843241),(13,15101075568),(14,129665559258870089339551829),(17,15100207189),(18,127557309071495),(19,12952928308),(20,116558433886297),(21,132504037294104),(22,1135024766794563636),(23,16980123760),(24,1376296),(25,4612122915425703157785),(26,1085494518889906311),(27,139101174464624),(29,15369674905),(31,309518561313305554164122075180),(32,139103657705574),(33,117112150016204),(34,12886278296),(35,1135037413527888044),(36,10939588632),(37,5756068766864311230488),(40,869298643609600052),(41,563007134334910526),(42,6980034645),(43,139103255052384),(44,1031445275242373267),(45,520010609654045720836650860347833543065631),(46,16980385985),(47,4237311747681774479715133414076786582412017710),(48,1711436586065690716),(49,139101174472756),(50,14020088513050675093573),(51,139103523487844),(52,9335137994714264248482),(53,32038895686787773401235486),(54,9002970472558433034292),(56,132506252222623),(57,127006546477231),(58,9798991985),(59,846764701413171340),(60,58489946718252439623320052873583788056),(61,1013427578130858008),(62,117661971980313),(64,9298113844446847803421),(65,127008962273404),(66,37783101264015368273960980),(67,4612154446120653176863),(68,8322211925),(71,15369674899),(72,1080990919531315369),(73,84122639949876),(74,62642404882371106219488308550749929525),(75,86321663205428),(76,15237573616966830923863),(77,117107988783156),(78,86321931657268),(80,117108257234996),(81,117108525670452),(82,2535563675180437673791798980804637),(84,126035128889807458127020068),(87,33249297399069381186805789),(90,210013230948383),(92,13578406981846893895725),(99,115465624150917801633890374),(102,117110941655092),(103,1531277205459083284),(104,959354692097482888),(105,14020088513050473963580),(106,4612122915425703165972),(108,7708187196958725059795520710180941),(109,15237519568823500128294),(110,132506654629974),(111,117108995465268),(112,32039153918680209994088487),(113,9334921798841399500947),(114,9002857882567747993621),(115,990909026882756660),(116,131956496613585),(118,4501514517374651056198),(119,5192920853160968421677524556570796),(120,127006345076788),(121,1139528367697559616),(122,113945870693662265891635229),(123,1040448626072297634),(124,1139528366354497600),(125,9445602263832808628369),(126,12986944727638819987481),(127,4612194981816908365884),(131,1022658462396072986221040287822),(133,10201251864),(134,1720437186371412047),(135,1540285504292577311),(136,1099002018432000147),(137,138552828133500),(139,1761393),(141,107598678099293235598630948),(142,954848891298914397),(145,1022576255255867242151963975762),(149,102763306875732796166021188),(150,309521886338924840862033125405),(151,7748189982017836973216184903639070),(152,309517050192924524573888847897),(153,127557778931874),(154,725165861937610782),(156,106115556941876),(157,13134644792563942072388),(158,118207701729304),(159,77380587377115861690359832),(165,127006345150599),(167,83568655605784),(168,633898146602654646519524098222),(169,12013690932),(170,37782510954694208404062237),(171,15238051027663786278999),(172,16912687228),(173,15369674915),(174,74357793388417197140197542),(175,1031445275242471588),(179,16107323526),(181,95119098552372),(183,10773132750418941878276),(184,1098981675118133300),(186,125905424130100),(187,1031430430359044148),(188,58337681351883070110957725),(189,125355869667493),(190,125355869642805),(192,4612122915975593631776),(193,1324083581899038726),(196,1080990364607520792),(199,116561118134297),(200,125908511531156),(202,12987016787981905371153),(203,1139527813914173464),(204,131949717749847),(206,14429650968),(208,1035953271506542656),(209,3449191),(210,1013427578131193942),(211,1098976176620339252),(212,1098981675118002228),(215,1139528367697231896),(219,1769972931565568044),(220,106115557072948),(223,1013427027905290292),(224,14362001473),(226,1720442135448510495),(228,12886237208),(229,102266259734690),(233,16107593862),(234,126035128903318257009442861),(235,103365100077108),(236,16980549684),(237,208915598770236),(238,105016045478050),(239,116558232887380),(240,1044962120096358536),(241,16443416628),(243,16443547700),(244,8560320680630114598964),(245,1466420),(247,12550823988),(250,14228332628),(252,1062975420436390052),(254,1080989267847356468),(255,14020088505353087230043),(256,16107380870),(257,1966295),(258,139100905906228),(259,990909030103982132),(260,134153036398644),(262,1966233),(263,34155954870293303415611409),(264,2292184664666116030829683314130976),(265,1013427578130890780),(266,1098976177224319028),(270,120960574447668),(271,623995531359238160629116338228),(274,869296994543485073),(275,1035951623716372582),(276,1253462),(279,1139514621251829812),(280,963875880353570880),(281,13208337187768711503919),(282,604168542015505107841442095156),(283,12885426206),(284,9003038026553112035380),(285,134698496589876),(286,139101174136884),(288,139101174267956),(296,309519165776233357734404456468),(297,134153036267572),(298,139103254085719),(299,1697925786579542076),(300,124830151204883443418333271),(301,7859114711802325475380),(302,117660629778485),(303,77378373745313420347080756),(304,689132665597231156),(305,8117436673482284015668),(307,127558852821127),(308,125905423990836),(309,125905088446516),(320,8265100717856723771444),(321,959348643239198744),(322,1085495067840979080),(323,44734867520721996256837684),(324,8449478078354129362996),(329,702645110458195989),(334,959370086669557812),(335,5608481308422950846488),(336,869298643609600157),(337,7121226928957875716148),(338,16912449560),(339,125906699231284),(340,77380587539282836839481501),(341,8892344059557907267636),(342,73752740007113499922038812),(344,7859182267996497584180),(345,9445602263833949544608),(346,71637415128334463239766069),(347,77380587593326032367927348),(348,117108928356404),(350,1720435537103675423),(352,14362001432),(353,85772108734517),(356,1819512527936544812),(362,117110606028852),(365,1013430326977044532),(366,105014904504479),(367,14020088513048594522141),(368,2150170653798176453410861072367660),(370,13245325257006199382081),(371,2535561198998127652642737797734432),(372,37782141889192951520952351),(373,14362599510),(374,309512818362206001125912772628),(376,210015110283311),(379,16175079617),(380,131956832239721),(381,1843368),(385,127556302217379),(386,34437892466009623975075872260158730984833849663519),(388,548888),(389,9076879075184429351081),(391,7261412157273111147648739443400764),(392,1135032458006954051),(393,108312768168070),(394,109412279795846),(396,15234908294),(398,886463599752063460756744224846),(399,4706086072595375122592780919177269),(400,15101255873),(401,127008962273384),(402,1843415),(406,1085497267669442729),(407,16107044928),(409,206715770151000),(410,4612208496464282501208),(412,7896075727001489162325),(413,206714964738089),(426,9335151509363181977757),(438,113810326306950),(442,8892375584755768672420),(446,115465033909141841289822287),(450,116558702747783),(458,1013427027301343385),(464,13909394532861196697679),(468,114852565098911131977089069),(470,1035944473802907732),(471,35063018201415896829460567),(474,5192920853160968408155732638793927),(475,92368775725081),(480,125908847091925),(482,831929559901757939104627564577),(486,9076667376861260857506),(487,1013427578131185728),(498,125909182669013),(511,12544200349672429617172),(547,73752776990681340564414612),(580,106390084249006641569308697),(584,58337681405932862709162129),(586,1720443784515035223),(605,12885426200),(614,9482639885309171630216),(623,1720443782971269151),(630,107599010140684363212816420),(632,1139516821281816738),(640,1071984270166614182),(650,130857387614377),(678,1376281),(700,1135037413527748780),(708,33551491928950896100589612),(730,9003096605238333579428),(743,15385134060406556999730),(782,126035128804232467466305562),(798,2292184663456931943283924251574304),(804,1153060608667254972),(820,1751958533056086060),(822,208915598770268),(823,105015844151461),(824,126035128817741066922393660),(825,633901471333153050184327233708),(826,117658348167263),(829,106389641527148872540086289),(835,1153054010859307228),(839,3350823),(841,14499618272979467206722),(846,106115691282594),(853,87971199082632),(854,11275534389),(858,1612345298226036774),(859,4612194981816908103728),(862,9335137994716478775460),(865,3318097),(868,14610298737421724516418),(872,125354124558436),(874,116558031536212),(884,105562915258432),(885,138548264091772),(887,114852565098911131977130029),(893,3514721),(894,117657543163990),(895,9445872506201683009693),(896,954849988797194324),(898,37783433336941040001228877),(901,3121511),(904,3481959),(913,3481969),(916,15237560107816880586802),(917,83572682702872),(918,123155101302880),(946,12886155328),(947,9335137996365948010660),(957,1026913084218613784),(960,125359158239381),(968,135252682260627),(992,37783211921961261162004511),(999,83572682702901),(1011,13221773465),(1026,1612349146651205670),(1032,15033639008),(1040,1720443784716410974),(1071,15302557813),(1074,127554221711496),(1079,1711436585461653564),(1080,1080989269122424916),(1112,210013029638203),(1115,123159665344601),(1116,210015110283326),(1117,1540282755513507925),(1118,7708157486397560813708492415868996),(1120,3416421),(1123,3383639),(1124,3416445),(1130,3383679),(1131,3137917),(1133,117658012532766),(1139,869299742987010207),(1140,13208364209916567396422),(1144,1080990919531282601),(1147,302091525540503080380547072032),(1149,3416405),(1154,210015110414430),(1156,1540281106246066207),(1160,1035953273654026336),(1162,309521886228302928163606331430),(1164,869296994543542434),(1166,127554691555352),(1172,262470492037476332793191841836),(1173,14020088513050473963612),(1186,1080989265095893016),(1190,129660873218382780596396061),(1191,9297843613625530097688),(1195,1720443782971244575),(1198,3449209),(1200,3383655),(1208,12987016787981636984849),(1214,86871217586206),(1215,125355601207437),(1220,1711436584387518493),(1232,623995533130310267332200071364),(1235,4612122919272450531357),(1242,115465993126336620609208367),(1245,9445602257235269116061),(1247,1080990919531421865),(1249,7121298999746992775313),(1257,864776896871931929),(1259,9335137974922853712048),(1266,1040437078246555688),(1275,122609909473438),(1286,1720442135448969310),(1287,4612194981816907989030),(1295,869298092913451057),(1300,105563384627264),(1302,9445602257235269124253),(1308,9445746381769663594653),(1312,563007134200692796),(1318,127006345150639),(1325,10268778536),(1328,1085473625552068770),(1336,210013231210558),(1337,123314603042287727034376258),(1338,1657386792460812336),(1341,2352999702804366491168060356165652),(1348,13577871053491706593360),(1351,1035951070872674400),(1352,118210385412126),(1356,76171182081789450612244640),(1358,1711436585461653596),(1367,107598678076773038438522948),(1373,33249039131139350811099168),(1378,108312969494662),(1381,210014103388219),(1401,309520072249196622818757050399),(1422,14094852763865703964703),(1425,119859250970779),(1427,1085495068646211720),(1442,309516445471746786130017910813),(1444,1860039978324254802),(1451,87971199090823),(1463,1035953268822188056),(1464,36875816589985437895344160),(1466,1044928033423917191),(1472,127006345150630),(1480,12986944728738600509472),(1484,761191909103435792),(1487,990909026882756756),(1488,15033171992),(1489,9335047910074916995096),(1492,15033172033),(1494,8523188488507164344344),(1509,1720443784716410942),(1512,9335097462319832473769),(1531,1112516666678870180),(1546,1080956279747059736),(1547,1376309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691014 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x624037c055029d 0x9bc0f580450122 0x2463bf87850056 0x1dfc048894500dd) (w 0x2512037c7850056 0xc3a048c1890006 0x69c0b480a90e1a 0x6a414582690f16)) (q (w 0x4a065c1eb03c6 0x32c3c680f101ee 0x1cc40ce87870c2e 0x5a42fa87950152) (w 0x69c3c5828b032e 0x7ac3bc82690352 0x78c01580910f26 0x1143bf826f00de))) (q (q (w 0x21bc46b84de8027 0xc060878b0eea 0x185a054c0c50f0e 0x17cc07a82e5061e) (w 0x14f45ba40cb852a 0x1e34065878b02ea 0x43ca82950152 0x62c06287730f0e)) (q (w 0x1bc00982830146 0x9bc01587930122 0x1dfc3c78309008a 0x40c887868027) (w 0xbd45918104808b 0x15cc30283550c92 0x2fc062836c80df 0xb4c0d7806f1746)))) (q (q (q (w 0x1de4278869d05b2 0x10cc53d406f85ae 0x1dcc14984570242 0xb143c2860300de) (w 0x1dd402e8789093e 0x1143bc817705b2 0x41e08786808b 0x2f4460a406f8906)) (q (w 0x1d544ae86170a32 0x2462f186190ca6 0x4040f681730d59 0x1bc01480910c96) (w 0xb1417986590bf2 0x1e2424f82d709e2 0x5dc16c877500ba 0x1de434e85730c0a))) (q (q (w 0x4fc5b8406f808a 0x186402e87890052 0x1bfc15486450896 0xb5c27882c500de) (w 0x1dd402e8789093e 0x1a742b9860505b2 0x5dc02282c30ef2 0x80c3c340458ef2)) (q (w 0x5a4120406f8002 0x2d4538805b060a 0x1cc439788c111aa 0xc243c989450666) (w 0x1e2c300849f0f1e 0xda02dc05d0f12 0x1e24014805b0b36 0x1ba01bc78500ba))))) (q (q (q (q (w 0x11401b802f0b36 0x1de416b82c509e2 0xac201bc2d90eea 0x28e4025404583d6) (w 0x6c06982fb008a 0x1e1c4ab87531192 0x1de434e82c5064a 0x1e2c30d82d90eea)) (q (w 0x16fa025c0370f2a 0x2dbc1dc818d056a 0x14c03c8519128a 0x22e43ac86fb085a) (w 0x1de44d38773145a 0xb4c48c80450216 0x1e2424f87790d3a 0xb1416c87750096))) (q (q (w 0x4f202dc0370f2a 0x1ab43c3805105aa 0x16c018833b085a 0x127c45c875512ba) (w 0xb143bc804b0f12 0x1e5416c877505ae 0x1da025c78b006e 0x1dcc5d6837503ca)) (q (w 0x1dec5b789a7031a 0x197c30b80270a32 0x17ec25c842d0666 0xc2a02dc78b0f2a) (w 0x13a43c684d90c26 0xbec022824d0236 0x6c4a2855501a6 0x186c02d87890cba)))) (q (q (q (w 0x25743ca878b0bf6 0x1d4c3aa88c11192 0x42c3ca84a912ae 0x1a7417782f305ea) (w 0x12c16282d70ef2 0x11616c8775006e 0x12e00388f10d59 0x15a417d853b02a1)) (q (w 0x16e3bc865d14c2 0x57c2a9844b00c1 0x232417d817303f2 0x16c3c98bcb0ea6) (w 0x5dc025878d0c36 0x1a7401b8795008a 0xb1416b82d30ef2 0x7e41e18a8880b7))) (q (q (w 0x62432f80fb0eba 0x127c45c87570e46 0x1e4c2be87950f12 0x2a62030c1730f1a) (w 0x83c3ae8225028e 0x1de43c980610062 0x1e2424f89a70ee6 0xa84003878d0f2a)) (q (w 0x1e2424f89a70ee6 0x1140bb804b00b6 0x1a7416982d7058a 0x1e5416c87750ef2) (w 0x1343ae4045806e 0x5cc09282a103da 0x269c60b8b710ee6 0x1de453085690052)))))) (q (q (q (q (q (w 0x1e1422a849f0c36 0x305c4df81888097 0x12c3c28309010e 0xdc3ca804502ee) (w 0x1de434e82d90eea 0x12e16282d705a6 0x12c3c4832100f5 0x117c54e404b808a)) (q (w 0x13639880951192 0x19443c6857b0a29 0x13b202dc61b1796 0x2a7406983f9049a) (w 0x16c3a988c11192 0x64018804d0c2e 0x17f430d878f0612 0x16a026c0230f0e))) (q (q (w 0x1184495874111aa 0x5ac06282a3053e 0x13417d861b0ef2 0x1e1c17b8793128a) (w 0x1363c587850046 0x2dbc0928b9903c1 0x21c5b885190ef6 0x1e2424f84550052)) (q (w 0x1143c2804b009a 0x1dd401b87950c36 0xc2416b82d90d3a 0x4c014c2c50ef2) (w 0x1161538030806f 0x1ed2025c44b0f81 0x22f2026c11d0102 0xc202dc8fb1192)))) (q (q (q (w 0x4e40eb4061836a 0x1de0ba803080df 0x1ba024c0490ff5 0x54c0d3406f813a) (w 0x7bc33740798126 0x1bc14483070602 0x8f40ac406f8286 0x24609580888103)) (q (w 0x1b4436a852900a9 0x21fc0268286812b 0x152026c87510ee 0x105c45b804d03fa) (w 0x7ac129829d03ce 0x136040862b0452 0x25fc1cc80fb009d 0x97c0de82630206))) (q (q (w 0x50c0eb806f0566 0x13611e804d0cbe 0x1340a68b570401 0x13e2cd8026809b) (w 0xae43f5404d809a 0x206295805480df 0x146454781e91221 0x14403987f300aa)) (q (w 0x13411487f310ea 0x13c0fe409d83d6 0x56414582691482 0x2902027c04d00c6) (w 0x1bc0288073075a 0x10b402781eb0516 0x18c0ac811d0452 0x9a054c04d0272))))) (q (q (q (q (w 0x13c01880a90102 0x8a404e811d085a 0x13403181590272 0x78c01d8238809b) (w 0x1360f5804d0502 0x8c03782ab0419 0x136026814d0452 0x212027c0b700e9)) (q (w 0x24c027406f884e 0x149402a404d809a 0x1360268026809f 0xcca040c52100a9) (w 0xe4018409d81ea 0x2a604f84468073 0x2b2a065c1b10061 0x8c3c240d384fa))) (q (q (w 0x1f9c1ca81f481e3 0x3de05680b70022 0x46008811f12f9 0x2b400840938126) (w 0x24a008c11916ae 0x2cc00880a1070a 0x8a401180f68023 0x3ac17180c90392)) (q (w 0x49c4be40118022 0x2cc05b80ad0e5a 0x9dc00940118022 0x44075c2e30127) (w 0x9dc18186e88023 0x9e402440f78a9a 0x14ec29680fb8062 0xbea080c31302ce)))) (q (q (q (w 0x40608083130606 0x4042bc832d05f5 0xc4c0dd816700ba 0x9dc0e44101864e) (w 0x40618981010fbe 0x1bf408080230da9 0x14fc07b4101864a 0x12413c80310207)) (q (w 0x416189816701ba 0x146401880f71239 0x1b541898055012a 0x14d41814095820a) (w 0xae2082c0490392 0x59c3bc8105182e 0xedc04ac0950626 0x40c0b341098336))) (q (q (w 0x42401880950626 0xc407b8104812b 0x2540ad831281ef 0xf845a486d68207) (w 0x14943fd80dd0122 0x1b5407b84330bfa 0x1cb4189831b0206 0x14643b386eb0202)) (q (w 0x59c18c8ac5012a 0xffc14580e48123 0x37622a88fb0ce2 0x154c04585b50091) (w 0x23ec02d80dd07fe 0x59422a86170e62 0x3ea02dc5f70866 0x59c40580830d7a))))))) (q (q (q (q (q (q (w 0xc4c04a8ac50632 0x22c19180488107 0x79c39888fb07fe 0x20c22a805b0c2e) (w 0x59c36a84330bee 0x4043968ac50636 0x56c18980950122 0xc202dc0950626)) (q (w 0xf6407440838a7e 0x24612180e28117 0x22204ac0c305d5 0x17ec37740d581aa) (w 0xce019808881bb 0xcd2071c1eb0799 0xa4411a40e58be6 0x3de2fa81d481d3))) (q (q (w 0xb9a07dc2730261 0x6040444101884e 0x41629083ae8207 0x2532084c51b0639) (w 0xb7c3a583e1084e 0xc208ac0890c36 0x88c018411d8442 0x4860b58030823f)) (q (w 0xc2092c2170061 0x8b401841278456 0x4c629d80308257 0xc209ec53d0061) (w 0x14dc018413f8a6a 0x53e10d8030828f 0xc201ec03d0061 0x6340184151830a)))) (q (q (q (w 0x56e0b9803082b3 0xc20afc18b0061 0x6ac0184165835a 0xc60d9803082d7) (w 0xc20b9c19b02f5 0x13437441758256 0xd720bbc27104ea 0x9c374417b94b6)) (q (w 0x1cac03a827704e6 0x16c041817b00eb 0x210a02dc31502ce 0x5920bdc8490076) (w 0x5840b18049027e 0x1a740bc40498192 0x12402d41618286 0x72402d404982ce))) (q (q (w 0x1ba413a804d0192 0x4ac024405b809a 0x5dc02d826f0dd2 0x16e3e7804982ce) (w 0x214a024c04900e9 0x1d61398277005a 0x214a05fc0bf0091 0x296c018416384de)) (q (w 0x1d6438980c682cf 0x296c041835e82ef 0x2de05b804882f3 0x43c241818d56) (w 0x5640ab41858f2a 0x60401c804882af 0x2c40558048830f 0x26d416680e08157))))) (q (q (q (q (w 0x1d4c28385091796 0x186c2be870d0e3e 0x92412382508163 0x1d4c20c85ce8317) (w 0x17ec30d882101da 0x45c01340ed89b6 0x9cc42384311106 0x6461388a5a831b)) (q (w 0x65e0c680bb0f11 0x1e2442381910099 0x4740be4191831a 0x51c0ac80310196) (w 0x3fc125818a82fb 0x20c43240ed81da 0x5f444980ed1132 0x15c44d804d0fe6))) (q (q (w 0x2cc3e384a91122 0x220c45b803b0322 0x211c0c68789032e 0x6343c4804d04e2) (w 0x2b405b40ed908e 0x1e2413b80ec816f 0x47c0b240ed816e 0x47e03b826a81ff)) (q (w 0x62e0ac813f0061 0x63613681dd02c9 0x23a4482823305c1 0x186c26d85890ca2) (w 0x15840b684e88323 0x544071416d8bfe 0x5d20cbc1b900a2 0x66e01e808302be)))) (q (q (q (w 0x2e005800f0091 0x61a007c05d1085 0x5360a68187815a 0x82201cc03900b5) (w 0x9cc009405b8242 0x764102805a833f 0x69e118884280b7 0x33a0a2c145030d)) (q (w 0x49c4e140cf849e 0x61e01181a4824f 0x6ae424804d0f15 0x9c413c804d0f09) (w 0x340048048835b 0x20c52d82848013 0x56e0ad8060801b 0x6be423845510a5))) (q (q (w 0x253c3c241b19086 0x36c07081768367 0x1bec311855903e6 0x84431e8abb0de6) (w 0x146c2be84c311ee 0x31405f4177893e 0x6d600481ca817f 0x26ea0ddc00911cd)) (q (w 0x2402841bd8012 0x70e00482a080a3 0x21920e3c009045d 0x2412d41c98012) (w 0x73600484908397 0xb720e7c0090d39 0x245cf41d58012 0x76600482b683af)))))) (q (q (q (q (q (w 0x38a034c00900d1 0x2409940e38012 0x776004831e8267 0x39a054c0090151) (w 0x240b040e78012 0x65e004819682c3 0x56a004c0090319 0x6ec180415b827a)) (q (w 0x6360de8137023a 0x57416b81d31499 0x5640a384dd04ce 0x10bc12c415d8c26) (w 0x22e4178806a8377 0x128446388d51212 0x4dc0e182fc80d7 0x64c2808072826f))) (q (q (w 0xea20c9c1c30b1e 0x125405a8589052e 0x70a0e9c5ff0c36 0x6360de818d024a) (w 0x63208ec11d0369 0x35c30e418d8cbe 0x2b401c40d78946 0x2b65d488468073)) (q (w 0x6d605e80c10091 0x3b201ec03d0091 0x1c3c541bd885e 0x7861e284be8387) (w 0x2112020c0411159 0x3c44041e580ba 0x141c0708508801f 0x7960f2888e81c3)))) (q (q (q (w 0xbf411f81250239 0x6ea08ec2d904da 0x212c42389e5027e 0x7a612a889a8377) (w 0x176448805d1149 0x220a0f6c49f0579 0x3c43a41e583ca 0x16602c804883df)) (q (w 0x9b20f9c02f1089 0x400741f9839e 0x15e02b81e50046 0x4dc01e81510061) (w 0x2112018c2d9017a 0x47205ec8830036 0x2aba08ec1590c26 0x2112032c0650abe))) (q (q (w 0x10e40764137834a 0x129c086837c834b 0x42e139810a821b 0x122100c02905f9) (w 0x96201ac03d006a 0x1640ee420582b2 0x26840458475004a 0x137419583e50c16)) (q (w 0x42c20b807b0002 0x1cba012c273028e 0x2240c240598132 0x62401289448133) (w 0x9cc0cf801b0b36 0x5643c8803c830b 0x940eec17d0c26 0x67c00d859b006e))))) (q (q (q (q (w 0x1c2c187402584e6 0x6140edc55503b6 0x1e2400d80250f1a 0x9cc0858099033e) (w 0x6d40588774841b 0x93414b84e91182 0x136c0c2878f0bf2 0x6c2aa80250f1a)) (q (w 0x9cc0858099033e 0x83412b8616804b 0x67c00d85f9004a 0x1e240c2810b0132) (w 0x23c01e402584e6 0xcac1f2808b06c2 0x1ec012878b027a 0x9cc08584170f12))) (q (q (w 0x67c0ee8b6e804b 0x1d0201ec273006e 0x64c319878d0246 0x4643b982010516) (w 0xf8408a84990c36 0x1c3c281b30206 0x10b431585f9007a 0x67c0958083004a)) (q (w 0x1e139810b0132 0x185c39780830409 0x1c012842d0bf2 0xc43ba403d8216) (w 0x3643b9844d03a6 0x126430d89891482 0x67c09580830612 0x1543c281c30132)))) (q (q (q (w 0x1cbc46a87311192 0x1c30b87390df6 0x42c012842d0bf2 0xc6139803d0f1a) (w 0xa3439483e70321 0x186c01880d9048e 0x1e3426d816d0932 0x258446a86fb007a)) (q (w 0x1ce40e188c11192 0x185c3c287310e5e 0xc242fc800700aa 0x10b413980990f1e) (w 0x2512003c10b004a 0x9cc0cf818902ba 0x51c1024031800e 0x17e401886170e5e))) (q (q (w 0xf60858025085a 0x26401e80590f19 0x9421685f90c2e 0x42c01880070f26) (w 0x8a4003c27104e6 0xc605d8006804b 0x1c408814d0ec9 0x296c0be403d84de)) (q (w 0x1ee0a180d080b3 0x185c28c8a5b0391 0x10b42fc81570e5e 0x22e003803d0932) (w 0x22c514803b00b1 0x3ca02cc00704de 0x23e089808b84de 0x1b5c058c0cf0c65)))))))) (q (q (q (q (q (q (q (w 0x6c40ab80cf8e82 0x17e424c826f1086 0x186c01e84b9116e 0x22c12e80590226) (w 0x5d40ae405980b2 0x2324058408b82fa 0x2c622a85f911f6 0x1c52d81590115)) (q (w 0x1c05d8059028e 0x1c01c818080b3 0x112c04f81d68073 0x126c5a284c10f42) (w 0x10b430b87390df6 0x46400088530bf2 0x212a045c0070302 0x22c09a409f84de))) (q (q (w 0x12640aa81a10f42 0xec02c842d04de 0x1c01c811914b6 0x34604181c88117) (w 0x12045c08b0079 0x5543d6810501a2 0x296c03d80390232 0x534408842d0932)) (q (w 0x1c02c85f90116 0xe60008163000b 0x41445a8a5b01a1 0x534408842d0932) (w 0x400280410072 0x9402c85f9000e 0x9609180ce800b 0xa64176403987c2)))) (q (q (q (w 0x69c0d7803880f7 0x186c31585f91086 0x9bc24c842d0972 0xe60028059013e) (w 0xe4408826f079d 0x140478007000a 0x2c437088ba8073 0xf443c842d0932)) (q (w 0xf630d800500b2 0x22e003800503e9 0xf8402a84550049 0x17e421684990116) (w 0x2042012c03d0c36 0xe40038025029a 0x1264082802e804b 0x10404481ef085a))) (q (q (w 0xe417180250226 0x9602c80050bf2 0x324184808711b5 0x1ea01cc0071022) (w 0x5a40b087a7011a 0x5d4030815b02a2 0x1484442888d0256 0x296c01c85190a3a)) (q (w 0x4dc42288b70672 0x14439800704de 0xe602c8025110e 0x29ca01ec0b3000d) (w 0x188400f81830d1e 0x31c06d81ed002a 0x7cc2be867b141a 0xf43e28675016a))))) (q (q (q (q (w 0x258446a86fb0e46 0x185c39787390e6e 0x1c06483090bf2 0x44c02c88871112) (w 0x9bc09b88b703ca 0x1e01c8005004a 0x3cc0038521005d 0x221c01c811304de)) (q (w 0xc402c8005004a 0xec075400584e2 0x82430a8196800f 0x214c13c807500ee) (w 0xec0f38795000e 0x26c0244007800a 0x5600280c5023e 0xcac09e8bf70011))) (q (q (w 0x1402281eb00ee 0x1a403182fe803f 0x9600280290cb2 0x1c01d80130406) (w 0xbc13c8014805f 0x3e403b8240802b 0x543c381c104f2 0xec1fb80070002)) (q (w 0x140014007800a 0xf9c22980d6802b 0x140a9806c805f 0x156c231866c8063) (w 0x7e0af801e8073 0xee002811f0506 0xf616080bb0339 0xfdc270804d02f5)))) (q (q (q (w 0x2943b94059800a 0x4c3c680cd0a4a 0xc5d080590f1e 0xec01e82750032) (w 0xe00280070612 0x1e0af80210195 0xbc0e282cd00bd 0x232401c861b12ae)) (q (w 0xc400f80488043 0x79c001827900ee 0x1344224003800a 0x5c200fc0050f0e) (w 0x140d4402f800a 0xe600281b88063 0x26a01dc0050145 0x140b7403d800a))) (q (q (w 0x186002827a80b3 0x79a034c00503c5 0x140f5406d800a 0x18e002806280f7) (w 0x822045c005040d 0x14028408d800a 0x23e002821480a3 0x71a04dc005043d)) (q (w 0x1411d409f800a 0x2c6002823c8147 0x72a05ac0050481 0x1414340c7800a) (w 0x32e00282ac8193 0x872067c00503b1 0x1416a40d1800a 0x36e00280e281af)))))) (q (q (q (q (q (w 0xb206fc00501bd 0x140fe402d800a 0x9e002802681c7 0x292075c005037d) (w 0x1406640a5800a 0x3e600282da819b 0x98204bc005012d 0x140504103800a)) (q (w 0x42e00281388143 0x13203bc00500ed 0x14008404d800a 0x39e00280e68023) (w 0x1e208ac0050241 0x140224079800a 0x466002811e808b 0x65a02dc00500b5))) (q (q (w 0x140d5411f800a 0x40c0988006800b 0x1dc001887f0f0a 0x54400441038232) (w 0x122004c131013e 0x1b603b806d00f2 0x1b4009c2e30025 0x3545d04079818a)) (q (w 0xb0408c807f0046 0x1e6008810300f2 0x1e2081c3d90265 0x10d4076407984ee) (w 0x46404b80488243 0x1440a88164812f 0x210c09881238256 0x11403b800310fe)))) (q (q (q (w 0x24429413380f2 0x1dc03d811f10a2 0x2112004c079008a 0x2430a8113016a) (w 0x1e403b80030112 0x2bcc54840098266 0x1e8423085fd0516 0x274c09981210012)) (q (w 0x47c3bf8097108e 0x31403680450c2a 0x2144098810300f2 0x1e40228615023e) (w 0x1dfc4e980d48013 0x25c0918845108e 0x1dc098800700da 0x1e408c807f008a))) (q (q (w 0x1e419780090266 0x4c409183ce812f 0x1e402280770006 0x223203cc0970012) (w 0x2404b80790046 0x4f400340098266 0xb8c03b809300da 0x1b608b8008800f)) (q (w 0x1dc00180b501e5 0x5aa03cc06d000e 0x144092815103be 0x11403b80031086) (w 0x2e8203bc0070232 0x46403f801f00de 0x1e408980070012 0x1be03b800300da))))) (q (q (q (q (w 0x211419c85211481 0x2144494097910e 0x1bc09080970102 0x1fc022828b002a) (w 0x44c00380090232 0x1dc001806d00f2 0x240c383ce8013 0x1dc03680070006)) (q (w 0x1a004c275000f 0x13c3c640458032 0x1e12027c007002a 0x240018843009a) (w 0x24026876480db 0x149404382a480df 0x1dd43c98789004a 0x54037877f0f1a))) (q (q (w 0x1b41848009000e 0x961608117008a 0x1344258525034d 0x540018417009e) (w 0xe0368009000e 0xc16080c30049 0x1e13c80068007 0xa004c2cd1595)) (q (w 0x35c0244003800e 0x70405d8092800f 0x5405f8844802b 0x18c09589d6802b) (w 0x1f2454e87d2804b 0x1ce446486fb01fa 0x9a022c0030e62 0x22244428859013a)))) (q (q (q (w 0x41c364404f8006 0xeec1df872f089e 0x15f40bb8617015e 0xbe444687c509b6) (w 0x52c01280c1110e 0x18c02d8007039e 0x1e9c094804f111e 0x17d44448859019a)) (q (w 0xb8c00f8279110a 0x112036c00300f6 0x1e9c2cd8333031a 0x44c19c804f004e) (w 0x1b44398279110a 0x220c171801f034a 0x11600180bf002a 0x49c3e289710edd))) (q (q (w 0x944468063012a 0x1dba027c05b039e 0x19d40488195039a 0x1e9c00e80a708ae) (w 0xccc39c86fb009e 0x16c0e78025111a 0x21cc02280630162 0x220c0d2827900da)) (q (w 0xb8c05f801f110a 0x560018015009a 0x344021833f0091 0x3600681790116) (w 0x7d2005c3b50015 0xa9404480990002 0x20c0b3401d802a 0x960a8814f003f))))))) (q (q (q (q (q (q (w 0x2e42021c07b018e 0xb2401f86c303c2 0x232407b86fb01b2 0x1ce416385450b0e) (w 0x185c02980e50e62 0x186c24c851d09b6 0x15201fc5f3085a 0x10c43b40458202)) (q (w 0x1eac00880450f16 0x4b4184803f1146 0x186c21685f30932 0xdc136403f8006) (w 0x1e340ac861300f6 0x7425d803f016e 0x403a401d802a 0x2240c78037882e))) (q (q (w 0x19ca01fc015003a 0xec063808f029e 0x39404187a10af6 0x18ac24c851d01f6) (w 0x1a4426884900f6 0x53c07740438006 0x1e8401d80c7011e 0x6ec09f86f30912)) (q (w 0x126403480431096 0x1ec3158015037a 0x45407f40438006 0x1efc0ac8b8103aa) (w 0x69c01985190342 0x9dc42880431086 0x5400e841700f6 0xc01f862b0cc2)))) (q (q (q (w 0xce00082a4803b 0x4429403f802a 0x37c04781728087 0x9d43bf80a100f6) (w 0x9e40018069003a 0x14a40d34045803a 0x11413a80031092 0x9c00e8015082e)) (q (w 0xc03388a4803b 0x1060ab8040808b 0xde00a8037007d 0xfe20b81050081) (w 0x217c199872f04ea 0x11401b8843085a 0x5424c84170112 0x1e2a01bc003003a))) (q (q (w 0x12ea020c003016e 0x22c406c892901ba 0x7ec2a2886f03fe 0x39446488d50df6) (w 0x1cbc39c83a100a6 0x126419985270e62 0x15542fd83090c36 0x7400a8041085a)) (q (w 0x9dc4244041806e 0x43c07b40498006 0x22c406c8929025e 0x7ec2a2886f03fe) (w 0x232446388d50df6 0x1ce41d0805301ca 0xccc29387310e5e 0x186c31584990622))))) (q (q (q (q (w 0x13e00185550bf6 0x5402081bd0092 0xb201bc037003a 0xdc00a84170002) (w 0x29406687728003 0xc24002878f0a4e 0x106001804d05c6 0x38c06680a50f55)) (q (w 0xc1718861113e 0x5402081bd009e 0x401b801d0b36 0x1cbc0d6803e8003) (w 0x21dc24c885f0666 0x1e140de80030112 0x13400e80150112 0x32201fc001006e))) (q (q (w 0x6cc213808500fe 0x13417180050f0a 0x152020c0030c56 0x13c001887701c6) (w 0xfc02081bd0b36 0x5400e80370002 0x40f480148003 0xde00080ac803b)) (q (w 0x32c01b403f804e 0x185c07a87a90076 0x225442e80ed0a4e 0x7401f85fb00d2) (w 0x7600180011122 0x21d401f852700a9 0x540008891003a 0x24c42440018006)))) (q (q (q (w 0x2ec00084b900ba 0x11200ac003110a 0x1e2a00ac015082e 0x9dc00188850176) (w 0x6e00d8848803b 0x760018001003a 0xa5422587c10f91 0x2a43d580e70166)) (q (w 0x542f980050f16 0x4011887700d2 0x6a00ac003003a 0xc000801504ee) (w 0x14742fa8064802b 0x1a408880348037 0xde01e809a803b 0x12e405f81c10179))) (q (q (w 0xb4021403d8002 0x105c25c800f00ae 0x2c743e6400f8046 0x27dc343402d8a8a) (w 0x20c2df80470af2 0xfe001800107b2 0x66c01f8039000d 0x4ac00080710cba)) (q (w 0x1dd402687be8073 0x1dcc02687a0807f 0x1e3c026884c8083 0x2e00581788087) (w 0xb8c04980f901d6 0xc00c808307b2 0x296c266800c808b 0xac006c3d90142)))))) (q (q (q (q (q (w 0x64019862b008a 0x401e827705c6 0x27c3c080308067 0x28c1528657019e) (w 0x21e2022c0030112 0x7c0c5817f0d6a 0xba43aa820b0346 0x5401187c309be)) (q (w 0x5e41988011007a 0x6452d80b307b2 0x9402282950002 0x51452d8213164e) (w 0x6401e84170106 0xac019807b0002 0x2a008c27705c6 0xf6407c80eb001a))) (q (q (w 0xe43bf80030106 0x18ac00c84170002 0x401e8011001e 0x1ac00d85888017) (w 0xb3446088c901ee 0x39402987310e5e 0x186c26d851d0c2e 0x20fc21880150bf6)) (q (w 0x3601e84a9109a 0xd400e80371701 0x76034807b13ca 0x74425800d046d) (w 0x400c84170072 0x2c01e862b0022 0x44000803d001e 0xf3c02680f08017)))) (q (q (q (w 0x9c1e7400d882e 0x401e84170016 0x12c3e8400b8022 0x1ec05580e701d2) (w 0x1a400a85f50332 0xf4000802310fe 0xcbc17180930016 0x2ec009400b8016)) (q (w 0x162008c2770382 0x2012009c6690d16 0x4a00ac00b0afa 0x46c4da80d3002e) (w 0x230438e87570276 0x1c344b0871103a2 0x15f448a8015141e 0x2c2aa85f30c36))) (q (q (w 0x232400d805e8027 0xfdc30d88591182 0x12ac2be800903ee 0x2f2c04a87c5094a) (w 0x221429388890026 0x7944108019026e 0x4400084b9017e 0x1a4a004c0030016)) (q (w 0x4242d186c10e0a 0x1294004870d0e3e 0x208404a87c50956 0x15f442c861b0aaa) (w 0x2c293888909b6 0x12e405f81e5110a 0x2600180010022 0x21bc0b4828b005d))))) (q (q (q (q (w 0x1d4c46088c90236 0x22142aa85fb0012 0x1a425c81e50016 0x4403d8001026e) (w 0x232004c003017e 0x184c02880db022a 0x24443807302b2 0x6409b806900f6)) (q (w 0x4405f88450002 0x2400780008013 0xb8c05b8092801f 0x287a007c00f0023) (w 0xb453a86510282 0x2c0008545109a 0x24218800f0c36 0x840da87c8802b))) (q (q (w 0x1cbc46388d5021a 0x184c0fc40178e62 0x45401d87a10f5a 0x1c017803102be) (w 0x1c0200dc07b00d2 0x2e0200ec157023a 0x5c30b401f82b2 0x38c06684310f56)) (q (w 0x218444f8849000a 0x8c005859b0972 0x4400785f30012 0x1ada002c0030002) (w 0x1e34167801303e2 0x6dc060814b007e 0xa2c147829b000e 0x2c002852700f6)))) (q (q (q (w 0xa403086a70086 0x12ec0668041009a 0x44000800f0032 0x76c00f878c800f) (w 0x10407a8617000e 0x12ec0268029019a 0x17cc00483090086 0x440008019001e)) (q (w 0x2c002852700f6 0x3d408d801a800f 0xa2c046801502d2 0x231c46a872310de) (w 0x1cbc39b88c11192 0x10c418886170e62 0x142aa8527000e 0x18ac004800b00d2))) (q (q (w 0x400c800f0be6 0x382002c0030022 0x15f426d80b901a6 0x2584460887b0032) (w 0x26d439888c910de 0x155430d87370e46 0x185c39788d510ee 0x105c008800d00fa)) (q (w 0x14438800f0be6 0x4011800b0b36 0x89a003c0030012 0x42c0a48007003a) (w 0x185c07a872f0426 0x21ec438885510ee 0x141e7800d00fa 0x3c2f980190022))))))))) (w 0x2c2cd80010046 0x18009082e 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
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
  intro h28 h60 h63 h64 h66 h75 h91 h100 h108 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u60 (R u57 Z3000 57) 60) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691014 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4007,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1159 85),Z2140,(R u57 Z2954 57)⟩,⟨⟨Z463,Z4122,Z463,Z463⟩,(R u85 Z1475 85),Z2373,Z3432⟩,⟨Z715,(R Z1655 u92 92),Z2593,Z3775⟩,⟨Z943,(R u37 Z1910 37),Z2813,Z3926⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4029,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1219,(R (R Z2194 u11 11) u59 59),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z501,Z4143,Z501,Z501⟩,Z1529,(R u63 Z2394 63),Z3566⟩,⟨Z781,Z1732,(R u60 Z2652 60),Z3828⟩,⟨(R u28 Z994 28),(R u37 Z1960 37),Z2871,Z3946⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4066,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2307 101),Z3204⟩,⟨(R u91 (R u75 Z555 75) 91),Z1550,(R Z2458 u64 64),Z3644⟩,⟨Z813,(R u100 Z1799 100),(R Z2695 u124 124),Z3873⟩,⟨(R u85 Z1065 85),Z2026,(R u57 Z2915 57),Z3968⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4087,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1338 u92 92),Z2348,(R (R Z3313 u124 124) u127 127)⟩,⟨Z650,(R Z1603 u127 127),Z2541,Z3718⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u100 Z1870 100) u108 108),Z2771,Z3897⟩,⟨(R u85 Z1106 85),(R u57 Z2067 57),(R u121 Z2938 121),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4013,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1180,Z2162,(R u121 Z2979 121)⟩,⟨⟨Z474,Z4127,Z474,Z474⟩,Z1496,Z2377,Z3467⟩,⟨Z724,Z1659,(R Z2616 u59 59),Z3783⟩,⟨Z969,Z1931,(R u63 Z2824 63),Z3931⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4036,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1224,(R u60 Z2226 60),(R Z3155 u127 127)⟩,⟨⟨(R Z510 u66 66),Z4149,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1536,(R u63 Z2401 63),Z3587⟩,⟨Z790,(R u100 Z1750 100),(R u60 Z2662 60),Z3833⟩,⟨Z1028,(R u37 Z1970 37),(R Z2885 u64 64),Z3952⟩⟩,⟨⟨⟨Z261,Z4071,Z261,Z261⟩,(R u28 Z1290 28),Z2325,Z3208⟩,⟨Z565,(R u63 Z1562 63),Z2475,Z3665⟩,⟨Z819,Z1811,(R u37 (R u21 Z2720 21) 37),Z3877⟩,⟨(R u85 Z1073 85),(R u100 Z2043 100),(R u57 Z2925 57),Z3973⟩⟩,⟨⟨⟨Z401,Z4094,Z401,Z401⟩,(R u91 (R u75 Z1386 75) 91),Z2356,Z3325⟩,⟨(R Z670 u69 69),(R Z1630 u64 64),Z2563,Z3735⟩,⟨Z883,(R u101 Z1891 101),Z2792,Z3901⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R u121 Z2942 121),Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4020,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1202,(R Z2167 u108 108),(R u121 Z3039 121)⟩,⟨⟨Z484,Z4133,Z484,Z484⟩,Z1513,Z2381,Z3517⟩,⟨(R Z747 u11 11),(R u37 (R u1 Z1678 1) 37),Z2642,Z3789⟩,⟨(R u91 Z979 91),(R u101 Z1936 101),Z2842,Z3935⟩⟩,⟨⟨⟨Z146,Z4041,Z146,Z146⟩,Z1228,(R u60 Z2233 60),(R Z3180 u64 64)⟩,⟨⟨(R u75 Z543 75),Z4155,(R u75 Z543 75),(R u75 Z543 75)⟩,Z1540,Z2413,Z3611⟩,⟨Z796,Z1765,Z2677,Z3859⟩,⟨(R Z1039 u92 92),(R u101 Z1988 101),Z2900,Z3956⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4075,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1313,Z2335,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1574 u27 27),(R Z2483 u108 108),Z3677⟩,⟨Z824,(R u100 Z1850 100),(R u101 (R u85 Z2746 85) 101),Z3881⟩,⟨(R u21 Z1078 21),(R u100 Z2048 100),(R u121 Z2930 121),Z3977⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4100,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u60 (R u28 Z1409 28) 60),Z2362,Z3331⟩,⟨Z687,Z1640,Z2577,Z3756⟩,⟨Z920,(R u101 Z1896 101),Z2796,Z3913⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),Z2946,Z3999⟩⟩⟩,⟨⟨⟨⟨Z61,Z4025,Z61,Z61⟩,Z1214,Z2172,Z3105⟩,⟨⟨Z492,Z4137,Z492,Z492⟩,Z1519,(R u63 Z2388 63),Z3525⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),Z2647,Z3823⟩,⟨Z985,(R u101 Z1940 101),(R Z2858 u127 127),Z3941⟩⟩,⟨⟨⟨Z175,Z4045,Z175,Z175⟩,(R u121 (R u91 Z1265 91) 121),(R u60 Z2242 60),(R Z3184 u64 64)⟩,⟨(R u75 Z547 75),Z1544,Z2435,Z3632⟩,⟨Z807,(R Z1788 u36 36),(R u100 Z2685 100),Z3863⟩,⟨(R u85 Z1060 85),Z2011,Z2908,Z3962⟩⟩,⟨⟨⟨Z334,Z4083,Z334,Z334⟩,Z1334,Z2343,Z3305⟩,⟨(R Z643 u5 5),(R u91 Z1585 91),Z2488,Z3708⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u100 Z1866 100) u108 108),Z2766,Z3885⟩,⟨(R u21 Z1085 21),(R u100 Z2054 100),(R u121 Z2934 121),Z3983⟩⟩,⟨⟨⟨(R u75 (R u65 Z446 65) 75),Z4117,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,(R u60 (R u28 Z1414 28) 60),Z2368,Z3341⟩,⟨Z698,Z1647,Z2589,Z3761⟩,⟨(R Z930 u66 66),Z1905,Z2804,Z3921⟩,⟨(R u21 Z1141 21),Z2128,(R u60 (R u57 Z2950 57) 60),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4008,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1166 85),Z2141,(R u57 Z2956 57)⟩,⟨⟨Z466,Z4124,Z466,Z466⟩,(R u85 Z1481 85),Z2374,Z3439⟩,⟨Z718,Z1656,Z2594,Z3776⟩,⟨(R Z957 u27 27),(R u37 Z1911 37),(R u63 Z2814 63),Z3927⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4030,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1221,(R (R Z2195 u11 11) u59 59),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z504,Z4144,Z504,Z504⟩,Z1530,Z2395,Z3569⟩,⟨Z784,(R Z1734 u36 36),Z2654,Z3829⟩,⟨(R u28 Z1000 28),(R u37 Z1961 37),(R Z2880 u64 64),Z3948⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4068,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u121 Z1280 121),(R u101 Z2310 101),Z3205⟩,⟨(R u91 (R u75 Z557 75) 91),Z1551,(R Z2460 u64 64),Z3645⟩,⟨Z815,(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37),Z3874⟩,⟨(R u85 Z1066 85),Z2031,(R u57 Z2917 57),Z3970⟩⟩,⟨⟨⟨Z353,Z4088,Z353,Z353⟩,Z1339,Z2349,(R (R Z3315 u124 124) u127 127)⟩,⟨Z656,Z1606,Z2547,Z3719⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R Z1888 u5 5) 37),Z2776,Z3898⟩,⟨(R u85 Z1107 85),(R u57 Z2070 57),(R u121 Z2939 121),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4014,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,(R Z2164 u108 108),(R u121 Z2980 121)⟩,⟨⟨Z475,Z4128,Z475,Z475⟩,Z1500,Z2378,Z3488⟩,⟨Z727,(R u37 (R u1 Z1666 1) 37),(R Z2618 u59 59),Z3784⟩,⟨(R u91 Z970 91),(R u101 Z1932 101),Z2829,Z3932⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4037,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1225,Z2227,Z3158⟩,⟨⟨(R u75 Z539 75),Z4150,(R u75 Z539 75),(R u75 Z539 75)⟩,Z1537,(R u63 Z2402 63),Z3598⟩,⟨Z792,(R u100 Z1752 100),(R u60 Z2665 60),Z3835⟩,⟨(R Z1036 u92 92),(R u101 Z1985 101),Z2888,Z3953⟩⟩,⟨⟨⟨Z265,Z4072,Z265,Z265⟩,Z1294,Z2329,Z3209⟩,⟨(R u28 Z577 28),(R u63 Z1563 63),Z2476,Z3666⟩,⟨Z820,Z1817,(R u101 (R u85 Z2736 85) 101),Z3878⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2044 100),(R u57 Z2926 57),Z3974⟩⟩,⟨⟨⟨Z404,Z4095,Z404,Z404⟩,(R u91 (R u75 Z1387 75) 91),Z2358,Z3327⟩,⟨Z671,Z1634,Z2565,Z3737⟩,⟨Z898,(R u101 Z1892 101),Z2793,Z3903⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),(R u121 Z2943 121),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4021,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1203,Z2168,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z488,Z4134,Z488,Z488⟩,Z1515,Z2382,Z3519⟩,⟨(R Z749 u11 11),(R u101 (R u65 Z1692 65) 101),Z2644,Z3791⟩,⟨(R u91 Z980 91),(R u101 Z1937 101),Z2851,Z3936⟩⟩,⟨⟨⟨Z152,Z4042,Z152,Z152⟩,Z1231,(R u60 Z2235 60),(R Z3181 u64 64)⟩,⟨⟨(R u91 (R u75 Z544 75) 91),Z4159,(R u91 (R u75 Z544 75) 91),(R u91 (R u75 Z544 75) 91)⟩,Z1541,Z2417,Z3613⟩,⟨Z797,Z1782,(R u100 Z2679 100),Z3860⟩,⟨(R Z1040 u92 92),(R u101 Z1995 101),Z2903,Z3957⟩⟩,⟨⟨⟨Z305,Z4077,Z305,Z305⟩,Z1322,Z2339,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z619,(R u91 Z1580 91),(R Z2484 u108 108),Z3689⟩,⟨Z825,(R u100 Z1851 100),Z2753,Z3882⟩,⟨(R u21 Z1080 21),(R u100 Z2049 100),(R u121 Z2931 121),Z3979⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4114,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u60 (R u28 Z1410 28) 60),Z2365,Z3333⟩,⟨Z693,Z1641,Z2580,Z3758⟩,⟨Z922,(R u101 Z1898 101),Z2797,Z3918⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),(R u60 (R u57 Z2947 57) 60),Z4000⟩⟩⟩,⟨⟨⟨⟨Z88,Z4026,Z88,Z88⟩,Z1215,Z2175,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z495,Z4139,Z495,Z495⟩,Z1520,Z2389,Z3545⟩,⟨Z778,Z1712,Z2648,Z3825⟩,⟨Z989,(R u101 Z1941 101),Z2859,Z3942⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4046,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u121 Z1268 121),Z2276,Z3198⟩,⟨(R u91 (R u75 Z548 75) 91),Z1545,Z2437,Z3635⟩,⟨Z809,(R u100 Z1796 100),Z2686,Z3864⟩,⟨(R u85 Z1061 85),Z2019,Z2909,Z3963⟩⟩,⟨⟨⟨Z335,Z4084,Z335,Z335⟩,(R Z1335 u92 92),Z2344,Z3306⟩,⟨Z645,Z1587,(R u57 Z2490 57),Z3710⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1867 100),Z2767,Z3886⟩,⟨(R u85 Z1103 85),(R u100 Z2055 100),(R u121 Z2935 121),Z3984⟩⟩,⟨⟨⟨(R u75 (R u65 Z447 65) 75),Z4118,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,(R u28 (R Z1415 u27 27) 28),Z2369,Z3399⟩,⟨Z700,Z1652,Z2590,Z3762⟩,⟨(R Z932 u66 66),(R u37 Z1906 37),Z2806,Z3922⟩,⟨(R u21 Z1144 21),Z2135,(R u57 Z2951 57),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4009,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),Z2143,(R u121 Z2977 121)⟩,⟨⟨Z470,Z4125,Z470,Z470⟩,(R u85 Z1482 85),Z2375,Z3449⟩,⟨Z720,(R Z1657 u92 92),Z2600,Z3778⟩,⟨(R u91 Z967 91),(R u37 Z1913 37),(R u63 Z2815 63),Z3929⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,(R Z2217 u108 108),(R u121 Z3137 121)⟩,⟨⟨(R Z506 u66 66),Z4146,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1532,(R u63 Z2398 63),Z3570⟩,⟨Z786,(R Z1735 u36 36),(R u60 Z2656 60),Z3830⟩,⟨(R u28 Z1007 28),(R u37 Z1962 37),(R Z2881 u64 64),Z3950⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4069,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1288,(R u101 Z2311 101),Z3206⟩,⟨(R u91 (R u75 Z558 75) 91),Z1553,(R Z2461 u64 64),Z3661⟩,⟨Z816,(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37),Z3875⟩,⟨(R u85 Z1068 85),(R Z2034 u36 36),(R u57 Z2923 57),Z3971⟩⟩,⟨⟨⟨Z377,Z4090,Z377,Z377⟩,(R Z1340 u92 92),Z2351,Z3321⟩,⟨(R Z665 u69 69),Z1608,Z2553,Z3721⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1889 101),Z2790,Z3899⟩,⟨(R u85 Z1108 85),(R u57 Z2074 57),(R u121 Z2940 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4017,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1192,(R Z2165 u108 108),(R u121 Z2981 121)⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,Z1507,Z2379,Z3501⟩,⟨Z738,(R u37 (R u1 Z1672 1) 37),(R Z2619 u59 59),Z3786⟩,⟨(R u91 Z971 91),(R u101 Z1933 101),Z2838,Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1226,(R u60 Z2229 60),Z3166⟩,⟨⟨(R u91 (R u75 Z541 75) 91),Z4152,(R u91 (R u75 Z541 75) 91),(R u91 (R u75 Z541 75) 91)⟩,Z1538,Z2409,Z3603⟩,⟨Z793,Z1755,Z2674,Z3854⟩,⟨(R Z1037 u92 92),(R u101 Z1986 101),Z2889,Z3954⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,(R u28 Z1299 28),Z2332,Z3210⟩,⟨(R Z587 u11 11),(R u63 Z1569 63),Z2477,Z3668⟩,⟨Z822,(R u100 Z1845 100),(R u101 (R u85 Z2742 85) 101),Z3879⟩,⟨Z1076,Z2045,(R u57 Z2928 57),Z3975⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4096,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R u91 Z1389 91) u92 92),Z2359,Z3328⟩,⟨Z674,Z1635,Z2567,Z3742⟩,⟨Z901,(R u101 Z1894 101),Z2794,Z3905⟩,⟨Z1128,(R u121 Z2096 121),(R u121 Z2944 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4023,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1204,(R Z2169 u108 108),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z489,Z4135,Z489,Z489⟩,Z1516,Z2383,Z3521⟩,⟨(R u75 Z751 75),(R u101 (R u65 Z1698 65) 101),Z2645,Z3810⟩,⟨Z981,(R u101 Z1938 101),(R Z2853 u127 127),Z3938⟩⟩,⟨⟨⟨Z153,Z4043,Z153,Z153⟩,(R u57 Z1254 57),Z2236,(R Z3182 u64 64)⟩,⟨⟨(R u75 Z545 75),Z4163,(R u75 Z545 75),(R u75 Z545 75)⟩,Z1542,(R Z2432 u127 127),Z3619⟩,⟨Z804,Z1785,Z2680,Z3861⟩,⟨(R Z1041 u92 92),(R u101 Z1996 101),Z2906,Z3959⟩⟩,⟨⟨⟨Z308,Z4081,Z308,Z308⟩,Z1331,Z2341,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z621,Z1582,(R Z2486 u108 108),Z3694⟩,⟨Z827,(R u100 Z1857 100),Z2764,Z3883⟩,⟨(R u21 Z1081 21),Z2051,(R u121 Z2932 121),Z3981⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4115,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u60 (R u28 Z1412 28) 60),Z2366,Z3337⟩,⟨Z694,Z1642,Z2583,Z3759⟩,⟨Z924,(R u101 Z1901 101),Z2802,Z3919⟩,⟨(R u21 Z1133 21),Z2112,(R u60 (R u57 Z2948 57) 60),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4027,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1216,(R Z2191 u59 59),(R u57 Z3111 57)⟩,⟨⟨Z497,Z4141,Z497,Z497⟩,Z1521,(R u63 Z2390 63),Z3546⟩,⟨Z779,Z1729,(R u60 Z2649 60),Z3826⟩,⟨Z990,Z1958,Z2860,Z3943⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4048,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1271 121),Z2299,Z3199⟩,⟨(R u91 (R u75 Z550 75) 91),Z1546,Z2440,Z3641⟩,⟨Z810,(R u100 Z1797 100),(R u100 Z2689 100),Z3866⟩,⟨(R u85 Z1062 85),Z2020,Z2910,Z3964⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4085,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1336 u92 92),Z2345,Z3310⟩,⟨Z647,(R u91 Z1591 91),(R u121 Z2516 121),Z3713⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u100 Z1868 100) u108 108),Z2768,Z3895⟩,⟨(R u85 Z1104 85),(R u100 Z2056 100),(R u121 Z2936 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),Z2371,Z3415⟩,⟨Z701,(R Z1653 u92 92),Z2591,Z3763⟩,⟨(R Z934 u66 66),(R u37 Z1907 37),(R u63 Z2811 63),Z3923⟩,⟨(R u85 Z1156 85),Z2138,(R u57 Z2952 57),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),Z2161,(R u121 Z2978 121)⟩,⟨⟨Z472,Z4126,Z472,Z472⟩,(R u85 Z1487 85),Z2376,Z3458⟩,⟨Z723,(R Z1658 u92 92),(R Z2615 u59 59),Z3780⟩,⟨Z968,(R u37 Z1915 37),(R u63 Z2823 63),Z3930⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4035,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1223,Z2224,(R u121 Z3138 121)⟩,⟨⟨(R Z507 u66 66),Z4148,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1533,(R u63 Z2399 63),Z3582⟩,⟨Z787,(R u100 Z1749 100),(R u60 Z2658 60),Z3831⟩,⟨Z1016,(R u37 Z1969 37),(R Z2884 u64 64),Z3951⟩⟩,⟨⟨⟨Z258,Z4070,Z258,Z258⟩,(R u28 Z1289 28),(R u101 Z2320 101),Z3207⟩,⟨(R u75 Z560 75),(R u63 Z1557 63),Z2464,Z3663⟩,⟨Z817,Z1810,(R u37 (R u21 Z2719 21) 37),Z3876⟩,⟨(R u85 Z1069 85),(R u100 Z2042 100),(R u57 Z2924 57),Z3972⟩⟩,⟨⟨⟨Z400,Z4093,Z400,Z400⟩,(R u91 (R u75 Z1384 75) 91),Z2353,Z3322⟩,⟨(R Z666 u69 69),Z1609,Z2562,Z3722⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1890 101),Z2791,Z3900⟩,⟨(R u85 Z1109 85),(R u57 Z2076 57),(R u121 Z2941 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4019,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1201,(R Z2166 u108 108),(R u121 Z2982 121)⟩,⟨⟨Z480,Z4131,Z480,Z480⟩,Z1510,Z2380,Z3506⟩,⟨(R Z746 u11 11),(R u37 (R u1 Z1677 1) 37),Z2641,Z3787⟩,⟨Z972,(R u101 Z1934 101),Z2839,Z3934⟩⟩,⟨⟨⟨Z141,Z4040,Z141,Z141⟩,Z1227,Z2230,(R Z3179 u64 64)⟩,⟨⟨(R u75 Z542 75),Z4154,(R u75 Z542 75),(R u75 Z542 75)⟩,Z1539,Z2412,Z3608⟩,⟨Z795,(R Z1763 u66 66),(R u100 Z2676 100),Z3858⟩,⟨Z1038,(R u101 Z1987 101),Z2894,Z3955⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4074,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u28 Z1300 28),Z2333,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u75 Z592 75),(R u63 Z1573 63),(R Z2482 u108 108),Z3670⟩,⟨Z823,(R u100 Z1848 100),(R u101 (R u85 Z2745 85) 101),Z3880⟩,⟨(R u21 Z1077 21),Z2046,(R (R u57 Z2929 57) u59 59),Z3976⟩⟩,⟨⟨⟨(R u75 (R u65 Z434 65) 75),Z4099,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,(R u60 (R u28 Z1407 28) 60),Z2361,Z3329⟩,⟨Z681,Z1636,Z2574,Z3746⟩,⟨Z904,(R u101 Z1895 101),Z2795,Z3908⟩,⟨Z1129,(R u121 Z2100 121),(R u121 Z2945 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1213,Z2170,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,Z1518,(R u63 Z2385 63),Z3524⟩,⟨Z774,(R u101 (R u65 Z1703 65) 101),Z2646,Z3820⟩,⟨(R u91 Z982 91),(R u101 Z1939 101),(R Z2856 u127 127),Z3940⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4044,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1256 u27 27),(R u60 Z2239 60),Z3183⟩,⟨(R u91 (R u75 Z546 75) 91),Z1543,(R Z2434 u127 127),Z3620⟩,⟨Z806,(R Z1787 u36 36),(R u100 Z2683 100),Z3862⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1998 101),Z2907,Z3961⟩⟩,⟨⟨⟨Z309,Z4082,Z309,Z309⟩,Z1333,Z2342,Z3304⟩,⟨Z622,(R u91 Z1584 91),(R Z2487 u108 108),Z3707⟩,⟨Z830,(R (R u100 Z1865 100) u108 108),Z2765,Z3884⟩,⟨(R u21 Z1083 21),Z2052,(R u121 Z2933 121),Z3982⟩⟩,⟨⟨⟨(R u75 (R u65 Z443 65) 75),Z4116,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,(R u60 (R u28 Z1413 28) 60),Z2367,Z3339⟩,⟨Z697,Z1646,Z2588,Z3760⟩,⟨Z927,(R u101 (R Z1904 u69 69) 101),Z2803,Z3920⟩,⟨(R u21 Z1140 21),Z2117,(R u60 (R u57 Z2949 57) 60),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,(R (R Z2193 u11 11) u59 59),(R u57 Z3112 57)⟩,⟨⟨Z498,Z4142,Z498,Z498⟩,Z1527,(R u63 Z2392 63),Z3561⟩,⟨Z780,Z1731,Z2651,Z3827⟩,⟨(R u28 Z991 28),(R u37 Z1959 37),Z2862,Z3944⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4065,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2304 101),Z3200⟩,⟨(R u91 (R u75 Z554 75) 91),Z1547,(R Z2456 u64 64),Z3642⟩,⟨Z811,(R u100 Z1798 100),(R u100 Z2692 100),Z3868⟩,⟨(R u85 Z1064 85),Z2025,Z2911,Z3966⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4086,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1337 u92 92),Z2346,(R (R Z3311 u124 124) u127 127)⟩,⟨Z648,(R u91 Z1596 91),Z2537,Z3716⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u100 Z1869 100) u108 108),Z2770,Z3896⟩,⟨(R u85 Z1105 85),Z2064,(R u121 Z2937 121),Z3988⟩⟩,⟨⟨⟨Z459,Z4120,Z459,Z459⟩,(R u21 Z1452 21),Z2372,Z3420⟩,⟨Z710,(R Z1654 u92 92),Z2592,Z3764⟩,⟨Z936,(R u37 Z1908 37),Z2812,Z3925⟩,⟨(R u85 Z1157 85),Z2139,(R u57 Z2953 57),Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)

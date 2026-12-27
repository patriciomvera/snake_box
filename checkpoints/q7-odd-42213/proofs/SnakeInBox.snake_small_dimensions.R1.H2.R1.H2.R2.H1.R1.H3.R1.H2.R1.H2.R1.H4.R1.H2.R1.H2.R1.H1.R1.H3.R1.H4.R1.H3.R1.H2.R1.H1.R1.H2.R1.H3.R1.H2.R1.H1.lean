import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2751765 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 155653) (lf 155653)) (node (lf 53328528744465) (lf 13422559304) (lf 53328528744465) (lf 53328528744465)) (lf 1135011022429847708) (lf 68725718556749)) (node (node (lf 92918464454789) (lf 3391845) (lf 92918464454789) (lf 92918464454789)) (lf 26940786663461) (lf 98531217821735768159698950) (lf 66527500738633)) (node (node (lf 46732801155093) (lf 10201333784) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 8707854109071898083468) (lf 137454121795762)) (node (node (lf 119307280507029) (lf 16643981347) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579116744491030) (lf 103367511405016791359471638) (lf 3482023))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 1368227) (lf 125358687682646) (lf 1368227) (lf 1368227)) (lf 4228358193) (lf 1794263)) (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (lf 828759099802173604) (lf 99135754527527676485877828) (lf 16980484325)) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (lf 26941055115281) (lf 1712209) (lf 7986667575)) (node (node (lf 87421711769747) (lf 136350717116456) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974297) (lf 66526426882121) (lf 3227927))) (node (node (node (lf 2617434119) (lf 3342667) (lf 2617434119) (lf 2617434119)) (node (lf 125906229469349) (lf 138553766936676) (lf 125906229469349) (lf 125906229469349)) (lf 1859779) (lf 55531981545509)) (node (node (lf 44531361882121) (lf 3391869) (lf 44531361882121) (lf 44531361882121)) (lf 1925295) (lf 876621) (lf 1958063)) (node (node (lf 30238247673863) (lf 116558836432926) (lf 30238247673863) (lf 30238247673863)) (lf 3691405331) (lf 5704933395) (lf 2056411)) (node (node (lf 6936696433977169445004) (lf 13087719478) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8254890043) (lf 119311441666201) (lf 3522847))) (node (node (node (lf 22541666164741) (lf 3391835) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 125907571875973) (lf 108203214782563847118798886)) (node (node (lf 14161191059) (lf 9664462864) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 7315529805) (lf 974947)) (node (node (lf 100615985488019) (lf 1597603) (lf 100615985488019) (lf 100615985488019)) (lf 93091568025196665124454420) (lf 102762974708232082422267924) (lf 8389599329)) (node (node (lf 1318945) (lf 14362894422) (lf 1318945) (lf 1318945)) (lf 4094074925) (lf 1810651) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 88521357631633) (lf 15772221512) (lf 88521357631633) (lf 88521357631633)) (lf 4228309039) (lf 139103053766869)) (node (node (lf 110512261111941) (lf 3359079) (lf 110512261111941) (lf 110512261111941)) (lf 10920940892388331929636) (lf 127008023060679) (lf 893035)) (node (node (lf 46732801122309) (lf 15771828248) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 5436465167) (lf 8121131061)) (node (node (lf 119309428007049) (lf 98967321215016) (lf 119309428007049) (lf 119309428007049)) (lf 11437512784544503480342) (lf 14564384919) (lf 3178761))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 29140078370853) (lf 136353804124246) (lf 29140078370853) (lf 29140078370853)) (lf 499761) (lf 1695903)) (node (node (lf 17043571204103) (lf 3252619) (lf 17043571204103) (lf 17043571204103)) (lf 828759099802157192) (lf 119310502125765) (lf 16980484269)) (node (node (lf 117108525670533) (lf 126454307012636) (lf 117108525670533) (lf 117108525670533)) (lf 11879702697) (lf 53331750363153) (lf 2039992)) (node (node (lf 1286173) (lf 13087703092) (lf 1286173) (lf 1286173)) (lf 136901614297241) (lf 66526963769429) (lf 3424537))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 125906229436549) (lf 16643981419) (lf 125906229436549) (lf 125906229436549)) (lf 46734143692805) (lf 107598678058756990325784612)) (node (node (lf 7674566190327676371080) (lf 3244417) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1417261) (lf 12175328519692063703106) (lf 16040960209)) (node (node (lf 47832446984211) (lf 126454441230366) (lf 47832446984211) (lf 47832446984211)) (lf 12148170899) (lf 14430150867) (lf 68727732019293)) (node (node (lf 8117414157133615890572) (lf 12214599734) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12819341499) (lf 136903762026649) (lf 3211559))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 7822338331541218279556) (lf 131407143297191)) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906218149) (lf 5167947789) (lf 1007699)) (node (node (lf 118209782145159) (lf 14228414548) (lf 118209782145159) (lf 118209782145159)) (lf 103916265447589) (lf 121510599237829) (lf 211114555015264)) (node (node (lf 53328528793629) (lf 15302418532) (lf 53328528793629) (lf 53328528793629)) (lf 33538661785629) (lf 1794259) (lf 3522863)))) (node (node (node (node (lf 1597575) (lf 3375425) (lf 1597575) (lf 1597575)) (node (lf 88521290481808) (lf 14227865684) (lf 88521290481808) (lf 88521290481808)) (lf 105015911309471) (lf 121510330736797)) (node (node (lf 110512261243017) (lf 3539303) (lf 110512261243017) (lf 110512261243017)) (lf 97318121824421) (lf 127008023044231) (lf 1941739)) (node (node (lf 99516071190675) (lf 10469269532) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 1712335) (lf 7852564565)) (node (node (lf 7969822186296669536392) (lf 109962437656616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 1777753) (lf 3326221))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 55528088969221) (lf 876640) (lf 55528088969221) (lf 55528088969221)) (lf 1597507) (lf 6510288929)) (node (node (lf 96217938927759) (lf 3473785) (lf 96217938927759) (lf 96217938927759)) (lf 483375) (lf 972891882211819716) (lf 9298226494919463764140)) (node (node (lf 7822122132367603810436) (lf 10603487262) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879686289) (lf 14027432137) (lf 2056315)) (node (node (lf 51129237020685) (lf 12080382004) (lf 51129237020685) (lf 51129237020685)) (lf 136901614182553) (lf 66526426865689) (lf 3244315))) (node (node (node (lf 13355901063) (lf 3490133) (lf 13355901063) (lf 13355901063)) (node (lf 1368103) (lf 138555109113976) (lf 1368103) (lf 1368103)) (lf 97926090784102505085681668) (lf 129757741859012)) (node (node (lf 7674638256168252833928) (lf 86871082516496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7315267629) (lf 1925325) (lf 130857723101360)) (node (node (lf 84022336846697872777953286) (lf 11274616867) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6863008549520194945170) (lf 14430134419) (lf 139104127525053)) (node (node (lf 10551816850933027127318) (lf 15772074038) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 12819325107) (lf 1117012018962530456) (lf 3375401))) (node (node (node (lf 79791760605864921497911300) (lf 3473761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875364007) (lf 47834058006599) (lf 130857387475110)) (node (node (lf 46730922074131) (lf 92369177608216) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 14832771277) (lf 679987)) (node (node (lf 7896026205551422750854) (lf 1335392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163571348) (lf 972894631594852500) (lf 3227907)) (node (node (lf 53328528793617) (lf 1925187) (lf 53328528793617) (lf 53328528793617)) (lf 139100906021045) (lf 1810525) (lf 3277107)))) (node (node (node (node (lf 872488965) (lf 3506497) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 15772319828) (lf 319523) (lf 319523)) (lf 12819292335) (lf 995415378645057692)) (node (node (lf 9887797121270329483268) (lf 3244399) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318121808009) (lf 1646665) (lf 1941613)) (node (node (lf 117110136283283) (lf 100066027552796) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 13893165199) (lf 8121147479)) (node (node (lf 32437673631771) (lf 125355600674856) (lf 32437673631771) (lf 32437673631771)) (lf 828762948696850582) (lf 48934106603545) (lf 3522833))) (node (node (node (lf 1543577607) (lf 3162443) (lf 1543577607) (lf 1543577607)) (node (lf 88255274414894044026257412) (lf 126459138850916) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 811075) (lf 106993846205060452603936802)) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (lf 1417379) (lf 972891882211819656) (lf 1958119)) (node (node (lf 47830433718291) (lf 100066161770526) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 941365585509941392) (lf 13946297033705294348346)) (node (node (lf 85837127663781805736230924) (lf 15772057652) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1116994424628641944) (lf 119311441764553) (lf 3522845))) (node (node (node (lf 22541129293831) (lf 3473751) (lf 22541129293831) (lf 22541129293831)) (lf 56628540153895) (lf 125907840344261) (lf 129757741613220)) (node (node (lf 3422740499) (lf 9664225296) (lf 3422740499) (lf 3422740499)) (lf 7315365933) (lf 1053962173398220994) (lf 974965)) (node (node (lf 100615985504407) (lf 12214255651) (lf 100615985504407) (lf 100615985504407)) (lf 11363464594523139899412) (lf 51132995510293) (lf 139104060407996)) (node (node (lf 10805829783) (lf 13423370312) (lf 10805829783) (lf 10805829783)) (lf 4094124085) (lf 8255152219) (lf 3506473))) (node (node (node (lf 92919001325703) (lf 3162467) (lf 92919001325703) (lf 92919001325703)) (lf 8486285992611741450374) (lf 56629748359175) (lf 57731273498665)) (node (node (lf 29139004497941) (lf 13087473688) (lf 29139004497941) (lf 29139004497941)) (lf 4228243495) (lf 13758931085) (lf 2056371)) (node (node (lf 10330573015638421454868) (lf 15436374118) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1499191) (lf 48934106488855) (lf 3318163)) (node (node (lf 2214830097) (lf 16912449603) (lf 2214830097) (lf 2214830097)) (lf 139100905971869) (lf 53332555767885) (lf 3424565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6509830169) (lf 125357748158536) (lf 6509830169) (lf 6509830169)) (lf 1564735) (lf 51132995575837)) (node (node (lf 110510650499205) (lf 3457381) (lf 110510650499205) (lf 110510650499205)) (lf 22542605918217) (lf 118211393167559) (lf 66527500738601)) (node (node (lf 29139004465157) (lf 125354526933016) (lf 29139004465157) (lf 29139004465157)) (lf 7449468943) (lf 1695823) (lf 8389599349)) (node (node (lf 88520954929289) (lf 16644333688) (lf 88520954929289) (lf 88520954929289)) (lf 11437512784544503578662) (lf 12618104419557713690646) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3293509) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 126458199326806) (lf 1466531) (lf 1466531)) (lf 4228358177) (lf 1794207)) (node (node (lf 112711552868493) (lf 3359091) (lf 112711552868493) (lf 112711552868493)) (lf 792726454291169416) (lf 99135754527523827993837576) (lf 15906676941)) (node (node (lf 117108257235077) (lf 117658213859356) (lf 117108257235077) (lf 117108257235077)) (lf 3288670225) (lf 53331750412361) (lf 2039929)) (node (node (lf 102815008792731) (lf 138549740404776) (lf 102815008792731) (lf 102815008792731)) (lf 136901614297269) (lf 48934106505241) (lf 3293463))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 125905424130181) (lf 15772467302) (lf 125905424130181) (lf 125905424130181)) (lf 1613893) (lf 57731139018789)) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1532067) (lf 745551) (lf 16040714415)) (node (node (lf 47830433718279) (lf 117658348077086) (lf 47830433718279) (lf 47830433718279)) (lf 92484965266054652776169490) (lf 6107619411) (lf 2056379)) (node (node (lf 8117288054694580748428) (lf 109963377180726) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8254906427) (lf 136903762043033) (lf 3178789))) (node (node (node (lf 40133852209157) (lf 3178845) (lf 40133852209157) (lf 40133852209157)) (lf 88859811120685952352403462) (lf 125908377247941) (lf 108203214755541699262988326)) (node (node (lf 10403111059) (lf 125353990062096) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 5436448781) (lf 974931)) (node (node (lf 118209782145171) (lf 13422362659) (lf 118209782145171) (lf 118209782145171)) (lf 11363716799950764670996) (lf 102762974726246480931749908) (lf 1024121)) (node (node (lf 18144022470681) (lf 786499) (lf 18144022470681) (lf 18144022470681)) (lf 4094074909) (lf 14832853203) (lf 3309867)))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 1597573) (lf 1597573)) (node (lf 88521223381137) (lf 136352864600136) (lf 88521223381137) (lf 88521223381137)) (lf 4228309023) (lf 121510733455517)) (node (node (lf 92919001391241) (lf 3408231) (lf 92919001391241) (lf 92919001391241)) (lf 10920940888539839889416) (lf 118210990497927) (lf 909419)) (node (node (lf 83417800140907063963435012) (lf 136349643374616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040468655) (lf 7449731143) (lf 8389566565)) (node (node (lf 6789122479188201341064) (lf 100066832859176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730988573316399126) (lf 14430134471) (lf 3211529))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 138552827412566) (lf 55528357437477) (lf 55528357437477)) (lf 499745) (lf 119861130412190)) (node (node (lf 25840603766799) (lf 3375481) (lf 25840603766799) (lf 25840603766799)) (lf 385069) (lf 119311039013063) (lf 15906480301)) (node (node (lf 117110136348821) (lf 10469859356) (lf 117110136348821) (lf 117110136348821)) (lf 11879702673) (lf 12396576851988690042896) (lf 16711876792)) (node (node (lf 33537051025429) (lf 109963242962996) (lf 33537051025429) (lf 33537051025429)) (lf 101716973658265) (lf 53332287332377) (lf 3473689))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 16644923512) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 55530236715013) (lf 107598678076771388835266596)) (node (node (lf 7674638247921714299016) (lf 3342721) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288703013) (lf 1695949) (lf 16040730801)) (node (node (lf 47830836371463) (lf 10604077086) (lf 47830836371463) (lf 47830836371463)) (lf 12550856883) (lf 14698586323) (lf 8389369917)) (node (node (lf 1302559) (lf 125356540198966) (lf 1302559) (lf 1302559)) (lf 12685107379) (lf 136903761928345) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (lf 100616656707719) (lf 8412634141899923931268) (lf 130857387704518)) (node (node (lf 1220629) (lf 86871619387416) (lf 1220629) (lf 1220629)) (lf 12684992653) (lf 7315628109) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 14362001443) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 103916265447573) (lf 121510599237781) (lf 3162371)) (node (node (lf 2214846489) (lf 15435874371) (lf 2214846489) (lf 2214846489)) (lf 68723570810925) (lf 2056411) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3408193) (lf 1335443) (lf 1335443)) (node (lf 88521156264080) (lf 125358553464916) (lf 88521156264080) (lf 88521156264080)) (lf 12819325111) (lf 139103053717661)) (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222823) (lf 7896134315035445444742) (lf 1958123)) (node (node (lf 117108257235091) (lf 10940022812) (lf 117108257235091) (lf 117108257235091)) (lf 12819226767) (lf 16040730831) (lf 7852564533)) (node (node (lf 7969822190145161576584) (lf 116559507521576) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 53332287348821) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 1925216) (lf 55528894341157) (lf 55528894341157)) (lf 565315) (lf 12986944727638820388896)) (node (node (lf 113810124972175) (lf 3506553) (lf 113810124972175) (lf 113810124972175)) (lf 876603) (lf 7969930299079227113608) (lf 1957999)) (node (node (lf 1237015) (lf 10940039198) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 114912724066449) (lf 8389615707)) (node (node (lf 51131384569877) (lf 125356405981236) (lf 51131384569877) (lf 51131384569877)) (lf 833265998702641304) (lf 53332287234073) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3539285) (lf 13356032135) (lf 13356032135)) (lf 30239724216359) (lf 97926681079912863791333380) (lf 129757741858980)) (node (node (lf 1543675923) (lf 10939924496) (lf 1543675923) (lf 1543675923)) (lf 4094009381) (lf 1695939) (lf 130857723101360)) (node (node (lf 84023517546404981246148614) (lf 11275624488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1482805) (lf 14698569875) (lf 139105000063196)) (node (node (lf 10551816850933027127310) (lf 136351656640566) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12819325083) (lf 1117012018962432152) (lf 3408169))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (lf 127005875298439) (lf 56630151028807) (lf 1071983720075411622)) (node (node (lf 46731190509587) (lf 98966247473176) (lf 46731190509587) (lf 46731190509587)) (lf 4228259887) (lf 15906513101) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 15301640227) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 990909030104334484) (lf 3252619)) (node (node (lf 6509830175) (lf 1597547) (lf 6509830175) (lf 6509830175)) (lf 139100906021021) (lf 53332555817045) (lf 3309875)))) (node (node (node (node (lf 1409359877) (lf 3522881) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 136353669906516) (lf 417827) (lf 417827)) (lf 12819292319) (lf 1135028616763703452)) (node (node (lf 9887797121271134789636) (lf 3285391) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 101716168319113) (lf 40136939708425) (lf 68726792429645)) (node (node (lf 86321931657349) (lf 10469531676) (lf 86321931657349) (lf 86321931657349)) (lf 3288719401) (lf 1958095) (lf 8121147447)) (node (node (lf 50029859676187) (lf 126455112319016) (lf 50029859676187) (lf 50029859676187)) (lf 855785096552431766) (lf 53332287348809) (lf 3178773))) (node (node (node (lf 2617319431) (lf 3195211) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 15301697636) (lf 99517413531813) (lf 99517413531813)) (lf 1614019) (lf 15504023779)) (node (node (lf 26939175854089) (lf 3277179) (lf 26939175854089) (lf 26939175854089)) (lf 1532077) (lf 972891882211803272) (lf 16040911055)) (node (node (lf 17044108140551) (lf 10603749406) (lf 17044108140551) (lf 17044108140551)) (lf 3959857203) (lf 1728595) (lf 2072827)) (node (node (lf 103914654638229) (lf 136351522422836) (lf 103914654638229) (lf 103914654638229)) (lf 1116994424494424216) (lf 136903762043093) (lf 3359007))) (node (node (node (lf 22541666164743) (lf 3490135) (lf 22541666164743) (lf 22541666164743)) (lf 56627600613383) (lf 112713432342661) (lf 1892455)) (node (node (lf 5570224147) (lf 13087408144) (lf 5570224147) (lf 5570224147)) (lf 7315234829) (lf 1679437) (lf 958563)) (node (node (lf 100615582834823) (lf 12215148598) (lf 100615582834823) (lf 100615582834823)) (lf 11363716799950764785700) (lf 102762974726248130400632900) (lf 16846282943)) (node (node (lf 10671579287) (lf 14227767363) (lf 10671579287) (lf 10671579287)) (lf 4094124061) (lf 6241869851) (lf 3522857))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 110511187370119) (lf 110511187370119)) (lf 8486322021408760414342) (lf 56630687948871) (lf 66527500755017)) (node (node (lf 46731190542357) (lf 109961363914776) (lf 46731190542357) (lf 46731190542357)) (lf 3154436111) (lf 15906611405) (lf 1859795)) (node (node (lf 10330573011789929414664) (lf 1925155) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638307680279) (lf 12618104419557713788998) (lf 3326211)) (node (node (lf 53328528777233) (lf 16913031292) (lf 53328528777233) (lf 53328528777233)) (lf 139100905906333) (lf 68725987057749) (lf 3473717))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 6509830161) (lf 126457259802696) (lf 6509830161) (lf 6509830161)) (lf 4228341815) (lf 68725718556701)) (node (node (lf 92919001325701) (lf 3506533) (lf 92919001325701) (lf 92919001325701)) (lf 57727112241161) (lf 127007486189767) (lf 57731139051561)) (node (node (lf 46731190509573) (lf 126454038577176) (lf 46731190509573) (lf 46731190509573)) (lf 91277957943850287122137102) (lf 5436465223) (lf 8121131109)) (node (node (lf 101715631349909) (lf 16912449571) (lf 101715631349909) (lf 101715631349909)) (lf 11437512784544503578646) (lf 12618104419007622332438) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3342661) (lf 4630814725) (lf 4630814725)) (node (lf 1859747) (lf 14362173526) (lf 1859747) (lf 1859747)) (lf 516157) (lf 1761487)) (node (node (lf 112711552966797) (lf 3391859) (lf 112711552966797) (lf 112711552966797)) (lf 828755251310133384) (lf 99135754527527676485877768) (lf 15906676909)) (node (node (lf 117110136316053) (lf 10469769244) (lf 117110136316053) (lf 117110136316053)) (lf 11215841098488869093392) (lf 53331750412305) (lf 13872496543863466164312)) (node (node (lf 102814874558611) (lf 100067638165556) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 66526426882073) (lf 3375385))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499013) (lf 136354877866086) (lf 99517413499013) (lf 99517413499013)) (lf 46734412161093) (lf 107598678076773038304280644)) (node (node (lf 97317584773257) (lf 3539325) (lf 97317584773257) (lf 97317584773257)) (lf 1925307) (lf 876623) (lf 16040911055)) (node (node (lf 47832447000599) (lf 10603986974) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 5839151123) (lf 16846119099)) (node (node (lf 8117414157133615939732) (lf 116560447045686) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3959840795) (lf 136903762026697) (lf 3227941))) (node (node (node (lf 40134925950981) (lf 3195229) (lf 40134925950981) (lf 40134925950981)) (lf 100617059377319) (lf 125907840311429) (lf 108203214782563847118569510)) (node (node (lf 14161207443) (lf 136349106503696) (lf 14161207443) (lf 14161207443)) (lf 12684992677) (lf 6241755205) (lf 974899)) (node (node (lf 100615985488007) (lf 13423108168) (lf 100615985488007) (lf 100615985488007)) (lf 101716973740181) (lf 102762974726248130400518164) (lf 1024097)) (node (node (lf 18144022470673) (lf 1597536) (lf 18144022470673) (lf 18144022470673)) (lf 8389107765) (lf 16846135515) (lf 3326251)))) (node (node (node (node (lf 1204359) (lf 3211583) (lf 1204359) (lf 1204359)) (node (lf 88521290514584) (lf 138551887888456) (lf 88521290514584) (lf 88521290514584)) (lf 4228243487) (lf 139103053766813)) (node (node (lf 110511187435657) (lf 3457383) (lf 110511187435657) (lf 110511187435657)) (lf 10920940892388331929608) (lf 127007083520135) (lf 876643)) (node (node (lf 83418980840616371454885892) (lf 138548666662936) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226791) (lf 5302181903) (lf 8389566549)) (node (node (lf 7969714099905612644488) (lf 11274838056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091763) (lf 14430036119) (lf 3178765))) (node (node (node (lf 13221568645) (lf 3375433) (lf 13221568645) (lf 13221568645)) (node (lf 29139809902597) (lf 15301640288) (lf 29139809902597) (lf 29139809902597)) (lf 401441) (lf 6510321753)) (node (node (lf 9961593105863934074886) (lf 3408249) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 483373) (lf 119311039013061) (lf 139104127590605)) (node (node (lf 117110136283269) (lf 136349911810076) (lf 117110136283269) (lf 117110136283269)) (lf 97318390276241) (lf 14027448521) (lf 16711876792)) (node (node (lf 51129237069845) (lf 116560312827956) (lf 51129237069845) (lf 51129237069845)) (lf 136901614280873) (lf 66526426865737) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 8412490009117514285188) (lf 16912449643) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 55531042086981) (lf 107598678076773038304034852)) (node (node (lf 7674638256168252850316) (lf 83572547584016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094042157) (lf 1679555) (lf 15973843152)) (node (node (lf 47832447049751) (lf 136350046027806) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 14295916691) (lf 68726792364093)) (node (node (lf 34636696870935) (lf 126456051843126) (lf 34636696870935) (lf 34636696870935)) (lf 12685107355) (lf 1117012018962530504) (lf 3309863))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 8412670172895966150788) (lf 130857387704486)) (node (node (lf 15944596496403) (lf 10200834072) (lf 15944596496403) (lf 15944596496403)) (lf 15906349229) (lf 7315496973) (lf 811091)) (node (node (lf 7896026205551489900690) (lf 14362632278) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 103915996881045) (lf 990910679573217476) (lf 3187075)) (node (node (lf 53328528793625) (lf 15436636262) (lf 53328528793625) (lf 53328528793625)) (lf 95509714816837451367415836) (lf 1794203) (lf 3211569)))) (node (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (lf 12819325087) (lf 139103053652125)) (node (node (lf 15944059559941) (lf 3244397) (lf 15944059559941) (lf 15944059559941)) (lf 101716168335497) (lf 8486430125394151096454) (lf 1925347)) (node (node (lf 99516339626131) (lf 92369446043676) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 1695943) (lf 7852433461)) (node (node (lf 7969822190145161560200) (lf 117659019165736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552530086) (lf 48934106603593) (lf 3293455))) (node (node (node (lf 13221666949) (lf 3490121) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275589) (lf 16643981408) (lf 55528894275589) (lf 55528894275589)) (lf 581699) (lf 1859683)) (node (node (lf 927837191354318991) (lf 3539321) (lf 927837191354318991) (lf 927837191354318991)) (lf 10994736881380318609442) (lf 936859236700815496) (lf 1648378493627318350)) (node (node (lf 17044108140563) (lf 92369580261406) (lf 17044108140563) (lf 17044108140563)) (lf 797232803100295312) (lf 14027432081) (lf 8389615675)) (node (node (lf 85837127663781805736280084) (lf 126455917625396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116994424628740264) (lf 66526963769369) (lf 3440925))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628003282983) (lf 97926681115943859833552900) (lf 125909249589412)) (node (node (lf 1812111379) (lf 92368640737296) (lf 1812111379) (lf 1812111379)) (lf 3020201997) (lf 1794255) (lf 15973613744)) (node (node (lf 100615582834835) (lf 12080021539) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834773) (lf 8043744303020015894674) (lf 139105000063164)) (node (node (lf 10551816850933027094542) (lf 138550679928886) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 9224227824150620029082) (lf 1117012018828214424) (lf 3424553))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (lf 6715398561535624495238) (lf 56630687899719) (lf 66527500755045)) (node (node (lf 46732801122323) (lf 100065759117336) (lf 46732801122323) (lf 46732801122323)) (lf 3288719375) (lf 14832738501) (lf 2056419)) (node (node (lf 18143619768341) (lf 15302156388) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 990910679573102740) (lf 3260675)) (node (node (lf 2214830105) (lf 16643981379) (lf 2214830105) (lf 2214830105)) (lf 103915996946589) (lf 68725718605909) (lf 3375413)))) (node (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 811043) (lf 138552693194836) (lf 811043) (lf 811043)) (lf 12819226783) (lf 1135028616763637916)) (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (lf 101716705222793) (lf 44535120453641) (lf 68726792429613)) (node (node (lf 99516339658901) (lf 13087506460) (lf 99516339658901) (lf 99516339658901)) (lf 26941189333009) (lf 1695887) (lf 7986798679)) (node (node (lf 10404369013426366930962) (lf 11275165736) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 855784546461073558) (lf 66526963769431) (lf 3277077))) (node (node (node (lf 4764803079) (lf 3244363) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 15772450916) (lf 125905692598437) (lf 125905692598437)) (lf 1630403) (lf 8634112179769926238370)) (node (node (lf 44531361898505) (lf 3309947) (lf 44531361898505) (lf 44531361898505)) (lf 1925293) (lf 647245) (lf 16040911023)) (node (node (lf 30238650343447) (lf 13087522846) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 5839167571) (lf 16980599003)) (node (node (lf 103914386137229) (lf 138550545711156) (lf 103914386137229) (lf 103914386137229)) (lf 1531963) (lf 119311441764505) (lf 3408159))) (node (node (node (lf 40133852209159) (lf 3539287) (lf 40133852209159) (lf 40133852209159)) (lf 56628540203047) (lf 125908377215173) (lf 56631493189671)) (node (node (lf 10134659219) (lf 116557896908816) (lf 10134659219) (lf 10134659219)) (lf 90673421238059478307602444) (lf 5436448837) (lf 958547)) (node (node (lf 118207768879239) (lf 548899) (lf 118207768879239) (lf 118207768879239)) (lf 11363716799950764785684) (lf 102762089264516544363790356) (lf 1958079)) (node (node (lf 12819095695) (lf 14228676692) (lf 12819095695) (lf 12819095695)) (lf 68723570860085) (lf 8255135771) (lf 3162411))) (node (node (node (lf 110512261111943) (lf 3342691) (lf 110512261111943) (lf 110512261111943)) (lf 8486322024707295297670) (lf 56630687883271) (lf 66527500754985)) (node (node (lf 29138736029701) (lf 116558433779736) (lf 29138736029701) (lf 29138736029701)) (lf 7449468967) (lf 14832738445) (lf 1859763)) (node (node (lf 10330573015638421454856) (lf 1335403) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 30239992635415) (lf 12617969311018801217558) (lf 3350935)) (node (node (lf 6509830173) (lf 116561655005256) (lf 6509830173) (lf 6509830173)) (lf 851282596235411612) (lf 53332555767837) (lf 3506485))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 88521357631641) (lf 13422649416) (lf 88521357631641) (lf 88521357631641)) (lf 4228341791) (lf 105181121531399715726917660)) (node (node (lf 110511187370117) (lf 3539301) (lf 110511187370117) (lf 110511187370117)) (lf 57727112224777) (lf 113812943986823) (lf 66527500509225)) (node (node (lf 46732801187861) (lf 10201423896) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 7449747535) (lf 8121131093)) (node (node (lf 119309428072601) (lf 16912769148) (lf 119309428072601) (lf 119309428072601)) (lf 11437512780695877238806) (lf 14564384967) (lf 3383707))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 15772336214) (lf 1351717) (lf 1351717)) (lf 516145) (lf 1761439)) (node (node (lf 918828892453707908) (lf 3539315) (lf 918828892453707908) (lf 918828892453707908)) (lf 828759099802173576) (lf 99135754527527676485861384) (lf 16980484301)) (node (node (lf 99516339626117) (lf 125354795368476) (lf 99516339626117) (lf 99516339626117)) (lf 97318524493969) (lf 53331750395977) (lf 2040024)) (node (node (lf 981886983952621714) (lf 12080144436) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297257) (lf 53332287332425) (lf 3408153))) (node (node (node (lf 11208302727) (lf 3342673) (lf 11208302727) (lf 11208302727)) (node (lf 125906229502117) (lf 138553901154406) (lf 125906229502117) (lf 125906229502117)) (lf 55531042054213) (lf 107598678076773038304280612)) (node (node (lf 6493974569610265067656) (lf 3383707) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1053944579064430754) (lf 876635) (lf 16040911023)) (node (node (lf 47830836371475) (lf 125354929586206) (lf 47830836371475) (lf 47830836371475)) (lf 12550840499) (lf 6107586579) (lf 2072701)) (node (node (lf 8117414157133615939724) (lf 117659958689846) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8254873627) (lf 119311307448473) (lf 3309861))) (node (node (node (lf 22541666230281) (lf 3342685) (lf 22541666230281) (lf 22541666230281)) (lf 96218610196615) (lf 125908377182341) (lf 127008828350631)) (node (node (lf 14161240211) (lf 138548129792016) (lf 14161240211) (lf 14161240211)) (lf 11611185293) (lf 7315497029) (lf 1007715)) (node (node (lf 118209782210711) (lf 14227767331) (lf 118209782210711) (lf 118209782210711)) (lf 103915996995749) (lf 121510599237843) (lf 991329)) (node (node (lf 2214846493) (lf 15301640259) (lf 2214846493) (lf 2214846493)) (lf 4094009373) (lf 14832853147) (lf 3391789)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (node (lf 88521290514576) (lf 117661971955796) (lf 88521290514576) (lf 88521290514576)) (lf 11732412989545260630046) (lf 139103053717709)) (node (node (lf 110512261177481) (lf 3506535) (lf 110512261177481) (lf 110512261177481)) (lf 10920940892388331913224) (lf 127008023109831) (lf 1007723)) (node (node (lf 86321931657363) (lf 86871887822876) (lf 86321931657363) (lf 86321931657363)) (lf 11745419407) (lf 14027448519) (lf 8389566517)) (node (node (lf 7969822190145161576596) (lf 13087604776) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091751) (lf 972895731106496662) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 15435874400) (lf 55528894308389) (lf 55528894308389)) (lf 1441185969645944864) (lf 6510321745)) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (lf 876589) (lf 119311039013001) (lf 139104127590573)) (node (node (lf 6641530511650192507012) (lf 138548935098396) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686313) (lf 14027448465) (lf 16711876792)) (node (node (lf 51129505521685) (lf 117659824472116) (lf 51129505521685) (lf 51129505521685)) (lf 136901614280857) (lf 48933972287513) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (node (lf 8412526040113556504708) (lf 16913358972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 55531042021381) (lf 130307497435301)) (node (node (lf 7674638256168252850312) (lf 85771570872336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288702989) (lf 1794253) (lf 15973843120)) (node (node (lf 47832446984199) (lf 138549069316126) (lf 47832446984199) (lf 47832446984199)) (lf 12550824083) (lf 14698602707) (lf 114852565098911132447113276)) (node (node (lf 34636696838159) (lf 12214689846) (lf 34636696838159) (lf 34636696838159)) (lf 16845873339) (lf 977398781112287384) (lf 3326247))) (node (node (node (lf 79791760533807327459983364) (lf 3440993) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127004935774343) (lf 1630279) (lf 127008761233574)) (node (node (lf 29138736029715) (lf 10939990040) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 14027432133) (lf 811059)) (node (node (lf 7896026205551489900678) (lf 786467) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 846777897163571364) (lf 990910679573217428) (lf 3195139)) (node (node (lf 2214846481) (lf 876611) (lf 2214846481) (lf 2214846481)) (lf 103916399665309) (lf 14698569883) (lf 3244337)))) (node (node (node (node (lf 873787397950718084) (lf 3473729) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 303139) (lf 14227955796) (lf 303139) (lf 303139)) (lf 105015642808479) (lf 1135028616763703500)) (node (node (lf 24740957921293) (lf 3342701) (lf 24740957921293) (lf 24740957921293)) (lf 101716705222821) (lf 8486466157489704943750) (lf 2056427)) (node (node (lf 117108525670547) (lf 98966515908636) (lf 117108525670547) (lf 117108525670547)) (lf 16040452239) (lf 16040714439) (lf 8121147495)) (node (node (lf 17044376608787) (lf 11275075624) (lf 17044376608787) (lf 17044376608787)) (lf 855785096552530070) (lf 66526426882133) (lf 3326223))) (node (node (node (lf 13221798021) (lf 3539273) (lf 13221798021) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 16912449632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 680003) (lf 6913040483)) (node (node (lf 927837191354310790) (lf 3187075) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433773) (lf 972888033719779464) (lf 1648378493627121710)) (node (node (lf 30238247673875) (lf 98966650126366) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 14027399313) (lf 8255135803)) (node (node (lf 85837127663781805736280076) (lf 12080472116) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1116994424628740248) (lf 66526426767385) (lf 3490077))) (node (node (node (lf 1122313) (lf 3408215) (lf 1122313) (lf 1122313)) (lf 30239321546759) (lf 117111747322053) (lf 1062975421309026468)) (node (node (lf 1812127763) (lf 98965710602256) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 1794243) (lf 15839396016)) (node (node (lf 118207768879251) (lf 12080930868) (lf 118207768879251) (lf 118207768879251)) (lf 29140480991253) (lf 1744981) (lf 139104999932092)) (node (node (lf 10551816850382935736334) (lf 13422362691) (lf 10551816850382935736334) (lf 10551816850382935736334)) (lf 1548349) (lf 1794139) (lf 3457321))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 110510650499207) (lf 110510650499207)) (lf 8486322024707362447522) (lf 47833655336967) (lf 57731273498697)) (node (node (lf 15944596496389) (lf 10201096216) (lf 15944596496389) (lf 15944596496389)) (lf 7449485359) (lf 15906480325) (lf 2056403)) (node (node (lf 13745439023113) (lf 15435874339) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163456660) (lf 1761367) (lf 3293443)) (node (node (lf 53328528777241) (lf 16644595832) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971885) (lf 51133398294557) (lf 3391797)))) (node (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 14362083414) (lf 1351843) (lf 1351843)) (lf 860289795624386718) (lf 1135028616360984732)) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 57729259986953) (lf 13429788191944845393964)) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (lf 3288703017) (lf 16040714383) (lf 7986798647)) (node (node (lf 10404369013426501148690) (lf 15771959336) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101717107974313) (lf 53332287348761) (lf 3211543))) (node (node (node (lf 4764852231) (lf 3293515) (lf 4764852231) (lf 4764852231)) (node (lf 99517145063557) (lf 136354743648356) (lf 99517145063557) (lf 99517145063557)) (lf 1728707) (lf 1876069)) (node (node (lf 26939175837705) (lf 3342715) (lf 26939175837705) (lf 26939175837705)) (lf 1532079) (lf 745549) (lf 1958095)) (node (node (lf 47830836387863) (lf 109961766567966) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 6107603027) (lf 16980598971)) (node (node (lf 121508719730837) (lf 12214362166) (lf 121508719730837) (lf 121508719730837)) (lf 4228358203) (lf 136903762043081) (lf 3490079))) (node (node (node (lf 40134925950983) (lf 3359067) (lf 40134925950983) (lf 40134925950983)) (lf 56628540137479) (lf 117111478853765) (lf 108203214782563847118798918)) (node (node (lf 12013707411) (lf 117657408552976) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 6241787981) (lf 958515)) (node (node (lf 118209782161559) (lf 1335363) (lf 118209782161559) (lf 118209782161559)) (lf 11363716796102272647188) (lf 102762974726248130400632852) (lf 16779165886)) (node (node (lf 7010483411371519295630) (lf 14362001475) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 68723570860061) (lf 12765696388745191374874) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3375461) (lf 84122371432581) (lf 84122371432581)) (lf 1384489) (lf 98531217785703672605851654) (lf 57731273269289)) (node (node (lf 46730922074117) (lf 117657945423896) (lf 46730922074117) (lf 46730922074117)) (lf 4228243471) (lf 15906480269) (lf 1728691)) (node (node (lf 10330573015638421438472) (lf 1925283) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 34638307581975) (lf 12618104419557713788950) (lf 3416479)) (node (node (lf 2214797329) (lf 117661166649416) (lf 2214797329) (lf 2214797329)) (lf 1135011022429913260) (lf 68725987057741) (lf 3522869))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ea39cc68f0e71 0x15ea529c4750b36 0x16745084a5588f6 0x165c50f4a57941e) (w 0x24b22d4ca570b52 0xd141cb4a578c26 0x49c11f837694b3 0x297629e857e94b7)) (q (w 0x15f252fc8c31101 0x21542bec5830dc6 0x5f42c1c7a50f0e 0x15f2531c59f14c3) (w 0x4041ae4a658b3e 0x29a619c871514cf 0x20b4535c8c710a9 0x198c377838694db))) (q (q (w 0x1e043c1888d100e 0x9642be885910b6 0x1e0639084750cfe 0x1e94537c8c71001) (w 0xce40bc838514e3 0x230c4604a738202 0x29d637e866c9183 0x29de0a2859902f1)) (q (w 0x15bc350803508d5 0x152c39e87530ada 0x29ee53587a494f3 0x1bc42bf4a7d8afe) (w 0xce41c24a7f8dca 0x1d4a541c14d1503 0x4540e04a858e76 0x5342c04a878342)))) (q (q (q (w 0x2a2629e87210b2a 0x2a2e096845f0ae1 0x1b741f180f906b9 0x4fc5324a8d8de2) (w 0xc341c7827c94cb 0x2a4654289bc951f 0x2a4e4de86a11365 0x2a5650e86a11425)) (q (w 0x26b254bc6370cbd 0x2a664dd89ab0b8a 0x2a6e2e485cb13f9 0x2a6c50585c71435) (w 0x23ec2e288fc9537 0x280254eca9b1216 0x240451a8a9f8b96 0x1ece46187b29543))) (q (q (w 0x2122551c1250add 0x1574552c855118e 0x1ed2553c53d0af6 0x204a3fcc7f9115e) (w 0x1a845424aa99186 0x1e4c45c883a9557 0x1cec3ab47938992 0x2abe5528560955b)) (q (w 0x228e3c388a30de5 0x2ac61d583af1341 0x2ace39d83f70ead 0x2ad650085c71421) (w 0x287a55bc7271469 0x28d255cca010b82 0x122c02a4abb8e5e 0x2234450885880ab))))) (q (q (q (q (w 0x2afe53787f4957b 0xe5a560c6ed0c91 0x230c4254ac38836 0x18cc2ae886d158b) (w 0x12da563c53d0b26 0x1a843284ac988ba 0x6e43fc83609597 0x21ce43a88728ff3)) (q (w 0x2aa43fb48199032 0xf1c0cf4aa9885e 0x12242c743c78bba 0x1ed4457884c8bbb) (w 0x158e0dc85630f6b 0x26ea426c4570ad9 0x2b3655889890762 0x28b2567c73b0ea9))) (q (q (w 0x1e7c0a84ad18cea 0x2b56537881095a7 0x26ea2edc5db0c65 0xe0a56bc9ab0b96) (w 0x15d217fc2ff05f6 0x20041c14ad988ae 0x2b7619c835e95b7 0xd661b186df06b1)) (q (w 0xd8e4dd81251435 0x1e8a56fc6a10eb1 0x1be43aa47798ef2 0x1ede3c187b68f47) (w 0x13243f18869107d 0xd241b84ae1856a 0xdda572c11915c7 0x1b043674ae78476)))) (q (q (q (w 0x1b742b24ae98d42 0xf5c3ab455d8aba 0xad43be87e48acb 0x1fdc46188ac8fcb) (w 0x2bb6135839a95d7 0x1d5a577c6ef0c91 0x22a43d04af187f2 0x2bce309856e8f43)) (q (w 0x13be25b84ef0971 0x1fda57ac2df058d 0x27dc00b4af79186 0xec44e949f79306) (w 0x1a9c3ac4af9874a 0x21d43fe4afb8c2a 0xd7c57fc85115fb 0xce4581c5611603))) (q (q (w 0x172c5144b058e2a 0x170c4ff4b078b82 0x213a583cb071416 0x1584584c8831142) (w 0x1cec5784b0b8c92 0x2c3e1fc8370961b 0x2142588c413058d 0x1c545814b1390ea)) (q (w 0x2c5e1d68728962b 0xa9258cc2071289 0x1d6258dc21f0442 0x231c4444b1d8d32) (w 0x1d5a590c87f163f 0x1bc42b04b238be2 0x1f8e3f182b4964b 0x2c9e4cb83b11469)))))) (q (q (q (q (q (w 0xaa2594c26f054d 0xcbc36b4b2b865e 0x24f400b4b2d8d52 0xe644ad493d9266) (w 0x1b3a597c2210446 0x2c3a598c2a905d2 0x184456c4b0f868a 0x2cce2c8872695b3)) (q (w 0x287259ac7651455 0x26b259bca0d0b4e 0x26b259cc9ab0b4e 0x23d259dc8fd075e) (w 0x269259ec8f30746 0x2cf659e83a9075e 0x2cfe47d85a711f9 0x28725a0c5a71325))) (q (q (w 0x230c3e94b438eca 0x2d1e1448b458fee 0x20525a4c11b0329 0x19523eac7d5115e) (w 0x1d14380481588ba 0x2d36378835c9697 0x23aa5a7c5c50e4d 0x22bc4184b5183e6)) (q (w 0x2d4e45487709063 0xb1a5aac0030fc2 0x20f25abc3f107ee 0x2d4e264800316a6) (w 0xdca5acc33906b5 0x14542494b5b868a 0x10f45a787270b76 0x20ba5afc05316bb)))) (q (q (q (w 0xe0a5b0c84b1186 0xfec1634b638672 0x1df43bd4b6587e6 0x1df61a480e88ef7) (w 0x13243c688b71071 0x156c376864496cf 0x22063bf884b1102 0xd2c3804b69905e)) (q (w 0x2db643a885a96d7 0x4545714b6f900e 0x2dc6117828895c7 0x1c025b9c34b058d) (w 0x41c2af4b758e7a 0x19225bbc7150bfa 0x2d8a5bcc22f0d0a 0x15ec42d8783100e))) (q (q (w 0x23ca5bdc4030e42 0x9d429e8b7b075a 0xe3c18688ff11ea 0x1c9c394875f0b0e) (w 0x944110846f0e76 0x1d944864b7b80a6 0x2d7c47e8b7b16fb 0x15ea5afcb330cd2)) (q (w 0x1b325bdc53d0e42 0x1c9a171c6d505c6 0x16ec3934b7f8b0e 0x2e0e5b7857c9703) (w 0x1ac2541c7211505 0x1b525c2c6cd05c6 0xa4c13a4b878956 0x1d0c1634b89860e))))) (q (q (q (q (w 0x2e365b783869717 0x2e3e0a283390afa 0x246a531c13f14c5 0xb1a5c8c8d90412) (w 0x21d441a4b9385c6 0x1eba5cac7d9106b 0x111c2ad47af8f0a 0x2e6607d8916972f)) (q (w 0x1dc63b987710005 0x5fa3b9c78715b5 0x1bc42af4adb8f4e 0x1fdc425835f1737) (w 0x1b5427986b0973b 0x80c0bf4b9f8d9e 0x128a5d1c06d1743 0x19c0be4ba58d0a))) (q (q (w 0x2ea62a78b4a974f 0x26ca5d2c06d1749 0x270a5d5c9ab088e 0x247a5d6c9cb088e) (w 0xdba5d7c91500da 0x1e143ed4bb1868a 0x2ece41b828d0fb7 0xb1a404c7851011)) (q (w 0x68c0e34bb584d2 0x2ede0808adc838f 0xad23c2c7850ffd 0xe8c5ad47ff96aa) (w 0x1f863f082b496ab 0x13225adc06d0945 0xfbc163483d907a 0x230c3d343ef87ea)))) (q (q (q (w 0x2eee0bf8bb98fee 0xd7a5deca5f105d 0x1c543fb884b164a 0x2f0641a84a0977f) (w 0xdc25e1ca5f0fa5 0xb941b84bc58066 0x1c54080835e978f 0x20ce45088329793)) (q (w 0x4045cc4bcb8f56 0x2f361d18bb09733 0x194a5e7c3a314b1 0x2b143d34bd18d5e) (w 0x1db43b5800297a7 0x2f5e101817c97ab 0x160442a87870f4a 0x1ca25ecc721028a))) (q (q (w 0x14dc0674bdb8746 0x239c07d892f0412 0xc1c0bc894f141a 0x102c0368067061e) (w 0xeb44d182750406 0x1e9440383890e52 0x215442d87870f06 0x275439081450b02)) (q (w 0x14c128822108de 0x2f6402b853d1666 0x2ccc2378bdb13aa 0x2dfc515853d16be) (w 0x2f6653587f48f07 0x1c840a28bb70b02 0x1f5a5eec7150a7a 0x2f7e3d587d79142))))))) (q (q (q (q (q (q (w 0x2ccc5f0c46f0af5 0x14dc3a18b9297c7 0x19c50688e70ebe 0x1dfc3d3817f00da) (w 0x293c3728bc90fee 0x71a3fbc2030202 0x1b3416386b109fe 0x114c31f853705c6)) (q (w 0x8243b5876d103e 0xc50688e7129e 0x4e409f83d7125e 0x7c036805b00ce) (w 0xd645bb85f10bf2 0x2e745df817f02f2 0x1dfc3d287f51092 0x2f8c42a88570f0e))) (q (q (w 0xe3c4d182030fee 0x2f744ea826d04e2 0x2ccc334822108de 0x14f44fc8985149e) (w 0x2e3a0e3c1010e2a 0x268c13689d50e42 0x12a432a8a41045e 0x94423787270b9e)) (q (w 0x155c5af8b330cce 0x1e0c4de8b7f1456 0x29ec2c044ff844e 0x1c840a28a770ccf) (w 0x13fc0e346b18a7a 0x2dfc5158783137a 0x16020e3c72916be 0x1e145e444ff971a)))) (q (q (q (w 0x1db634b8b8a8ed7 0x1dfe2af8bd302f1 0x1e0e10b821b1791 0x71a3fbc14102f9) (w 0x7b453141c78eca 0x1ea645787a894c7 0x22be390840b0711 0x2e2253bc73b0ebd)) (q (w 0x14c36a8b5f8442 0x173c25587290cd2 0x2e262ab8b7f0e4e 0x2e245c5c38f14ed) (w 0x71e0e387290cd2 0xe061c486e50701 0x29da1c4c5c50925 0x9d25c4c669061a))) (q (q (w 0x143c2494b8b9716 0x2dfc21e86d5170e 0x1c9c33480530526 0x8845c48b8b0e52) (w 0x2e26394866900a6 0x19525c5c7651345 0x1bc42c04b8f88ce 0x2e7607e817e9727)) (q (w 0x2efe11786850515 0x1e1e3c38801070d 0x71e5c481c71685 0x20063d68afd06b9) (w 0x2f2c0be46d98db2 0x2e2609f893e95fb 0x24d25e5c4670ae9 0x2efa5eec93f00da))))) (q (q (q (q (w 0x2e041c44be380da 0x71a1c4c43d0e4e 0x1b520e3c05316ba 0xea42498b5f0a1e) (w 0x1c9c39485c30b96 0x71c3348053087a 0x21d4442864c838f 0x2f962e4872c96bb)) (q (w 0x1f42397c5cb0e5d 0x170c3934be7918e 0x2fae2e5872697d3 0x31a27fc72109fd) (w 0xf341ff4bed861e 0xe2c5b7858087ff 0x1724393438b8e42 0x1c9c5c3849297df))) (q (q (w 0x2d7c21e8b7f0a2a 0x16644d74bf180a6 0xd725f9c8f3135a 0x19a45f84bf5957e) (w 0x124c25582e297e3 0x1d7c3b685150e4e 0x2fc4138838f16fe 0x19a4029843d0442)) (q (w 0x13dc3294bf18e52 0x2e542514bf78caa 0x1b422385af051a 0x19142218574972b) (w 0x3ec0fa86b097f3 0x2ff63ed828897f7 0x19125fdc59917f5 0x231c43f4bff8dc2)))) (q (q (q (w 0xd7c37786469803 0x1b5427986ce9807 0x301e18780b6980b 0x30261468bdf02fd) (w 0x302e24784850b9d 0xa32358c5990d61 0x3c0b54c0d80da 0x3ec48c4c0f8026)) (q (w 0x304e05880ce9823 0x2b8260ac6050abd 0x5aa60bc1990336 0xb1a0b5c007000a) (w 0x2d842534c198d8e 0xd145e28bcc96c3 0x2974552855e978b 0x307638885609837))) (q (q (w 0xaec1a3824d06dd 0x3086461888a983f 0x128a611c6ed0cc5 0x18ec3364c2594da) (w 0x21d44478662984f 0x16041c5885b0dde 0x21d4442485b8e3a 0x2c2658486449853)) (q (w 0x2232615c6990ea9 0x3084425488d9142 0x2eac2ca85609097 0x2222610c4990a7a) (w 0x56c13c488997ce 0xe541cb8221060e 0x2a405587fe97cf 0x7440ea8199032e)))))) (q (q (q (q (q (w 0x11bc33941e583ca 0x21465ae8850985b 0x19ba441c8a11105 0xe52450c25108de) (w 0x308c2c04b5d84e2 0x30c653588aa985f 0x1d520d1c1a307a9 0x300442a4c338d42)) (q (w 0x2bd61848af490ab 0x1d7a600c1250ae1 0x1bf41b74c358dea 0x30e637e8372986f) (w 0x129a3bdc77b0005 0x9cc1cc406b80d6 0x2c4620c8b109877 0xdca61ec2bf0801))) (q (q (w 0xc441ca4c3f8492 0x310639d84190ebe 0xd1452c830d0731 0xfc462082c69887) (w 0x310c1634c4587ee 0x18dc3304c478e7e 0x2f1e5e383729893 0x5c6003800502e1)) (q (w 0x206a1e7c3cf0e01 0x2c4452c481b903a 0x313631b86629897 0x3112627c71d08ea) (w 0x30a43d64c45868a 0x5bc006816c9853 0x5be027839482db 0x3052628c59514b9)))) (q (q (q (w 0x305638185970a7a 0x15ea60dc53d1835 0x20743e04c5388ea 0x2146428855a8f83) (w 0x31561a281591585 0x315e3a986f50cad 0x316650684471481 0xb9e01782e70499)) (q (w 0xb9a025c04b180d 0x88413d42e7843e 0x9de110827684f7 0x125a1a8c22306a1) (w 0x10f424a4497887a 0x18f6220863c892b 0x1552249c43d0925 0x10ec2364555887e))) (q (q (w 0x11a621d846888db 0x9d2235c43b08d5 0x88413e42758442 0x9e6110827884fb) (w 0x92a126c21f0499 0x87c127424b843e 0x2a3e1108a8e849f 0x2bd2603c3a118a9)) (q (w 0x1a2434f4af5843e 0x98e10c82628d3f 0xd0a130c21904c1 0x10cc22a43438436) (w 0x114e219845288ab 0x11fa240c4350901 0x1a2c35b447f886a 0x114621984508d6f))))) (q (q (q (q (w 0x18e235ac68b0d69 0x85c11b46398d1a 0x8e610b8238846f 0x2ca256ec70915b9) (w 0x1c545db4b2980fa 0x2f161d18bc4976f 0x294a627c677189d 0x1c7452a4a538e3a)) (q (w 0x2de63898b7894ab 0x2cc2457c14d115d 0xb0c60f4b31865e 0x29e626b8a78983f) (w 0xa5cac6851729 0x1dbc00147778eee 0xe3ba80028edf 0xad23bac7dd0569))) (q (q (w 0x1f9c16e42b58fbe 0xc163f4830485bb 0xd0a3eec7f10685 0x20e426443438fe6) (w 0x1f9e41d84c88fbf 0x13223f4c83f0991 0x217c2ef44c99082 0x177e43085de8fe3)) (q (w 0x18e23f9c87d0c71 0x21e431c483990f6 0x20ee45286f28c73 0x1ce2379c8a70de5) (w 0x22fc39c483f9176 0x1ce645e87389083 0x1fc23ddc8c70f75 0x230c16e47f1918e)))) (q (q (q (w 0x177e46185de85bb 0x1eb241dc8c31075 0x21d43df47ad90ea 0x1ee640e87b88f7f) (w 0xc123ccc81d0f31 0x22dc3ba4305903a 0x1f7e45b87de8eeb 0x219231cc8b70c71)) (q (w 0x22e43b7481d9172 0xad645c82b48edf 0x1f123f3c8b90fcd 0x22a43e547c59152) (w 0x208645488208f97 0x1e52001c89b0005 0x21a4411479590d2 0x20a643488289047))) (q (q (w 0x1fa23bbc8690eed 0x203c3cb47e990d2 0x1f3e40787ce8f2f 0x5a3c8c80f0f21) (w 0x10fc00b44d389a6 0x10ee21d8016887f 0x5a407c9f3002d 0x10f400b44318862)) (q (w 0x11062208016887b 0x5a266c4cd002d 0x263c00b44d789ae 0x21864f4801690bf) (w 0x5a432c9d9002d 0x27ec00b486993ba 0x21e64f0801690eb 0x5a43dc9c1002d)))))))) (q (q (q (q (q (q (q (w 0x23e400b487d93da 0x22964f280169137 0x5a453c9a9002d 0x247400b48a991b6) (w 0x5600a84d8802f 0x136245bc96109b1 0x4426c400b8016 0x13664bf88b68023)) (q (w 0x203a31ec2250c79 0x257c218480f92fa 0x110611284408863 0x20e23f9c21d0fe5) (w 0x87431c4839843a 0x217e4a9885e8c73 0x2192430c97510c1 0x25a4434486592ca))) (q (q (w 0x21d64c3887490d3 0x21ea43cc96d10f1 0x25e443e487b92b6 0x226e477889a90fb) (w 0x229a452c9711149 0x234c45448a792ae 0x5e48980169153 0x300a45bc4cf14f1)) (q (w 0x2b5421748b9845e 0x193245dc40b1506 0x2bbc1ad48bd845e 0xcec3ff48bf845e) (w 0x117425d48c3867a 0x2f1c015824c918f 0x297c45f48d386e6 0x27da45fc71315ee)))) (q (q (q (w 0x292c0058011002a 0x56c0aa89f691b7 0x102c0a6838491f3 0x257e136866e923b) (w 0x93a4b0c8090709 0x9bc59482a505be 0x263e575835c92ff 0x26a6120834906e5)) (q (w 0x2b824e0cb11072d 0x192434482d109ce 0x11d44da49d98c8e 0x1ae436749dd9356) (w 0x151423b877093c3 0xdca4f2c57f0afa 0x27b61a289e9847e 0x27ce38c859714b9))) (q (q (w 0x27ee49f840b1385 0xa941ca841315e9 0x9b435c8a75054e 0x29e635c8a748827) (w 0x22ea56ac4430c89 0x2fd454148bb87c6 0x19b2575c40b0672 0x18ec577c6b904da)) (q (w 0x1fec44186469653 0x300e309875897eb 0x163a62ac5ab1435 0xc4c0634c5b8266) (w 0xcc1b74c5d8612 0x307e60f834718bf 0x722630c81f08a1 0x2d4a631c37705ce))))) (q (q (q (q (w 0x1572632c5410a7e 0x2f4c2ae4c6781f6 0x3ec635c17f18d3 0x2c941ae4c6d8bfa) (w 0x1caa637caf7158a 0x96c3ff4c718b76 0x9441444c7384aa 0x307c1b84c75844e)) (q (w 0x4dc3b84c1f868e 0x31e637b858e98ef 0x312263dc0f702fd 0xd1c0d14c7d84b2) (w 0x5f41bf828c98ff 0x8c419f87fe9903 0xa22641c28b0706 0x3202642c219042e))) (q (q (w 0x1dea640c7db0f5e 0x5f407f80f10282 0xd041c24c8782fe 0x156a645c1371913) (w 0x1a645674c8d8be6 0x3246320883a991f 0x324e078813502f1 0x146c64ac62111b5)) (q (w 0x1b8c1c24c9794ee 0x2b14537855f0de2 0x4f40bc87a70f4a 0x326e37883849933) (w 0x1e7264ec73f0ead 0x13e4053479d8006 0x328612c8662993f 0x325c651c4fb0ead)))) (q (q (q (w 0x236a652c73b159e 0x2b3c3ab84fb0c12 0x183c42644fb8e76 0x3b60768776909b) (w 0x329e0368447094d 0x5f2654c257070d 0x31da655c05b0276 0x1b40be4c778282)) (q (w 0x10dc219855a995b 0xdd41a283b8995f 0x224c34f4cb186ee 0x1faa659c6890fbe) (w 0x1f7c42147eb8eea 0xb4434f48438a56 0x11443bd8824996b 0x2e9265bc4330046))) (q (q (w 0x191a65cc4350866 0x1bbc3314cbb8d1a 0x32fe1798382997b 0x330610c82170515) (w 0x330e34d844d1101 0x198a086c79d0219 0xbc4624479d8086 0x3fc0bf42f785ee)) (q (w 0x220c4584cc580c2 0x1c5c31b87250c8e 0x113463248b18e0a 0x331e657855f0aba) (w 0x22d23cec0410f39 0x1dc43f74cc98f5e 0x332e313894e8fdf 0x1912270c4e11969)))))) (q (q (q (q (q (w 0x1b41454ccd8c6e 0x130c25f852a999f 0x4400a887a99a3 0x13ac3264cd38016) (w 0x1be43ab4cd589ca 0x156465b4cd786ea 0xbcc17a81d4996f 0x3366275864485eb)) (q (w 0x313266dccb50c99 0x1a643a94c4d8e2e 0x337e03684a499bb 0x129265dc6891975) (w 0xdc21d4ce18a46 0x3396036817e99c7 0xa2a3fbc05b0fed 0x36c2af4ce78042))) (q (q (w 0x4443040db81e2 0xa3a674c00b002a 0x19c2675c17f17be 0x87c6714ced8d72) (w 0x33be04c81b699c7 0x2642958791108d 0x1a34322479189c6 0x1aa45674cf18d12)) (q (w 0xb1a67ac3f719e7 0x9441ce4cf7983e 0x33ee00a843c99f3 0x19b256acad50ae5) (w 0x1b045ab4cfd8d72 0xc6c18f87e299ff 0x1af4138866c9a03 0x28ac58689229a07)))) (q (q (q (w 0x21e2682c5fb0bfa 0x289c00a800b0022 0x122c0b4858e9a0f 0x29dc67f8ca49a13) (w 0x292c4c18cf51622 0x9441454ca594a2 0x156a67fc7db073a 0x2d5c67b4d0b8a7e)) (q (w 0x1b4c278875299ef 0x189418488db0d4e 0x33dc360875f0c42 0x292c4c1873b19ea) (w 0x329665283b914a2 0x343630a860d11b5 0x9fc0b987651949 0x31f2652c7671452))) (q (q (w 0x22241464d0f8e3e 0x19245e1828a9a23 0xa2a689c63704b2 0x142c3314d1584b2) (w 0x1c7c31b867918fa 0xc441634c7d84b2 0x1bd439f866f0cd6 0x345e3ac87570d52)) (q (w 0x3466296853111b5 0x16246218cf519ed 0x25943b28a0d0e56 0x1b413f8a090746) (w 0x346e39f875499ef 0x322a68ec01510c9 0x2bc45d74c8b94e2 0x347268fc5f10bfa))))) (q (q (q (q (w 0x2bc430a800b0022 0x347c64c80fb175e 0x282439d86210c4a 0x27f43888765141a) (w 0x9fc5ee89fb1702 0x33dc313806d1386 0x2ebe0368a03194a 0x16ac5eecb8113f9)) (q (w 0x2ebe652806d175e 0x1c0267bc7651419 0x30a40bf4d1d8e76 0x2ec45e2824c9853) (w 0x1af43384bc58746 0x1f5c213828c9a3f 0x1aa43aa4d218f56 0x1dc2691c2c716ae))) (q (q (w 0x32ae6558c93198a 0x334a692c01119c5 0x18843128aad0c2a 0x1d944ea83f913a2) (w 0x27145d68c6d1232 0x2ebc6528bdb1702 0x349e404889099a7 0x29c60be8a710701)) (q (w 0x31dc3b88c8b02f9 0x34a629f8c8c9917 0x340429185270fd2 0x1f5c419828d194e) (w 0x1c443d387ab158a 0x329a695c4470d0a 0x344c41b84810a46 0x109c1158b951902)))) (q (q (q (w 0x321c63b882b0fc2 0x34ac0be87f7198a 0x19142708ca698ef 0x200c4028a5f1066) (w 0x22543f0833f0706 0x1c7c68982311916 0x111c34287110c6e 0x1f42270ca710282)) (q (w 0xa3419f87738ee6 0x322c11584e10fc2 0x111c3428d130462 0x1c7c53881410e22) (w 0xa343ea842e89c3 0x1384158831b07da 0x8c41158c8b1016 0x1a14388871f1a26))) (q (q (w 0xfb65388141088e 0x8746608bc30c91 0x8ac14744e1842e 0x209c41482b51a02) (w 0x329c25185230902 0x5f43d587d71066 0x111c270840506fe 0x94c12c87110d0a)) (q (w 0x4f453847d584ae 0x209e31389409017 0x15c407584271811 0x102c41385490b76) (w 0x4f45c088269053 0x110c4148bc394e2 0x20a43428bdc9053 0x27ee31389fa9053))))))) (q (q (q (q (q (q (w 0x2e940be846f18b5 0x32043ec88370f5a 0x1a142a485bb051a 0x102c21389fb104e) (w 0x189c49f49fb86f2 0x20a44fd8bc29813 0x189c4a34829994a 0x27ea5e1c40b13f7)) (q (w 0x20a45e18a71027a 0x27ee5bf8cec9053 0x94412c8b81142a 0x334c5d78ca51052) (w 0x17cc5b48ba49053 0x225c2648481196a 0x1a1422387111056 0x2dfe313894a96d3))) (q (q (w 0x24ea405c40b1015 0x102463b4c5b8c4e 0x111c34284e1080a 0x2ffc6414c778e22) (w 0x297c146831f196a 0x20dc41788090fb6 0x138425e8523194e 0x2ffe38884470d0a)) (q (w 0x17e429388710c65 0x2e545d28b691066 0x2da641584470902 0x2ffc653831b1765) (w 0x1a1444b8b690a46 0x2da65388141026e 0x1eac11887d70515 0x5045b48c870ef6)))) (q (q (q (w 0x31dc1f68a71026e 0x1a142708c6d0eca 0x336a1f6c711088e 0xf5c66b4b698502) (w 0x2da4147842f044e 0x297c43886330be2 0x20bc419881b0fb6 0x12f42918ca7106e)) (q (w 0x1a1422387110eca 0x17e4293863296d3 0x13246328c8c972b 0x20cc5628871172a) (w 0x2da42408ba5105e 0x321c075882b112e 0x1a14270817f198a 0x95c12c8711088e))) (q (q (w 0x1f561a983ed0faa 0x31ac2ad80ff18c9 0x2e54438c62f0a46 0x2b14419886f094e) (w 0x1f543d387ab0f52 0x1a1427083ed04ae 0x2dfc62d8ccb088e 0x1c443b283531812)) (q (w 0x13864fd8a0487db 0x2e546788871094d 0x138422386851972 0x2b1452f883310de) (w 0x864128825904ae 0x29c43d387ab0f52 0xfb4205813d02fa 0x27ec51c43ed8e22))))) (q (q (q (q (w 0x4f4538825104b2 0xfb45e18627128e 0xfe457d43ed994a 0x334c1f6882889c3) (w 0x344433143ed975e 0x19e431b871f04b2 0x16ac2d98bdc8f53 0x5f21f6cca507da)) (q (w 0x22023eac28d17be 0x2b3c3ab86990be2 0x87c1b748298e76 0x17ec4ea48718446) (w 0xfb610183ec93f7 0x33ea414c7111051 0x32825b4c4830916 0xb9c0e04b7f8e3e))) (q (q (w 0x46421e4b9586ea 0x2ebe1a38374974b 0x9d25d9c76510e9 0x2f0e337866b0622) (w 0x12c231ec6950c79 0x15c25eec4b9005a 0x317c1b84bdf8232 0x30262df872697ff)) (q (w 0x2b3a1f6cca507da 0x2bc448c4c5f9946 0x30aa63bc5f10bfa 0x1e4c0564c2b87ae) (w 0x14a429185270bae 0x11bc28a84a50c56 0x288c35c867103aa 0x94c12b87bb1066)))) (q (q (q (w 0x1e943d5825104b2 0x4f4205817d14e2 0x80c51289df1286 0x1d7a3c9c06d0b66) (w 0xcac3b682c7082a 0xfb459a47bb8662 0x1a9c3078a849903 0x18a43118d071907)) (q (w 0x2f6c4e387931902 0x329451089ff0d0a 0x1c9c1f681730b9e 0x2c40664793994a) (w 0x10743af4c878656 0x31145e24c8b8d82 0xfbc1b84bc58746 0x17143954c8d8256))) (q (q (w 0x1d541748bcc9947 0xe8c39d8c45178a 0x289c13f8c81178b 0x32941f689c712da) (w 0x329e2c8872a979b 0xdd23ddc7bb0da9 0x17c46824cb98dfe 0x31401b84b49983)) (q (w 0x3ac1ba8b95049a 0x250c1a383d31932 0x18a428a8d23066a 0x29dc36a84030612) (w 0x1834683852d0d7e 0x289c27083f915e2 0x164467a873b12da 0x1c9c2e28a0f0e22)))))) (q (q (q (q (q (w 0x317c68340c59442 0x188c36086bf16ae 0x100c2058a771286 0x2e5639d896d144e) (w 0x2ab462f86230c31 0x32644a18c8b16ae 0x31449180fb172a 0x171450787111982)) (q (w 0x9fc393873b0b22 0x28844b68a27194a 0x2f343c983ed0406 0x4f44a140c59902) (w 0x1e4e3888c9887db 0xe125caccaf13b5 0x11aa5e6c13d0816 0x1adc32f4c5f89ee))) (q (q (w 0x2214589855a9903 0x4f420581d4994b 0x1fae3f583249983 0xe0a547ca8f0545) (w 0x334e38f840904ba 0x197a66dc25f070d 0x1b42283c5070a0a 0x1ae433546d18d72)) (q (w 0x3416205838099f7 0x3fc2ae4d11827a 0x2fc43364d13889e 0x16342494bf18cd6) (w 0x1caa695c0510a2a 0x133c30d4d2d8b86 0x9c053461b8c3e 0xdc2013c0cd019e)))) (q (q (q (w 0xc443af40a7823a 0x187e28a8496819b 0x34be04381210329 0x1d3a698c6a10ea5) (w 0x111c2514d338d36 0x1a8c36b4d3588ea 0xc4433482789a6f 0x2d9c04c466980a6)) (q (w 0x34e603d843e96cf 0x265a69dc14d13e5 0x30e432a4d3d8ece 0x2f5440f84529a7f) (w 0x350604f80d088a7 0x194a611cc2314a5 0x21426a1c6a5048e 0x71c3364851888e))) (q (q (w 0x1c445cb41c78cd6 0x351631d8652972f 0x31a6a3c63b0ca1 0x29726a4c0b1060e) (w 0x16fc4c84d4b8e3a 0xd140b78bce9a9b 0x1cec622875682df 0x354629086d29a9f)) (q (w 0x15f2633c44718cd 0x13c13c4d5388ea 0x355e31d81c69aab 0x1dea16bc2d71965) (w 0x13244f281390286 0x2af432f4d59907a 0x2af43314d5b8afa 0x357e18382789abb))))) (q (q (q (q (w 0x319a6b0cb090ac1 0x49c61f4c678b5e 0x169c223855c987f 0x7640ed81c29ac7) (w 0x86410d838283b3 0x35960a2858083b7 0x15ba6b3c63b0e01 0x31b26b4c56d006a)) (q (w 0x31a40bc4c6d83ee 0x7dc2fe85ab18d3 0x2145a44d6b81f6 0x17ec3868cae9693) (w 0x35be07c81789adb 0x15726b8c20302f1 0x35926b9c0fb0bfa 0x1c8421b84350b32))) (q (q (w 0x35de57f835c9aeb 0x35e636284850cd5 0x19b26bdc76713c5 0x1ae44f086530522) (w 0x2c21842918c76 0x41c1ae4431802a 0x35fe174824a9afb 0x328621c84351941)) (q (w 0x15c2327c64f0ae5 0x3043c84d8188ba 0x360e09e8c5a8f23 0x221a4b0c96110b9) (w 0x29ac5bd4d8597fa 0x36261eb8aac9b0f 0x221a6c5c73b1915 0x4043584d8d8f0a)))) (q (q (q (w 0x36461d783709b1f 0x364e45187f506b9 0x246a6b9c5ab1ae5 0x29a44d383f917f6) (w 0x10d46ba885d0f0a 0x13d42b84bfb87ae 0x19fc6504d758ade 0xec43944d958e3e)) (q (w 0x197a6ccc98d1b2f 0x2c5c4d34d9b8d66 0x316e6888c5a9b3b 0x7446cfc7bf100d) (w 0x368609e8bcd0816 0x33ea6d1cafb08d1 0x1a843294da58c76 0x36a623486549b4f))) (q (q (w 0x15826d5c04f0b1d 0x10cc21b87150202 0x36be1d787289b5b 0x2de46d8cd8710fd) (w 0x36ce21c8433086a 0x279c6dac6b91aad 0x1ca41d8898d1b66 0x172c4ed89d713c6)) (q (w 0x2fc26dbc5910b92 0x36e635c875f0dea 0xda43294dbb8806 0x5f26dfc7551b7b) (w 0x167c6b24dc180d2 0x370e3908437086a 0x223c6e2cb6d14a5 0xce4387835c9b8f))))))))) (q (q (q (q (q (q (q (q (w 0x15242dc884c9b93 0x372e08f8af2909b 0x12ea6e6c5490b7a 0x367c1c24dcf8a5a) (w 0xce441d4d9f83a2 0x374e19c835c9ba3 0x1c926eac54d087d 0x15342b74dd78d06)) (q (w 0x10c600884309bb3 0x375a68dc6a11a35 0x27c42184dd78e36 0x27c618486d28863) (w 0x376e38385970e49 0x19526eec54d1b01 0x7d40bc4ddf8c76 0x378e27a87529bc3))) (q (q (w 0x35dc2b04de589ee 0x379e57b835c9aef 0x27aa6f4c3af0e55 0x1c7c6504deb9b2a) (w 0x37b61d88d2c9943 0x23dc4ed82031b1d 0x1c9c1d889a70b8a 0x26fc21a8729162e)) (q (w 0xf941ad4d8f93c6 0x35b45528dc29bdf 0x1772552c9db11ee 0x171455245dd8aa2) (w 0x278c4df85910b96 0x2a963938c0913be 0x279c6f8c73b1865 0x32864df8ca10cf2)))) (q (q (q (w 0x1a644f387110c95 0x10cc39d8acf1866 0x1bf41ba4df38872 0x1ae46f98bf1044e) (w 0x363c4c68ca113d6 0x40452f888d134e 0x2fec42b885901d6 0x276c1018dc30d62)) (q (w 0x1c9c2e585c511ee 0x26fc21a8aa513f2 0x1ac660489df13c6 0x2a966db8b1f1bd5) (w 0x1ac44eb8d6d1092 0x170c4ef85c913b6 0x26fc393859113c6 0x275a5fdc3af134e))) (q (q (w 0x170c4ef86b1154a 0x2aaa552c9bf0e4e 0x21245ca8ca18be2 0x279c5fd89f9154a) (w 0xebc4d387151b66 0x276c35889d70e52 0x16442e189df0b92 0x2a966cc89bf0e4e)) (q (w 0x2e5629a80a101a1 0xccc31486230862 0x1a448d88d91722 0x5f407c893b00ae) (w 0xce41018d71179a 0x20240a28b17134e 0x1c846e1885d0f5e 0x275c55288f70b66))))) (q (q (q (q (w 0x10c64df89e30d62 0x10c44c6806d17ad 0x370c0a2885d0f5e 0x2a9447b85b3137e) (w 0x10c64f186b113ae 0x4046d68bd302f5 0x1cec1fc8c329277 0x36546da89ea9723)) (q (w 0x27e46b68849163e 0x246c21880c51722 0x16cc4df843318da 0x2a9447b806d13c6) (w 0x24ea4f5c6b113ae 0x276c4f589a71b06 0x277c4f185b31702 0x1ac44eb806d0862))) (q (q (w 0x24ee4df8aa511ee 0x277a4f5cdad1b39 0x2e825e9c4311702 0x27ac42987af0202) (w 0x23dc2d98bd313b6 0x278c35889d7154a 0x26346ce893b131a 0x94462d4ba19276)) (q (w 0x269c5db82270546 0x1a446c8333162e 0x20243c28ba100ae 0x2f4c4ed89eb10a6) (w 0x10c44ef893b131a 0x275c55288f70b66 0x10c64f189bf0d62 0x10c62188d7b13e9)))) (q (q (q (w 0x1b3a358c52d0da9 0x1faa289c6d70a26 0x12c23f5c9ef12ba 0x2366241852d08ba) (w 0x1b3a49dc2270cb1 0x1afc36a495d8d86 0x10cc33a8644937f 0x4cc1c349eb8872)) (q (w 0x1cb61d4872c93df 0x1942552c5310975 0x35fc3284ba18df6 0x2fee37d8bd38caa) (w 0x316e4558a6b0af5 0x64a6b6c1131bb9 0xea43944d7f80f6 0x10c46bd89f51b07))) (q (q (w 0x19142f88cdc9af7 0x363e136839899bb 0xdca6cac3a917c9 0xe726ccc2410222) (w 0xe7c1b84d9d8836 0x36ce04184b29b5b 0x36de510871d1471 0x12c45ee84f708d9)) (q (w 0x377653f83869b87 0x44005801510d1 0x105463f4deb9432 0xb1c3b683ef18ff) (w 0x21a26f9c3310656 0x1ffa6fac1110242 0x334c1c3840501a6 0xd1c1b74df78706)))))) (q (q (q (q (q (w 0xca43674df98482 0x37ee3ac8b650d7a 0x37f61348329054d 0x12ec28b8049092d) (w 0xa0c2514dff8962 0x92a700cc4f08ea 0x19441728e03806e 0x1d4c37a86531c0b)) (q (w 0x257a703c6a115be 0x4ac1b94e098c76 0x2342705c3450746 0x2d42706c20503e6) (w 0x4243bd4b518406 0x5444d4e0f81ea 0x3846484800b0022 0x1df62a681190ef9))) (q (q (w 0x1c92709cb1114ed 0x29fc1c24e158e12 0x29bc0a287211c2f 0xf241634e1994d6) (w 0x386e3ab875305da 0xd9606f836506a1 0xd720f1c1e31add 0x171c0ca48c39186)) (q (w 0x4845e341958122 0x53c65482369adf 0x1f8c3f087770f8a 0x3876282847e8f8b) (w 0x387e4038b6d14b9 0x5344038b6d18a1 0x1ce2628c7211506 0x33243924e218fd2)))) (q (q (q (w 0x2af42be4cc982f2 0x15f2711c475189e 0xe8c3954e2588de 0x1b423a8a629c4f) (w 0x1c7423a86629c53 0x163a715c21d0432 0x4b44f44e2d82be 0x38be223864893d3)) (q (w 0x260210ec21d042e 0x4844f64e318ece 0x9c461349ed873e 0x38ce033817e984f) (w 0x38d64c0876712dd 0x1a9c5674e3797b6 0x38ee3508d449c73 0x2f4271ec145070d))) (q (q (w 0x189c4984e3f848e 0x258c036880b1c83 0x80c10c896b0b7e 0x254439483af11da) (w 0x38dc4ac896f162e 0x259a721c7270b22 0x1b44b185c514ba 0x201c3d68b6d02fa)) (q (w 0x390c3908145070e 0x23b410187270b22 0x86c10c8729075e 0x25444b78e3712b2) (w 0x1b742bf4e37962e 0x391635c8a769c87 0x34b271bce371c69 0x13dc2344e47875e))))) (q (q (q (q (w 0x392e1d78be49c93 0x38f610d82191c79 0x124a68fc2691a3d 0x393e3368e4d8a2e) (w 0x39460ad80790315 0x333e10b8219199d 0x25da358c6bf0d61 0x394e33f89731b6a)) (q (w 0x2fc272ac76512dd 0x2afc71e4e578d72 0x38dc4aa8217176e 0x396e1d387289cb3) (w 0x173272ec3d71639 0x397e0c7818b0122 0x76c642842106b5 0x224440487db0f0a))) (q (q (w 0x85c10d867f1c56 0x25ba210ce3712aa 0x1ca471a4c858b26 0x1a1452f821c9c57) (w 0x355c0ed89731006 0x25dc72286b90806 0x1c9c2e589630842 0x25bc71583b112a2)) (q (w 0x255438a8e5911da 0x39544c28e351c6e 0x1d5c6c58b6483b7 0x24442f88931043b) (w 0x5e45bb855f027e 0x1ff43d68b130e76 0x23b408082030f06 0x14f44bd82150752)))) (q (q (q (w 0x1ca471b89550e2a 0x261464281db12b2 0x76e4b78e351caa 0x1d5c1eb8e4306b5) (w 0x3e448886130e76 0x2bdc3d68b6d1ae2 0x38f40a28803100e 0x38dc4aa82170436)) (q (w 0x39544c281db12ce 0x2444309821c842f 0x5fc09f80f91262 0x25ec10a87ad02fa) (w 0x76c4b38e3712aa 0x39544c2873b00da 0x333c5df8e528437 0x255410c821b0fb2))) (q (q (w 0x351a10dc06d1c6e 0x86c4a8421d8ad2 0x258c10b8959074e 0x23b42c885c50406) (w 0x259c3948bef0e4e 0x15ca0edc96f03b6 0x1e1444842178dee 0x10861d88be48437)) (q (w 0x76e4b781db1c61 0x26020d1c34b0345 0x24460ed87190e52 0x258a4b9caff0abd) (w 0x11bc2558a6100da 0x33b4171813f03d6 0x106c1c78b111262 0x2fc42c886f50ebe))))))) (q (q (q (q (q (q (w 0x25ec10a86b90e4e 0xe9c4a8871d12ee 0x260448883a911da 0x76c39089590e32) (w 0x29bc6888e4083b7 0xe9c3c189590fea 0x8646f6872911da 0x76c4b58e3712aa)) (q (w 0x258c0808ba2842b 0x170c2df896f11da 0x25540ed896b0b22 0x1ff43d687271c6e) (w 0x23b210ac21512a2 0x25ac10a878317d2 0x85671b895503b6 0x25ac10a8b8112cd))) (q (q (w 0x55c2ee41db83b6 0x76e0ed8e30842b 0x384a10cc03708d1 0x29da2eec6a90d72) (w 0x76c4b747838d82 0x23b66bd88f683b7 0x1fca41cc4391071 0x10e431c47f38872)) (q (w 0x5be1d1816e8873 0x35b231cc1251be9 0x170410a48f78b8e 0x244633a8c4c842b) (w 0x375a498c7191bb5 0x16e446c49518e0a 0x255638289ea91b3 0x39424acc3ab1b31)))) (q (q (q (w 0x182445b4963874a 0x259e2d58c6c916f 0x22f248ec7211239 0x79c45d48bd8e26) (w 0x22c633a88b09177 0x35924b5c1eb1981 0x144bf496f8e42 0x25ee38a8c6e92ef)) (q (w 0x330a440c7111101 0xe8c6a7497f8e1a 0x26160f58da09303 0x377245cc7131171) (w 0xd244ac49eb8e42 0x256633c8d0e8693 0x25fa4bbc07d12ed 0x1f44fb46018c02))) (q (q (w 0x17e4264497f9342 0x1c4c3244ba38be6 0x3b2626c637045e 0x193a076c1db01ee) (w 0x1d5c3ac8cd70dee 0x3de09583f90c26 0x1b0c327c0151a49 0x11ac14b84ad0daa)) (q (w 0xb1c01b84f7049a 0xba42b7857306e2 0x1be439f873d043e 0x335c3ac86970dee) (w 0x184c09583f915e2 0x1c244c78e1498db 0x34c3ce87fe931f 0xd7c1ad82f3077e))))) (q (q (q (q (w 0x1e145b183870512 0x1c7c19c88090fb6 0xd6a179c1db04b2 0x1e141798289059a) (w 0xbce12c83390fb6 0xbdc18087730511 0x256412c871f0cf2 0x1e740698776877f)) (q (w 0xd7c32483870046 0x1f4457b8a5f14de 0x10c419c87130fa6 0x8bc38f863706f2) (w 0x1dce0ed82590cf2 0x1e14179801b06bd 0xbce1bc84310672 0x114439985410de5))) (q (q (w 0x126c2738cb50eee 0x192432389d9003e 0xa2401e82f3110e 0x208c44987730516) (w 0x10c438987e30eea 0x19e43318c7d06f2 0xefc31b871f04b2 0x2564345822f0672)) (q (w 0x151c37943bf83b6 0x319437945478e6e 0x32cc410873508a2 0x1dce0ed84e7107a) (w 0x1bcc5ea853f18c1 0xefc3b987370a8e 0x191c24d84e705a2 0x1c4c17988870c92)))) (q (q (q (w 0x1a2c63e83790862 0xa2c01e828912b2 0x1c7c12c86790cc6 0x1ada168c1db0c6e) (w 0x1fcc45145479132 0x1dce11a835e8de7 0x1b5a229c1db08a5 0xd623ffc6a90662)) (q (w 0x17c41eb855f15fe 0x2bc2410c7530eaa 0x1b32411c73d0c1a 0x18f43804899895a) (w 0x31be4258c4e98c3 0x20cc4418e010c91 0x2e5c424884f163e 0x1c4431b85950a7a))) (q (q (w 0x330627b8758990b 0x27ae5378a6b13d5 0x194c661c4f50431 0x15847078ba2999f) (w 0x343e0ed8715172e 0x168c2a281390b01 0x1922692c71d08ea 0x353e389835f1b1a)) (q (w 0x29ee0bc8a7b14b9 0x76c19287eb0fdd 0x1c6438e8a448fd7 0x359623a865e8fdf) (w 0x27245178959132d 0x33a651e8ce89adb 0xa92053c3ab014d 0x2d4a6bdc07904d6)))))) (q (q (q (q (q (w 0x352c2bd813908f6 0x11d42c04b5383b6 0x349c1c34d998e3a 0x2e926d0c721189e) (w 0x12a42b7412d825a 0xe1a096c12d0ae6 0x42a254c1490682 0x42e0ed8bd50f36)) (q (w 0x22aa3cdc2cb0471 0x16940a2895113d6 0x27cc6188930974b 0x30c6235857293e7) (w 0x375e38c871b138d 0x375c4e987211451 0x23440fd890e9baf 0x7a40f888ce83f7))) (q (q (w 0x1a4c60c41f183f6 0x53c08541fb8ce6 0x22e2467c1450292 0x22d4456878514be) (w 0x30662d881011c2a 0x36ca6d6c3451b59 0x4fc2bf4db388be 0x3776415847e9bb7)) (q (w 0x15ca533c33b14cd 0x7ac0be4df58df6 0x76c0f24e01827e 0x305e0ed8c1683cb) (w 0x2762639c1db18e5 0x76c5ea49d983b6 0xe0ed800297ab 0x31923b7c1db0edd)))) (q (q (q (w 0x76c3bd4c6583b6 0x1dc60ed87708ef7 0x1f8a3bbc1db0eed 0x76c3f247e383b6) (w 0x1f860ed87e08fcb 0xad23bac1db0ee9 0x76c4f242b583b6 0x331e0ed8cc693cb)) (q (w 0x3402570c1db15c1 0x76c6554d0183b6 0x32de0ed8cb69957 0x3562086c1db0219) (w 0x76c6fb4d5983b6 0x230e0ed88c29bef 0x1f12707c1db1c1d 0x178431541db83b6))) (q (q (w 0x242c2de8a288f8b 0x16ec2e488fe8b7b 0x9ac15345bd8b7a 0x170c47e4e2b80f2) (w 0x1ddc3f14e31941e 0x1c8c2de8e309c6b 0x288411789949c63 0x191c273869e9c6f)) (q (w 0x8bc3898637189a 0x39065ea87889c7b 0x1ddc3e34e5180e2 0x17647104237846e) (w 0x3886562883b198e 0x23e44fb80790325 0x51453d4b499692 0x395607d8e538e42))))) (q (q (q (q (w 0x5400580111149 0x14c43664e599466 0x1dec2644e618d4e 0x18543068e109cc7) (w 0x399e2028d009ccb 0x39a629184710941 0x1b5a735c6ef0cc1 0x13d46604e6d8d42)) (q (w 0x1d6439e86189983 0x8bc1af4e6f8eaa 0xa9c01582a09ce3 0x39d637c87529ce7) (w 0x39de2db85af1435 0x39e608080f91241 0x19c45dac2211769 0x310e1d08c429cf7))) (q (q (w 0x8da73ec59914b9 0x8de1ad835d0042 0x11d423b8e0f0fe5 0x2b4e3b78ad29cff) (w 0x3a060f5813f14f5 0x3a0e15b82bf07f9 0x42a5d8c39f1761 0x9945b9410b81a6)) (q (w 0x35f25b9c39b1382 0x398a742c71507c6 0x4140798e87888a 0x1c0c2d08c150ab6) (w 0x1c0e23b84710a7a 0x117c09185c70ae9 0x1c840a283849d13 0x1bbc5bc4e8b8672)))) (q (q (q (w 0x194410c86529d1b 0x134634a869109a2 0xa3a747c0490925 0x2ff445a4e91845e) (w 0x57c1cc495192a2 0x3a4e0a6885a97fb 0xe0274ac25916c5 0x5ea74bc259027a)) (q (w 0x9645d24e998f5e 0x3a6e12c828c974b 0x35561ca8d55072d 0x32126c2cd850c8d) (w 0x5144f54e9d888e 0x37763bd8ddc9d3f 0x3a861c386f112dd 0x3a8e34886970ea5))) (q (q (w 0x380e3298e030ca1 0x15fa752c11b0315 0x71c5194ea78292 0x64a34ac6950d26) (w 0x43c21e4ea982be 0x3aae105818d0236 0x292c756c7671465 0x326c4b746958d2a)) (q (w 0x3abe14b83749937 0x29ca758c3450729 0x289c50c81450406 0x189c30989091466) (w 0xff41d885910e3e 0x100c4e8841f1372 0x396c58b87290e4e 0xaf45678a770ea6)))))))) (q (q (q (q (q (q (q (w 0xb1416086930d2e 0xb1634a8a430d22 0xb144dcc765149d 0xb165198ead1496) (w 0x10024e8cea3149d 0x293e1b78373023a 0x3ace19d833d18e5 0x308a75ac4471899)) (q (w 0x39040374c2388ea 0x11f40a78c2e9c83 0x17c42fd89d0985f 0x28f474e8a2693a3) (w 0x274439384d10b86 0x282433f8bef1432 0x18ca268c6951486 0xf5c2f8842f1032))) (q (q (w 0xc643488acf1d46 0x1a4c34b875f0806 0x242410185b31372 0x148429b8a0909a2) (w 0x28cc7568a4b0d9a 0xaf4162899f066a 0xaf634882c10d26 0x2982160ccbd0705)) (q (w 0xa22162c1eb027e 0x14c6d544d198e6 0x29ac58f8c228d2b 0x20663f2889e8d2f) (w 0x3212484c22706b5 0xaf4367499f8cfe 0xd6215ec6910d26 0x4044bd4691844e)))) (q (q (q (w 0x2ef425046938b5e 0x1c4c1ad49b98c8a 0x13424a49d1845e 0x28662018e8a9413) (w 0xe0a513c3d706b9 0x111c4bd4a33867e 0x1ddc6804a3d8202 0x8ac18f828e9487)) (q (w 0x8c422786489497 0x96c23e8910977b 0x32f603684a69847 0x36ae3f082570ee1) (w 0x3a7609c81430ef5 0x3a82751c39f14b1 0x3a860a2803d0076 0x3ab613082b50f91))) (q (q (w 0x19825e5c1291795 0x21475246e78dce 0x53453f891c9d4b 0x3ae60a787709d6f) (w 0x30ba75dc5cd0325 0xc043304c2f84be 0xcdc67c4ebd85f2 0x1e143ed835b0512)) (q (w 0x3afe042829e99f3 0x8bc31b82f30515 0x2b062238ac085e7 0x3b0674286f116ed) (w 0x2d8a761c785158a 0xa8a762c40304a2 0x4243b84ec7849e 0x16c0a1817a9d93))))) (q (q (q (q (w 0xf4022828c9d97 0x10c085447f88fe 0x14f438c89f30af6 0x24c44558a6b0b2e) (w 0x4fc6644ecd91da 0x156a767c71903d6 0x11f42c04ed188a6 0x1fc2769ce9d0ef6)) (q (w 0x19144518cb7078a 0x18dc5a9869f0e6e 0x3c407f8ed3112e 0x156a1e2c53d14d6) (w 0x31ca65bc44d19b2 0x5dc525828d078a 0x3c407f8a6b1a96 0xacc3ee88a2878b))) (q (q (w 0x142c35b42b38d1e 0x22c41408c491222 0xbdc44b889f196a 0x1a641fc87588503) (w 0x255448d89f90be2 0xa0217bc707195e 0x29ac17b87191da6 0x3fc07d88ab163e)) (q (w 0x297c31b8cb701e2 0x165c49888ad158a 0x25123eec7070a7a 0x9446b688b19b3a) (w 0xd0c15886b71892 0x130c2ec88a3066e 0x1ddc433889f0c0e 0x2c7c53587191da6)))) (q (q (q (w 0x39f2158c63706a6 0x29ac38c82b10272 0x13942198ecf1156 0x14f42b0844f0abe) (w 0x165c49888ad158a 0x176445142b18e0e 0x32ec1418c489237 0x308c15849558d16)) (q (w 0xac649888ab163e 0x2d4e00182b316a5 0x7d42fb8cc90272 0x18dc61187630562) (w 0x22ac58f8a6b0e32 0x157c272843306a6 0x2b1429e8561089e 0x1c1c2cb8931115a))) (q (q (w 0x2d4a158c997145e 0x316a5a9ca6b0a7a 0x174425b4c5b8a7a 0x1c8c5f0cbe1195f) (w 0x5cc38c85770aae 0x158422188ab14d6 0x24c44568ac50a7a 0x181a66cc7070b2e)) (q (w 0x11fe23f8ecf8986 0x7d4415886718b6 0x15c0bd817f1d3a 0x1f6c3d7871919b2) (w 0x15842728433116a 0x14f42cb87070abe 0x196c49888ad158a 0x158422784470ec6)))))) (q (q (q (q (q (w 0x24c44568ac50a7a 0x11fa62dc7070b2e 0x2f8223fc82b10ce 0x1c8c216817f00ae) (w 0x155c0b987190aee 0x22ac53588b50f5e 0x2b1429e85610886 0x1c1c2cb8931115a)) (q (w 0x2802158c2b118b6 0x2b1429e8561088e 0x24c43838597115a 0x4cc73e42b18562) (w 0x29ac38c87670562 0x1d9c4cb89311156 0x22d43ed83c48563 0x1d8c17b8b53098e))) (q (q (w 0x2c7c61180f101f6 0x297c65b82b101fe 0xd4c31b88ad158a 0x24c445585970e0e) (w 0x34d217bc53d0e32 0x1d8c3ee43c580da 0x20d41e282b105ee 0xac62cb89311166)) (q (w 0x28bc17bc41b1c89 0x4fc4e48945146e 0x1a3415943c593e6 0xac43b183c48fbb) (w 0xac63b389970ece 0x2564254868b1cc5 0x51473e43c584b2 0x1c6449888ab14d6)))) (q (q (q (w 0x98a158c2b116a7 0x2f86145828f05e2 0x3a743bd805b02f5 0x316e022828a9847) (w 0x228c11c82ad0685 0x1f243e385d917c2 0x1fcc03684711ab2 0x3a74229876f0eee)) (q (w 0x10d40a18139028a 0xd0e2728a6b0af6 0x33664e58b911231 0x94662842d051d) (w 0x11d42298d35803e 0x1f741a14d59886a 0x50c09c81450006 0xd0e535857b086a))) (q (q (w 0x27544a783451b39 0x35662728d589d3b 0x15846ac8d350685 0x1ebc1a987070abe) (w 0x22b456288b50fb6 0x14f438c85970af6 0x4e449888ab14d6 0x98a6acc9f30286)) (q (w 0x1e6c11c828d0556 0x103c2174ed597c2 0x8e415682ab05a6 0xd14458440f8f36) (w 0x1d8c74e48b199b2 0x103c14582511162 0x1ddc40687c70ece 0x3fc0ba81770ede))))) (q (q (q (q (w 0xac41a98d5901f6 0x4cc45a87db1036 0x4fc0a18139028a 0x165c2bd843513e6) (w 0x22ac535853d0e32 0x11d422941759262 0x10d40a181390686 0x5de2728a6b0af6)) (q (w 0x3b52158c7cf17c1 0x1dbc3bb87c90f8e 0x3a6c3cd828a8687 0x1ddc6ee87c704b2) (w 0xa2c3cd828c881f 0x7c24d8452901b 0x5d60ba8d3c9163 0x8bc1ac83e11c79))) (q (q (w 0x269456189369ab3 0x18dc45183371ab2 0x181c26185d91bba 0xd626acc4350e32) (w 0x1d3660c822f0e9a 0x1e1422387631ab1 0x50c0a2813314be 0x157c2b084e5027e)) (q (w 0x219c4568ac50e0e 0x15ec21a8c23112e 0x22ac535853d0e32 0x22d43d789f30272) (w 0x30660d485971262 0x275474ec6a118ad 0x303412883991396 0x228c19b833b1a02)))) (q (q (q (w 0x4cc30384c70bb2 0x308c43384430be2 0x1ddc41c87af0352 0x114c23a8be1044e) (w 0x4e4458876f0f92 0x29ac2bd84350286 0x157c0bb814509ca 0x1f6c4568ac50ac2)) (q (w 0x27cc49888ab116a 0x1c1c38c853d0b2e 0x13220bbcc190ec6 0x22b452f8ddd12aa) (w 0x255621a88ab163e 0x303611783e306b1 0x297c3c28d591362 0x139409f81450266))) (q (q (w 0x225c43381430abe 0x1c642bd84351846 0x27cc09c88ab14d6 0x158422388b50f5e) (w 0x24c44568ac50a7a 0x245a60cc7070b2e 0x1c6460c8c150e9a 0x1c1c2af88b50f0a)) (q (w 0x22b4562853d0b2e 0x24923a6c1771262 0x22c40bf8c1583ea 0x22d43d781770e9a) (w 0x10d44f981430272 0x22ac53587190af6 0x1c1c2af856109ca 0x22b4562853d0b2e))))))) (q (q (q (q (q (q (w 0x1c1c2b08d351262 0x1f6c3d785970a7a 0x24c44568ac5116a 0x1d3608089b082ef) (w 0x5cc0ba83bb02ee 0x131c30341758e46 0x5d63b3817482ef 0x22c61f0823306b1)) (q (w 0x5d63b38175132d 0x17c44928b0d146d 0x2c362fb85f51362 0x251260cc1751201) (w 0x51c611c9c9180e 0x23b4264877b0292 0x113c021855f09ca 0x24c44568ac50ac2))) (q (q (w 0x34d638385970a7a 0xd141cc82211895 0x10ba6acc2bd0742 0x4444524ed79a02) (w 0xe646b78bc704e6 0x28bc1d083451ab2 0x1d5c6458b569ab3 0x251415e873b12e2)) (q (w 0x35644e48d3b1adf 0x5d469a847b146e 0x29ac2bd89f30266 0x2c342f887191156) (w 0x24c44568ac50abe 0x306429e85970e0e 0x3772586c7631362 0x36400182b3078a)))) (q (q (q (w 0x1314263868d1146 0x113c2238b0d0d1e 0x22d4404817511da 0x157c2b084e5163e) (w 0x10c38388ad158a 0x24c44558a6b0af6 0x27cc29e87190b2e 0x1f0c3e58ed48567)) (q (w 0x24321e2c7df107a 0x1d8c48185f11556 0x24c44568ac50abe 0x131e29e85970e0e) (w 0x1f2e08e83a1161d 0x2c36451837d1019 0x1fcc3e187cf1da9 0x308c4d844398872))) (q (q (w 0x23b42298149028e 0xf120a3c04309ca 0x36421c88a30bb2 0x176458640d98686) (w 0x1ddc26487f30f8e 0x11d406c81490ef6 0x14f40a384710936 0x36602184e511da)) (q (w 0x27520a3c3a10731 0x26ca1a1c14719b2 0xd0a1e2c9bd1556 0x17642fb88a3066e) (w 0x305c20381d28687 0x181c0a880ad03ce 0x2b8443187a10f2e 0x23b43ef883d0992))))) (q (q (q (q (w 0x197415887f28873 0x6640e942b18516 0x181c0a881e7080e 0x1f3440e82b50ef2) (w 0x143423d8be10f92 0x14f415883430872 0x94417880430266 0xa3c18f83230516)) (q (w 0xac66768a2e82a3 0xf140a882f184b2 0x7c012828b04a2 0x27cc38380d90002) (w 0x17c445a87c10fb6 0x29ac2bd846f09ca 0x1c642cb89311156 0x11c473140018a7a))) (q (q (w 0x1d8c00040d98892 0x22b4562855f0ac2 0x14f42cb89310e0e 0x60ba82b3098e) (w 0x54655587631499 0x22b4562855f0be2 0x14f449887070b2e 0x615980011476)) (q (w 0x2159c6fd0739 0xaf462340018ece 0x10e6139866e8687 0x4142fb86031cc5) (w 0x197600d8ce6898f 0x27243bcc345028d 0x8414582511202 0x27cc0998ecd0036)))) (q (q (q (w 0x1e5e49888b50fb6 0x340414680c300dd 0x74c206840704c6 0x1414286847108f6) (w 0x1e2c3e487dd098e 0x2b4c3b787770006 0x4140d781b1035a 0x34c47687070f2e)) (q (w 0x22d43cc87c10fb6 0x22ac535857b0086 0x14f438c85971262 0x1a34451406f93e6) (w 0x94417841b18d1e 0x3b3400d80210516 0x15ec23788b50fb6 0x1bc29e87190b2e))) (q (q (w 0xbc649888ab14d6 0x1f84115847b0fe5 0x6c414488a3098e 0x10241bd837f0e72) (w 0x6bc29e842f080a 0x1dec30285f70366 0x34c08287770ee2 0x17c46b741af8086)) (q (w 0x24c44558a6b1a76 0x1bc1788605146e 0x1f82037c00102ea 0xf841ac41b3863a) (w 0xb6434f431d8452 0x8bc45c835905b3 0x126c23a8be08e73 0x1e5e5558bac8f17)))))) (q (q (q (q (q (w 0x25d451c85dd1509 0x1e5c74e85dd857a 0x369452347978886 0x3642fa87971482) (w 0x8bc229849908ea 0x11bc27285f1044e 0x1d2c39c84528f2f 0x1f243cb83590f16)) (q (w 0x23b43bd876f112e 0x297c45a87850fb6 0x2b142af856109ca 0x15ec0218707115a) (w 0x165c49888ab14d6 0x1ce64f9853d0e32 0x1d2c51b8adf1459 0xd7c1ae822f07ae))) (q (q (w 0xa3a3a5c5f1067a 0x8b400f83590852 0x157c2b0874b0e72 0x14f42cb88ad158a) (w 0x24c445a87db0f0a 0x54451d47398e0e 0x1e1439c86891172 0x157c2f88a5f116a)) (q (w 0x1c1c49888ad158a 0x5d4000853d0b2e 0x39040f7842e82a3 0x34043f0828d081a) (w 0x1ce647687770ee2 0x1ce22eec5dd1395 0x28b239cc8ed18e6 0x8bc51b874b9556)))) (q (q (q (w 0x17723cbc7630be2 0x33b452345dd9556 0xa2412885dd0f43 0x17763b1833b1a02) (w 0x228c1ec85d91081 0x11d473f85dd06b6 0x22ac29e87190e0e 0x24c445a87850fb6)) (q (w 0x4243bb8e0f08de 0x17763b185f101ea 0x100c3a58cf913a9 0xa3c72081ef085e) (w 0x206c19d83551a02 0x1d8c47687770fb6 0x377425e847e8f87 0xf841ec828918e6))) (q (q (w 0x17743e1835b0852 0x3d408481070e0e 0x24c445a87850fb6 0x1d8c2f888ed1c1e) (w 0x193416c88be88ff 0x1c1c3cb847f19aa 0x24c44568a5f0266 0x225c07a810915a6)) (q (w 0x156447680431c1e 0x13040bb42d98ec6 0x219c083876305b2 0x5de47680431c1e) (w 0x19620d9c3210365 0x89c51682d98d42 0x5dc2ad8443146e 0x14f449888ad158a))))) (q (q (q (q (w 0xc863b185970e0e 0xd5468082dd0e71 0xb7647687770676 0x10a41f083d909a1) (w 0x13a46ee82dd06b6 0x1e2c22984bd09ce 0x1e143ed881b0642 0x1dbc3e48ad3116a)) (q (w 0x23b407a81090086 0x22b456281770ab6 0x165c383853d1262 0x7342ef42dd9462) (w 0x7bc23d842f12aa 0xa241558e4104c6 0x191c680869f051e 0x1bac377833b06aa))) (q (q (w 0x2b4c45a87db1036 0x1dbc3e488970eee 0x8bc65d88ed0086 0x30a190c8ad14be) (w 0x1f847208e1d05f6 0xa3c1448e3d0136 0x10a421583e107b2 0x113465d832106b6)) (q (w 0x1d8c16e822f088e 0x1e643c287db020e 0x225c4158a5f116a 0x10c3b8878f1c1e) (w 0x156c476810901ea 0x22ac535857b02ee 0x22b456289f30e32 0x165c383853d1262)))) (q (q (q (w 0x5de7208be08137 0x26e0a881750135 0xb762f8806f0789 0xc8621781cd036d) (w 0x8e43cd83e705aa 0xf6c639435583ce 0x30c0e7842f07ce 0x23b414782891c82)) (q (w 0x6640db40c383ce 0x377406184291a02 0x114c25e84dd09d2 0x1f1c3ee83550f16) (w 0x1ddc00181e70f92 0x8c0858ad30ede 0x23b438382dd0ab6 0x34c3b1809b02ea))) (q (q (w 0x1ee43ed881b02a2 0x22b456288b50f32 0x22ac535857b0086 0x14f438c85971262) (w 0x100c72240c393e6 0x143423d81d3136a 0x1bc0d684c7137a 0x1f04069817511da)) (q (w 0x29ac2bd8043116a 0x1c642cb89311156 0x1f820d6c9f30a7a 0xa320e7c407081a) (w 0x74c05582fb1c82 0x10bc1ed81ab0fc2 0x23b43b881cf03ce 0x157))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,415984427043245742130542747668),(1,1805979735667294212),(5,1053962173398220933),(8,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,515044718053547161499015979150),(37,113260906135695),(42,64987179143083960426365063),(53,812120101089506725772176728081),(55,30077191149060060225645609513229123625),(77,3407744426338601169952075030110249),(83,6936791021115223023769),(85,16071195131330579333550770178052984717467114542812646841827332),(97,3407744426338748784438162944868393),(98,8412530502476195242009),(102,137451705589927),(108,144294679154210597108698960016868626284550),(109,841834288957424684238159142931),(118,14942159953224739758086),(123,1139536614101786781),(133,163423802254450953630540414980),(134,207993875794555023565875363844),(150,544758000333999643855835906182),(163,6752323580377926148246),(168,3407744426338601169952075030011924),(181,963857191877664901),(182,963870386419859607),(183,1121500773102297223),(184,963870386419851397),(186,6198651001501764984857),(187,221520352393136551894413717537570620040962320332013572),(202,64382716314351885700243604),(209,75564874335441879613825181),(214,1029929802331616390565172821268875392525486136240977977365),(215,169914416738420142820436015845826247838280168828411795372660416533),(216,15237542093418975084594),(217,14610298719827592028177),(227,1121527164602957921),(236,8117283551094752051340),(237,231980319633811849511895247523618401842687926962634756),(241,84628054238688839737745430),(242,47522050948155554692703369871835144196),(248,711654512695975969),(253,69823804902881143901438114),(266,1040449724912705683),(267,1130524467044843668),(268,954875284611965093),(269,2941237),(270,8707903660213745164501),(283,419247151880939454853230208444748456411142),(284,10773348927599370608644),(293,810742502202318980),(294,1026915284316102788),(295,1026919682631049348),(304,10847144907794660253702),(305,10847144912193109417990),(314,819750800968704134),(315,1035927981531660455),(316,1035923583082487942),(317,1035927981128999046),(318,1035927981531652230),(320,4549839325455166303166489105332331455929786409),(328,129757876101289),(344,108862792056928),(345,1022421581300023446),(346,1769972931565568044),(350,235),(352,7261870196598804012851694345314342),(354,3247018808625449869320),(360,59488956659663841706005026728650768388),(363,37480722203628425615786021),(364,139103590449316),(366,228690356059234397440128909708860414394409),(369,15973613741),(371,125355601207437),(376,2018382154414522415334300264932915980775129109),(377,4828598669015099560052797649971023293461110822),(378,10551758312384275669014),(379,139103724560543),(383,11437512780695877312527),(386,130870278536229392593764366),(398,1387137825308483604),(400,53174880263523174877388436758207848460),(417,626473526762809314453939830934),(420,1031423831812808851),(424,837769598330101906),(428,1387141674136010772),(433,9150274193224595308596),(434,837771247731761301),(448,1396149973036613654),(452,1121513419029667974),(453,1785067471473744778998824801976342),(479,886396201694690895436865437737),(483,1270082716897075218),(487,1017928977191755954),(502,7895918079571503816727),(503,8633927506343123763357),(511,1135011022027194523),(519,221502997016559089918075834167429225614762821153767428),(521,8634116659177344802952),(528,136903493230745),(536,1491011),(540,1040455772025577607),(541,887298196832829572),(542,896305396087570564),(543,950348591616016516),(544,124804368744580),(552,11953868503918762827780),(553,247610980104290664207699984388),(554,11953940565911115702276),(564,954875284611965060),(565,1026932878649892996),(566,1026937276964839556),(576,12027736550504854511622),(585,963883583378350214),(586,1035941177416278150),(587,1035945575865442438),(596,11437512798288398827539),(611,2150165700526935801809428260470790),(612,15053020595190753755202),(614,923326993851793540),(617,932334193106534532),(619,986377388634980484),(620,119860593524899),(624,139101979713693),(631,972890232944377992),(637,9335169511116435325048),(639,217903744076384856869003640854),(643,108203214755541699263078479),(649,15839387824),(675,217710752022574),(682,981902380739747986),(686,12544200349672429617172),(689,19275672131039408277628379748389519372),(690,139104999931965),(702,1540279456911376406),(705,1265559879641776150),(724,117661972242521),(734,977398225181523992),(749,106389051204313616998465563),(768,126035128849273411341033549),(781,138553297895580),(783,126458200121478),(796,815235655193903188),(798,15436906723),(807,8634058124478226407589),(814,10920940888539839766533),(819,84931392655893696445202454),(820,131404995559591),(840,1387199398966370324),(841,126033652970117782307250201),(842,972895731106242695),(843,1022574139598789430052689354790),(847,1639378441399271468),(856,13893181616),(858,201218077802574),(859,201218077605934),(872,129757875929264),(876,10367606130769331109908),(883,108203399286036679835312166),(889,8377645362256788207715756328763442),(897,3791296845040390002765814717956572204096831517),(918,136903694672025),(919,136902688047257),(933,139102985683040),(934,810700715189280789),(949,15975263202941212065817),(950,138000387637410),(951,1769950938648330244),(952,1787965337157812228),(953,93091568209844249846513669),(954,1751958533056086060),(955,1823994134176776196),(956,824258248752439446),(957,1842008532686258180),(958,959366236768223379),(959,2352987321590326626475598363672596),(960,31133086873886977576738838),(961,16980099247),(962,3547445),(963,15237542059880044871702),(968,24483625863555102776827908),(969,16783369646371237724627287249122435092),(970,3318031),(973,10773348927599706152964),(974,108203214755541699262603271),(976,1135015968889602150),(977,139104060145843),(980,31133566412661804285370376),(982,3514649),(983,3547417),(985,3416349),(986,2793757),(987,3514653),(988,3547421),(989,8781704135758633492625),(991,3514655),(992,3547423),(994,121510397853854),(997,1139511323186667673),(1002,2109588490735310590562870363340808),(1003,3481897),(1005,3547433),(1006,8377625554007159994497039079997458),(1007,14352044320389790793794),(1008,1783483730447679532),(1009,1819512527466643500),(1010,1842030525603495980),(1011,14499618272979467206722),(1012,14942340130748496445506),(1013,1176501089039917271056484411686916),(1015,136354877857879),(1016,15237560094622271291418),(1019,84628054247701536751951879),(1020,19275672069133640936976286897315938316),(1023,139102180974737),(1024,10367592619970448998420),(1028,3547447),(1029,26598397344524330000916488),(1030,6004316231099598000573751083728900),(1031,80273342496875),(1034,1031448573777617060),(1036,1652879341253935148),(1037,3547457),(1040,42041906553441638036667007117381894164),(1041,139102919237789),(1043,118211727753246),(1044,1032518464258541976168451186756),(1048,3449161),(1049,3481929),(1050,3514697),(1052,222108194734179),(1053,126035018231867610875183154),(1054,14610298737421724516418),(1055,1801508028924248122),(1056,1837536825943212090),(1057,262470492148165809933201719312),(1061,2941269),(1062,1139528917520589001),(1064,19275996696640531480412628307396861988),(1066,2924887),(1069,17282053251296826546188019068156821526),(1071,756685010740740136),(1072,1026900988382969956),(1074,900800198816596040),(1076,954843394345042004),(1080,103366442524835),(1081,3514721),(1082,1134987379439861884),(1084,963850593599782998),(1085,819735405523927094),(1086,1035908187637710950),(1088,1032474637598514425730978979908),(1089,3481957),(1092,2941225),(1094,3481959),(1100,1071986468250525893),(1101,684627416702812184),(1104,127008760193063),(1105,124826092412252981700476978),(1106,80273342496864),(1107,810728206269186100),(1108,657604719426961424),(1111,1396163716931960863),(1112,1387164214124453908),(1115,1139531116745236680),(1116,881506399244266231986032812052),(1117,3209981195945246973981),(1118,107598382910851808959569961),(1119,126034354072493372836585513),(1120,3416445),(1121,419247152002633912475140212974032112369668),(1123,8449581680390435315848),(1127,215421516141055859897210675204),(1129,68915560935102388437680265),(1132,1031442526463713481),(1133,1117012568181407864),(1142,548888),(1147,1031441426146336915),(1148,9150409303414520447096),(1156,11363937507119301304370),(1160,13208413748962578186278),(1165,1022574140041488767624826994738),(1166,1396163716932059167),(1176,1693419987324821589),(1181,129757741613093),(1182,711649014467035166),(1192,2454429084098647300345526502080548),(1196,13208364209366676987945),(1198,129756265054383),(1199,1040455772025577641),(1200,12654997893409333985302),(1201,6752269527285920596103),(1203,3579051193653321211912),(1205,1288059732078305294),(1207,103366404595866019574505497),(1209,93393799624234754296659988),(1211,69823878703367138647023751),(1213,126033763704625420093005844),(1215,74960817064825511073480744),(1216,76473745623137274023026850),(1218,4353679326864830840857),(1223,299617156656059775173943246868),(1231,255046176864326375480163336233),(1236,8449437547607555735699),(1244,19275996696640531701773554442528407620),(1247,13960339632),(1248,70728949673531531723030678),(1256,11363649245956354228265),(1260,3969690553638714945877731433676775144420655140),(1262,8486403092793753395252),(1264,15839584432),(1266,8052963399303143055856927481446404),(1268,7859141737249454235781),(1269,15237406969483745345558),(1270,824258248953766021),(1271,11437661434118532382758),(1272,1071986467646464175),(1273,544992735355641878),(1275,1116972980930379896),(1277,9297978721614351212598),(1284,1035941177416278159),(1292,11437841561061196996633),(1299,11364045593509888409620),(1305,11437512784544772055078),(1310,1032472521387962221729939890201),(1313,262463237744567271133242507268),(1317,10920940921525658525704),(1319,623978001639660807331530440857),(1321,12618036870511105556553),(1322,12618036865563303231567),(1323,9335169515514951041052),(1324,855785096552554646),(1325,6936804533563372576901),(1326,12618104419557713813526),(1327,3416421),(1328,26599578080260235085398024),(1329,3579060201952221798408),(1330,12618009843414641926169),(1331,93091568137790504703533081),(1332,11363577188362450542617),(1333,3383639),(1334,2810185),(1335,3383607),(1336,217896187293743957622208512008),(1337,2393542236369772647757286555721750),(1338,130857387319462),(1339,16980492478),(1340,15503614118),(1341,292180448849497559105689272340),(1342,10367601642565148491798),(1343,1540279456911220758),(1344,11437512784544503603222),(1345,11437373172956055117855),(1346,16980476124),(1347,56826191963905616159858828),(1348,103366367693365725098336287),(1349,7969952822025367494789),(1350,1387154318519672857),(1351,569510151105249558723380183174),(1352,1062970470419103796),(1353,1067452076055625780),(1354,1067469668241670228),(1355,108203214782563847118823494),(1356,8006697641899207491636),(1357,977365239832674376),(1358,977347095474798616),(1359,1121515614495309896),(1360,977347096280104984),(1361,8117540287063797440665),(1362,972890232944361608),(1363,292181657812219698221616234516),(1364,1391646373744869408),(1365,16980418780),(1366,16980345020),(1367,103669669072943054303297556),(1368,833265447134494760),(1369,139102986346669),(1370,977365238222061640),(1371,14496497760),(1372,977365238222078024),(1373,118759604813920),(1374,2941271),(1375,2548021),(1376,881448370657337257603008897060),(1377,828762948696793238),(1378,3416405),(1379,240188176125331228580265590804),(1380,8449581680389965529224),(1381,139103590695108),(1382,833250051756556328),(1383,16980476092),(1384,1026887242541228128),(1385,163424406791147737239764647940),(1386,59155108469967490513573170471867555938),(1387,8006697660043565269044),(1388,7969952819276588228756),(1389,15348087403687419478024),(1390,11363739315200122454036),(1391,139103590645948),(1392,262470492037476332793191841836),(1393,846777897163399315),(1394,959370087072440467),(1395,6936804533563641110676),(1396,139103590285487),(1397,35062058772539289297477652),(1398,7010591510957722353799),(1399,127008761110697),(1400,1139548159443640477),(1401,9335025395928627650708),(1402,1053947328648847525),(1403,3416373),(1404,833258850064728118),(1405,139101979771037),(1406,12138353934861957513224),(1407,2793781),(1408,12581201904967103053844),(1409,2352977417163207235219136799080468),(1410,217903139613466042355362856980),(1411,977365239832690760),(1412,103065206253218178899132484),(1413,19275915559573569796066474858350149652),(1416,1053947328447479970),(1417,3514709),(1418,217903139613466041255649902612),(1419,16711590057),(1420,725165861937872926),(1421,101166412488840),(1422,139102986403949),(1423,3383655),(1424,2941285),(1425,139104999669853),(1426,102762974708232081482604564),(1427,833250051756916776),(1428,127008962437289),(1429,828757450534715528),(1430,139102180974761),(1431,101166009729078),(1432,1071957877995151496),(1433,2039897),(1434,138552827191382),(1435,9298113886230101631065),(1436,7822320306140880773172),(1437,9187433413538822389784),(1438,1121498015665127448),(1439,7822320290747717984280),(1440,7822176145322535362600),(1441,138552692973652),(1442,2531625),(1443,11400556238304780271652),(1444,41210449325424029869817061098728341624),(1445,1017933926403367090),(1446,11363716812595618291732),(1447,16711852233),(1448,86871619936289),(1449,4464580488033418534937),(1450,1121496924677243028),(1451,9335106447525834768546),(1452,11363716799950899028004),(1453,812120101089475198925517692953),(1454,8523251547150365376687),(1455,833265998501306502),(1456,103064763441275221303656456),(1457,11437512784544503603238),(1458,9335106447525364908189),(1459,2150158270771006118234128973406212),(1460,579421832775745762476176982148),(1461,1126024165750956215),(1462,3514711),(1463,2810167),(1464,89464348029142593159110694),(1465,579413369151215735964855189654),(1466,1139534965237235890),(1467,102762273731957281459183645),(1468,107598124629397786098835497),(1469,12617969311019002544183),(1470,138548666441752),(1471,108202698242201285109932073),(1472,16711868629),(1473,1400667868462891030),(1474,9298230998519091167436),(1475,1071976021816303792),(1476,7379409246058533036055),(1477,138549740183592),(1478,12654997889560707645462),(1479,1031448573777313925),(1480,139103590326429),(1481,103367511405016790554009622),(1482,7563957791726800871560),(1483,102762421323925919114084425),(1484,810733700538114069),(1485,102762974726248130400378900),(1486,84628054238689389224984581),(1487,9298230998519090905260),(1488,129757741736132),(1489,123314344747336099095494722),(1490,36573806527533111514046489),(1491,84628054184646193696653329),(1492,1017933926738911410),(1493,8412616116498780954676),(1494,8412616117598292582454),(1495,846779546430898324),(1496,846777347407683748),(1497,1134987379439861857),(1498,8634116660276118233255),(1499,11363577185613537116185),(1500,2531609),(1501,11400484171913575432200),(1502,881448370657337264749968433157),(1503,89464237222577360865640456),(1504,129661131472797063147208772),(1505,8523413684433464918150),(1506,626472924144776577593654968482),(1507,828761849185280148),(1508,11363577184513824161817),(1509,8449599696438547423365),(1510,11437512780695877181465),(1511,1121500773102297238),(1512,1139536614974136484),(1513,8449626707038980866180),(1514,1751936540138848260),(1515,10330613578821393367048),(1516,2810165),(1517,16711606453),(1518,972891882211819653),(1519,7969952822025031950483),(1521,89464237222577360865640473),(1522,136903493353625),(1523,569509848836932697064733999257),(1524,16711868569),(1525,16711753881),(1526,53199193175658590463164552),(1527,16711852185),(1528,136905171460322),(1529,7896161325634938413108),(1530,93393799696301145501483044),(1531,125909249663140),(1532,59155108477396037443650163093143330914),(1533,8449559153044570308740),(1534,7932928714643804045465),(1535,846777897163571333),(1536,7969952822025031950489),(1537,1139540462392541341),(1538,15973589168),(1539,100617461948569),(1540,16711868617),(1541,8523373159735077953688),(1542,11363649242107258052628),(1543,963859941059395735),(1544,6715317451105014849557),(1545,62870636662092569238446216),(1546,85768349687833),(1547,2150128559605231334346751075393563),(1549,292188911514715843286486138900),(1550,102762421305909871135719444),(1551,8412562077158187901096),(1552,6896583820305423996690734640431124),(1553,815235651636477982),(1554,103669226351078687398985736),(1555,1071983720276615343),(1556,13171371602989692387336),(1557,139104999022653),(1558,1071983720075149383),(1559,7261949424761318277199185171636231),(1560,564567156693471053444235296900),(1561,139105000005820),(1562,15973769406),(1563,1022420481855627428),(1564,1022418282630906004),(1565,8523224525002509566087),(1566,1135011021691650204),(1567,8449437547608159789189),(1568,1139511873076871343),(1569,824258249356419222),(1570,76473192018133288295506082),(1572,108203214782563847118823462),(1573,70728949673533180990472342),(1574,107598235332395619655786537),(1575,13208332683068834390054),(1576,26297272851907576523563039),(1577,103367511472571335861485641),(1578,9150539889658148102169),(1579,9335115476717939490980),(1580,9298185943824139460677),(1581,89464347894028006462652423),(1582,7047444454062500708488),(1583,1067478469435760772),(1584,1126026365982359730),(1585,4624934140076169162931527503552660),(1586,262468981064678267941168398340),(1587,102762421323924269040902169),(1588,227807566732794247322431307796),(1589,227807566732794247322431291400),(1590,1139536064345972893),(1591,12581143384562709635110),(1592,136903627808952),(1593,2150190453584585897409895756611588),(1594,10921224683490514436137),(1595,626473224457558381117762609206),(1596,1130522268155822230),(1597,84628054144112147782762501),(1598,13208332683068297371689),(1599,9224218816401206665373),(1600,7424248315671788772765056908181550),(1601,16980287693),(1602,2109625644956638050465994297081897),(1603,7674633752569565028492),(1604,11437512784544503349267),(1605,16778649759),(1606,579420320474669516182225436829),(1607,16980082797),(1608,8458066897759923977738387414466597),(1609,84628054382804577703632915),(1610,1117010918913966200),(1611,9335169512215812751480),(1612,19275672138467954986321925487148081172),(1613,56830784658962734433899197080849817622),(1614,139102986404027),(1615,887303695062114436),(1616,16980418653),(1617,136903493492920),(1618,107900909459610304393134148),(1619,16711614553),(1620,93696104699460626541625351),(1621,8052809885671217246535492279984153),(1622,84628054328766330044620822),(1623,614082944839222818653569482888),(1624,74960337607122626161082516),(1625,37480722203628425615786028),(1626,1639378441399271473),(1627,59157542118927522824365464420080042061),(1628,950362887616233620),(1629,13134604256868827963428),(1630,812120101089506725772176728089),(1631,93696104699460627078701094),(1632,139101979844796),(1633,995412079304810661),(1634,84628054382809525573066757),(1635,462803294968600701273900144005811613515780),(1636,2454463750953809558968432324689940),(1637,138552894521374),(1638,107598678076773038438522948),(1639,71335072983983906331623621),(1640,1513259508011958288),(1641,1396172513025081391),(1643,9335043396581295685780),(1645,93696104915636158038458375),(1646,7221164292122016912313637610954820),(1647,812120101089506725772310945817),(1648,812120101421584151194838286344),(1649,108312969494662),(1650,84628054328766330044620820),(1652,1026940575633997924),(1653,2109588490735310581555671108583432),(1654,15503769766),(1655,386605299826214757733571640212996665507844),(1656,13134604256868827963460),(1657,16980082861),(1658,16980025517),(1659,138551887667272),(1661,15503999174),(1662,15503999142),(1663,8782753830911025701930268279209992),(1664,1819512527466668073),(1665,127008761110703),(1666,1396146123605008406),(1667,981902380337037398),(1668,7969961829224622252167),(1669,102762974726249779869425732),(1670,9335169515514481582200),(1671,31058091870267404045425355146334599523536998932486),(1672,1396146123605008409),(1673,102762421323925919113617413),(1674,89464348038150891455676424),(1675,76473192207304264861057186),(1676,1117012568382709880),(1677,139103590383803),(1678,139103389237426),(1679,127006881996969),(1680,10367538578423382589448),(1681,76473782516606729610182818),(1682,12618036865012607426579),(1683,2941239),(1684,102762974748767778006278212),(1685,13423403159),(1686,136903627571353),(1687,65289410679069454651039877),(1688,139105000005852),(1689,940872213290279993158461399100),(1691,125908041703600),(1692,63778253305456582278062212),(1694,11275280424),(1695,8449491592453157060756),(1696,62870636653085369849487496),(1697,125909249466541),(1698,129757876101284),(1699,129757876101316),(1700,52896666541324006669254792),(1701,12618036865563303256086),(1702,9187455948035270967336),(1703,257522057164172478927826354196),(1704,130857722839121),(1705,12618036865563303157782),(1706,69520245219352135872135336),(1707,1121527164602982497),(1709,2393596711475411674346944002048022),(1710,103669742931986839857840166),(1711,1035925232349929606),(1712,19275996696640531701773557191911440404),(1713,102762421346446116274118676),(1714,886400735498763035597200875593),(1715,1126026915805282482),(1716,990910679573217413),(1717,3579051193653321211926),(1718,108207347177530716070912096),(1720,10330613578821393367060),(1721,12544222866020157857817),(1722,972894631594926228),(1723,2352977417163207235222985291218964),(1724,127008761307337),(1725,6789226070776663449735),(1726,93091568137790504300855325),(1727,65289410679057909309161607),(1728,8449581680390569533588),(1729,16711606425),(1730,2353026940507877404979661744947236),(1731,15237406969485758873655),(1732,16980344893),(1733,16979976351),(1734,2924853),(1735,8523224525002509721750),(1736,9187325324955051303060),(1737,2474746160557239841457292339200020),(1738,136903493345433),(1739,16711491737),(1740,103366958002694580072947734),(1741,108207678930658481849253958),(1742,824256599485046934),(1743,292172589650920817312087097366),(1744,255046176679795867854066466838),(1745,76472380410940788137238660),(1746,15504023750),(1747,139103590695076),(1748,69219342056134121580953732),(1749,17613609726801645310645872814238875652),(1750,846777347407683732),(1751,16711590041),(1752,13171371633230289092663),(1753,65289853509024612403519621),(1754,136904701681761),(1755,1035953272983052388),(1756,16711999678),(1757,16711999551),(1758,8707894651363075236021),(1759,76473782525637571384910005),(1760,84628054328761381772509201),(1761,71637267500358471861739718),(1762,15827770339336567537737),(1763,13245226169017230311497),(1764,11363757332347545362452),(1765,9335025395928627650713),(1766,1139528917520195737),(1767,972891332455989384),(1768,1032478869355459468289500438581),(1769,11363716799950899027988),(1770,959382729979379844),(1771,136353804632183),(1772,990910679572709523),(1773,103367511405016791359152153),(1774,252563344724350999821138575364),(1775,127008962543780),(1776,10330573013989154013204),(1777,1139548160517578949),(1778,139104999809221),(1779,15385107008019447037972),(1780,136903694655641),(1781,981901280825409620),(1782,136903627448473),(1783,11363757363133736697892),(1784,16980418748),(1785,70728838966036694736019601),(1786,1022438075987951764),(1787,3456776136663793465656812243666798028146130948),(1788,8449455565305607004329),(1789,626468995135876361187879043229),(1790,1040432680737775752),(1791,72241804197143180798927044),(1792,10330573045875393896456),(1793,8707894651362471149736),(1794,71335072983966311997833381),(1795,1139536614571540648),(1796,1040457421293019305),(1797,9187437916045448609949),(1798,86871083065377),(1799,15089819494550180372486),(1800,981897982155882520),(1801,9335124486663490076834),(1802,13872496543862660726837),(1803,846844682976048207787620491286),(1804,15237406969484215246873),(1805,76473782516625421978943650),(1807,11474406286987721613334),(1808,1405338236592799252148157062111543762546679678021262318162602360881156),(1809,31133566493744191441780758),(1810,1540340479873966102),(1811,136903694672053),(1812,31133418915280303409061913),(1813,6789226074625289691271),(1814,7969961829224420925593),(1815,881448370657337264749968695332),(1816,1121515609998917656),(1817,84628054184646193696636945),(1818,262463237744553761983627837444),(1819,8412679160296561352741),(1820,16980222140),(1821,139103724937380),(1823,1139536614974202029),(1824,178283313818643190094904737796),(1825,12618104435500699541526),(1826,16980435134),(1827,136903627546777),(1828,1067469673342738564),(1829,136903493329049),(1830,1076477972109123718),(1831,69823804974946436332699782),(1832,178283314408939000453610389508),(1833,26599578147826874349461524),(1834,26599578147826874349494297),(1835,16711999714),(1836,119860593524832),(1837,16711606441),(1838,139102985756733),(1839,5030567484122286010487354743242900),(1840,139104194502857),(1841,262470492037476332790507159556),(1842,9335047910074916995096),(1843,14905446627756126642217),(1844,812120101421584155593287475268),(1845,108203214782563847118413862),(1846,139103590547632),(1847,9335115467371016847516),(1848,93091568209844249846685716),(1849,828759099802173573),(1850,139104060407987),(1851,1117009261793714201),(1852,954848886466486293),(1853,71939720383737310022566057),(1854,12618104419007823290390),(1855,2028486098790218399601680219283477),(1856,35666558697448432440909844),(1857,103915929854108),(1858,1387155418031472669),(1859,17614096571487847391846150224063021060),(1860,990909029500002437),(1861,11437373172956055117849),(1862,107598124516805045628854313),(1863,963883583378350217),(1864,89464348029142593159110664),(1865,17282053251296826546188019068156821535),(1866,93696104915640006664953897),(1867,93695551328666361425813529),(1868,15975276698345052209160),(1869,89464348038150891925479432),(1871,15237406969483745345561),(1872,6937351642939786918192336760545287),(1873,855784546662424726),(1874,55616823422432118175875205),(1875,103367511405016791359348755),(1876,65289927187904618030112904),(1877,4381493223491685054086858595696774),(1878,262474118076930293647676858374),(1879,56826339632444244713873556),(1880,855785096552554662),(1881,2150190453584401461496005454520324),(1882,881444743842984925567394422825),(1883,12618969110686168703007),(1884,119989097627488584571437060),(1885,5030567484122876373851707859452040),(1886,108203214755541699262930991),(1887,55617081717386495296479365),(1888,102770058298490433005068317),(1889,130881604994738629999239197),(1890,11437841605045889982517),(1891,564555066070044689668406050948),(1892,119989023840511190087385094),(1893,84628054391816724358004743),(1894,2454429079867296237708086993920004),(1895,105181121531399714988720156),(1896,31058203372631436463359943398578107975207581958148),(1897,556758779173054506858215528194726961496068),(1899,1000352269719145432245032263712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751765,get4 s2751765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3404191819919dd 0x2e5c22680ab0852 0x1e3c3ee81ad0ab6 0x1dc43bb800303ce) (w 0x84115810b15a6 0x26c0ba88ed0e0e 0x206c0a880d30ec6 0x22d43dc87c10fb6)) (q (w 0x15ec02188ad158a 0x165c49888ab14d6 0x30c4f9853d0e32 0x26c03789b0835b) (w 0xf9c04b832080df 0x23b414780ab1c82 0x5da055c1e701a6 0x1f2405583230502))) (q (q (w 0x42c569877b0ede 0x156c5cb8023089a 0x30c0d68cbb00de 0x29ac58f857b0086) (w 0x1f043dc8ac514be 0x22ac069881b0fb6 0x24c44f988b5115a 0x14f438c87070ec6)) (q (w 0x5440ba88ed0b2e 0xf7c3a7406f8136 0x12f4767409b8e6a 0x36441c891a8157) (w 0x157c2b0822f09ca 0xce40d8859715ba 0x11d438387190a7a 0x2d8c14184a68187)))) (q (q (q (w 0x2104303840509be 0x8bc73f88a30bb2 0x156443383390a7a 0xa2412987e081a7) (w 0xd6c21483e107b2 0xbfc182410b8672 0x76c680840904a6 0x228c22280d90e6e)) (q (w 0x30c0698e7f0ab6 0x165c23884750d6a 0x20d44568ac51012 0x14f445581b11166) (w 0x227c3bb87070e32 0x22d43c28e850ef6 0x8a411783391262 0x158427284528187))) (q (q (w 0x9646fb40d38abe 0x12f40558ed082a3 0x30c06981511bba 0x3a14085822f0452) (w 0x1f6c40485970ec6 0x22b456288b50f0a 0x24c445583390362 0x1dc438387190a7a)) (q (w 0x2102061c77b10ce 0x195a085c5d90782 0x23b406141778ea2 0x30e0a7814902ea) (w 0x30c084822d15b9 0x30e49888b50f0a 0x28b423782d90f41 0x110c24d828d04a2))))) (q (q (q (q (w 0x1e6c15784c70ab6 0x14f438382270472 0x2b1445a87db0b2e 0x11c43e38931115a) (w 0x11d40a781490eee 0x156c0d884c6835b 0xa3c144849b06fa 0x6dc1e388a2839f)) (q (w 0x1114145809906fa 0x10b416e855b0936 0x1ee40a684290646 0x20e43b887b10f1e) (w 0x6b40e784750eee 0x30c0008ecd08e2 0x22b45628a6b0af6 0x5240a788b50fb6))) (q (q (w 0x1bc4f989311156 0x14f42cb817511da 0x73c18f87070e32 0x22d43ed8707035a) (w 0x476688ad158a 0x5d4476814f0186 0x15ec23889f30292 0x1bc49888ab14d6)) (q (w 0x6b629e87190b2e 0x6c445187330e05 0x156c24d880d06fa 0x1c1c41c81ad0c0a) (w 0x22b456288b50fb6 0x1f1c06180011d9a 0x5d447681490eee 0x15ec23a89f3029e)))) (q (q (q (w 0x1bc49888ab14d6 0x6b629e87190b2e 0x111c5cb8cf1098d 0x23b43838471035a) (w 0x297c562814f0292 0x40ba8ecd115a 0x22ac535857b0186 0x14f438c85971262)) (q (w 0x156a0d6c06f13e6 0x377425e8453035e 0x14f411c828904b2 0x53c0a487770f8e) (w 0x39040fc81b68363 0x12f425f840f033e 0x1c1c0d7855b08a6 0x22ac2cb853d0e32))) (q (q (w 0x1ee43ed881b029a 0x24c44568ac5116a 0x53c0a487710f62 0xab416982d511da) (w 0x29ac2bd8ecd0362 0x1f6c4568ac50a7a 0x24c445588b51036 0x1c642cb88ed13e6)) (q (w 0x2104451419f8e0e 0xdf46ee88390986 0xab40cf828904b2 0x1f6c40d87070362) (w 0x15ec4568ac5116a 0x165c49888ab14d6 0x1dec766853d0e32 0x53c47681490eee)))))) (q (q (q (q (q (w 0x30c16e419f93e6 0x24c44558a6b0af6 0x27cc29e87190b2e 0x12f4229855b00de) (w 0x67c1918e41081e 0x2b1445a87db0e0e 0x15ec0618001115a 0x165c49888ab14d6)) (q (w 0x23b40a4853d0e32 0x1bc4f9814f02ea 0x1adc373419f835a 0x8e416982ab0e9e) (w 0x96472081b30512 0x139c6ee840f0136 0x156c22984bd0982 0x1f6c383819f0c0a))) (q (q (w 0x22b44608ac5116a 0x30c0008ecd163e 0x24c44558a6b0af6 0x1dc429e87190b2e) (w 0x1ddc3e3877b113e 0x53c0ba88ed0292 0x26e0d6806f13e6 0x1fc40cfc1ab085d)) (q (w 0x5440fc86eb06f6 0x390411584c70992 0x3a6c4a8868b196e 0x377412c89590c6e) (w 0x23b43bd8b1f0e0e 0xdf418287e082a3 0x35b20d5c33f06f6 0x6c61c1825119da)))) (q (q (q (w 0x11bc1bc88410786 0x524476814f0ef6 0x165c2bd850b0986 0x10ba0d9c53d0e32) (w 0xdfc0fc87e107b6 0xa3c1448e4104a6 0x6ac0d988a30c82 0x142c2628771163e)) (q (w 0x6b404d81510a1a 0x5240a7880914be 0x206c3ed81af0ab6 0x30c0008ecd116a) (w 0x27cc4558a6b0af6 0x2b1438c817511da 0x14f40378931115a 0x10ba0a8c5970e0e))) (q (q (w 0xa24720837f03f2 0x54411583e71496 0x206c0a7814911da 0x5d476688b50fb6) (w 0x29ac2bd80c30002 0x1c642cb89311156 0x6b403789f30a7a 0x1adc4ac41518136)) (q (w 0x6ae3bd889f1bba 0x142c680833f0361 0x109c18d81ab098a 0x2c7c45a880906f2) (w 0x22ac535857b08de 0x14f438c85971262 0x54404d81ad0eee 0x5240ba88ed029e))))) (q (q (q (q (w 0x228a04dc06f13e6 0x26a0a8c3830786 0x8ac3f0409b8ec6 0x156c17889b08357) (w 0x404d8023020a 0x2b14535857b0186 0x24c44f988ad1156 0x14f438c870700de)) (q (w 0x63b381750b2e 0x2b7c1eb869118ad 0x11dc06c40238d42 0x1d9c51b406f888a) (w 0x30e01e8c5a8137 0x160402080390515 0x8841ca40418186 0xfa41ac40c38446))) (q (q (w 0x18ec67e40d98452 0x11dc02f84a2835b 0x6c612c8664835f 0x24020d9c15b1149) (w 0x1bd432841b79846 0x74e0a48c88839f 0x94412c81ad148d 0x8e6357824a83f3)) (q (w 0x2e7a140c2bd058d 0xaf45b2428f857a 0xabe15e83ee8557 0x2bd2163c2bd1709) (w 0xaf458842d3857a 0xb7615e8b5685ab 0x312a178c2bd1889 0xaf44e042fb857a)))) (q (q (q (w 0xc1615e841285ff 0x42005c2bd0015 0xaf400a4011857a 0xc8615e8d16802b) (w 0x32321aac2bd1a45 0xaf43dd437b857a 0xdfe15e8bc486fb 0x2da21e0c2bd1301)) (q (w 0xaf470d43c3857a 0xf1e15e8e12878b 0x37ca1efc2bd1bf5 0xaf432743e9857a) (w 0x101e15e8e7a87df 0x2dca206c2bd1769 0xcfc45142bd857a 0x54619f8150881f))) (q (q (w 0x1adc37783010705 0xc0612c81b10cc6 0x25e2209c1550365 0x10ae1108975035a) (w 0xa22207c735081d 0x26c223fc2270632 0x2c45341b7836e 0x2464603890e897f)) (q (w 0x131620487e28983 0x21ea000c27f0001 0x21d2263c00b002a 0x4443e44d1802a) (w 0x23c226fc00b002a 0x34fa0bac00102ea 0x4425f450b8482 0x106c15e44bf802a))))))) (q (q (q (q (q (q (w 0x5442f45dd82b2 0x18dc32345df8016 0x193e20e82808c0f 0x23d2332c2f11b59) (w 0x24da348c9a50202 0x5d235ac8eb0202 0x13420bac3a1073e 0x1f8a268c00b0022)) (q (w 0x2402373c3d907c2 0x1b0416e46eb8e9a 0x88c10f83728e07 0x1cd631b86488e67) (w 0x2e64474810711e5 0x26cc08089028e73 0x1d3e58c89248e9b 0x39623c5c2ab0eb1))) (q (q (w 0x1d8c51b47978c1a 0x8fc20982fa8f33 0xe62209c9710476 0x2b9a3cdc221181e) (w 0x1e8620c82d5055e 0x2ab20a3c26b028d 0x56c57647bb8556 0x43c08d88a48f87)) (q (w 0xca419782808f8f 0x78a3e7c2a30f9b 0x9045d841e3827e 0x105c20882808fbb) (w 0x29dc28d862a8fe3 0xaf616a82bc8fe7 0x1e2a406c6a91509 0x228a364c6c90d82)))) (q (q (q (w 0x19063bd86410216 0x1d5436b830b05b9 0x207635385311cc2 0xb743e686c10da5) (w 0x1d4c3aa84f107e2 0x190241cc73b0d4e 0x15841af835d0ee6 0x5400880168c83)) (q (w 0x3b1472248418016 0xb943ac486399da 0xcbc35482a91147 0x230660888f49167) (w 0x251248dc2dd0ead 0x272409f83451586 0x25464f981331202 0x23a408a81271135))) (q (q (w 0x26c43b3895092ab 0x5d44e449518ece 0x5d63b389511362 0x1d9c0ba8b531201) (w 0x25461a2814682eb 0xbec20983f706dd 0xfde1d58971068a 0x260631186291cb1)) (q (w 0x27064a289711072 0x4cc1fb89c9029a 0x44cb8a3713e6 0x5d63b381750ec6) (w 0x2b4e6c7826d14f1 0x5d63b381751361 0x27b41b980dd0365 0xeac1a2841307ee))))) (q (q (q (q (w 0xfde04888b28367 0x2382209c02501a5 0x15c047817f03fe 0x23e2b08443096e) (w 0x111c5178e091459 0x23c4f6ca0108ea 0x29ac2b0857b08de 0x22ac4e487af158a)) (q (w 0x38545a988b5115a 0x155c2e889010dd6 0x1c1c391853d0aee 0x5d41a985970e32) (w 0x23e3b38001132e 0x3964573c6b11401 0x28b42f8860d172e 0x30cc406832f15f6))) (q (q (w 0x14f4083892507f6 0x24c44568ac50b2e 0x4cc4b882bd0e76 0x44cb89c9074a) (w 0xd7c320841295db 0xaf257ac5610abe 0xe94099897107ee 0x2bb42af85f11392)) (q (w 0x1d8c51b88ad158a 0x265c498853d0b2e 0x23c4f987070002 0x15844f681750ece) (w 0x265c38389c915da 0x11bc4568ac50002 0x29ac2bd8763146e 0x1c642cb89311156)))) (q (q (q (w 0x5d404789f30a7a 0x126475d43f78ece 0x3ac3e38af500f2 0x14f42bb85571cbe) (w 0x165c38c87070e46 0x1cdc3f147c793c6 0x18dc66984c91076 0x8cc1ad473788f6)) (q (w 0x218c51749ed87c2 0x14f422689ed0e6e 0x202445687190e0e 0x11bc49888b50f0a) (w 0x4243bb8e0f0672 0x188c72c486393c6 0x136c25a89450a5a 0x278c221886308a6))) (q (q (w 0x12640848a3708de 0x18dc65b873690c7 0x1c64383853d13da 0x22d43c288090b2e) (w 0x24c44568a5f158a 0xf643f147378672 0x377439b874a95db 0x218c2ad85f10156)) (q (w 0x1c1c29e84990122 0x2b1400089970b2e 0xce47428a37115a 0x1ddc49888b50f0a) (w 0x278c70788670212 0x11d414a82b08157 0x2ac2e68a01031a 0x1c8c2bb855701d6)))))) (q (q (q (q (q (w 0x1d3c2378001132e 0x22d43c283391d0a 0x1dec37940ab9262 0x1bc01284750bb2) (w 0x158456e864115ea 0x1d3c3e380ab0abe 0x5340a48e85124a 0x10c3b183f70672)) (q (w 0x1e145628a6b0af6 0x22d445688ab0266 0x265c047893113e6 0x1c64383853d13c6) (w 0x5d43b380010b2e 0x1ae419786ce8003 0x23e00885de8087 0x363a055c011098d))) (q (q (w 0x1bf44af4175868a 0xbe413042959b1e 0xac634c864684c3 0x1b3a1fbc73f0501) (w 0x112474344c79526 0x5840b288a48bb3 0x3c407f877a8bbf 0x2b1431b8cb68c83)) (q (w 0x30942bd46f394be 0x1a840e7473788ea 0x1044169474b9a62 0xb4e3e18d7b1c56) (w 0x28c2208c2e90501 0x6000874f8ece 0x87c4ab8b551305 0x366455e8c4e8f8f)))) (q (q (q (w 0x19be727866e90c7 0x219e49680fb1215 0x12d2498cabd1b31 0xb8416a495f8886) (w 0x24024f9c395053e 0x23aa549c92501f6 0x27da55ec90f01f6 0x48408888f9028e)) (q (w 0x187c36584b4828f 0x2db46a546cb8ebe 0x2bd674782a695bb 0x2c364d98c6f1841) (w 0x2f420a3c345028d 0x1af43364b0f847a 0xa043b68c7e9623 0x2d4e6ae896e9633))) (q (q (w 0x2d5e1948267054d 0x1d4419486c30da5 0x7d43bf4b6585ba 0x242c496886716d3) (w 0x2e1631188da96e7 0x17c42fe8af11259 0x201c5b68e7c973f 0x24b42fe8b72976b)) (q (w 0x30dc5e8828096e7 0xaa418382dd1bf2 0x1af40e342a5854a 0x1324617877a978b) (w 0x233a5f0c72114aa 0xd1c05348cf8042 0xdda053c2af0502 0x1922607c11d055e))))) (q (q (q (q (w 0x1c4431b84751b62 0x32943244c11888e 0x2c6c1524c198e22 0x1c446b042a58482) (w 0x308674c885c9637 0x3922611c1f51ca5 0x309632a8653006a 0xddc1a3823b0501)) (q (w 0x2c7c5f04c2f86e2 0x2c242ad4be194d6 0x1c4466e855a9613 0x311641984a4986f) (w 0xe7c4c181470cc9 0x18dc158414794a2 0x213c52287551106 0x3742af81750686))) (q (q (w 0x89c11d81310e22 0x36b45d88bff147e 0xd144c185570fba 0x28d2098c867073e) (w 0xd0e58b81758002 0x51a3eecb1f152d 0x2c643f941478eca 0x1d5c09885e105aa)) (q (w 0x1cec1788cf5173e 0x260c2c9853d1882 0x29440a3839f068a 0x274c00085770eca) (w 0x4c61a18b170002 0x11020a3cb13172d 0xa946d3808500f2 0x19621a1c2410692)))) (q (q (q (w 0x29721a4c6a308b2 0x14f45cb884914d6 0x2e163148b849763 0x312e0a68c47929a) (w 0x164c00087211762 0x1b0419486d498af 0x260c41180a71a32 0x2a43bd40a799ea)) (q (w 0x142422688430992 0x7542ad86330336 0x1f04562886b03a2 0x217442b8a6b0816) (w 0x4145c28a5d129a 0x10c4390853d01e6 0x260c41c859306f2 0x7f4388873b173e))) (q (q (w 0x2e7c2c987211836 0x24b451f87110e76 0x282c0538c4b0153 0xeac1a18a3f18ae) (w 0x1cec5cf89831072 0x4c40ba876514a2 0x110c6b54c578002 0x9045c882d9125a)) (q (w 0x31be28a8dc298b7 0x208c5678d1911b6 0x2ec45b98a0b07f2 0x51462d8a3f0e22) (w 0x2e7c62b890b0ba2 0x15dc2ab88390e76 0x164c4c187210a7a 0x4c40ba876514a2)))))))) (q (q (q (q (q (q (q (w 0x178430c41318002 0x34644bf84ba98af 0x9fc4118a5b15c6 0x4c658b813092ff) (w 0x2b8e00087291375 0x26f462dc7651361 0x18ec72b4c7f8262 0xa042068b109913)) (q (w 0x323637a873f081b 0x3ac0e1802f049d 0x29ec2f682a30422 0x12bc29b8751061a) (w 0x1b543678a770c56 0x1f343608d8b0d62 0x173c1fd83f30556 0x17b62ab85770e4e))) (q (q (w 0x12d430f84870021 0x5f431980570a42 0x217453587af10d6 0x1a6458484431cfa) (w 0x1d5471c85f10c1a 0x255c29e85ed0eae 0x23cc0a28bf30e42 0x1cec4d88e5b134a)) (q (w 0x44dd87270b9e 0x18dc38885570aee 0x1dfa652c9b3136a 0x335648b8b990bfa) (w 0x1f3c60584150c55 0x14841138251096a 0x18cc323838100ae 0x21ac43f880902fa)))) (q (q (q (w 0x3864221885d0f4a 0x18d42018b091cfa 0x39142f8860d0d32 0x32943ab87551cae) (w 0x26cc3888cd50bda 0x2fcc39089570a7a 0x396c4d288f3028a 0x1c9c2e7873b1362)) (q (w 0x155c2bb80011376 0x1f3436084c6994b 0x1d1c4ab83f30556 0x131c72a8916898f) (w 0x1cec652863f1866 0x23cc5f989b10406 0x15dc2ab8ae3159a 0x31fc72d89a504fe))) (q (q (w 0x4c609880011376 0x20ec2b083570c91 0xd5e38a8ac514be 0x29d428b87cd15e9) (w 0x9b46c782950696 0x131e11a8b04852b 0x39f228bc05702f5 0x29d653487f514d6)) (q (w 0x313c5224ae3828a 0x5e257ac25104da 0x29b452e4bf39772 0x29b67078ba31cd2) (w 0xce45bb8aff1d09 0x111c5578a5295ff 0x102c6284aaf8a7a 0x90e121829e98a3))))) (q (q (q (q (w 0x35da63fc34d13ed 0x1d940ba4ca58e2a 0xe7266cc00114a2 0x14c436b4417882e) (w 0x339e2c98a3499bb 0x29d2677ce5b19b1 0x387a53ac1450e42 0xce4678c91d029a)) (q (w 0x5e268bc72119f3 0x18d472b4d2383d6 0x34ee55087269a6b 0x273269fc46f0969) (w 0x24726acc71d0e42 0x29ca544ca8916de 0x28ba539c1eb0816 0x1d945164b6f8eca))) (q (q (w 0x35863b28a009abb 0x24026b6c3b10e5d 0x365c4804d6f8eca 0x35ee66c87651aef) (w 0x27226d6c5cf0e4d 0x35ec53ac76514ea 0x35ee677813107ca 0x33646d8cd971219)) (q (w 0x396c4ea4dc39af6 0x33bc72989d49bbb 0x370c10181310202 0x398a677cd7b146e) (w 0x33626bdc47d08f6 0x363a66cccef1666 0x27da63fcea518fe 0x397c752810f05a6)))) (q (q (q (w 0x257a169c159040e 0x17c4306855b1a32 0x34c012856092bf 0x1c5457b8ac506be) (w 0x102412e838a81a7 0x1dec3f2847b0292 0x157c1ec810b1c42 0x1bcc4f6835d0ee6)) (q (w 0x14f457b8ac51076 0xce466c87470e2a 0x131a1c5c6370262 0x258452e44c7889e) (w 0x38245358e2492c3 0x5e44e987ef0f4a 0x4041018e5314f6 0x23e4042830499df))) (q (q (w 0x13fa6f9c2951b87 0x38d26fcc25f08fa 0x1ada6fdc4050812 0x23e2704ca9719a6) (w 0x39d46c789f3010a 0x2c6c11386990eb2 0x2bd437087ef1616 0x21245358b1f14ba)) (q (w 0x260c29e84470ac2 0xe6a57ac3a50002 0x35ec54b4b1b878a 0xc141e38a450d66) (w 0x384e4c189f51166 0x384c16a85d70fe5 0x2234379895f1166 0x297442b8859158a)))))) (q (q (q (q (q (w 0x336438a853d0aee 0x24b408480f51306 0xc145228131020e 0x187c3f7895f8002) (w 0x2d2404285cd060a 0x258c0aa815911f2 0xe942bb85571cbe 0x4c4083892d01d6)) (q (w 0xf425049638002 0x2e5c2948a6d094e 0x257a536c53d088e 0x29b450583050c3e) (w 0x215c42c8ac51066 0xe944fa857714ba 0x24b410588e5040e 0x60c0008131020e))) (q (q (w 0x1fba709c15b12c6 0xe940c18e13060a 0x12ac5964e1392c6 0x2440c88cd912be) (w 0x2b144198a6d1416 0x27d452e885710b2 0x81c10588e501d6 0x4c4083892d12c6)) (q (w 0x44c18e13057a 0x29e46c7495f874a 0x257c56987ee92c7 0x12d24afc3a51c26) (w 0x22cc30f83c70d92 0x260c2bb815b060a 0x2c6a364c091074a 0x43c4fb82b704d6)))) (q (q (q (w 0x1b2472f8ea5057a 0x2bd42b08a0b0886 0x306c42b85f1158a 0x14f42bb855714ba) (w 0x1cec00089830e2a 0xe946e1426b874a 0x25dc2e68b4894db 0x29b472f8c7f021e)) (q (w 0x15dc2ab826b0fde 0xe9431f83530002 0x1b2445982bc84d7 0x158450584430122) (w 0x215c2f88ac515ea 0x1c5429e8a5d1836 0x1b2600083a51306 0x258c1d281830609))) (q (q (w 0x9ac36487ef04da 0x257c1d28cd90262 0x9ae2378cec8307 0x29ac3f7857d04da) (w 0x2ddc2fe88491836 0x14f44af8183125a 0x60e09887150002 0x1ddc6fc8e451489)) (q (w 0x27d429e80f50212 0x42c64846c98672 0x306c1ae835f0ac2 0x27b43f187e50d92) (w 0x10142048785158a 0x258442e88570806 0x274c6eb833914ba 0x429e85770306))))) (q (q (q (q (w 0x33643a381310e2a 0x42e0ba80011216 0x21fc4f6869f0c89 0xce431b8be10fea) (w 0x1b267308b848307 0x15640c147e58d72 0x1c5429e85f90be6 0x42407a8cd90e8e)) (q (w 0x101426241838262 0x1b1c20e8a76898b 0x1ae46028b8492bf 0x15c14e8737148a) (w 0x282c2e68447031a 0xe946eb80010a7a 0x1cde2bb85571cbe 0x1f8c12883bd0f9d))) (q (q (w 0x8cc4048cd31bee 0x156c60c8853044e 0x3d43bb83390e2a 0x1f3a4b1c6370212) (w 0x191c12883bd044e 0x20ec34f8df7107e 0x217442b89ed1012 0x2f8452a87f510fe)) (q (w 0x225c00183390992 0x223470440038c6e 0x2dec42e88591012 0x175c68c84b508de) (w 0x110c22680030986 0x1f94522818312c6 0x225c44f87370122 0x5340a7894d1c1e)))) (q (q (q (w 0xe9457c8dd70672 0x14f42bb85571cbe 0x260c4fa87470e2a 0x3ac66c81330002) (w 0xe098810901ea 0x2be415e83fb19e5 0x81c4a6814d13a6 0x4c4083892d0006)) (q (w 0x4cc000898319b2 0x60e57d8b848007 0x14f42238ca507ae 0x157c4258c48877b) (w 0xa9c2f886b304a2 0x282c04888b31662 0x10c3f78a45155e 0x2be415e86a9065e))) (q (q (w 0x44c1853d13a6 0xd744588aec8e6f 0x2e8c2af88530f0a 0x200c42b8cd314aa) (w 0x282c3f28a450716 0x24b43bb877b077a 0x53c0a484c7129a 0x1c8419c814d15fe)) (q (w 0x4c438a853d0e6e 0x4cc00089f519b2 0x242c0ba810b0006 0x1bd46d340038002) (w 0x25cc742410b9a62 0x1abc567438b820e 0x8f437e8da68e6f 0x20ee0ac85dd1586))))))) (q (q (q (q (q (q (w 0x23e418580850485 0xaac15e83c704ca 0x1fca121c98307f6 0x1abc41fc60d05aa) (w 0x1cec1218acf0eae 0xaf2121c9831076 0x1fbc5968a5d0266 0x21b43198b290a42)) (q (w 0x17f44248ac514d6 0x7cc121892d16ee 0x274c57c883b129a 0x3364098853d0aee) (w 0xc51f890b1306 0x2572121c1750002 0x212e1f982ab0f9a 0x212c68d87cd0a25))) (q (q (w 0x1ab45c2484b8d42 0x236a459c73b0ea6 0x258e30a860d1096 0x33c4496894d1166) (w 0x90c390833915fe 0x260c66c81310a7a 0x5d40008003147e 0x90e35483de8007)) (q (w 0x80c53d8e450fdd 0x18543538a8492ef 0x29b60008cd9170a 0x18cc282849d0f21) (w 0x6e400c86e50af6 0x21b40bf88b11d0a 0x1ebc3c287b914d6 0x17f44298849158a)))) (q (q (q (w 0x29b449683e316ee 0x80c09881010a7a 0x1e46001800102ea 0x17c44bb824305a9) (w 0x3a045b9877f0fde 0x80c3c8894d027e 0x336438a853d02ea 0xc08081731306)) (q (w 0x90e00089d30262 0x2b144bd841306b1 0x73c3a9441395ee 0x104a0e7c6ad08b2) (w 0x22cc51f44138e2a 0x1e4651f898312c6 0x19624bbc13f19dd 0x2aac1138a6d89ea))) (q (q (w 0x1e141ac8b850d42 0x24b41f18b7710a6 0x5d44bb894d0f22 0x429e8243147e) (w 0x4c4001810119b2 0x21743c28a6882eb 0x394c73e89610846 0x51419c87210202)) (q (w 0x4c400181750487 0x17f40fb877e8007 0xf6466987e282eb 0xaac190442387c2) (w 0x17c401143219a3e 0x1e461d885ce8047 0x396c4e18d6d11e9 0x2b4e72d89c8955f))))) (q (q (q (q (w 0x30da576c7a502f1 0x2b1452f83570e62 0x1cc609f8d2286af 0x2bd672d8d9711e9) (w 0x155c57a81731b59 0x2bd600184990aee 0x2abe57a8aaf0005 0x2c6e31186290155)) (q (w 0x29ac190846f14c9 0x1dfc3d289190be2 0x24e409f873102ea 0x14f435c8e611636) (w 0x396c4e6895b0406 0x2996155875682eb 0x2b4c72d81751385 0x33640018af50202))) (q (q (w 0x2cc655781310e2a 0x84c25a804d03bd 0xa7427a86cb079a 0x1d4c3ae83fd0666) (w 0x39841558b2d0dae 0x2c6c71c85310d4e 0x15dc6458a7b0266 0x196c101817306a6)) (q (w 0x256c5698e811272 0x396c4e187290e76 0x2abc0808b310e3a 0x33640018af50262) (w 0x2c6c1138348809b 0x77e38a86a11042 0x2dea109c3530dd5 0x18dc223835710ae)))) (q (q (q (w 0xd5e23a87210a7a 0xaac3ab86291cc9 0xf36477873b1916 0x18a47088e65039d) (w 0xf3447546cb8c46 0x33c46cb8aaf91d2 0x336429e8d7715fe 0x13419c87210006)) (q (w 0x4c402682430262 0x4c610f8da6809b 0x15fa57acb1f05a1 0x53c6fc4b31971a) (w 0x8bc2238b029693 0x2c042af4b738e2a 0x1ff45898b769603 0x1d6434c88bc971b))) (q (q (w 0x13fa2acc5f10ab2 0x1aa61bc25708ee 0x1f6c57a406b8a52 0x8bc323888710fe) (w 0x54257ac3390c6e 0x146c3af415194de 0x2eac6424c498e76 0x2c3263fc4991366)) (q (w 0x6c2586c9b30e22 0x1cec3af86b31b8e 0x2f0a642c4750e3a 0x8045d34c919c9a) (w 0x8061008e32974f 0x2dcc66cc6ef1615 0x30866108a5c96e7 0x1c54117844716e5)))))) (q (q (q (q (q (w 0x176621985d896e7 0x96460d86df1661 0x22e2677c53d028a 0x214c42787851106) (w 0xce45da83869a37 0x397445c4d23828a 0x1c746b248b986b2 0x363e38a8dd09acb)) (q (w 0x12d26e1c6bb0ce1 0x371e002804708da 0x15825c6cb8d06b1 0x1aa416a4dd18c86) (w 0x2ee40bd4df99c8a 0x23c42e589909c13 0x3856172824a9c27 0x1dca70dc6bb0da9))) (q (q (w 0x25ce38a810912e6 0x2cc270ec5e111b5 0x25ca70fc14f04ae 0x1c54084844f19b2) (w 0x194411c865492e7 0x118412486548473 0x924660846899b3 0x18ec35086530ca2)) (q (w 0x388624c8685147e 0x28b2596c5211659 0x25d2712c9970d06 0x8944a986831b4e) (w 0x5344b04e2b843e 0x2ef41684e358672 0x201452f87d7111a 0x8bc31b87111006)))) (q (q (q (w 0x13c436b4bbd8672 0x38f63508adf1cde 0x348a724cae91331 0x1f9a691c71d04b2) (w 0x157c23d85f70c06 0x1ff45358b130af6 0x1dbc11683590fea 0x17de38a871d0a7a)) (q (w 0x54005801110c9 0x363e6c789b68fcf 0x2dca726cbb906b1 0x38845224e4f8d0a) (w 0x12146e14e218cfe 0x25ec32183589b87 0x397642e88570f0a 0x386a021c6a90085))) (q (q (w 0x1a9c36b4e1b8a5a 0x1ca2731c5311cbf 0x39d65f58e6f8766 0x23bc6fccdf9159d) (w 0x1d5a73dcbeb1cea 0x375c67c4e7f8c1a 0x1aa44a683c713a6 0x26ec35c8acf0fca)) (q (w 0x33e62bb8e7b1306 0x1af435d84d90501 0x1bd439e873f038e 0xf1a73dc6a70d52) (w 0x3a1e35c81c7044a 0x255c74cc6b9078d 0x2b3c3548e869d37 0x3a1c4b88df89d0f))))) (q (q (q (q (w 0x7ac3bf4e879cea 0x1d5c4a685f1027e 0x26ec080873b0fca 0x1c4429e8cf91d0e) (w 0x1d6435482808eff 0x1d5c37a873f1a06 0x3a1e0b985ce99f3 0xa0274ec5770aae)) (q (w 0x39144af86a9082a 0x33c449f8ea5959e 0xea44e187210672 0x1ca43938e9d11f6) (w 0x1dfc50589651356 0x25d46fc8e748eff 0x24ca6fcc77f147e 0x3a6411182211b3a))) (q (q (w 0x1eb439881790266 0x8bc08083590ffa 0x278274dce9b0406 0x3a6274ec6a905c2) (w 0xf5c74e8e9b12e2 0x3a6e19586d49d33 0xb8c1c784ab19d9 0x1ae472283c71d3b)) (q (w 0x39d474c88ef1d77 0x3a665f587290e4e 0x3b1635482e10d9d 0xf1c4e98dd71c69) (w 0x1f94201894d1d8a 0x260c2bb86b91c8a 0x304e1958c129c6b 0x3a6674c8e351375)))) (q (q (q (w 0x1ca43938ebb1ce9 0x37e474c8a3f12ea 0xce4678893e9bf3 0xa044e1841d0e42) (w 0x391476283c9078e 0x1dfc4d589650d72 0x1b3a3bfcdf91406 0x68c1404df9860e)) (q (w 0x106c6c5862909b2 0x15520d1cafb0e76 0xe3416a87010026 0x1d5c30681a30fe6) (w 0x68e56786a90e76 0x68c1c6ce3918ad 0x155c394873b0eae 0x2bd274cc63d0aee))) (q (q (w 0x270c117867912e6 0x17c42e58a03140a 0x2b3c3ab83b30d32 0x3a6439d87290e4e) (w 0xeca4b9c7150a7a 0x2a7e3948727153e 0x315a4b9c77f12e5 0x1d5c56b83b30346)) (q (w 0x1cec39487271c72 0x18f42bb855712e6 0xc1c36a41a38efe 0xa043f8839d0622) (w 0x25ce5de8e948fe3 0xf3447783fb107d 0x1d4441081010e72 0x20fe38a853d0aee))))))))) (q (q (q (q (q (q (q (q (w 0xaac5898b771251 0xf1c1ac86c10ffa 0xf5c48289790202 0x3b3636083c69d33) (w 0x40439c88ef0556 0x191c443878506b2 0x1aa474c86790c6e 0x8bc38a83d70d32)) (q (w 0x20fe41f87529d33 0x14f41178e990e76 0x14ae29586329d33 0x21b442280b914aa) (w 0x17dc170833510ae 0x4e42fe86d70826 0x136c29886a70286 0xaac6748a7b124e))) (q (q (w 0x251c6c586230c52 0x240c3a682031d02 0x28ec4ba89e71b6e 0xea42e78e991472) (w 0x15dc2ab87290e4e 0x3b322fbc3d70a7a 0x181a3a6c2ab07f6 0x211644186078cf2)) (q (w 0xd6441087fb0d32 0x28bc5168715045e 0x1c9c550873b0202 0xf5c3bf853d0bee) (w 0x1b0c36645f78346 0xc461888df893cf 0xaaa6dbce751409 0x247c49f8df99b16)))) (q (q (q (w 0xce45de8aff123a 0x1c9c2e589651386 0x280a73ac53d0cf2 0x36dc7378e7517d6) (w 0x68c3bf85f7153e 0x211c66888428bef 0x2954769863309c6 0x21b41008cc50372)) (q (w 0x2b143d787b914d6 0x4e42af88531092 0x245c66a87390bfa 0x255c1eb853d0e9a) (w 0x80c38e89a7136e 0x1ca41d48b3d1362 0xeca421c71106f2 0x3346394872715ae))) (q (q (w 0x334256ecadd100d 0x17dc4d989b51086 0x38720d1c77f0346 0x1aa435383c70d7e) (w 0x1cec4c18acf0eae 0x2e32421c1a30bef 0xf5c3a6892d020e 0x8bc4c1853d1086)) (q (w 0x28d40d189bb147e 0x17cc5f048438346 0xd7c580844d0fea 0x1c5429e84c7160a) (w 0x2d1c4f64b058672 0x2c140848df7063e 0x2ef45a484a9146a 0x210c4e9833904b2))))) (q (q (q (q (w 0x1fbc38a822f0cf2 0x27d44dd8a3f148a 0x14f43bf81a31492 0x1dfe16f86d68347) (w 0x210e7018653095a 0x1c9c667863b1a8e 0x315a582c63b1a8e 0x194c27a82250e9a)) (q (w 0x2b3c41082270cb2 0x1c5435085570e76 0x210e4218650968f 0x68c703853d168d) (w 0x30cc36182aa968f 0x210c29686f50d9a 0x1ce447d88ef1cca 0x1a841d48b470202))) (q (q (w 0x68c39387291c0e 0x12a420281da968f 0x8b44048e9519a6 0x157c58088530452) (w 0x96419c87150a7a 0x2b3c64582aa971b 0x24fc5f0c6a10e76 0xce457f8cf1123e)) (q (w 0xecc2e589651386 0x14f45a38d59153e 0x155c3508e07160a 0x2a7e0d187270e52) (w 0xb9413c80050495 0x2d1e09983491b3a 0x322c2f08a7b0c32 0x333e61985570e9a)))) (q (q (q (w 0x1c744ab8e81126e 0x33464d88203136a 0x30cc668874d1731 0x23cc42186f50dfa) (w 0x2b5c4ab89ab0766 0x2c143948727153e 0x68c35085571c0e 0xcf42718d7a953f)) (q (w 0x158c5538ac70bae 0xd242218619194a 0x29143f781fd0cb2 0x38d44968227045a) (w 0x1d3441085f107ae 0x155c39d8aab159e 0x27d452486a10a7a 0x194a2ebc7151306))) (q (q (w 0x1bd468c8e030efe 0x1a843ac87550c1a 0x175e2eb89ba8eff 0x2a9e70182df0ca5) (w 0x41c496874d0efd 0x26ec4c18a350bae 0x175e0d18a9f1416 0x183468c89e711b5)) (q (w 0x380c37a8d310c2a 0x1a843bf83fb0556 0x2bfc51a477f9306 0x175c4e9877f125a) (w 0x26ec50581a30a7a 0x1c40bf41a3953e 0x214c05c87890f5e 0x8d45bb833517aa)))))) (q (q (q (q (q (w 0x1b5c410891505c2 0x38e429886a70556 0x29ec04781430272 0x24d46c586230c52) (w 0x3aec4cd871d1d02 0x26344a9853d0e76 0x80c08087290e2a 0x2e64c887271c26)) (q (w 0x262c1218e130e4d 0x2e64cc89890172 0x1bd437e8ccf1269 0x4041018e810766) (w 0x384c2e588430e3a 0x2c1439487271336 0x265c05c86a11c0e 0x26844c8898912a6))) (q (q (w 0x173a05cc5570346 0x68e39487270752 0x175e38a822f10a1 0x1dfe2bb85570345) (w 0x279e05c88518932 0x3a942f88b8d1471 0x251c64582ab0eae 0x1c8457f8c51124e)) (q (w 0x28ec4ba89cb0e76 0x2a7e218853d1c9e 0x251a2ebc6850bad 0x25d44e58ea518a2) (w 0x39ec59185d6958f 0x14f45638acf0d32 0x175c2f88aac958f 0x10543274ad78a7a)))) (q (q (q (w 0x19fc64289470c9f 0x25d44e58a3918a2 0x14f434c86a915ae 0x273a563cac7159e) (w 0x6bc1ad8d0f0672 0x20bc3c28b131cd2 0x193445f8887110a 0x14f4342822f088e)) (q (w 0x251a56bc7150862 0x249c62882ab1b16 0xd6a591c9751396 0x2e8c3c28c190dde) (w 0x6bc687877b10a6 0x22fc344882f1cd2 0x1a14117844715ae 0x42438a84310a7a))) (q (q (w 0x41c1eb8b2301ea 0x26d2344cac7153e 0x17c45298b091a6a 0x20a43ab869910ae) (w 0x1c4429e873b159e 0x20a624c8bab1366 0x148434c846f1371 0xc3436a86cf19da)) (q (w 0x3b141e482810612 0x395c35c8e450c6a 0x2c3446788629373 0x31fc12c8c110bfa) (w 0x2694218853d136a 0x20a44dc89b30d0a 0x26cc5d587110d0a 0x12644f3868912ae))))) (q (q (q (q (w 0x17c42eb46898172 0x1cec56787570d32 0x1d1c3b445d78a7a 0x20bc0d78e0f1196) (w 0x111c2eb83d7117e 0x2dcc34488510862 0x28b429e80b90d0a 0x175e34489b10d12)) (q (w 0x19443298cc10431 0x8663508c330dea 0x31444948be11291 0x14f44bc89cd15fe) (w 0x21245358a528d13 0x1c5429e88298abe 0x232e28886cc90c7 0x185430686c10156))) (q (q (w 0x1a844ad89190556 0x198c10d835a919f 0x194432c8635044e 0x2c7c52a83009373) (w 0x214c424880914d6 0x227c4dc84430ab6 0xce412c8b491c1e 0x17c4350853d119e)) (q (w 0x41c218871507ae 0x1a2433f847510c6 0x17c42bb81a31ab2 0xc062ab84990432) (w 0x41c4a28be11249 0x11d419c8b8d1512 0x25c45188a2f1392 0xc043bf84311ab2)))) (q (q (q (w 0x381c58285f10c7e 0xc062ab84990d42 0x14842218bc1111d 0x1acc36b86590362) (w 0xff476282e105ca 0x216c0a6893717c2 0x26c464284030792 0x19fc42889a504b2)) (q (w 0x255c4da89dd0e3a 0x381c58282190602 0x14f42ab85d70d42 0x3a920d8c0b90932) (w 0x262c628893512a6 0x24544a98df910a2 0x314449a853d15fe 0xd5a180c8511316))) (q (q (w 0xc044cd43578cee 0x265c428898b06ae 0x1b0c46543019312 0x185430682ab011e) (w 0x262c4cb8aff122a 0x1a8470382190efe 0x26244a983011332 0x126429e85570362)) (q (w 0x6bc68741b18172 0x14f441a8b131cd2 0x12820d7c4470d0a 0x2dc42938251185a) (w 0x1ddc44b8d010d3e 0x20cc35d80411c1e 0x212442788db14d6 0x15643ac8b970c1a))))))) (q (q (q (q (q (q (w 0x3d4084874715f6 0x14f47278107125a 0x291431a86e10fb2 0x1a1432686991d6a) (w 0xd6c1ec83d713da 0x111c4428b790dde 0x29244fa81af0ffa 0x2532020c22f0e2a)) (q (w 0x10451a41af92be 0xdc6d18e3c8083 0x19443298aa705ca 0xc06350863b1c06) (w 0xd5e0208df1147d 0x2b145bb874d1259 0x260c29e8a5310ae 0xc041ab8a45146a))) (q (q (w 0x155c24c8041147e 0x2e40d889bb1342 0x22cc0df818e8ab3 0x25344968133040e) (w 0x96457f84ff1216 0xed419c8ae318a2 0xd5c1eb855913a6 0xc0452287ef08ea)) (q (w 0x26840208a3f0a7a 0x155c2e68a351376 0x2e424c85770362 0x2e61c786708083) (w 0x33aa0c7cd3f0af5 0x20820d8c06703fe 0x73c35684f51276 0x18543a941bf8e2a)))) (q (q (q (w 0x18a43f341cf8d5a 0x80c72942078c46 0xd5e4af82aa8603 0x1d5a2acc62309bd) (w 0x1b946f3435786ae 0x96c14645cd8f4e 0x3a042e687308baf 0x1c7462945cd8e2a)) (q (w 0x1a261e483fc8c9b 0x8e220bc271082d 0x228c5e846e188d2 0xce4742477f8d5e) (w 0x208670c87a48fb3 0xd6a428c6c7184d 0x95414648638452 0x39c2f785549147))) (q (q (w 0x39e1a58b6b07aa 0x6ba1eac14f186d 0x6be4c182ab18a2 0x1f0a2f7c031193d) (w 0x19e462647c3874a 0x12a639084a89167 0x4c20e9c72103a5 0x1c246e94131844a)) (q (w 0x24ee21b8c64919f 0x1dca4dcc5431bb5 0x10cc22947738e26 0x277638a8a6688a7) (w 0x3a524f3c6851d69 0x23b47204a538e3e 0x27b638989ec94cf 0x17723cdc2230f35))))) (q (q (q (q (w 0xabc58c45dd874a 0xd0e1d583429513 0x395254fc871185d 0x16647294ac78b32) (w 0x1a5e38e869695af 0x1ba51ec5af1479 0xe7c3d0406f886a 0x19961cf86648f43)) (q (w 0x29ca571c4351af5 0x1c746ad4a73827a 0x29ee2cc8a7a960b 0x3a02585c7111615) (w 0x1c847504b0d8b32 0x2c8e3888cb69633 0x2bd2584c7111611 0x164c6784af58cf2))) (q (q (w 0x2cc63908b3096d7 0x20ea4b0c72112c1 0x1c8470f483b874a 0x2e363888cc696e7) (w 0x3b4a168c22f05a1 0x1c840ed4bc18e3a 0x3de07b8c6c83b7 0x2ef24cfc447133d)) (q (w 0x1c4c57a4bbd8cf2 0x2dae3908b6a95eb 0x1025e8c06d19d5 0x371c5af4c1197b6) (w 0x14b424286b11b86 0x173c1128ea50c56 0x178471c87271cae 0x33b260cc73b0eae)))) (q (q (q (w 0xb741868309170e 0x39142e782251832 0xebc39386b91cae 0x1ca42bb8557170f) (w 0x30b64af82dc9833 0x36b260ccc891831 0x3082617c5770aae 0x30ba610c06d028a)) (q (w 0x111c60e4c378932 0x100c70c88f0983b 0x31363948e45075e 0x30660208c111831) (w 0x1f1c59781810f35 0x1cdc16a418186f2 0x106c0c0837f05e2 0xd4c3958c411aaa))) (q (q (w 0x2c6a0c0c3450746 0x1cde4ad873b103a 0x2cf44e18e811272 0x28ba3cdcd5906a6) (w 0x308c49247c78602 0xc0467785f115e2 0x1e6c39d8d590f8e 0x384416e8e388f8f)) (q (w 0x2cbe3148623083a 0x256447586b314ee 0x20245358b1f1d6e 0x308e47788531092) (w 0x17c42fe8af111d1 0x1c44611855e95e3 0x308e39d8af10a7a 0x18a4311881d1c21)))))) (q (q (q (q (q (w 0x306c0a68c5391d6 0x2bc639d8af111de 0x116471c83690cb1 0x188c7084c658d5a) (w 0x1b7c5b588eb0c52 0x1b7c60d4af195e2 0x240c6328af08dbf 0x241469d88fb1846)) (q (w 0x1ca46ac879b0f8e 0x1f1e18089968f37 0x30443cd898b11e2 0xd523cdc0411832) (w 0x36bc3cd4af1882a 0x5cc61b479b8082 0x308c59e87289847 0x35646104c2386a6))) (q (q (w 0x307c1aa4c219846 0x2412632cc8b05ba 0x2cbc4754c6d9b5e 0x216c0a68daf11de) (w 0x11d429e8c850806 0x216e63682590cfe 0x2402597c40b1d25 0x308c610885b1b5e)) (q (w 0x1f1c6d788f090b7 0x30443cd885b1316 0x36fa3cdc0411832 0x1c540ba47c78d42) (w 0x26944e188f51392 0x1ca432d83b1074e 0xa7427a818e82eb 0xf5c36b87531cba)))) (q (q (q (w 0x2c6c71c85310d4e 0x273c026873b0a7a 0xec447a8e811272 0x77c4e5418f874e) (w 0x3a0439d8939031e 0x26946ac89c311ea 0x5d429e83b1074e 0x26c20bac79b0e52)) (q (w 0x2aba0c7c3010486 0x240419c8aff16d6 0x14f41d8818f11e6 0x5d639481750f36) (w 0x63e29686c30da9 0x2b140698dd106bd 0x1c5442e88570f0a 0x1e6c58b817483bf))) (q (q (w 0x5d46cb8c3682eb 0x1a40bf41758f36 0x21143fd479b83fe 0x5d65998174908b) (w 0xb4242dcabf14a5 0x10ba557cb1f0fae 0x15e43314abf9022 0x1c74401888b0702)) (q (w 0x2b8e57186628af3 0x14c43538de31bfd 0x253420d8b8514ee 0x17dc1eb8e350b9a) (w 0x90c4e985770e76 0x155c2e881750b32 0x26ec0ba890b0aee 0x1be41ce45cd82ea))))) (q (q (q (q (w 0x89c27a82d89823 0x2aac2fb883f170a 0x291433b8a3f0d42 0xc4dd873b05ee) (w 0x104524890b0b32 0x1734505890b0b32 0x166412142f782ea 0x28fc4bb8a348487)) (q (w 0x1cc43d38ac5183a 0x10429e82f7129a 0x274c2e68a0b0b32 0x5d44dd890b0486) (w 0x89c0428b2a8487 0xcdc1a6836113ee 0x177456187850f86 0x2ddc1f188530836))) (q (q (w 0x155c51a82d3125a 0x1c544c1853d0aee 0x1041d281751376 0x1f920acc24302b2) (w 0xef450542d382ea 0x2bfc496833905a6 0x26ec0ac89d3146a 0x3292169c1750a7a)) (q (w 0x214c32188090846 0x29545d1855f1602 0x1c543bd877703be 0xce45a48677098e) (w 0x159472e41df8a7a 0x14f460d857f0be2 0x5d452480030e2a 0x29140ef81490e76)))) (q (q (q (w 0x10400189f505a6 0x28d42bb8dd71492 0x5d44dd815913a6 0x260c4b18aaa83bf) (w 0x77c51f804105a7 0x28d429e8aff125a 0x5d44dd815913a6 0x260c3a685f682b3)) (q (w 0xaf4596863283bf 0x306c562813310da 0x77c49685fd16ee 0x14f404883050fde) (w 0x7cc4dd87151306 0x274c0ac894d146a 0x1041218af902ea 0x9b46958cec857b))) (q (q (w 0x282c33b8a45052a 0xc4c18577057a 0x2be40ba89d31492 0x282a121c0410486) (w 0xaf452285f11052 0x10429e8b291556 0x90c51f89d30e2a 0x5644a68a351a2e)) (q (w 0x12e20acc1751376 0x349c331424380f6 0x17dc38183c6852b 0x2e1215eccf51306) (w 0xbde39d8983103a 0x1cec5cf86df16d5 0x274c0a685771bae 0xc160ba8159057a)))))))) (q (q (q (q (q (q (w 0x56418282f71299 0x28d217bc1751416 0x291217bc2f702ea 0x260c33f8e21185a) (w 0x257c5788e4486c3 0x32842af43bd8e76 0x1b6c6278ac5147e 0x215c42c888d0cc6)) (q (w 0x291423a82590c9a 0x14f42ab8361077a 0xaf46eb89d31306 0xd860ba857702b2) (w 0xc164a683051469 0xbde17b817506c2 0x20e415e8c4b13a5 0x2e121b0c9831342))) (q (q (w 0xbdc4d089831072 0x5d4182817502b2 0x291433b8a3e82b3 0x253448583bd0686) (w 0x274c4c1814d028a 0x307c20842f7857a 0x3104178836f159e 0x1e1c3d243058742)) (q (w 0x386c183827486df 0xd1418243079b86 0xc6018846c860b 0x5660ba8ce702b1) (w 0x5d60fe820311d1 0x104600283070015 0xc1c211c0470969 0x10442368c0b1b86)))) (q (q (q (w 0x1a643d144c78a5a 0x11b401b8b0906ea 0x335a2b2c5570886 0x11b42ad80370be2) (w 0x13fa2e6c5570886 0x5143908b530dde 0x164c2ca8a008bbb 0x5f402b84b48c87)) (q (w 0x14b442e87af0a2a 0x19e4055857f0aca 0xfe4411813f0c6e 0x24e46ac89cd103a) (w 0x256c46089cb0406 0x2cf439b8c77170e 0x15dc617872917b6 0x1cec075853d0aae))) (q (q (w 0x314a2b2c3530b26 0x1cec0a2814d11de 0x2a2431484d88db7 0x13844118cf51b16) (w 0x93400385548dbf 0x258419b83750e02 0x208c36f87f30806 0x1cec2ab857707f2)) (q (w 0x14aa381ccf50b26 0x31f44238ba31646 0x24a432086370cf2 0x1fdc5d3892b124e) (w 0xde4218820301f6 0x188c30c8aac8a57 0x362c39d881d05ba 0x23bc07d89128c33))))) (q (q (q (q (w 0x14ac12c89048c83 0x297c446886b115e 0x29ac40487af158a 0x29fc42e885710b2) (w 0x190430c8abd16d6 0x2e1c31e86db0e06 0x155c2bb84990e52 0x15941bc80eb0a7a)) (q (w 0x2262295cc2f0b26 0xd5432c85cf0d82 0xfc41b487270c82 0x1a8461987291722) (w 0x14ac2b2c73b0aae 0x164c02081590aee 0xb7471c82068a57 0x307a103c93f1b16))) (q (q (w 0xba41bb461987e2 0x1ccc16e8281159e 0x1046d7852a8c83 0x2e1c1b8452b8b26) (w 0x15dc38186fd0c7a 0x15944c583f90aae 0x262c07d8145122a 0x3ac2bb8bdb11e2)) (q (w 0x14ac2c9804102b2 0x14ae2c980411b5e 0x190420e8b6b1299 0x2ffc30c8c49066e) (w 0x9344e983b911b6 0x33d415e8afb1046 0x10443383f91962 0x14ac0ac80eb0b26)))) (q (q (q (w 0x1040ac88671722 0x1021dcc52b0b26 0xc164c18593060a 0x297c20886071489) (w 0x215c5058227049a 0xcdc53f8bb106ea 0x2e144a68b6b029a 0x2e7c4118acf0d32)) (q (w 0x5640758cf515f6 0x274c51f87110e76 0xfe44d085771bae 0xee418285930082) (w 0xe3455646198a56 0x151c4ac438d8aae 0x1f445358b1f14aa 0x151e33c82590512))) (q (q (w 0x5460a88405157d 0x1ea20d5c1ab0a8d 0x6ac3b8847d00b2 0xc6419588e502a2) (w 0x282c29886a70da6 0x96431b899f170a 0x164c29e83bd148a 0x1c444c189f51492)) (q (w 0x305a02cc6c105de 0x18cc18f844d0a12 0x10bc0e881d50ab6 0x206c3e08ac510d6) (w 0x29fc42e885714d6 0x25345b5840b029a 0xf5c16e82ef00b2 0x27d4524853d071a)))))) (q (q (w 0x3cc08287111306 0x17f42c981fd02b2 0x274c6eb8619125a 0x1042bb8a3f060a) (w 0xee429589a10b26 0x391418681ac80b3 0x282c2f08d1881e7 0x416360867f0d9a)) (q (w 0x2e44698881d18ad 0x362c4a641518e76 0x5445058475165e 0x3cc5228259020a) (w 0x30cc69889d305ba 0x14f42ab82bd0d42 0x4164c185930e76 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,74959636293042663672438869),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(17,93096623194259816534417428),(19,515044718053547161499015979150),(24,1026937276964839565),(32,76471199675162544740950101),(33,139103724478633),(37,113260906135695),(38,6235476935654840655957),(42,64987179143083960426365063),(44,76472970562593621461885013),(53,812120101421584147895967621137),(55,262470492369558262365773406226),(71,981897982156013608),(77,16912449657),(83,626472620695624888190852341880),(84,189339731911205814556912237180429923368973126561357846),(85,981897982156128310),(92,8781690619464139612343),(97,104465954168995),(98,8412530502476195242009),(102,137451705589927),(105,4649841501463635461889897146382433668370153478),(108,11363433064927097757716),(109,841834288957424684238159142931),(115,619038331847659695132846284983),(118,14942159953224739758086),(121,139103724937391),(123,139102516584605),(130,5132063717201039600652495088164905),(133,139103590645924),(134,207993875794555023565875363844),(150,544758000333999643855835906182),(152,16980418723),(163,129661020810351418251296841),(168,9335083942173423870114),(172,1139476682261569556),(181,963857191877664901),(182,963870386419859607),(183,1121500773102297223),(184,963870386419851397),(186,85772108308513),(187,76473007717346079250292900),(192,626472923997139574609195368568),(193,9335169497369385607288),(199,113812943798447),(202,64382716314351885700243604),(207,96716353181625850207100949),(209,1121513969188143287),(214,15504023718),(215,344406966077563664650146892727332161118261),(216,257518126310462717474587705361),(217,9334876759545986883680),(219,432375254531424280),(223,42041906536137380255135781876385882132),(227,1121527164602957921),(231,1139548160047816861),(233,1396163717401862163),(236,8117283551094752051340),(237,28317776298909169624835092882556359134184931999748),(239,1139547057448788088),(241,84628054391823321830498329),(242,47522050948155554692703369871835144196),(248,711654512695975969),(252,9298190405637694103591),(253,69823804902881143901438114),(256,84628386437713650757304337),(259,9334953320739181756446),(265,684599925623136277),(266,1040449724912705683),(267,1130524467044843668),(268,1139536614034833596),(269,2941237),(270,8707903660213745164501),(283,419247151880939454853230208444748456411142),(284,76473007717332334281031812),(289,7969930299079226761351),(293,810742502202318980),(294,1026915284316102788),(295,1026919682631049348),(304,10847144917140509089798),(305,10847144912193109417990),(309,15503507527),(314,819750800968704134),(315,1035927981531660455),(316,1035923583082487942),(317,1035927981128999046),(318,1035927981531652230),(320,102266259734690),(327,1135037963283333292),(328,129757876101289),(330,93998336375069806460190758),(338,9335083926778918805640),(341,1139514621251829917),(343,851279847053607069),(344,107603142224867673034735652),(345,1022421581300023446),(346,1769972931565568044),(350,1139547057448984696),(352,7261870196598804012851694345314342),(354,3247018808625449869320),(355,1135037963283595468),(360,7261835529744121302002566739337220),(361,9335169519910045065336),(362,105015642783906),(363,37480722203628425615786021),(364,139103590449316),(366,1139514621721690274),(369,15973613741),(371,125355601207437),(376,9334903782793958301858),(377,4828598669015099560052797649971023293461110822),(378,10551758312384275669014),(379,5132063702693487043423574008864791),(381,6789226077374270161046),(383,6789226075725002719382),(384,29319698144471630884315156),(387,8523328117689812320390),(392,15839125671),(398,1387137825308483604),(400,76473081477288130128396445),(417,1139536611954204825),(420,125907840344228),(424,837769598330101906),(426,9335178503470605254818),(427,76473782503114621150552221),(428,1387141674136010772),(432,76473708490903364328292375),(433,9150274193224595308596),(434,837771247731761301),(439,10367601624420723245078),(445,64382089111547529435299997),(446,1071971071396405393),(447,76473745596095335159365794),(448,1396149973036613654),(452,1121513419029667974),(453,287229897655069168272356556829),(478,1139537711465775263),(479,886396201694690895436865437737),(480,9335174018562809831586),(481,65894390187793823386845316),(482,9335178522162974015650),(483,1139541559890772130),(486,1139498127436480536),(487,1017928977191755954),(490,217903744076398367667885776903),(495,76473265994280557752893597),(500,6678518580888015708305),(502,7895918079571503816727),(503,981897982156251301),(507,1139548706112372898),(511,1135011022027194523),(515,8781690619463803961513),(518,8523413677835724071074),(519,1022576255735541137062188507191),(520,69823509782005809321148549),(521,4649841501463635461889897146413960515029188614),(523,8523220018653901873302),(528,136903493230745),(529,7674750867053080797319),(533,10939580516),(536,1491011),(540,1040455772025577607),(541,887298196832829572),(542,896305396087570564),(543,950348591616016516),(544,124804368744580),(552,11953868503918762827780),(553,30225949719762040749342724),(554,11953940565911115702276),(564,954875284611965060),(565,1026932878649892996),(566,1026937276964839556),(575,10921269719486788083750),(576,12027736550504854511622),(585,963883583378350214),(586,1035941177416278150),(587,1035945575865442438),(596,1396163716931960851),(607,981897982156111924),(608,6678424000340991131676),(610,1819512527802261548),(611,314458794454929633996356213694677948629144),(612,15053020595190753755202),(614,923326993851793540),(616,1135026966690889852),(617,932334193106534532),(619,986377388634980484),(620,119860593524899),(623,1035947774888738918),(624,139101979713693),(631,972890232944377992),(637,9335169511116435325048),(639,217903744076384856869003640854),(643,108203214755541699263078479),(645,8449491592453157101716),(649,15839387824),(651,10330793722806488186900),(661,76473745325844717263052885),(682,981902380739747986),(684,1035941177684385894),(686,12544200349672429617172),(689,19275672131039408277628379748389519372),(690,626472923960246085360317800469),(700,8437739917780722073242583626604582),(702,1540279456911376406),(705,1265559879641776150),(724,117661972242521),(734,977398225181523992),(742,3791471087392665903020546030327595949454172242),(747,89464348038147043164749831),(748,262470492295739760873408970758),(749,106389051204313616998465563),(750,2109625641027444646751466701504537),(751,824246153117728864),(758,12706380448608465422154942724204258654466653144166629581725718),(759,108313439338637),(763,1139547057784545400),(768,126035128849273411341033549),(771,107598678076772488547999780),(781,138553297895580),(783,126458200121478),(796,815235655193903188),(798,15436906723),(801,109957136179285),(806,12618036865563303231561),(807,105014904504479),(814,10920940888539839766533),(818,9334876759545986957460),(819,84931392655893696445202454),(820,131404995559591),(823,8523413693230765883526),(836,860291444757594268),(840,6715425574331791884309),(841,126033652970117782307250201),(842,972895731106242695),(843,124825428261901887647326246),(847,1639378441399271468),(856,13893181616),(858,6641539518845151330325),(859,201218077605934),(868,9335169524859994890360),(869,76473007604722001088020504),(872,129757875929264),(876,10367606130769331109908),(879,139100368920733),(880,5132016674573996467982646822371460),(883,1819512527668027438),(885,810731502253547541),(889,8458052038247732569181269674049613),(918,136903694672025),(919,136902688047257),(920,10330573045875393896468),(921,101167217795220),(922,107598678058758090038738980),(924,810733705034899477),(933,139103590645956),(934,1139514621855809693),(935,991339),(949,15975263202941212065817),(950,138000387637410),(951,1769950938648330244),(952,1787965337157812228),(953,11363649242107861958661),(954,1751958533056086060),(955,1823994134176776196),(956,824258248752439446),(957,1842008532686258180),(958,959366236768223379),(959,1139536614974521517),(960,31133086873886977576738838),(961,16980099247),(962,3547445),(965,9335115471767049879709),(968,75263639121825537983979689),(969,16783369646371237724627287249122435092),(970,3318031),(971,9335047910078071152736),(972,16912425056),(973,10330573038178409807889),(974,108203214755541699262603271),(976,57732960210173972947640468),(982,3514649),(983,3547417),(985,3416349),(986,2793757),(987,3514653),(988,3547421),(989,1139531663682060445),(991,3514655),(992,3547423),(994,121510397853854),(995,9335178527113125241013),(997,1139511323186667673),(998,102266461036706),(999,6862949995027451101320),(1002,2109588490735310590562870363340808),(1003,3481897),(1004,1387155418165714973),(1005,3547433),(1006,124825944802264998271033414),(1007,14352044320389790793794),(1008,1783483730447679532),(1009,1819512527466643500),(1010,9335169521011704193144),(1011,981897982156275784),(1012,14942340130748496445506),(1013,1176501089039917271056484411686916),(1015,136354877857879),(1016,515039278145640340894900281494),(1017,1139530566855016606),(1020,19275672069133640936976286897315938316),(1023,139102180974737),(1024,10367592619970448998420),(1028,3547447),(1029,26598397344524330000916488),(1030,16980345005),(1031,80273342496875),(1034,1031448573777617060),(1036,1652879341253935148),(1037,3547457),(1038,9335178513917307953314),(1040,10367466534024893620249),(1041,139102919237789),(1043,118211727753246),(1048,3449161),(1049,3481929),(1050,3514697),(1052,1139523417814671522),(1053,76473007523662705689092249),(1054,14610298737421724516418),(1056,981897982155915292),(1057,71335072983981706570006696),(1058,93393799696300595745202212),(1061,9335083939422497161373),(1062,1139528917520589001),(1064,127008962437295),(1066,2924887),(1069,11400551742402673942569),(1071,756685010740740136),(1072,1026900988382969956),(1073,93091568025196665124528169),(1074,900800198816596040),(1075,9150287705672744869909),(1076,954843394345042004),(1080,103366442524835),(1081,3514721),(1082,1134987379439861884),(1084,963850593599782998),(1085,819735405523927094),(1086,1035908187637710950),(1088,1032474637598514425730978979908),(1089,3481957),(1092,2941225),(1094,3481959),(1101,684627416702812184),(1104,127008760193063),(1105,89464348038147043567673352),(1106,80273342496864),(1107,810728206269186100),(1108,657604719426961424),(1111,1396163716931960863),(1112,1387164214124453908),(1113,13134545706772720951337),(1115,1139531116745236680),(1116,59156893421050835694568873673198174228),(1117,3209981195945246973981),(1118,107598382910851808959569961),(1119,126034354072493372836585513),(1120,6715317487940734992405),(1121,419247152002633912475140212974032112369668),(1123,8449581680390435315848),(1125,15973843151),(1127,11363739317949035880468),(1129,68915560935102388437680265),(1132,1031442526463713481),(1133,1117012568181407864),(1142,548888),(1147,1031441426146336915),(1148,9150409303414520447096),(1156,11363937507119301304370),(1160,13208413748962578186278),(1165,9335178522162302927010),(1166,1396163716932059167),(1176,108504892736056754065448982),(1181,32039670540121858879045636),(1182,711649014467035166),(1192,6752323575429251383431),(1194,6678405983748827086872),(1196,13208364209366676987945),(1198,129756265054383),(1199,139103724495007),(1200,26599578147830724183867414),(1203,3579051193653321211912),(1205,1288059732078305294),(1207,103366404595866019574505497),(1209,2393581855892634949342602126073897),(1213,126033763704625420093005844),(1215,344406965773357242945850620833326779572344),(1216,13691510880),(1218,4353679326864830840857),(1223,299617156656059775173943246868),(1231,31133566511758590756855849),(1236,8449437547607555735699),(1244,103367511418528140332621849),(1247,13960339632),(1248,1139510222869233694),(1256,11363649245956354228265),(1260,3969690553638714945877731433676775144420655140),(1262,11363577188362718978073),(1264,15839584432),(1266,8052963399303143055856927481446404),(1267,107598198429891477224464425),(1268,7859141737249454235781),(1269,15237406969483745345558),(1270,1387164214124494893),(1271,11437661434118532382758),(1272,1071986467646464175),(1273,3833831032339546779526326211854472),(1275,1116972980930379896),(1277,9297978721614351212598),(1284,1035941177416278159),(1292,11437841561061196996633),(1299,11364045593509888409620),(1305,11437512784544772055078),(1310,126034243319974085320417305),(1313,262463237744567271133242507268),(1317,10920940921525658525704),(1319,623978001639660807331530440857),(1321,11437445230550093045801),(1322,12618036865563303231567),(1323,9335169515514951041052),(1324,855785096552554646),(1325,6936804533563372576901),(1326,12618104419557713813526),(1327,3416421),(1328,26599578080260235085398024),(1329,3579060201952221798408),(1330,9335178522161833066653),(1331,21761550277852453192908804),(1332,11363577188362450542617),(1333,3383639),(1334,1062975420973555876),(1335,3383607),(1336,217896187293743957622208512008),(1337,35666558688424741988196377),(1338,55010736870343955689414681),(1339,16980492478),(1340,15503614118),(1341,35666521794923948306251796),(1342,10367601642565148491798),(1343,1540279456911220758),(1344,11437512784544503603222),(1345,11437373172956055117855),(1346,16980476124),(1347,56826191963905616159858828),(1348,6678505075586893078685),(1349,7969952822025367494789),(1350,1387154318519672857),(1351,569510151105249558723380183174),(1352,1062970470419103796),(1353,702645111196655637),(1354,1067469668241670228),(1355,108203214782563847118823494),(1356,8006697641899207491636),(1357,977365239832674376),(1358,977347095474798616),(1359,6936804533563708219540),(1360,977347096280104984),(1361,8117540287063797440665),(1362,972890232944361608),(1363,8707894651362471190696),(1364,1391646373744869408),(1365,16980418780),(1366,16980345020),(1367,8621046651157975999391358970568708),(1368,833265447134494760),(1369,139102986346669),(1370,977365238222061640),(1371,14496497760),(1372,977365238222078024),(1373,118759604813920),(1376,881448370657337257603008897060),(1377,828762948696793238),(1378,3416405),(1379,3210116305032505958425),(1380,8449581680389965529224),(1381,139103590695108),(1382,833250051756556328),(1383,16980476092),(1384,1026887242541228128),(1385,136900539842614),(1386,59155108469967490513573170471867555938),(1387,3210116305032505925652),(1388,7969952819276588228756),(1389,15348087403687419478024),(1390,11474338732993311055894),(1391,139103590645948),(1392,262470492037476332793191841836),(1393,3991994021428548795083833469492981830307168260),(1394,959370087072440467),(1395,113811265421384),(1396,139103590285487),(1397,35062058772539289297477652),(1398,15200513451097743081492),(1399,127008761110697),(1401,9335025395928627650708),(1402,32644797613767974375989252),(1403,3416373),(1404,833258850064728118),(1405,139101979771037),(1406,12138353934861957513224),(1409,2352977417163207235219136799080468),(1410,272378244514564321168350298134),(1411,977365239832690760),(1413,2109620692289638961272484285153300),(1414,4353823461294360174612),(1415,1139536614974136489),(1416,127008761045158),(1417,3514709),(1418,217903139613466041255649902612),(1419,16711590057),(1420,846844681869239042170750574599),(1421,112162401148982),(1422,139102986403949),(1423,3383655),(1424,2941285),(1426,102762974708232081482604564),(1427,833250051756916776),(1432,26599578134316076675416086),(1433,2039897),(1434,138552827191382),(1435,9298113886230101631065),(1436,7822320306140880773172),(1437,9187433413538822389784),(1438,1121498015665127448),(1439,7822320290747717984280),(1440,7822176145322535362600),(1441,138552692973652),(1442,2531625),(1443,2564897430544665865224593129160954524571262999),(1444,31133086873891925379137543),(1445,1017933926403367090),(1446,11363716812595618291732),(1447,16711852233),(1448,86871619936289),(1450,1121496924677243028),(1451,828758550046113927),(1452,11363716799950899028004),(1453,812120101089475198925517692953),(1454,8523251547150365376687),(1455,833265998501306502),(1456,103064763441275221303656456),(1457,11437512784544503603238),(1458,626464460704714011062895452322),(1459,2150158270771006118234128973406212),(1460,2352987321590326626473949096230932),(1461,3579060210200169824287),(1462,3514711),(1463,15436062822),(1464,89464348029142593159110694),(1465,26599578134316076675440647),(1466,1139534965237235890),(1467,102762273731957281459183645),(1468,107598124629397786098835497),(1469,12617969311019002544183),(1470,138548666441752),(1471,108202698242201285109932073),(1472,16711868629),(1473,1400667868462891030),(1474,136353133355128),(1475,5132066193687315498564881640505525),(1476,7379409246058533036055),(1477,138549740183592),(1478,56494340006368608151984496294695583748),(1479,1031448573777313925),(1480,139103590326429),(1481,103367511405016790554009622),(1482,7563957791726800871560),(1483,102762421323925919114084425),(1484,810733700538114069),(1485,102762974726248130400378900),(1486,84628054238689389224984581),(1487,626473226892528611492075642965),(1488,129757741736132),(1489,123314344747336099095494722),(1490,36573806527533111514046489),(1491,84628386437713650757320721),(1492,1017933926738911410),(1493,8412616116498780954676),(1494,8412616117598292582454),(1495,846779546430898324),(1496,292184378042892288427081408534),(1497,1134987379439861857),(1498,11474406286437831090198),(1499,11363577185613537116185),(1500,2531609),(1501,11400484171913575432200),(1502,93997782959226897801060393),(1503,89464237222577360865640456),(1504,67963718123630520544414784668303507460),(1505,8523413684433464918150),(1506,1121523315976298593),(1507,828761849185280148),(1508,11363577184513824161817),(1509,8449599696438547423365),(1510,11437512780695877181465),(1511,1121500773102297238),(1512,2109588498291355231084333014130708),(1513,8449626707038980866180),(1514,1751936540138848260),(1515,10330613578821393367048),(1516,2810165),(1517,16711606453),(1518,972891882211819653),(1519,7969952822025031950483),(1520,1139536610679054493),(1521,89464237222577360865640473),(1522,136903493353625),(1523,569509848836932697064733999257),(1524,16711868569),(1525,16711753881),(1526,53199193175658590463164552),(1527,16711852185),(1528,136905171460322),(1529,11400484171913575448596),(1530,93393799696301145501483044),(1531,125909249663140),(1532,59155108477396037443650163093143330914),(1533,8449559153044570308740),(1534,7932928714643804045465),(1535,846777897163571333),(1536,7969952822025031950489),(1537,1139540462392541341),(1538,15973589168),(1539,100617461948569),(1540,16711868617),(1542,11363649242107258052628),(1543,55617266207344130883035289),(1544,1130507972356915350),(1545,7674633752569565028488),(1546,85768349687833),(1549,292188911514715843286486138900),(1550,102762421305909871135760404),(1554,8449626715836416032917),(1555,1071983720276615343),(1556,13171371602989692387336),(1557,139104999022653),(1560,564567156693471053444235296900),(1561,139105000005820),(1562,15973769406),(1564,1022418282630906004),(1565,8523224525002509566087),(1566,1135011021691650204),(1567,8449437547608159789189),(1569,824258249356419222),(1570,128452205653182433972502536),(1571,136353133035550),(1572,16980238526),(1574,68626527348589967519956427680757768232),(1575,13208332683068834390054),(1576,3210116314929654308895),(1578,9150539889658148102169),(1579,121510263619740),(1580,9298185943824139460677),(1581,12080619572),(1582,7047444454062500708488),(1583,1067478469435760772),(1584,1126026365982359730),(1585,4624934140076169162931527503552660),(1586,626473226154672392882445631647),(1587,102762421323924269040902169),(1588,227807566732794247322431307796),(1589,227807566732794247322431291400),(1591,71637267500358471861788873),(1592,136903627808952),(1593,2150190453584585897409895756611588),(1594,10921224683490514436137),(1596,1130522268155822230),(1597,84628054144112147782762501),(1598,13208332683068297371689),(1600,7424248315671788772765056908181550),(1601,16980287693),(1603,7674633752569565028492),(1604,16711999717),(1605,16778649759),(1606,9335183031808640229538),(1607,16980082797),(1608,591805162583386717836973244550),(1609,84628054382804577703632915),(1610,1117010918913966200),(1611,9335169512215812751480),(1612,19275672138467954986321925487148081172),(1613,56830784658962734433899197080849817622),(1614,139102986404027),(1617,136903493492920),(1619,16711614553),(1620,93696104699460626541625351),(1621,8052809885671217246535492279984153),(1622,84628054328766330044620822),(1623,614082944839222818653569482888),(1625,37480722203628425615786028),(1626,1639378441399271473),(1628,950362887616233620),(1629,13134604256868827963428),(1630,812120101089506725772176728089),(1631,93696104699460627078701094),(1633,995412079304810661),(1634,84628054382809525573066757),(1636,2454463750953809558968432324689940),(1637,138552894521374),(1638,107598678076773038438522948),(1641,1396172513025081391),(1644,1031448572972146821),(1645,93696104915636158038458375),(1646,129756131041456),(1647,812120101089506725772310945817),(1648,812120101421584151194838286344),(1649,108312969494662),(1650,84628054328766330044620820),(1651,1116958684258951253),(1652,1026940575633997924),(1653,2109588490735310581555671108583432),(1654,15503769766),(1657,16980082861),(1658,16980025517),(1659,138551887667272),(1660,9335092953769852723362),(1661,15503999174),(1662,15503999142),(1663,8782753830911025701930268279209992),(1664,1819512527466668073),(1665,127008761110703),(1666,1396146123605008406),(1667,981902380337037398),(1668,7969961829224622252167),(1669,102762974726249779869425732),(1670,9335169515514481582200),(1672,1396146123605008409),(1673,102762421323925919113617413),(1674,89464348038150891455676424),(1675,3247018816873397919775),(1676,1117012568382709880),(1677,103064911087296948547690516),(1678,139103389237426),(1679,127006881996969),(1680,10367538578423382589448),(1681,31133049971381735164026905),(1682,12618036865012607426579),(1683,2941239),(1684,102762974748767778006278212),(1686,136903627571353),(1687,65289410679069454651039877),(1688,139105000005852),(1689,940872213290279993158461399100),(1691,125908041703600),(1692,63778253305456582278062212),(1694,11275280424),(1696,62870636653085369849487496),(1697,125909249466541),(1698,129757876101284),(1699,129757876101316),(1700,52896666541324006669254792),(1701,12618036865563303256086),(1702,9187455948035270967336),(1703,257522057164172478927826354196),(1704,130857722839121),(1705,12618036865563303157782),(1706,69520245219352135872135336),(1707,1121527164602982497),(1708,126456051982423),(1710,15301845092),(1711,1035925232349929606),(1712,13422796872),(1713,102762421346446116274118676),(1714,108202919607636519910301769),(1715,1126026915805282482),(1716,990910679573217413),(1717,3579051193653321211926),(1718,136902687924377),(1719,10201571352),(1720,10330613578821393367060),(1721,12544222866020157857817),(1722,972894631594926228),(1723,136900539842584),(1724,127008761307337),(1726,93091568137790504300855325),(1727,65289410679057909309161607),(1728,8449581680390569533588),(1729,16711606425),(1730,2353026940507877404979661744947236),(1731,15237406969485758873655),(1732,16980344893),(1733,16979976351),(1734,2924853),(1735,8458210500013480715471594657038391),(1736,9187325324955051303060),(1737,2474746160557239841457292339200020),(1738,136903493345433),(1739,16711491737),(1740,103366958002694580072947734),(1741,108207678930658481849253958),(1742,824256599485046934),(1743,292172589650920817312087097366),(1744,255046176679795867854066466838),(1746,15504023750),(1747,139103590695076),(1748,69219342056134121580953732),(1749,17613609726801645310645872814238875652),(1750,1121513969188143256),(1751,16711590041),(1752,1135044006637436952),(1753,65289853509024612403519621),(1754,136904701681761),(1756,16711999678),(1757,16711999551),(1758,8707894651363075236021),(1760,84628054328761381772509201),(1761,127007486189734),(1762,15827770339336567537737),(1764,11363757332347545362452),(1765,9335025395928627650713),(1766,1139528917520195737),(1767,972891332455989384),(1770,959382729979379844),(1771,136353804632183),(1772,990910679572709523),(1774,1135044006637436982),(1775,127008962543780),(1776,10330573013989154013204),(1777,1139548160517578949),(1778,139104999809221),(1780,136903694655641),(1781,981901280825409620),(1782,136903627448473),(1783,11363757363133736697892),(1784,16980418748),(1785,41210753635849625490235510575827460216),(1786,1022438075987951764),(1789,262463237929061735117369688068),(1790,1040432680737775752),(1791,72241804197143180798927044),(1792,10330573045875393896456),(1794,71335072983966311997833381),(1795,1139536614571540648),(1796,11400484168065083408392),(1797,9187437916045448609949),(1798,86871083065377),(1799,15089819494550180372486),(1800,981897982155882520),(1802,851279296895164548),(1803,846844682976048207787620491286),(1804,15237406969484215246873),(1805,127007486189744),(1809,31133566493744191441780758),(1810,1026913082138239072),(1811,136903694672053),(1812,31133418915280303409061913),(1813,1139503075641204841),(1814,7969961829224420925593),(1815,881448370657337264749968695332),(1816,1121515609998917656),(1817,84628054184646193696636945),(1819,8412679160296561352741),(1820,16980222140),(1821,139103724937380),(1823,1139536614974202029),(1825,12618104435500699541526),(1826,16980435134),(1827,136903627546777),(1828,9334845231049992863784),(1829,136903493329049),(1830,1265544484197007380),(1832,178283314408939000453610389508),(1835,16711999714),(1836,119860593524832),(1837,16711606441),(1839,139102181236912),(1840,139104194502857),(1841,139101979877552),(1842,9335047910074916995096),(1843,14905446627756126642217),(1845,108203214782563847118413862),(1846,139103590547632),(1847,1121496374854353048),(1848,93091568209844249846685716),(1849,828759099802173573),(1851,1117009261793714201),(1852,954848886466486293),(1854,12618104419007823290390),(1855,1139548159376588957),(1857,103915929854108),(1858,1387155418031472669),(1859,977398781112287257),(1860,990909029500002437),(1861,11437373172956055117849),(1862,107598124516805045628854313),(1863,963883583378350217),(1864,89464348029142593159110664),(1867,93695551328666361425813529),(1869,130855843782801),(1870,589329282172716012217646375085),(1871,15237406969483745345561),(1873,855784546662424726),(1874,1139537711935537311),(1875,103367511405016791359348755),(1876,65289927187904618030112904),(1877,4381493223491685054086858595696774),(1878,262474118076930293647676858374),(1879,56826339632444244713873556),(1880,855785096552554662),(1881,2150190453584401461496005454520324),(1883,12618969110686168703007),(1884,119989097627488584571437060),(1886,108203214755541699262930991),(1887,55617081717386495296479365),(1888,102770058298490433005068317),(1889,130881604994738629999239197),(1890,139104194371757),(1891,564555066070044689668406050948),(1892,119989023840511190087385094),(1893,84628054391816724358004743),(1899,1000352269719145432245032263712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1620d5c07f0319 0x164c02089a1020a 0x2e1c51740598a56 0xcdc40483711d2e) (w 0x100c73e896110ba 0x208c36f87f3128a 0x2404549814507f2 0x1c8407585570aee)) (q (w 0xdfc4cb8daf1392 0x16451a815912e2 0xebc2b241058082 0x1b145f843058e52) (w 0x15dc182438d8c76 0x28d40ac8041020a 0x16451a8b3300b2 0x16618486d48083))) (q (q (w 0x15fa082c3c9083d 0x67c0e8430594d6 0x201c53787bf1022 0x2234160419f83ce) (w 0xb0642e88591012 0x38e43068629097d 0x5144ab85ed0f76 0x322c1e681010406)) (q (w 0x56437587390082 0x396c348873b0e42 0x1ce21dcc04102b2 0x564080895717c2) (w 0x36b40ac87390d96 0xee62ab85770772 0x67403880bd0bb5 0x1dc45ea87b10f12)))) (q (q (q (w 0x22bc4b581d10076 0x21ac40487c11c02 0x386419f885d0f4a 0x1c842058b6b0afe) (w 0x9fc29e8e5b0d22 0x1bac5a887390352 0x1ad409f80f101fe 0x40402089a70772)) (q (w 0x396c348407182b2 0x1ad402088f31a2e 0x1c205ec1590772 0x15dc6d680bd0932) (w 0x1046cb8b330aae 0x118403e843a80e3 0x2f628589a9054a 0x1c60208b1700e1))) (q (q (w 0x260c078c2ab0305 0xee636086c8854b 0xce45b5894d054a 0x24b451a81df13a6) (w 0x282c0388159020e 0x31ba0efc0711376 0x18346868acf1a32 0x17441fc8aad1722)) (q (w 0x155c2bb8ab110ce 0x282c020827f02b2 0x11b2152c1df00e2 0x17441fc897f14b6) (w 0x260c41c855710ce 0xf3405380a8879b 0x15dc1b0866513a6 0xa9405e8a3504fe))))) (q (q (q (q (w 0x1c450589831492 0x564075804103be 0x2a616e8a9e814f 0x19dc522895f01e1) (w 0x31444a682d3147e 0x104001898315f2 0x41c49680a71492 0x1c40ac81011216)) (q (w 0x260c2bb8df2817b 0x2914080890b0932 0x2f41698a3f0cee 0xc0ac8107125a) (w 0x1c40538a490082 0x6bc0c1894c817b 0x291405e89d318a2 0x24b41698a3f0cee))) (q (q (w 0x1040018159020e 0x2f605380711492 0x28fc1a182d310cd 0xbdc5cf8dd71762) (w 0x2f44dd873b0cca 0x260c0ac80eb0aee 0x28d452480410006 0x1c467380a700e2)) (q (w 0x265c33e8a2e8007 0x1aa476287548083 0x1cec72286b905aa 0x29e3b3800280e3) (w 0x2f600180011c4a 0x18ec3508aa713c1 0x1a1c50040f1817a 0x1d9c715899702a2)))) (q (q (q (w 0xc000855701e2 0x1d9c02040bd817a 0x2f60018001017a 0x3512078c6fd072d) (w 0xb520acc63b1c0a 0x2512021ce450086 0x398468b81839302 0x1ae40218a011392)) (q (w 0x26c44b88a2d0d02 0x165c05e87670002 0x89457741af8006 0x2b4451740438086) (w 0x4152c76703bf 0xa420d7c1af0006 0x2f40d782918d42 0x20ec54981be85a7))) (q (q (w 0x2b3c4c0874d1402 0x29c517867b0e76 0x4c435080010a7a 0x165c16980bd035e) (w 0xe2c49242f78006 0x2aac19c85f117c2 0x14f417b80a71392 0x165c0d781310e0e)) (q (w 0x6fc62b42f78006 0x1d345008925020e 0x19ec39d8aab159e 0x14f42ab80a7145e) (w 0x6bc09886a10002 0x6fe001859705a6 0x29c4e48d171289 0xc2cb82f7037e)))))) (q (q (q (q (q (w 0x6fe3b389b0814f 0x137a053c003014e 0x20e41e3851b0bd2 0x33a2169ccf512f2) (w 0x20e41e3851b0bd2 0x33d4169867512ea 0xd14021863d1a3a 0x256c1de89388087)) (q (w 0xbde1de894485a7 0x2c34169830112e2 0x29c00185970e32 0xd863b389008603) (w 0xf12180c0030602 0x306c04885f11bfa 0x2514340814d1402 0xef43b38a2d1392))) (q (q (w 0x165c38380010e32 0xeac39d8e450006 0xc0605380bd0602 0xe2e11082250cd9) (w 0x29c02186b90602 0xc060018001017a 0x18ac02b8485195d 0x1e94424817d0b9a)) (q (w 0x7ac1fc88231402 0x24943408e19028a 0x1d9c51689c9128a 0x14f42ab857701f6) (w 0x29c38380010e46 0xd84001859701d6 0x145474743618006 0x2a46fe8d1f0122)))) (q (q (q (w 0x20e41de83610756 0x3ac05380bd0aee 0x1ae41c58e450806 0x2f405380430602) (w 0x415280030002 0x2ba416e40038006 0x1bd461983f10f9a 0x4c405382411b4e)) (q (w 0xa02001c0bd0006 0x33f2021c2dd193a 0x1102053c221044a 0x2f600880150016) (w 0x906398813f14f9 0x22e2152c1a31435 0xc061178af714be 0xcf409c8bf306bd))) (q (q (w 0xd862c181788273 0x22c41ac82351185 0x1cec1ab42358e26 0x1c9c350884286af) (w 0x183c047438b8c76 0x153457943978c12 0xcc2ba43cd822e 0x3402230c467171e)) (q (w 0x142e3bb850987b2 0x93a28dc63b1029 0xba61508e7305d2 0x14ae304860f11b5) (w 0x1eaa2a3c3090501 0x183c4204565988a 0x165e30985838c12 0x1f8a11ac6e70469))))) (q (q (q (q (w 0xd5a1edc3db07ce 0x28444b889450c26 0x1cc46f08d71124a 0x38e21abc003028a) (w 0x15fc72c86dd144e 0x17364a28c490c46 0x17322e8c7131ce1 0x29ac745891d0806)) (q (w 0x1e9c3d28af714de 0x173619c81450e42 0x29922edc5e11bd5 0x5421d45ed8c26) (w 0x119c23184d90022 0x17423b8a6088cf 0x76a320c1430c33 0xe220edc22f0452))) (q (q (w 0x37d4287846b000a 0x2c4435386a10daa 0xf7c19082690652 0x1eec35e87270b8a) (w 0x3702190c3b30c26 0x39fc6f5438983fe 0x10c419c81da87bf 0x1d3457d41db86f2)) (q (w 0x115e22b857288d7 0x18aa190c3210e51 0x37aa267c4cb099e 0x38e41ef46658c1a) (w 0x25a44af86290556 0x52c4f243df8e76 0x1514753414b8ee2 0x1a1e378835a8ceb)))) (q (q (q (w 0x2492057c0af0191 0x3ac08f88cf07c6 0x1a460a78ca88193 0x28fa35ac3d7117d) (w 0xd62362c9a113a2 0xce44e846c9968a 0x121412183068d97 0x90e304852b1a32)) (q (w 0x1d5c51f83d713a1 0x1cec13f82431556 0x260c03889d30672 0x9a429583c48db7) (w 0x89c18c82a30d62 0x100c39d835b085e 0x1c44e983391c8a 0xa4451f87131306))) (q (q (w 0xf8c52b875684d3 0x244134829187ae 0x2bdc40886db1342 0xce41c2880314de) (w 0x25346eb89d3029a 0x39143f2840300e2 0x1cec50589830aee 0x167c2c8890b04d3)) (q (w 0x1c9c318859b0b3a 0x37644fb46db8b22 0xa8c358804f0a56 0x10bc0b882270632) (w 0x2bdc408818d06b6 0x2bac4018a6f01d6 0x15dc0e5840b1506 0x1b7e4e983390122))))))) (q (q (q (q (q (q (w 0x1bae54286a71709 0x1c0e375860f1709 0x161451f846f1591 0x201c36e871316da) (w 0x102c0a68a830dbe 0x274c0488703129a 0x6142a5856e8b0b 0x93c35382a911b6)) (q (w 0x2aac744880d150a 0x61604886b10a56 0xca42f68703041d 0x1cec4c181850666) (w 0x65409188f8830b 0x65604883a50326 0xa441a981850b09 0x21144e845858e76))) (q (q (w 0x28fc34c8713045e 0x361236fcaab150a 0x1c4c33c8637045e 0xc6434c86a1147e) (w 0x346435f86b10d9a 0x96436f86090a56 0x274c19c85851342 0x1c1e39d82910b22)) (q (w 0x34720c2c1850329 0x18f419b87f30a96 0x2aac36f86eb078a 0x65639d8a451306) (w 0x1afc36982e1078d 0x182429587511a32 0x26840ca85f71306 0x17dc3a68e83030a)))) (q (q (q (w 0x15dc39d82910e0e 0x242c1a986310b22 0x166c50589830b3e 0x1b6c3f7859d148a) (w 0x15bc0278dd48db7 0x63c29546df8322 0x5c402786df04fa 0x1b6a027c9830322)) (q (w 0x13c15341719666 0x2441dc83291bfa 0x260c56689a10152 0x3602027c9bb057a) (w 0x646350845d1742 0x206213ec24d06e9 0x1b6e35b8199063e 0x11f40cb81e514cd))) (q (q (w 0xa3433181d10462 0x1f5c44687bf0512 0x5344578805100e 0xf9c27d8629129a) (w 0x23b41eb84250852 0x375c07b892d1492 0xaf44e982590aee 0x8c651f86370cf2)) (q (w 0x31f40e886db085d 0x22343df881112b2 0x22bc402880714de 0xee44a6814d0816) (w 0xee612c8a4905de 0xcd428a8db30499 0xd1c68c86b106ea 0xb741aa86090a56))))) (q (q (q (q (w 0x24b411883b90086 0x33d439d898301ee 0x28fc13f82bd13a6 0x8c62c88a0b0322) (w 0xc341dcc6fb0cd9 0x1ae412180430ade 0x9fc1188a451c8a 0xd8c15e8cf5009e)) (q (w 0x242c4c189bb1416 0x167c2c880030aee 0x5c4318859b0b3a 0x15b2027c5910e4e) (w 0x27aa0b8c6090a96 0x14ec579423184b2 0x78c2bf80eb125a 0x201c3d28b6d0e62))) (q (q (w 0x5142058bcd1c32 0x117450542438672 0x89c6cc8a3f05b2 0xd741ac8a8d0e26) (w 0x1e9c3d28af714d6 0xce40a280f91bc2 0x24b430986ea8c63 0xa44121894d0c62)) (q (w 0x2bdc54646318e76 0x3e40f182410f4e 0x1d344a6892d03c7 0x18c44e985f7170a) (w 0x1fbc52289831906 0x6441688a3e8483 0x161407580211342 0x1b74505835d06b6)))) (q (q (q (w 0x2db42be857f08ea 0x201c57b87d7111a 0x53448e8803100a 0xde439d829103e6) (w 0x29146418c470672 0x13c120890b0fde 0x1aa428886d28043 0x1fcc35f82d5065e)) (q (w 0x260c0c288b711b6 0x6520c2cc83170a 0x320c5c287f30c12 0xb84289852a832b) (w 0x1cec16a83c50d52 0x654289c5f71306 0x1d3474181851342 0x242c01089d30bee))) (q (q (w 0xd4c02785770482 0x8639d82911306 0x236c0c2c5110da9 0x10bc45b8319032b) (w 0x29bc13488110932 0x1c841218a831216 0x391420186b90522 0x1cec5c2894d03e6)) (q (w 0x106428942419906 0x3914120824393a6 0x233a010c04f0042 0x18ca120c1791772) (w 0x9a62f887511aa2 0xd72010c7670041 0x1e9457b8a6b1c86 0x7dc07c81790f4e)))))) (q (q (q (q (q (w 0xd722c2c339028a 0x29ac2bf8a7f0dba 0x5e43d387a515ee 0x56635081588c63) (w 0x2dc2118c14d0461 0xf2c68e46db8632 0x203431e83fd0dbb 0x1b7e304854b1556)) (q (w 0xce40a68b831239 0x18f436e82808dd7 0x18242a58aab101a 0x1d3474185130fe6) (w 0x291423a86eb13a6 0x25344c183530aee 0x347c57b86c48a27 0x107c237880301e6))) (q (q (w 0xde419c86eb1506 0x90c7228403129a 0x1cec1488e450792 0x25ac05d83248487) (w 0x10bc70089ed0fda 0x1e943fa876f0f7e 0x386423e88071022 0x102c3758a8315ea)) (q (w 0xbbc51f86990672 0x1eec5558a8513a6 0x3f449686130e9a 0x4fc31881e301de) (w 0x29143f78513153a 0x260c4fa80030486 0x2ee4a6873b0522 0x27440f284770fd5)))) (q (q (q (w 0x2a7417a810313da 0x6645758af70f7e 0x201c0f188bb032e 0x367c49687131006) (w 0x53420586eb1506 0x274c3098a3f0672 0x17dc3ab8c331bae 0x15dc4a681f30176)) (q (w 0xa4452489f50006 0x843b387030e76 0x12b436a4021809e 0x20245358e168177) (w 0x1c6439288b51156 0x79638286830207 0x3402121c145174d 0x143401f80ad0f2a))) (q (q (w 0x7440ea857d0332 0x10bc3df8b6d0646 0x8c44578811100e 0xfe205814d04b2) (w 0x2b65378a6b1d6d 0x61c0c485ef18b9 0x8c62a588b70ae6 0x9c37d81871545)) (q (w 0xa4628a851103f6 0x152c11885c71545 0x3dc4c1829111b6 0xc341848cf51906) (w 0x8c60928e450626 0x317c01b8c390cd9 0x49455185730b8e 0x3cc36082310772))))) (q (q (q (q (w 0x8c65428e45061a 0x9c03685371415 0x8c4485820d02fa 0x10bc134832311ca) (w 0x291472283090626 0xb7417786c1007e 0x260c52483d707e2 0x320c07b892d03d2)) (q (w 0x2044205814d19ea 0x2684056886b0f4a 0x9e4a682bd13a6 0xfc35b83e71031) (w 0x7440ea81990606 0x201c44687bf12b2 0x53412c88af100a 0xc3420f403f8816))) (q (q (w 0x75637e83470ce6 0x23940658b5f19d9 0x10440158a0b0a52 0xdc4173824d000a) (w 0x242a118c52106ea 0x8c4075836306ae 0x391428e851503aa 0x28fc319803f148a)) (q (w 0x135428186bf0be2 0x9c27d8aad1866 0x268405687a510d6 0x25340f48a490006) (w 0x320c39d80f7125a 0x26ec15e89d319ea 0x15cc2e38c5e804f 0x2b340928aa313d2)))) (q (q (q (w 0x2ec2e9403f84fe 0xb7205dc5730ade 0x7564c189bb0f06 0x171c1b38ebf18bd) (w 0x2b345518573007e 0x2d5a118c12504fe 0x15344f489f700f2 0xb7454282310dfe)) (q (w 0x2b344c183f10f9a 0x8c64dd834304fe 0x14b45358d531415 0x14ac1348b6510d6) (w 0x1f3407b892d03d2 0x652134c98307e2 0x1cc407580bb0a96 0x8c44858e190f4a))) (q (q (w 0x534641857704d2 0x1f3415e89d30816 0x75418686c107e2 0x26ec16e894d004e) (w 0xdac15041959306 0x1bec01f80bb06da 0x27842068a790ea2 0xc340ca8a4501e6)) (q (w 0xb743e686c103aa 0x33d44c1857707e2 0x61201fc0271376 0x2b340928a9f0652) (w 0x26ec27d86bf04fe 0x2a7c1a38eae832b 0x148436a83290f9a 0x21ac398863301d6)))))))) (q (q (q (q (q (q (q (w 0x6544858e190f4a 0x3dc49681e91306 0x1afc15e89d30816 0x26ec55685f109f6) (w 0x25340278027007e 0x1c0a010c7670042 0x1c02010c0210ece 0x89426c80278a96)) (q (w 0x1b7c3f9403f8446 0x182431541959c8a 0x3a0c0ca83c503ab 0x2fbc2bb8e6f0e9a) (w 0x8c639d8c83007e 0x652134c3cb0e01 0x317a148ce83020a 0xd941a88573000e))) (q (q (w 0x6f40dd80c68543 0x18f420383211d1e 0x14e42a582a10e02 0x29dc36a862b0626) (w 0x2aac54286c10652 0x184c3dd83fb07e6 0x396c3948b4f0522 0xfc5f785770462)) (q (w 0x1d5a0ddc73b1906 0x1cec2bb81bb03aa 0x1aa417086d28377 0x16602c841e837b) (w 0x1c7430388550afd 0x4fc389822f0a76 0x29c4ba870110fa 0x89449988ef12a6)))) (q (q (q (w 0x4c1118009001e 0x1a6402c8e5b0e9a 0xff43098aab150a 0x2fbc39d83c9037a) (w 0x6ec35f85111892 0x7561f1891880b3 0x8c60108bef1cdd 0x29c4bc871d03c5)) (q (w 0xb54499891311de 0x6ec6248bef0462 0x1d5c3098acf0d52 0x1cec027802100b2) (w 0x33b41e88c6083c7 0x159c1948293083e 0x396c39487270daa 0x1643ab8c3303c6))) (q (q (w 0x1afc62485150a22 0x8439d804f0376 0x1d5c2f6819480b3 0x1fcc53b86090d82) (w 0x14440de41bb8e76 0x182425f86bf03c7 0x1cec74183fd078a 0x2b3c1e489571906)) (q (w 0xb5420c86a90bda 0x2612118c9570e76 0x26fa06ac34101aa 0x182431984bf0a42) (w 0x6a414887570be2 0x235c19980d5021a 0x2a6400d805d00d2 0x21ac39387311c02))))) (q (q (q (q (w 0x39bc39080ad0f4a 0x7cc0dd8231134a 0x255c4d3893711e6 0x15dc6418bef00b2) (w 0x1cec391804f0006 0xaec20f401b8042 0x1b9436c4059856e 0x9a206ac63102f2)) (q (w 0x2c0088281087e 0x188c31e84d9002a 0x362c39d8e450c52 0xf14314803e8463) (w 0x2aac40687570462 0xfe6c58c830e76 0x219429085c51bfd 0x2c7c4398d650c66))) (q (q (w 0x19e44e887f50ffa 0x8c635985770c6e 0xcdc118823919d1 0x11040fe83e30e02) (w 0x137c047843f0876 0x5400580110b06 0x39143148a7709b2 0x184c2f88c830e76)) (q (w 0xd42118c03f0c12 0x3842134c4150836 0x396c5f780ab0b0a 0x184c2c183e30462) (w 0x9a472b84df0e3a 0x110426c843f0e02 0x5439d800b0022 0x320c01f86090c52)))) (q (q (q (w 0xfc3048629097e 0x6c010804f1906 0x15cc06f83508037 0x10741e242318e02) (w 0x19742e842698e76 0x181c44387db0f0a 0x1c4c33c822f15ea 0x352148c2590672)) (q (w 0x38a44e142a181f2 0x15940bf42e79272 0xa4461589d085eb 0x10944e843038672) (w 0xce4404878514a6 0x313c4448bbe8643 0xd5e726817e8687 0x2bb21b1c3e301f2))) (q (q (w 0x2ee46b8436593d6 0xdb657e84a486cf 0xf8c07c88011ae1 0x1cf423343b98672) (w 0x34c21e8cd310e96 0x1aec2b484670e7a 0x1c9c3508d571a8e 0xe1c376829487cf)) (q (w 0x2b345f2429589fe 0x3842208c72311e2 0x23ac01f86290c12 0x1413e44159906) (w 0xb7402182750ad6 0xdac6fa4275861a 0x145428aad18be 0x145470884930c12)))))) (q (q (q (q (q (w 0xf9c37e827519da 0x1ca472b87271c8a 0xde40a68781120a 0x104467a8c830aee) (w 0x2d3c47d88ef06a6 0x23d213ece4b082a 0x9f6725827d17b6 0x140c19b8027011d)) (q (w 0x227420186b7070a 0xbf4076880914ee 0xd84711885d0d66 0x1cec30c857d160a) (w 0xde421881450e42 0x19dc32d863d08ea 0x3922013c9990c6e 0xe5c16e8c490612))) (q (q (w 0x9c31f8aab1866 0x1cec3c08953122a 0x51407b82031906 0x664680402784fa) (w 0x1efc076819f03a2 0x1e94403805b1ae2 0x102c0568d1114e2 0x281c48f8259040e)) (q (w 0x2d3c013899112ca 0x10c40a280f70406 0x317a013c37904fa 0x124c5428573000a) (w 0x33b40758515072e 0x1bec3d282751ae2 0x1c9c7228c4d0dfa 0x33d42bb899b1cae)))) (q (q (q (w 0x67e0a28379169e 0x391462485591291 0xbf62018e1883a3 0x5f43d280ad03a2) (w 0x80c641819f00da 0x15a432c419f828a 0x1a84619872706d2 0x25e20e8c73b1556)) (q (w 0x30c21b5c2251cae 0x124c3f380050c12 0x35c433880eb0a2a 0x1bf437d87a504ea) (w 0x1c9c72286b9015a 0x67c50282071cae 0x2d3c67a8c830aee 0x67e1b58379028a))) (q (q (w 0x67a0e8c1d10e51 0x9e0e8827d004e 0x6044c58b1b05cd 0x60639185770cb6) (w 0x1bf4237827519d9 0x1c9c72282d314c6 0x27344e1806d1cae 0x6041b5837f1316)) (q (w 0x33d45a781d1004e 0x29c2013c27d1906 0xa520c0c17d1a42 0x9a0cfc5dd0de2) (w 0x9e010801b009e 0x840138b170035 0x862d08a008037 0x6ea013cd8d06b1))))) (q (q (q (q (w 0x320c4b8898105aa 0x9a448e8944809f 0x28bc3fa8e4514de 0x272419c829106b6) (w 0x20345428699009e 0x26c411789710aee 0x1afc0f183c68377 0x2474314894483a3)) (q (w 0xd6c3fa8a6f03c7 0x7444e482078672 0xf5c0dd86091cb2 0x8bc641870912e2) (w 0x81a13ac01b1362 0x249472c89c907c6 0x1aa43098609009e 0x8bc13a8acf0eae))) (q (q (w 0x1c244cb8577145a 0x6c641873b1362 0x251418c88ba840f 0x1afc28886290da6) (w 0x249472c81d11392 0x2aac61986130c12 0x1cec64182070d42 0x6c4d88971146a)) (q (w 0x9d63a689d2840f 0x18dc48e82f7145d 0x202452f86450dde 0x110c39288b5115a) (w 0x49455185730b22 0x9f6382871912e2 0x12b40338e9b11c1 0x15bc2b9817d0ba6)))) (q (q (q (w 0x332445a80eb0f5e 0x16940fa81450e4a 0x24942bb827d1202 0x28d4382871901ee) (w 0x33d436083c71392 0xb4e542869912e2 0x240452f812517f1 0x9645d285910af2)) (q (w 0x53451781030c6e 0x100c186894503f6 0x29dc6c58e590a2a 0x1a6416986fb0a96) (w 0x28d46418705150a 0x1b041e389c907e2 0x7ee4b88cf505ba 0x792169c259189d))) (q (q (w 0x39144a28403029a 0x2c7c1698a2f077a 0x25c42d087251156 0x1b320f2c7050e32) (w 0x39640f28a010a5a 0x27240fd86090ea2 0x25c416e86c1078e 0x7ee51a8cf51906)) (q (w 0x110c1138cb91801 0x15e452f86450c8e 0xb9e092863704b2 0x33b418380470971) (w 0x53408182e7145e 0x100c3148515128a 0x1c140018ab514ee 0x28042968acf0d32))))))) (q (q (q (q (q (q (w 0x1afc1e389c903ca 0x28b4712897119ea 0x2ab43048e59132e 0xbf445541e59906) (w 0x24042d2872514ee 0x1afc1e389c903ca 0x7ec55686091cb2 0x265c4b88c8319ea)) (q (w 0x28b43828e250e32 0x79600d8207146a 0x1b4c0fdc52f11c1 0x204421783190646) (w 0x79c20588af14de 0x272412c8629128a 0x1b0407981d1145e 0x18241eb82dd1cb2))) (q (q (w 0x1a846418aab159e 0x25c44cb892503ca 0x3ce10380f70036 0x28020f2c18f1401) (w 0x28b434081df1c36 0x18dc2a58ad4840f 0x39143148a2f1cb2 0x2474064894504d2)) (q (w 0x22b4404878514be 0x1c644b88725116a 0x2a1434c8c830e0a 0xc343e740c98672) (w 0x3a241e283c9049e 0x77c5008e450122 0x203451689710d02 0x10fa134c73b0eae)))) (q (q (q (w 0x1f3c6e583cd04ce 0x99e04882bf1d06 0x1d5c2bb81cb0329 0xaac1e281830e76) (w 0x2804744824f04ce 0x9a406485910b42 0x15dc4d8804f1392 0x20346418a2d12e2)) (q (w 0x40a064c73b0eae 0x2446fe41038e0a 0x28b434081df1402 0x16840f28e588307) (w 0x60c13e81030a96 0x2724194814d0816 0xeac0d980431382 0x203454286990192))) (q (q (w 0x3266418a2d12e2 0x22d4404833903c5 0x13c0e88cf28307 0x14b425c419592e2) (w 0x280455a84850122 0x78e516868103be 0x24429685150971 0x1c942c885a11402)) (q (w 0x26c40ca89c90306 0x60e38287190aee 0x40e205814d0205 0xca408185a115cd) (w 0x6cc05489c11392 0x78c0c181250756 0xc06486091cb2 0x3266418a2d12e2))))) (q (q (q (q (w 0x2f343dd8d8b1289 0x22d407c8809124a 0x1c144b88725131e 0xf5c51a8901145a) (w 0x26c419c873b0eae 0xc2418682e88207 0x40c0ef8e45078a 0x25c402789c9076e)) (q (w 0x2a14406873b146a 0x2ec29d857e809f 0x332445580eb14d6 0x169438c85770e4a) (w 0x123437d812c8177 0x77c2038a01081a 0x27240a280bb0d02 0xca436081f5078e))) (q (q (w 0x3dc02183f1124a 0x15dc4068757009e 0x28b4382871912e2 0x28d448085a50e76) (w 0x27240a28240809f 0x26c40ca83e301f2 0x2ee0fa85a50aee 0xcfc4ec82cb0fc5)) (q (w 0x2f344dc842f0dde 0x18a41ed89450816 0x7d451889e305de 0xa5c0c240f78a06) (w 0x2a41aa834706ea 0x2c6407680f705ba 0x1ebc52f8a6b02fa 0x22ac075881b1012)))) (q (q (q (w 0x1c9466488b5115a 0x1cec382871913c6 0x27240a281f50b4a 0x1afc4b88cf5078e) (w 0x1df45ff88a48153 0x1bf416e826f0526 0x1f346e1816d07a6 0xef47228d790652)) (q (w 0x1a040ef82071402 0x2ec67a83c70152 0x18244928e590d7e 0x324480804f0c26) (w 0x3cc2bb8a2d1906 0x13e00d8a3512e2 0x2a6304860f1cb1 0x257414040bb87a2))) (q (q (w 0x1bd439f8b0f0f9a 0x1afc46540c98d42 0x6c02786a10176 0x3a3c0028ec6809f) (w 0x3e43cd40ed8926 0x34c406483d081e7 0x5140cf40f78262 0x40a096c2590207)) (q (w 0x6ea0b6c25908ea 0x1d5c1eb89b10e26 0x1e9470041838e76 0x24042d1806d1c32) (w 0x251420581831c96 0x6564cb8a2d007e 0x28ba0cfcbef009d 0x65402741b384b2)))))) (q (q (q (q (q (w 0x2db40a541958036 0x2bac40380ef01fa 0xf5c2058a830e26 0x23243ab89451362) (w 0x1da439d803f162e 0x1c844f187230e8e 0xfe02785a30036 0x6542108901145a)) (q (w 0x52e00d8a01009e 0x265c4b883c10305 0x13c0a589c91cb6 0x5e20a5c01b145a) (w 0x5140fa80f90b9a 0x1aec28a86708307 0x6041288259145e 0x24040a285a300da))) (q (q (w 0x26c20cac01b033e 0x67c48085a30306 0x265c58b81bb8036 0x67c48081f5032a) (w 0x184c49280a9009e 0x8bc1b140a98036 0x2f6c4d8419583ea 0x240403685a3032a)) (q (w 0x272472d8d95132e 0x2494516804f0152 0x28040a5801b0c26 0x1bd46de40a98036) (w 0x34c43948adf1c0e 0x89c1b1414b8d42 0x15a40fa806d0cb2 0x2fbc39389010b22)))) (q (q (q (w 0x24944cb86a11362 0x1c9a0cfc14b0c26 0x60412c8a2f043a 0x168c0fa806d028a) (w 0x392c5ed89011392 0x52c3098925033e 0x2a43508a01132e 0x26c20cfc01b009e)) (q (w 0x168c0c1c183162e 0x27244258901124a 0x67c72d80bb0842 0x6c5008971009e) (w 0x1c7409640a98152 0x13c5a780a8825b 0xfc30989248153 0xeb44e489010376))) (q (q (w 0x265c72d87290842 0x2a4027801b0d0a 0x1a8410e814a807f 0x265c33f8a2f0e4e) (w 0x25c442580ba833f 0x60c49240bb833e 0x108448085a30176 0x28b40cf8e5b1392)) (q (w 0x2a4027801b007e 0x2a65a78a00807f 0x6e027801b007e 0x1cc201fc4d9087d) (w 0x3192027c40b1042 0xc844a089ad1676 0x4b43c08891029a 0x1a142cd896905a6))))) (q (q (q (q (w 0x1d9c50d873b1326 0x11d4001801b1426 0x2ec15289c48177 0x27f43b38577142a) (w 0x2ee00d80031422 0x1fd41ef80ad1281 0xf5c76289d10d12 0x6c0018e450d72)) (q (w 0x2b443f41838672 0x3a9434c89410c8e 0x8bc3898183159e 0x27140b983af1676) (w 0x395c0d185cf0c6a 0x1a1405d87290e4e 0x166c4b485771326 0x284c50887671436))) (q (q (w 0x2ee001801b13fa 0x60e39487910e4d 0x28443b38a1b0aee 0x2ee05d80030036) (w 0x5b62d1872102d9 0x29bc535846f1935 0x5f412887a50ce2 0x67e0a2872114e2)) (q (w 0x5b2021cab30085 0x8a46fd416d8cfe 0xa34144842f00ca 0x18cc29086d70632) (w 0x1a5c40887d110d6 0x7f412c867f0b36 0x5244a08be11242 0x28543c0814d029e)))) (q (q (q (w 0x5cc1d78b3b02b2 0xf5c4e287270b9e 0x86439481a30be2 0x276c2bb86a10296) (w 0x166c05d8969142e 0x264c3b38a1b13fa 0x2ee001801b1422 0x2ec3b381831435)) (q (w 0x6c00185771422 0x1f6c12c82f28177 0x60e2638dea82b3 0xd520ddc6c11d35) (w 0xdc0dd82dd175e 0x14dc07584b508da 0x11bc40e88dd06ca 0x4b41d9805700ce))) (q (q (w 0xde412c81450302 0x1ca439d80bb12d2 0x264c33c87270b22 0x606001801b1426) (w 0x22cc30384e708a1 0x1fec5ea8883103e 0x16c03083590272 0x1d34490819501f2)) (q (w 0x6c4b489db07ae 0x8bc05d84990006 0x31242ed41e38e26 0x38e43ab86a905aa) (w 0xdfc4d681e3159e 0x264c4b48181138a 0x284c39385910e76 0x6ea0c0c0030036))))))))) (q (q (q (q (q (q (q (q (w 0x178446e83c50a6e 0x39840cf818300ce 0x1c435c8403138a 0x25a40c08a151c8a) (w 0x2a6c2c8873b1326 0x286c3938a9d0406 0x28443b380bb0932 0x37aa0c0c01b0006)) (q (w 0x17843e280d5168e 0x3e41eb89ad0aee 0x74437e89211d06 0xecc1c588430e9a) (w 0x5443508c33135a 0x2a7410181811556 0x1ca439385911536 0x25a43b38a1b0e76))) (q (q (w 0xc50880bb0932 0x1fd448440d58036 0xc3425780ad0546 0x362c53b86d51282) (w 0xfcc15587cd0d82 0x248419c896907ae 0x51439385910772 0x396c4e28d6d11fa)) (q (w 0x286c05d8b17135a 0xc50880d50ece 0xc40e040ad8036 0x13c28a80eb096a) (w 0xa744a0821107a6 0x18a462483330f9a 0x18346f5852d0d62 0x24840568e390eae)))) (q (q (q (w 0x25a450987130772 0x2c5c4d687290e76 0x23f40a287270b22 0x2ec72d89c51ada) (w 0x28443b380d51436 0x1612018c01b0006 0x73c332404f8e42 0xf5c02789211096)) (q (w 0x16440188aab1866 0x1c9c47e89c5135a 0x35b472d873b162e 0x284406a87671436) (w 0x2ec001801b12d2 0xc642d83028037 0xd6a010c59d0041 0x10dc2bd404f8dce))) (q (q (w 0x11040bb40ad886a 0x440058467002a 0x15b205dc60f0c12 0x255a06ac45d0b8e) (w 0x171c6c0417790e2 0x60e0308c7a8303 0x27420e8c0611739 0x334c11a41e38de2)) (q (w 0x52475c41e58eee 0x84622e84b4840f 0x12c210ec47516b5 0xe72024c4bb0092) (w 0x81c66d423582ca 0x101426287e10eee 0x14b4298800a840f 0x99e49886628483))))) (q (q (q (q (w 0x3ac211ac2730469 0x282a134c26d073e 0xa7a137ca350b36 0x8fc607832717da) (w 0x22c1058009013a 0x170c396427d8756 0x353c3788b0a851b 0xa761178685088e)) (q (w 0x29245038b4f142d 0xa7e2da85b30b56 0xa34152c7671491 0x273c512829f120e) (w 0x1ca4524429f9462 0xfec56742e78e9e 0x5440742e98d5e 0x312431080110016))) (q (q (w 0x24ac0e782e905aa 0x1e9c57b8ac51d82 0xa740368a3b02fe 0x404101868d12fa) (w 0xba63b28a4d0e76 0xba61748c09140d 0x26dc1748b81142d 0xa941d383a3133a)) (q (w 0xb9c14f89cf144a 0x292214fca31120e 0xb9e4e783a90e9e 0x28c41738d2d0549) (w 0x10ea14fca25053e 0x2d342af42a597ba 0x2a5c5908cba85cf 0x1a2c3898679045e)))) (q (q (q (w 0x16ac080817885d3 0xbce1298daa85df 0x20243c281db06b5 0x13b404c41db8672) (w 0xbf60af839c85ef 0xc1e11684491605 0xc86378833d0825 0xc9e11182250e01)) (q (w 0x26ba1aac0530739 0x25b21b2c9ad0006 0x39dc505437f8036 0x33321c5c5570b62) (w 0x2fd42e84397888e 0x17442f88b9a876f 0x1e9c57b8ac50602 0x341c0018dea877b))) (q (q (w 0xf1e63c87528783 0x1c8412f847d0205 0x14dc19880d08207 0x2d628e80b4879b) (w 0x16d462a41dd83ba 0x5fc01c8b8c87a3 0x6b21e9cd1302f2 0x218a029cda500a6)) (q (w 0x7c49d41ad87d6 0x5fc2ae855f0072 0xc4e243db82f2 0x6c71843df938e) (w 0x28741d4872b02e6 0x29821f8ca110eca 0x68a1f9c4750b46 0x36620d1c5770932)))))) (q (q (q (q (q (w 0x1e9457b8a6b151a 0x168c07c8de10f4e 0xa743768c1c880f 0x104631084be881b) (w 0x1a5415244138c4a 0x122410a85c10962 0xa9600d89ae842b 0x87c11182b9149d)) (q (w 0x349c16944158586 0xc31c441d94a6 0x88c1d78373082a 0x2fa44b6821f001e) (w 0x22fc42b864c882b 0x14f42ca804d10be 0x21944b48677088e 0x261c1f2872f17ca))) (q (q (w 0x3c453897d0036 0xefa026c0130012 0xf9434e8b590436 0x6bc4b98987080a) (w 0x8bc38e87130c7e 0x3c45382910cf2 0x76a0d7c0130012 0x22440a4806507ca)) (q (w 0xd0c4c38409080a 0x6c20e82d31b42 0x6bc4348b4f10ca 0x217c43d833904b2) (w 0x25f402683b10752 0x229c3898be912da 0x4c004800f082a 0x11a2026c98306d6)))) (q (q (q (w 0x13dc0048beb17de 0x89410f86550ca6 0x1364c1804d12ea 0x152419341af91de) (w 0x884007866e83b7 0x1cec0ed4291844a 0xc9e3b3897083b7 0x141c1dfc4730941)) (q (w 0x10260ed8986880b 0x195a0d7c327035d 0x1056112821f0d42 0x205220ec0f51d91) (w 0x2fda20fc225043e 0x1032112c225043e 0x2abc3fd440d8202 0x25ba210c3390fea))) (q (q (w 0x16bc206442597b2 0xdcc0958400881b 0x87c11182b902ee 0x38ca0bbc9570586) (w 0x2c74322440183fe 0x10de0f682ee886b 0x287a091c1230ae1 0x56c4a844778ece)) (q (w 0x4960928370895f 0x432263c0ef0edd 0xde421881d31d16 0x2be03b80ae89cf) (w 0x166429e842514d1 0x3bc1178138884b 0x297c560855a89f7 0xd8a283c711158a))))) (q (q (q (q (w 0x1a8c328436383ea 0x96423a82948a27 0xdbc0be42958e42 0x34520bec05d04be) (w 0x182c005436f80da 0x18dc6a7451d8c22 0x37407181c08a57 0x69e2f381a681c7)) (q (w 0xbca29dc54d17bd 0xffc0e4455987ba 0x137422a43ff8386 0x14ae117852a88ab) (w 0x15841eb86ed0869 0x1c545628a5f0d26 0x157c2218022886b 0x32b2011c7150ac2))) (q (q (w 0x117c09145658b66 0x117e305856e8247 0x159e43b8ec310d9 0x1b42b5c4e908a5) (w 0x6e42ae80db00b6 0x2c4c0bc818302fe 0x36e07d87ad0f6e 0x37e01980df0879)) (q (w 0x8720c1c6ab19b9 0x55c2c7421d8b46 0x132c26a861c8ae7 0xf0c241800a8af3) (w 0x144427884be8787 0x22842be44838bc2 0x14460a28a6b1d3e 0x12fa05bc317016d)))) (q (q (q (w 0x2e0415243178c4a 0x312420842a5937a 0x255c35686af05aa 0x16ac5cc8bd08823) (w 0xc64113867f167a 0x302436b86591356 0x245c4da81e90e52 0x12fc27a86151a8e)) (q (w 0x189c3108483126e 0x396c4c489b11892 0x259a0f4c9a50822 0x2cf4221841180da) (w 0x26b44d587290cb2 0x30244d28e5b1312 0x189c082457b86ca 0x170c1d9410594ee))) (q (q (w 0x9fc2c1c7270e52 0x15c0028a8e8b0b 0x110c27a896708d2 0x2c3c32c88f30c76) (w 0x16144c48ded0e52 0x30244d6868905c2 0x2a442bd83790352 0x26f41528365159e)) (q (w 0x188453684be8af7 0xa941b2857b1892 0xc5a25fc9bd1522 0x12fc48b81cf0c1a) (w 0xa941b2873b1522 0x1a844de41cf937a 0x12fe18a8280862f 0x1ca42c182970dad))))))) (q (q (q (q (q (q (w 0x26b434481e906f2 0xb9420986150906 0xa941b28acf039e 0x26c418b8a91137a) (w 0xc246028412839f 0x26f41528365062a 0xc5630a841283d3 0x1ce464c8627126d)) (q (w 0x7a41e285f1062a 0x1c4439d8957134a 0x73c4d684031366 0x23cc1018c091672) (w 0x26f415283651bda 0x38e20f4ce5b1362 0x416209875d020a 0x2b141c186f1172d))) (q (q (w 0x2564448888b1012 0x26f40828364862f 0x2cf46964105854a 0x4141bc841111e6) (w 0xc544d58bab122e 0x1cec4ab83c51812 0x26f41528365135a 0x7a44c489b1039e)) (q (w 0x18543538a90820b 0x4142098e391d06 0x4164de82a506ca 0x4f44c48e5b1349) (w 0x111c6358d6b00da 0x24dc0f981cf1366 0x26c42d585fd0c4e 0xa944d689bd06ca)))) (q (q (q (w 0x245c4d688f30e72 0x255c2098e390556 0xa941b28c091356 0x1c7c18b41e9937a) (w 0x2b3459e82590816 0x39144da81e902e6 0x17f460489ab1672 0x255c39182ab122e)) (q (w 0x1acc4d681cf1366 0x24dc2098e3914ee 0xd9408289b10c4e 0x1b0439489bd054a) (w 0x4164de810514ee 0x397a0e7c00504f1 0x1409741e98a6a 0x1b5417684be854b))) (q (q (w 0x128a18ac3c90dae 0x1b8c5cb431788f2 0x104661a81c686cb 0x3a2209c5311a6d) (w 0x1a8c6a340e9869e 0x2de28f80b6869f 0x176031805d0ee1 0x14e6d280530925)) (q (w 0x11e623c84730bb1 0x12ca241c79d19b5 0x34e225fc58b1bca 0xf4240451f810e) (w 0xe6201ec4a1094e 0x8420b1c34d02c6 0xa92108c07d090e 0x6fc4dd400d801a))))) (q (q (q (q (w 0x41c5a68b76837f 0x21b456288770f0a 0xd362de856e854b 0x24321ccc63b161d) (w 0x131a2b7c9a30762 0xb842a344c781fa 0x14cc05745478792 0x23fc07c8922815f)) (q (w 0x161600f84508af7 0x4d609a813b0ee1 0x15842af84e508a5 0x114e24684388277) (w 0x39a246c5531695 0x18ec1ce83c905aa 0x1bdc15d8013068a 0x139607285510a9a))) (q (q (w 0xd141e4838f06e1 0x11a46bc801486e3 0xda432a865309ee 0x1c31d80e714b2) (w 0x3942a8854d0dee 0xdc427240e58aa6 0x1c02072c0e101ca 0x18ec1a280e50eda)) (q (w 0x39615d82bf0026 0x1c046bc87410029 0xdd408c80e1184a 0x195432984f705da) (w 0x18ec1388281048e 0x39e0728013068a 0x3841ce875b0e01 0x39c336834501ba)))) (q (q (q (w 0xbb41ba40dd8c76 0xa02070c2470ca6 0x39406e80e110a2 0x3761a2863b0026) (w 0xdd41408555079d 0x124c61286a509aa 0x141248cd90ca6 0x39e10f8e3a81cb)) (q (w 0x229208cc765143d 0x39c4c342718ece 0x9cc072843c85db 0x19b43358c270442) (w 0x1ae406e83450c76 0x3094229843a81cb 0x91c0708655006a 0xd606e83450c76))) (q (q (w 0x10ea070c41f0521 0x9241b8c655171e 0x19b43358273087a 0x39407080dd0c76) (w 0x10f467d40e18d72 0x18ec06e83710492 0x39632d863f0856 0xa02139c4910871)) (q (w 0x11940058ba91a06 0xd421e82490caa 0x9cc07280dd068a 0x3846d2848f0c76) (w 0x87c1128da8806b 0x369424480350012 0x18ec070827301ca 0x3762a78b74806b)))))) (q (q (q (q (q (w 0x30ea070cd9d1299 0x2f1c17f40e582b6 0xc47f4225868a 0xc4ca424991fa) (w 0x7bc4a242739326 0x7c60f8837191c2 0x28a21e4c4670ca1 0x321e7ca1b0006)) (q (w 0x152c2b8856d0c16 0x10e63b28a348857 0x1a846a38cc31c75 0xe14130838688a7) (w 0x77618981dc84c3 0x9ba026c3270099 0xb6c17b426f8042 0x37e10f80de85ef))) (q (q (w 0x15ca10fc7210ce9 0x4c442543138aa2 0x32609880c888cb 0xe5a098c7210d21) (w 0x1c4471743978e22 0x6b638781ac8923 0xc5210ec67f0439 0x167c12143158a8e)) (q (w 0xb4619c82d08487 0xb02272c7110de5 0x88410a42c18e3e 0xdbe33f836e842b) (w 0x14aa283c4470a0d 0x1ccc112452b8cf2 0x6c619181b0844b 0xa5209cc0ef0271)))) (q (q (q (w 0x1c7c24142958cfe 0x56633c81588907 0x5f2183c109060d 0x1bdc25f417d8282) (w 0x10d60808434897f 0x273a103c71d040d 0x153e347868d1b1e 0x154e48681011379)) (q (w 0x2da21a7c459069d 0xc9c16a4555828a 0xade15b8c3c8ae3 0x10f421f8e2d10f5) (w 0x29435585008ae7 0x162e65f8288814b 0x55e0ab815d1149 0x2ba2cac16d1401))) (q (q (w 0x45c6ec40af8142 0x18407f817a8b3b 0x32ac4dc883c81ff 0x201c30087ad16da) (w 0x6c51145a19006 0x176e1eb8afa8b9b 0x128a0b4c1690739 0xc5a22ac4a508aa)) (q (w 0x101441e893b00ba 0x16bc371853f0a82 0xc5e3428e9080bb 0x1f52029c38d00a5) (w 0x4122eec06703fe 0x1daa2f3c9d517b6 0x103414e88530dde 0x10362d78101045e))))) (q (q (q (q (w 0x2c2a2f7c5990e61 0x29422fbcb150dde 0x28dc6da86018136 0x1ae474e82d48c33) (w 0xe041428bd68c57 0x29743d2885d1012 0x275439081451c32 0x104448684030c56)) (q (w 0x1ca439386b90b96 0x18645208685141a 0x180451b8593130e 0x2b741c046199346) (w 0x9640a28a370b26 0x18c63008bdb13aa 0x134431cc4590a25 0x253c37a85eb0c52))) (q (q (w 0x18c4201840b0ebe 0x275439385cb121a 0x2a222f5c60117b6 0x24bc1a4841305be) (w 0x261c3118ac709a2 0x164c56e8d108c63 0x18c44a7465d828a 0x17ac35f86c10cba)) (q (w 0x2f6c4ea820304b2 0x1c9c2e5890d146e 0x73c1ce45eb8c02 0xb7c18586fd0496) (w 0x14c420988430d9a 0x188c26886a30692 0x4fc4a7841b0c52 0x27541018a7b0266)))) (q (q (q (w 0x17ac4de85531a46 0x283439385cb121a 0x1c7433c867f1482 0x180451b8619148e) (w 0xa0c5db41cf9346 0x21743d7878502f6 0x5140808a5d1662 0xc2e19c87210a7a)) (q (w 0x11a400284931785 0x186622784208927 0x12a4145801f0275 0x1ff453787d71626) (w 0x2c541af87f50ff6 0xce45a482590e2a 0x2fac506413b8a7a 0x28dc2c982950c63))) (q (q (w 0x334c103465d8c02 0x34c4018a53040f 0x14f451b85931692 0x19740a48229045a) (w 0x29344fc8d23121a 0x294a069c339045e 0x1ddc1148a4d098a 0x201a332c9f9045a)) (q (w 0x52406986651b8a 0x2d24691890d0cba 0x14f451b85930672 0x198c23a863081a7) (w 0x156c22186550c6a 0x22345b68a551746 0x200c4028807158a 0x154c07a8e0f0cca)))))))) (q (q (q (q (q (w 0x89c1178a4101a6 0x73c30089f9149a 0x268c12c87150e42 0x164c4de83391692) (w 0x142a069c53d146e 0xd6c1af82890212 0x200c4028af70fae 0x1c540e789f9149a)) (q (w 0xce45a489a304b2 0x14f451b8593137a 0xf84262450b81a6 0x399c144465d949a) (w 0x19745ac87fb0fae 0x27e452681090eee 0x7c168465d8e2a 0x1f5c34b828b0276))) (q (q (w 0xd7c3fa87fb163e 0x142c529865d162a 0x268c12c8715039e 0x164c4de83391692) (w 0xb46069853d146e 0x3d414a8bbd0275 0x34c16881490952 0x268c51b859304b2)) (q (w 0x34e4de8339039e 0x12a42c0825104d5 0xd7c3fa8a6f14d6 0x164c29e814901ea) (w 0xce438a8721146e 0xb462c98a5c8277 0x24345bd806f0c61 0x157c2f982d1028a)))) (q (q (q (w 0x1fd43fe8a6b1626 0x14f45268b1506be 0x1c543908a370b26 0x291c09d86010672) (w 0x29ac1358b7a80df 0x13a135ca370b26 0x1c54526826b0fea 0x4243bb82510672)) (q (w 0x27e412b825300de 0x13e4de8a470276 0x1f5c1ad85090511 0xe0c401880515ee) (w 0x2934084865d0eee 0x1bc19c871513f2 0x1c840e7813b009e 0x291c19c853d16e6))) (q (q (w 0x164c4d189bd01a6 0x2fac249404f946e 0x35146ef86bb09ee 0x8bc5208d570c76) (w 0xc2c486804f044e 0x15dc4de80d3148e 0x180451b85930aae 0x36bc027c3791346)) (q (w 0x133c163406f8c02 0x395c35c863b06fa 0x239c39385cf0a6e 0x39f442e87af0486) (w 0x261c037890d028a 0x268c51b85570aee 0x1be3008a470e42 0x5b450685eb009d))))) (q (q (q (q (w 0xa22069c06f1346 0x1f8c1158647196a 0x1dec3bb8ebd112e 0x139444680ff0702) (w 0x1e943e8887f1012 0x215c42c8341067e 0x352c59889eb10ba 0x34c52087110c6e)) (q (w 0x27e452681450206 0x73c51b85930a7a 0x268c03782590e42 0xebc394860080df) (w 0x13c300806f121a 0x1be30085e7009f 0x2bdc6d285d11481 0x1c7423787a7148e))) (q (q (w 0x29ec1b081790dca 0x1042069ca370b26 0xb8c3f840ff8d72 0x1be43a184d10a62) (w 0x18a44c3875f0c46 0x108c13c41038836 0xcc40c1413b8cd2 0x4ec1ce834b0502)) (q (w 0x17dc0d8844311ce 0x14c44d18987045e 0x194409d82b28307 0x60c52086a308b2) (w 0x1b0431184d10a62 0x106c31480ff0206 0x34c099813f129e 0x14f448685530406)))) (w 0x27540e78a370b26 0x268c0378353009e 0x6f8c02 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(5,119860593524869),(6,810733705035423879),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,2072663),(16,109959283679319),(17,6896781912778774834165959528718356),(19,1607818055877165076),(24,626473221542612510257459929129),(26,127008962437301),(30,54504960150234700260387877024921362500),(31,65894242622850078675615876),(32,1035920281392980064),(33,1139531664151920802),(36,972891882211803271),(37,113260906135695),(38,1335449),(39,9297915686062572347447),(41,1121523316177944776),(42,64987179143083960426365063),(44,105015575683230),(46,267917366081851534907446259885672749303423917843750916),(53,812120101421584147895967621137),(55,76169742983527577850404949),(56,139103724560546),(71,981897982156013608),(77,16912449657),(82,8117504253867792375965),(83,1892515),(84,136903492632648),(85,981897982156128310),(86,1540295949653041219),(87,61964864567030738534408327),(90,95668115996815),(91,131402243891334),(92,8781690619464139612343),(93,76473007694823683738017956),(94,124809201172684),(97,104465954168995),(98,8412530502476195242009),(100,1139548709803647145),(102,137451705589927),(106,8449599694789079015577),(108,11363433064927097757716),(109,583943817470738052515207732173487128944665),(110,1139534965237276850),(111,896314743211597958),(112,74960153126169989732040734),(113,6936696433976968110220),(114,8523224525002509590663),(115,139103724937379),(116,7748474768760792842387),(118,37887338825617033654401516684835102886),(120,1022421581367271574),(121,84628054328772926913060881),(123,1139536614571810985),(127,136904701362273),(130,136901278269492),(133,139103590645924),(134,207993875794555023565875363844),(140,14362320982),(145,7969952822025367265413),(146,7859159753297432559769),(150,257522661258232982507327135769),(152,11437373169107428777991),(154,14647012049144898576388),(156,287228688692211925017509961747),(157,591804859687790478531419766951),(163,129661020810351418251296841),(165,1139547610292125864),(168,9335083942173423870114),(171,968358042658701408),(172,8783169758512061568340150718996521),(177,968375087236694163),(180,7932955736241568268423),(181,963857191877664901),(182,3800421132487614603289),(183,1121500773102297223),(184,1139531116745236676),(186,85772108308513),(187,1135024216435089460),(190,2393579375478051402244477753171975),(192,8449568167941815607444),(194,15973605552),(199,113812943798447),(200,9335083944373252595860),(202,30528623810939681727782920),(207,4827785440566825450830532121403400),(209,1121512867729432649),(211,995397782834733202),(213,65287897906426778783719557),(214,11363757328498919055401),(215,1335320),(217,1035880694544670759),(219,432375254531424280),(221,13960077457),(222,1139541561568633005),(223,16644472884),(227,1121527164602957921),(232,84628054238694337497210885),(233,1396163717401862163),(234,819740898182479925),(236,8117283551094752051340),(237,139102651064483),(238,12818972815),(239,1035953266741813344),(241,11363649258601207734313),(242,28320028682343657189770624113516424199377566875652),(244,139101979672721),(248,86871888756769),(252,9298190405637694103591),(253,114912857423888),(256,84628386437713650757304337),(259,421967749342211455522458759613479662010372),(264,69218862422775455957721223),(265,684599925623136277),(266,69823399128566814393819289),(267,1130524467044843668),(268,1139536614034833596),(269,2941237),(270,99135717629532080812924953),(271,1540279456911253523),(274,828762948898046100),(280,5071162016309453935514758474547380),(282,8523251546600273862791),(283,419247151880939454853230208444748456411142),(284,76473007717332334281031812),(288,119860794826885),(292,1139528367697231896),(293,810742502202318980),(294,1026915284316102788),(295,1026919682631049348),(304,6288274921542192697173355966676998),(305,10847144912193109417990),(307,160630559239959010684460686725998973337622),(308,1040435979809628329),(311,136352864346199),(312,80273342496889),(313,1139528367697362984),(314,76473708526955255789715510),(315,1035927981531660455),(316,1035923583082487942),(317,1035927981128999046),(318,6678482549341814923397),(320,102266259734690),(326,136903627563161),(327,1135037963283333292),(328,127007955943587),(330,255042247670882120309248696342),(334,250093509865237177021342490644),(335,7181353014),(336,217903743264651543786324959254),(338,874020730163312012124980944925),(341,1139514621251829917),(343,851279847053607069),(344,107603142224867673034735652),(346,1769972931565568044),(347,138551150108828),(350,1139547057448984696),(352,103669226418631032005124134),(354,3247018808625449869320),(355,1135037963283595468),(361,108202661339699891323461673),(362,105015642783906),(363,37480722203628425615786021),(364,139103590449316),(366,1139514621721690274),(369,15973613741),(371,6896781871368011104488712401494036),(372,35667259745789626152296489),(374,127008962273404),(375,84628386424209449414762518),(376,9334903782793958301858),(377,2150098843603716459575852614696964),(378,2109588500407897883215809248133128),(379,1207024624592855044),(381,6789226077374270161046),(382,7932955736241568268441),(383,6789226075725002719382),(384,1032518465439133596883513319444),(385,762647537981720837778584281129),(386,15237542078024470118422),(387,2352977417163207257737134935973893),(389,26599578147826875758878745),(392,15839125671),(393,972895730300821651),(394,114362028630178),(395,89464237222577361335427080),(398,1387137825308483604),(400,567607605159135185196445648264706773909510),(403,1335417),(417,255046176679795866753950859272),(420,125907840344228),(422,66498779337617298539855896),(423,127008962617545),(424,837769598330101906),(426,7342659925882862485639),(427,217895582757038166813528195080),(428,1387141674136010772),(433,3246865667546287382536),(434,102763085447247168528883785),(435,11400524735096547360788),(437,16711442534),(438,2109588500407897883215809248149512),(439,89464311009554755215458329),(440,86871083057185),(445,64382089111547529435299997),(446,1071971071396405393),(447,16980295843),(448,1396149973036613654),(452,10330573038178409824273),(453,1117002664724045849),(454,136904701681871),(459,107598382910852910686052425),(460,1139537714687090857),(475,19275996696640531701615911960748261396),(476,287231408812208562625474404374),(478,46694265088808418820520352171400962068),(479,812120101642945080629511397444),(480,9335034403677772824780),(481,8043748802220925706402),(482,9335178522162974015650),(483,76473265944738765915865238),(484,8707894651365021622478),(486,7416370328337436999816),(487,1139547059529613432),(488,1117009262330716185),(489,462830544142514292049294672050548166041620),(490,217903744076398367667885776903),(493,3791507819277113487246985052919993327545425940),(495,1139528367697477686),(499,9335174024613211054177),(500,6678518580888015708305),(502,7895918079571503816727),(503,981897982156251301),(504,1121512867729973332),(505,31133049917325893372657672),(507,1139548706112372898),(511,623988277361513036796581281932),(512,10330573020586223763473),(514,59489605733910268203474826212166672452),(515,31133049917337438513209366),(516,118211795509372),(518,3726625148993387438105),(519,1022576255735541137062188507191),(520,1121527164602663009),(521,125907840344240),(522,139103590449315),(523,8523220018653901873302),(526,14647097636781151133702),(527,125908377215139),(528,93393320049403090404974596),(530,26297272838395678129823769),(533,66196658576715274691739783),(536,1491011),(538,567633029321879689881552235532509650526233),(539,84628386424209449347653654),(540,16644022392),(541,887298196832829572),(542,896305396087570564),(543,950348591616016516),(544,124804368744580),(552,11953868503918762827780),(553,9335092958719869878472),(554,54504919585414888494128210767748595716),(555,8117526774615312507028),(559,8080646798916378140820),(560,8449626720235536687237),(562,1139536613699035293),(563,1031444175731146949),(564,954875284611965060),(565,1139523417948831901),(566,1026937276964839556),(571,14362288214),(572,262474421489152474352848510994),(575,10921269719486788083750),(576,12027736550504854511622),(577,886458763716739102561779728391),(582,1017933924859789459),(584,107598235323386772274618404),(586,1035941177416278150),(587,1035945575865442438),(599,824258248953766023),(607,626462949805711934653841612936),(608,6678424000340991131676),(610,1819512527802261548),(611,14499438108649850052614),(612,15053020595190753755202),(614,923326993851793540),(615,14362976414),(617,932334193106534532),(619,986377388634980484),(620,119860593524899),(623,1035947774888738918),(624,139101979713693),(627,51509349614293674749765282574907785220),(631,972890232944377992),(637,2353009604511107419697400464482323),(639,217903744076384856869003640854),(643,1032473428561973812063675949092),(648,124830114288834416237535257),(649,125909249663172),(651,10330793722806488186900),(653,1040457422299799716),(654,995412629462950021),(655,7785431311701242953865),(661,31133566403653505653219348),(669,972894630655205523),(675,105016045478050),(679,126037232120380733033979986),(681,9297969744653746610197),(682,19275672138468560297903570026563313684),(684,170158797070203461017491916287379673071620),(686,12544200349672429617172),(689,19275672131039408277628379748389519372),(690,84628386370159656816549910),(691,13023838213587014688797),(693,30225802132270614308765700),(695,9298280511169976664088),(696,105015642783865),(697,534855082711522775972787028022),(700,138553297854620),(701,7895909108658213396501),(702,1540279456911376406),(705,1121514516930527400),(706,11953868503918762827785),(709,51513588722093454341494791137673920548),(714,60450091442404039577640985),(715,1139532216055480348),(718,990910679572783251),(720,1906517999721711573969727810007613245279563958229842255897),(724,117661972242521),(734,977398225181523992),(742,139103657705574),(744,11363649242107862130708),(747,89464348038147043164749831),(748,262470492295739760873408970758),(749,139101979516989),(750,257518126310462718574099349521),(751,824246153117728864),(758,9335178518313542369437),(759,10330568541176254898196),(763,2109620689267213718252972620939284),(768,16913465468),(771,107598678076772488547999780),(780,765078077844845233383405953065),(781,138553297895580),(783,126458200121478),(789,69823472875001365663244450),(796,125909249663177),(798,15436906723),(800,3247018810274784419847),(801,109957136179285),(806,12618036865563303231561),(807,105014904504479),(819,84931392655893696445202454),(835,11363716812595618291748),(836,860291444757594268),(847,1639378441399271468),(858,126037490032514844821200937),(868,1337602078234935316),(869,11363649245956488470569),(872,129757875929264),(877,89467041267314542250369062),(880,5132016674573996467982646822371460),(883,1819512527668027438),(885,3247018808627060711455),(918,136903694672025),(919,136902688047257),(920,10330573045875393896468),(922,107598678058758090038738980),(924,810733705034899477),(934,1139514621855809693),(951,1769950938648330244),(952,1787965337157812228),(953,11363649242107861958661),(954,1751958533056086060),(955,1823994134176776196),(956,824258248752439446),(957,1842008532686258180),(959,1139536614974521517),(962,3547445),(965,9335115471767049879709),(969,16783369646371237724627287249122435092),(971,9335047910078071152736),(972,16912425056),(973,10330573038178409807889),(976,57732960210173972947640468),(982,3514649),(983,3547417),(985,3416349),(986,2793757),(987,3514653),(988,3547421),(989,1139531663682060445),(994,121510397853854),(995,9335178527113125241013),(997,1139511323186667673),(1003,3481897),(1004,1387155418165714973),(1005,3547433),(1006,124825944802264998271033414),(1007,14352044320389790793794),(1008,1783483730447679532),(1009,1819512527466643500),(1011,981897982156275784),(1012,14942340130748496445506),(1020,19275672069133640936976286897315938316),(1023,139102180974737),(1024,10367592619970448998420),(1028,3547447),(1029,26598397344524330000916488),(1030,16980345005),(1034,1031448573777617060),(1037,3547457),(1040,10367466534024893620249),(1043,118211727753246),(1048,3449161),(1049,3481929),(1050,3514697),(1054,14610298737421724516418),(1062,1139528917520589001),(1072,1026900988382969956),(1074,900800198816596040),(1075,9150287705672744869909),(1076,954843394345042004),(1081,3514721),(1082,1134987379439861884),(1084,963850593599782998),(1085,819735405523927094),(1086,1035908187637710950),(1088,1032474637598514425730978979908),(1089,3481957),(1094,3481959),(1101,684627416702812184),(1105,89464348038147043567673352),(1106,80273342496864),(1108,657604719426961424),(1112,1387164214124453908),(1113,13134545706772720951337),(1118,107598382910851808959569961),(1120,6715317487940734992405),(1123,8449581680390435315848),(1127,11363739317949035880468),(1129,68915560935102388437680265),(1132,1031442526463713481),(1133,1117012568181407864),(1142,548888),(1147,1031441426146336915),(1160,13208413748962578186278),(1165,9335178522162302927010),(1181,32039670540121858879045636),(1182,711649014467035166),(1194,6678405983748827086872),(1199,139103724495007),(1203,3579051193653321211912),(1213,126033763704625420093005844),(1216,13691510880),(1231,31133566511758590756855849),(1256,11363649245956354228265),(1262,11363577188362718978073),(1264,15839584432),(1267,107598198429891477224464425),(1270,1387164214124494893),(1271,11437661434118532382758),(1272,1071986467646464175),(1273,3833831032339546779526326211854472),(1275,1116972980930379896),(1277,9297978721614351212598),(1284,1035941177416278159),(1292,11437841561061196996633),(1305,11437512784544772055078),(1310,126034243319974085320417305),(1313,262463237744567271133242507268),(1317,10920940921525658525704),(1321,11437445230550093045801),(1325,6936804533563372576901),(1326,12618104419557713813526),(1327,3416421),(1328,26599578080260235085398024),(1329,3579060201952221798408),(1332,11363577188362450542617),(1333,3383639),(1335,3383607),(1336,217896187293743957622208512008),(1337,35666558688424741988196377),(1338,55010736870343955689414681),(1339,16980492478),(1344,11437512784544503603222),(1346,16980476124),(1347,56826191963905616159858828),(1348,6678505075586893078685),(1349,7969952822025367494789),(1354,1067469668241670228),(1355,108203214782563847118823494),(1358,977347095474798616),(1360,977347096280104984),(1362,972890232944361608),(1364,1391646373744869408),(1365,16980418780),(1366,16980345020),(1371,14496497760),(1372,977365238222078024),(1373,118759604813920),(1377,828762948696793238),(1378,3416405),(1381,139103590695108),(1383,16980476092),(1385,136900539842614),(1387,3210116305032505925652),(1388,7969952819276588228756),(1389,15348087403687419478024),(1392,262470492037476332793191841836),(1393,3991994021428548795083833469492981830307168260),(1394,959370087072440467),(1403,3416373),(1405,139101979771037),(1410,272378244514564321168350298134),(1411,977365239832690760),(1413,2109620692289638961272484285153300),(1417,3514709),(1419,16711590057),(1423,3383655),(1426,102762974708232081482604564),(1427,833250051756916776),(1432,26599578134316076675416086),(1433,2039897),(1434,138552827191382),(1435,9298113886230101631065),(1437,9187433413538822389784),(1439,7822320290747717984280),(1440,7822176145322535362600),(1441,138552692973652),(1447,16711852233),(1448,86871619936289),(1450,1121496924677243028),(1452,11363716799950899028004),(1454,8523251547150365376687),(1456,103064763441275221303656456),(1457,11437512784544503603238),(1459,2150158270771006118234128973406212),(1462,3514711),(1463,15436062822),(1464,89464348029142593159110694),(1467,102762273731957281459183645),(1468,107598124629397786098835497),(1469,12617969311019002544183),(1470,138548666441752),(1471,108202698242201285109932073),(1472,16711868629),(1476,7379409246058533036055),(1477,138549740183592),(1481,103367511405016790554009622),(1482,7563957791726800871560),(1483,102762421323925919114084425),(1486,84628054238689389224984581),(1489,123314344747336099095494722),(1494,8412616117598292582454),(1497,1134987379439861857),(1498,11474406286437831090198),(1500,2531609),(1501,11400484171913575432200),(1502,93997782959226897801060393),(1503,89464237222577360865640456),(1504,67963718123630520544414784668303507460),(1506,1121523315976298593),(1507,828761849185280148),(1508,11363577184513824161817),(1509,8449599696438547423365),(1510,11437512780695877181465),(1511,1121500773102297238),(1513,8449626707038980866180),(1514,1751936540138848260),(1517,16711606453),(1521,89464237222577360865640473),(1523,569509848836932697064733999257),(1524,16711868569),(1525,16711753881),(1526,53199193175658590463164552),(1527,16711852185),(1528,136905171460322),(1533,8449559153044570308740),(1534,7932928714643804045465),(1535,846777897163571333),(1536,7969952822025031950489),(1537,1139540462392541341),(1538,15973589168),(1539,100617461948569),(1540,16711868617),(1542,11363649242107258052628),(1544,1130507972356915350),(1545,7674633752569565028488),(1546,85768349687833),(1550,102762421305909871135760404),(1556,13171371602989692387336),(1561,139105000005820),(1567,8449437547608159789189),(1569,824258249356419222),(1575,13208332683068834390054),(1579,121510263619740),(1580,9298185943824139460677),(1581,12080619572),(1583,1067478469435760772),(1585,4624934140076169162931527503552660),(1587,102762421323924269040902169),(1588,227807566732794247322431307796),(1589,227807566732794247322431291400),(1592,136903627808952),(1593,2150190453584585897409895756611588),(1594,10921224683490514436137),(1596,1130522268155822230),(1600,7424248315671788772765056908181550),(1601,16980287693),(1603,7674633752569565028492),(1604,16711999717),(1605,16778649759),(1606,9335183031808640229538),(1607,16980082797),(1608,591805162583386717836973244550),(1609,84628054382804577703632915),(1610,1117010918913966200),(1611,9335169512215812751480),(1612,19275672138467954986321925487148081172),(1617,136903493492920),(1619,16711614553),(1621,8052809885671217246535492279984153),(1625,37480722203628425615786028),(1630,812120101089506725772176728089),(1634,84628054382809525573066757),(1637,138552894521374),(1638,107598678076773038438522948),(1641,1396172513025081391),(1644,1031448572972146821),(1647,812120101089506725772310945817),(1648,812120101421584151194838286344),(1649,108312969494662),(1650,84628054328766330044620820),(1652,1026940575633997924),(1653,2109588490735310581555671108583432),(1654,15503769766),(1659,138551887667272),(1660,9335092953769852723362),(1661,15503999174),(1663,8782753830911025701930268279209992),(1664,1819512527466668073),(1666,1396146123605008406),(1667,981902380337037398),(1668,7969961829224622252167),(1669,102762974726249779869425732),(1670,9335169515514481582200),(1672,1396146123605008409),(1673,102762421323925919113617413),(1676,1117012568382709880),(1677,103064911087296948547690516),(1679,127006881996969),(1682,12618036865012607426579),(1684,102762974748767778006278212),(1686,136903627571353),(1687,65289410679069454651039877),(1688,139105000005852),(1689,940872213290279993158461399100),(1691,125908041703600),(1694,11275280424),(1696,62870636653085369849487496),(1697,125909249466541),(1700,52896666541324006669254792),(1702,9187455948035270967336),(1706,69520245219352135872135336),(1707,1121527164602982497),(1708,126456051982423),(1710,15301845092),(1711,1035925232349929606),(1712,13422796872),(1713,102762421346446116274118676),(1715,1126026915805282482),(1716,990910679573217413),(1717,3579051193653321211926),(1719,10201571352),(1720,10330613578821393367060),(1721,12544222866020157857817),(1722,972894631594926228),(1723,136900539842584),(1724,127008761307337),(1726,93091568137790504300855325),(1727,65289410679057909309161607),(1728,8449581680390569533588),(1729,16711606425),(1731,15237406969485758873655),(1732,16980344893),(1736,9187325324955051303060),(1737,2474746160557239841457292339200020),(1738,136903493345433),(1739,16711491737),(1741,108207678930658481849253958),(1742,824256599485046934),(1747,139103590695076),(1750,1121513969188143256),(1751,16711590041),(1752,1135044006637436952),(1754,136904701681761),(1756,16711999678),(1757,16711999551),(1764,11363757332347545362452),(1766,1139528917520195737),(1767,972891332455989384),(1771,136353804632183),(1774,1135044006637436982),(1777,1139548160517578949),(1780,136903694655641),(1781,981901280825409620),(1782,136903627448473),(1783,11363757363133736697892),(1784,16980418748),(1786,1022438075987951764),(1795,1139536614571540648),(1796,11400484168065083408392),(1797,9187437916045448609949),(1798,86871083065377),(1799,15089819494550180372486),(1800,981897982155882520),(1802,851279296895164548),(1804,15237406969484215246873),(1809,31133566493744191441780758),(1811,136903694672053),(1812,31133418915280303409061913),(1816,1121515609998917656),(1819,8412679160296561352741),(1820,16980222140),(1823,1139536614974202029),(1826,16980435134),(1827,136903627546777),(1829,136903493329049),(1830,1265544484197007380),(1832,178283314408939000453610389508),(1835,16711999714),(1836,119860593524832),(1837,16711606441),(1840,139104194502857),(1841,139101979877552),(1842,9335047910074916995096),(1845,108203214782563847118413862),(1846,139103590547632),(1847,1121496374854353048),(1852,954848886466486293),(1857,103915929854108),(1858,1387155418031472669),(1859,977398781112287257),(1861,11437373172956055117849),(1862,107598124516805045628854313),(1867,93695551328666361425813529),(1873,855784546662424726),(1876,65289927187904618030112904),(1877,4381493223491685054086858595696774),(1878,262474118076930293647676858374),(1881,2150190453584401461496005454520324),(1893,84628054391816724358004743),(1899,1000352269719145432245032263712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275403783a90e5d 0x2752037c601009e 0x36b4300804f1b06 0x1bc30085570aee) (w 0x1be3008db1009f 0x3774101810115ad 0x1bc0278601146e 0x1bc58b810480df)) (q (w 0x2942027c601009e 0x1be51b87671c96 0x28ac04d8e4714a1 0x1be0378a1d009e) (w 0x157c29f85410bb1 0x17046bf409b8aba 0x31450f40d382ba 0x40e31f840d135e))) (q (q (w 0x33820aec6ed172d 0x2e4c1c2418388e2 0x6c63908a6f14d6 0x3aaa0e7c4430439) (w 0x185a121c48b011a 0x205212bc4cb09aa 0x9ae37d8bfb0056 0x6aa082cc5b0209)) (q (w 0x4140df41ab8236 0x6fe28c8a08820b 0x94c40487db0b15 0xd2423f841284a7) (w 0xf8c554835c8567 0xcfe08382d18672 0x350a1a0c103141d 0xe8411243618c76)))) (q (q (q (w 0x11fe3128c948847 0x124e515804f1439 0xce42e886190a55 0x13460778c728953) (w 0x12c226ac01b1345 0x86c54b4487890e 0x1396037890c8437 0x2882284c01b143d)) (q (w 0x1d944e4450b8036 0x32342298d308a33 0x114c0a543998732 0x17142df83de8b17) (w 0x164e1ec89dc87bf 0x1cb46ca85c30925 0x123624680148bb3 0x359a2ecc5d91219))) (q (q (w 0x27f22f1c7450bc6 0x6c4ea41a38346 0x17ae1a983b28bcf 0x2d72300ce470209) (w 0x51c3fe44198832 0x169c0ae8490828f 0x2c4c3fd88830bf6 0x2e4208415d8ffa)) (q (w 0x247c20689268173 0x17ee2068a408823 0x41230bcbbb0ba1 0x18c62068619818a) (w 0xa7614e86ed0bed 0x70232ec01b0925 0x16fc55b41a7834e 0xdb20e0c7231402))))) (q (q (q (q (w 0x11bc290813f03d6 0xb8c4a2868500da 0xb5420d8a0119da 0x1d7c480862b071e) (w 0x1ca42c886f50752 0x25c43938e570d72 0x2804206890086db 0x2e045088c09051a)) (q (w 0x28b44e4836d143e 0x2b4c4cb428d9912 0x412146c28d06db 0x2724146838f97b6) (w 0x68e0d18a0e851b 0x18ae386870b1425 0x722331ce4d0e61 0x18c447a4665855e))) (q (q (w 0x18c64e589c70b86 0x179c334c7650519 0x179c31089c68bcf 0x19b61498c048cd7) (w 0x18942c386710156 0x18c44c587290d72 0x179c4e385bb138a 0x275439383df1386)) (q (w 0x19ac644828d0cd2 0x179e336867087bf 0x2872318ce5b07bd 0x29044d185d9081a) (w 0x10344a980708cd7 0x19b44ba80708cdb 0x1a14117829c8cdb 0x6bc038429d888e)))) (q (q (q (w 0x2f6c08286310cda 0x37aa336cc8907be 0x1c2337c60d0c2a 0x16ec335866d12d2) (w 0x2f6c08286310e4e 0x2832335cc8907be 0xf7c335896500e2 0x283400d89fe8cd7)) (q (w 0x19d603883de8cdb 0x106c2378a63129d 0x1b435c80ff0172 0x19d44d185d91456) (w 0xa3433582910cda 0x2e61ef87290c62 0x124c00d896d00e1 0x1c9c05c8b4f0b7e))) (q (q (w 0x19c2038c66907be 0x41205cc6bb091e 0x6b43f1428d962e 0x21fc3c28253081e) (w 0xce43868491110e 0x10fa129c22f0d0a 0x1ce0c681ab00e6 0x2c5c0828a1901fd)) (q (w 0x13ac319418d80e2 0x126c24e84c90c8a 0x1dec2a18471093e 0x1c4c2bf857d033e) (w 0x297c5b688730c82 0x283452086350806 0x1ae407f8803100e 0x6345a780531cae)))))) (q (q (q (q (q (w 0x3f43b28a4d0926 0x15dc1bc843101de 0x167c03881450e42 0x6320d5c01b0406) (w 0x6ac6b887a514de 0xa342cf8071028a 0x1c9c00d85bc831b 0x9fc39187650ade)) (q (w 0xec448083b111fa 0x9245be41ab8e52 0x6ac2ab8d771b2e 0x161c68f82aa8357) (w 0xa4639d87270eae 0x161c31085e71c21 0x1ca439386b90c4a 0x6ae0d58ded0356))) (q (q (w 0x265c4e880531459 0x28b21efc0710672 0x395c644863504a6 0x1fd453781d30eee) (w 0xce418383d507be 0x265c51883790862 0x1c3429e80710e42 0x284450f8003146e)) (q (w 0x94e6d7810483a7 0xf9412941d383a6 0x28440018a3703a6 0x172c55085c9143e) (w 0x1c8c39385910b86 0x74e0d58dbb1202 0x15621efcde90209 0x103e1bc843107d6)))) (q (q (q (w 0x117a238c52f0da9 0x1d940e9445f8a96 0xde46488bf0891f 0x3644082449b80e2) (w 0x132620180fe893f 0x193c26744eb83a6 0x378a163c2c705c6 0xebc37082390d5a)) (q (w 0x124c002873b0e52 0x1c9c2e585c90936 0xb8e24781ab0c76 0x2fa4171850b1481) (w 0x178c70842e3891e 0x246c1408e39068e 0x1b1c1d98e3f05ba 0x355c1c6873b0e52))) (q (q (w 0xb8c481890d0c76 0x74c0d5807106f2 0xa72171c48f035e 0xd1e4ff8a0f0b4e) (w 0x2dc21c6c6131245 0x172432e43af8fae 0x126e24787270b86 0x2ab41c185f106c9)) (q (w 0x27b41eb83d905e6 0x20243c28b130d96 0x18d42488887110a 0xde421884eb1cae) (w 0x8bc03883390d0a 0xd1c07a810905c6 0x9cc512859103a6 0x6ac24785c90926))))) (q (q (q (q (w 0x126c4ff82e31c62 0x9ce12987270b86 0x9cc48686250491 0x2f140214347891e) (w 0x220432285f10c6a 0x23c434281af14be 0x1c440e98b3f0356 0x23ec17188fd088e)) (q (w 0x123c139890d020a 0x38e43108e108087 0x123c4868249068e 0x1484319434784e6) (w 0x1af419585fd0daa 0xfe416e88e902ea 0x21b403588cd068e 0x1a140d78043105e))) (q (q (w 0x74c59f81ab11e2 0x23ec17188fd088e 0x123c139890d020a 0x1d4c27885388087) (w 0x1b3c05c86f50656 0x1af418881c70d9a 0x1ac16e8ace80d7 0x6bc08280430d32)) (q (w 0x9cc48681d30492 0xd4c7374043891e 0x9cc03883790086 0x16f439340438356) (w 0x2434021801b0e46 0x2d3c021c273091e 0x123c604849280d7 0x92205cc06b0086)))) (q (q (q (w 0x2e439385cb0b7e 0xfb2021c04300d6 0x2c01f406b828a 0x2e60628994807f) (w 0x3144cc41ab943e 0x189c4a241c7945a 0x9261a08a2083a7 0x9ce2d585b313f9)) (q (w 0x19c42e784ab058d 0x2174404838104a2 0x322435c8db914ba 0x16440b98dbb014e) (w 0x51439085770e8e 0x284439380710086 0x4f40f58a70814f 0x33b44a2806d04a2))) (q (q (w 0x161c31389971402 0x164402180710b7e 0x29c163cdbb143e 0x29e0828b170e4e) (w 0x29c51b801b058d 0x29e3938105162e 0x23844c0853506f9 0x67c0f581ff128a)) (q (w 0x265c03686b91b76 0x25c42c88105162e 0x16ec50f85c51402 0x10c0388727014e) (w 0x1592163c0ff014f 0x87a171c1451042 0x139c086880716da 0x1e94031855702f2))))))) (q (q (q (q (q (q (w 0x38640cf86410b9e 0xde42188577028a 0x43624c859102e6 0x189404784e11715) (w 0x80c08681ab0c42 0x100c0d48727020a 0x1c4021828d058e 0x43605386b91912)) (q (w 0x434062820305c5 0x1c9c2c881051912 0x10c1638403014e 0x4401f410d80e2) (w 0x67a0d5c48d007f 0x164402180710d72 0x80c03684c90e4e 0x13520cfc043014e))) (q (q (w 0x67e053819f0eca 0x10c0cf80530171 0x67e24c80a7020a 0x67c2bb8c890189) (w 0x87e05381050086 0x189c0e387931269 0x1d944d1858b1b76 0x24544c985fd01f6)) (q (w 0x67c2bb85bb043e 0x1c9c2c8810500e2 0x10c08682030932 0x19b2086c28d014e) (w 0x3120cfc5c50b76 0x67c4c98a1d0036 0x10c14687651912 0x4340538727020a)))) (q (q (q (w 0x2e40628d4c838f 0x29c39381050086 0x1af41fb40b9821a 0x355c17683610f8e) (w 0x1ca41d680b90c76 0x29c08287470006 0x16fc50640b9838e 0x2e43b280c58926)) (q (w 0x71c393810d0aae 0x16ec4ff40a7814e 0x16fc50740b98b8a 0x2832086c0b913fa) (w 0x1f9a062c0c50b8a 0x18942c386210bce 0x71e35c87290b7e 0xf1418a84ab1a3d))) (q (q (w 0x250a10fc73b155a 0x32641e082c78c52 0x80c10f85f10bc2 0x100c0e3866d1cc2) (w 0x1ca435c80ff0766 0x16443a3807106f2 0x43438a81010172 0x10c0b983530036)) (q (w 0x2e632d836b014e 0x2e605c81c10a11 0x183c0e0c6291a0d 0xf1407f41c78c12) (w 0xee4035895f038e 0x25b42c880711246 0x287c39d8a210e26 0x1ae02180a70036))))) (q (q (q (q (w 0x33b41d9851501d9 0x29dc184830d0e52 0x184c2f6880d0d8e 0x1264038837900d6) (w 0xd4c00d896d0172 0x1cec0218173014e 0x5cc05c84990b9e 0x3a1c021406b8086)) (q (w 0x287a076c0b90932 0x6c03580ed07ce 0x12641cc858a80d7 0x39c03585bb0172) (w 0x2e745dc877281cf 0x1e5c49240ed80c6 0xf5c1f18e390eae 0x29cc0e940ff8e76))) (q (q (w 0x1ff45898c1d0dc6 0x1c451680ff14d2 0x189407380b90b22 0x29c021810100d6) (w 0x24d4148890e81ff 0x35cc6b185f10c4e 0x1ff46b88b13027a 0x164451e8a690f4e)) (q (w 0x40432d836b00d6 0x1c4053840d01fe 0x71e05c84470086 0x243c30680bd1cad) (w 0x4f4313806b0c4a 0x38e43ab85f118d2 0x80c0e383d707c6 0x1ac39d859100e2)))) (q (q (q (w 0x3fc05380430202 0xd9a0e3c0b9088e 0xf5c4a38a69027a 0x40439d87570c4e) (w 0x266419989e083a7 0x1e6c0bf88e300da 0x29a43fe82030f5a 0x87e08083d70ea2)) (q (w 0x87c71c862119d1 0x29c07f81c703a6 0x2e42c8804300e2 0x2e6035862501ce) (w 0x209a07fc06d0c2d 0x19bc49083b9027a 0x18942c8804300e2 0x2e450987131422))) (q (q (w 0x29c03585bb01ce 0x18843538dea81cf 0x189405c80e7150a 0x3b2035c06b0b76) (w 0x38242e840b981fa 0x1ae035872681cf 0x1ac076c7650925 0xbe401d8eac838f)) (q (w 0x1e14540817b0ba2 0xf7442e88090f5e 0x10942c084ff07d6 0x514080853d0b32) (w 0x28c45168a110e42 0xee3b28339143e 0x166453485110fe9 0x1c4185811882f7)))))) (q (q (q (q (q (w 0x3142df85910086 0x29c24c806b0e4e 0x191c34d858483a7 0xe1c40f82850c92) (w 0x184537888317aa 0x39c3fa87fb00b6 0xce41bc84310ba2 0x34ca10fc22f0e1e)) (q (w 0x1a7426242858bfe 0x207c14284510c96 0xe1c3bb8bd5081e 0x220c4628e8b0262) (w 0x1fd43fd878514de 0x1c3c19c83790862 0x171450b8a11045e 0x151410f80fd0dd2))) (q (q (w 0x43439081450dda 0x164403580c503a6 0x29c03884990e4e 0x1c3c19c8def0086) (w 0x29c117806b018a 0x4c603884990e4e 0x29c2c883391661 0x1c9c0e9810d028a)) (q (w 0x4c403880430932 0x1b2c18287f4843f 0x39a142c721081e 0x13ea073c0fd00c2) (w 0x87c07382850406 0x284450b81450262 0x1c419c81d3021a 0x1c3c2e285910086)))) (q (q (q (w 0x12640358727018a 0x16442bf40e7814e 0x10c0a287210e4e 0xf74756413180e2) (w 0x131c1af8dc90466 0x3a2c13082f90f92 0x4c442e88090f0a 0xce41bc84310cb6)) (q (w 0x1ac39380c50e1e 0x1c8407380a70932 0x74e0388043028a 0xea10fc18d1325) (w 0x16fc2e280430cb6 0x12640358727018a 0xee038863f014e 0x74c42b854f142d))) (q (q (w 0x1c8401d80450262 0x29c1a9807106f2 0x46201dc7270b8a 0x1ac39380c50b7e) (w 0x87c50841318932 0x51401d8b3083a7 0x1c405383390262 0xee39385910086)) (q (w 0xec098853d03a5 0x1c9c2e2804301ce 0x17140e38a108077 0x5ea073c7270b7e) (w 0x1d94516863b07ca 0x314021807101ce 0x29c24c806b0e4e 0x2cd201dc1310076))))) (q (q (q (q (w 0x4f466540e780d6 0x307442987af02f2 0xec5068a410202 0x1ac0218071014e) (w 0x5ee5398cca8263 0x16cc10181310dc6 0x29c035803b141a 0x1ac50e80710086)) (q (w 0x4c63b28db51702 0x2d8c2c3825119d9 0x1c9c60e8dbb0dc6 0x28f43fe88031626) (w 0x1c40808a690b5e 0x28b401d8a010086 0x1ac51b80a707ca 0x74e5c08a10838f))) (q (q (w 0x4c60988c89038e 0x39e09880e7143d 0x4c60bc8bb91b91 0xde4394818d0765) (w 0x1c4053835302e6 0x1ac0218a3701ce 0x260402c41c78eca 0xde414985e7051e)) (q (w 0x15dc02981c700d6 0x33b435c87290076 0x201c5b6857d08de 0x29c6dc84031d16) (w 0x39c2d18071028a 0xde439483b30086 0x1c4053835302e6 0x63450040538086)))) (q (q (q (w 0x39c02987290766 0x5cc05383530076 0xee03883790086 0x31a021c3ad0209) (w 0x2ffc0824053816e 0x35d422b85d280b3 0x1c6095810480d7 0x29e36089f10ebd)) (q (w 0x1cec3af81bd0d11 0x254c2788314816f 0x39e3538a851c72 0x6d41cb819b1965) (w 0x1e143dc88831162 0x7f46b18853109e 0x146af418d820e 0x1bf42c48e15073a))) (q (q (w 0x1c9c0f485830cb2 0x13d471c803b0a26 0x6320dec6a7150a 0x23540de89990cee) (w 0x24d431985290a46 0x4142b380e70c4e 0x24540fe80a705ba 0xf5c2f8861509e2)) (q (w 0x1a9c71c8993150a 0x254c4c684db1906 0x1cec3a3803b1336 0x26844cb8c091322) (w 0x39e00d89951a7a 0x26543128621011d 0x2d04073408f8036 0x30244c8808f1906)))))))) (q (q (q (q (q (q (q (w 0x34f44d0801b132a 0x23e4cb8b8b132e 0x412073c11d0209 0x4ac332411d979e) (w 0x6361fa81048257 0x4120dec2450209 0xd4c1a841c78476 0x8ce1b98104843f)) (q (w 0x41211dc3a30209 0xddc082424586ea 0xa16543810484c3 0x4ba147ca5b0209) (w 0x49c082412f86a6 0x45608a8104824f 0x412088c1110209 0xeac08241218242))) (q (q (w 0x8fe11f81048523 0x412149c39f0209 0xd1408242e38742 0xc161a983fc85db) (w 0xeea123c2470209 0xd4c1da430986a6 0x92e1a9824a8617 0x412127c353049d)) (q (w 0xfe4082430d86d2 0xabe15781048623 0x4121a0cb550209 0x30040824345980e) (w 0xd465e38104868f 0x41216ec2dd0209 0xbec08242f185e2 0xd86469810485f7)))) (q (q (q (w 0x4121b2ca8b0209 0x5bc082436786f6 0xda6631810482df 0x4121b5cd2f0209) (w 0xd4c7034373987e 0xdde1a98bfa86eb 0x4121bdce0b0209 0x310c082437d87d2)) (q (w 0xe7e1a98e828733 0x4121d0cea30209 0x1de408243a38f96 0xeb61a987388757) (w 0x4121d9c9550209 0x1e8408243b59512 0xf1626081048777 0x8e215ec2bd0209))) (q (q (w 0x3364082423986a6 0x5460a8810487bb 0x412118c3530461 0x9f4082426984d2) (w 0xf9e713810484fb 0x4121f4c35317a5 0xd4c1ff4125824a 0xfb6257810487d7)) (q (w 0x4121fac53b0209 0xd4c2a943f795ca 0x896112810487f3 0x321fec3530855) (w 0xd4082400d86a6 0x1be0378104806b 0x412135c35304d5 0x108c08243ff89ca))))) (q (q (q (q (w 0x2de1a980b6881f 0x1dca082c12b0209 0x2f22095c44f164a 0x3421a9c5610de2) (w 0xec50a44238a6a 0xce46be44259436 0x11462b487268857 0x9a222bc613141d)) (q (w 0xe2c67242698776 0x1d94528438b9416 0x982246c01b0777 0x388a130c1210522) (w 0xc027414d829a 0x69e0d381c8809f 0xb9a0e4c80102f1 0xb9e38a8af7158a))) (q (q (w 0xce41c381cd16c5 0x46c08784cc870f 0x12640868726821f 0xf8c1c68a2a8237) (w 0x90425d438d87ca 0x12466cb8a28891f 0x1c9a24dc8830e69 0x1b3a255ca29160e)) (q (w 0x2dda257ca770a8e 0x222c58986610dda 0x41c74282e70ffa 0x96419c82ab1246) (w 0x38c435986c10e3e 0xf5c25789c70b22 0x30cc1d487270be2 0x25b4394814b0d42)))) (q (q (q (w 0x265401d8a2302e6 0x287c39d8a290922 0x109c1d787fa8753 0xc612c80310606) (w 0x28840188d83138d 0xec511873b0752 0x2cd424889951452 0x19fc2554031943e)) (q (w 0x28a401d8a230062 0x28a41298491132a 0x60608f81808063 0x107c28f85c7118d) (w 0x13c430e430391ee 0x13cc287803e8753 0x171c22e8651096e 0x107c28f854b0df6))) (q (q (w 0xc2181c30311ee 0x6c23b43af8036 0x1ec21e43af875e 0xfa203dc4bb0962) (w 0x10f422084b70122 0x11741a388f7083e 0x109e2e383030246 0x294223bc5c70e4d)) (q (w 0x182423b84918872 0x35427884270022 0xc0c091807b0a5a 0x107c22e88f70b8e) (w 0x11de3b38798884f 0x14b427880110c12 0x107c47b812300f6 0x11742e3830301aa)))))) (q (q (q (q (q (w 0x24411c4427884e 0x135c22084b70c3a 0x1ec2788427087a 0xd1c0c080d50246) (w 0x107c47b85c70606 0x1a841e4407b88ba 0x178405ec61d017a 0x117425884f10a5a)) (q (w 0x21340b880bc81ab 0x359a091c8d908ba 0x152c2f28d8101be 0x146c1a7861d01bf) (w 0x142406a8579092e 0x9ac6c041818ece 0xa622e80890052 0x104c16f82990495))) (q (q (w 0xa42f0861d0692 0xea2044c1810246 0x48c04484bb0bc2 0x1242044c45d0302) (w 0x48e04481230e4e 0x606265834f092d 0x48c06a8579092d 0x121406f80bc8473)) (q (w 0x48c06a81810472 0x48c0448a290036 0x22428d861e8113 0x2265a7812301aa) (w 0x64437d86390c39 0x22400683fd1b02 0x4ba006c07b08ba 0x15d437d854d08c2)))) (q (q (q (w 0x1ec22e800d0ada 0x1f46e78010801b 0x152c1bb843f0c72 0x15b45e5859d0df6) (w 0x1f6006845d083e 0xddc21f852d0421 0x117420f854d007e 0x4429684868113)) (q (w 0x37e3b389f681ab 0x14dc049829b1946 0x229425b84b1102a 0x360408b843d0882) (w 0x35403d841f0112 0x3403e86110c16 0xa4247407b88ba 0x3403e860b00f6))) (q (q (w 0xf74269400d88ba 0x117c37d803f01aa 0x107c0388ad91b02 0xa622e800d07ea) (w 0x134c21f80bd0ad9 0x341fa841f099a 0x122014c02908ba 0xd92024c0d50a62)) (q (w 0xa203dc3dd0df6 0x3403d845d0092 0x1c9c23b8490801b 0x3622e800d02e2) (w 0xa630986090179 0xfe2a6854b007d 0x16e4024c5090f31 0x4c203dc00d0ece))))) (q (q (q (q (w 0x1441aa407d828a 0x22616a875e80a3 0x24e514848d1469 0x342e2807b0b72) (w 0x1ee00d8a28801b 0x2f61418eb306bd 0x1ac561830900e1 0x1ae30886f70df2)) (q (w 0x1e6a06ac1bd0489 0x89c1a941178202 0x40432886530886 0x111429384a08247) (w 0x3a143788022825f 0x29c16e4023820e 0x157426e83da8263 0x2bec05382aa82e3))) (q (q (w 0x4aa0c0c5310d4e 0x3ec2aa412b8212 0x13c302853d0b32 0x236c01d84de8323) (w 0x39e41d688fc837b 0x18c301805c8423 0x2c4c0bf8c67183a 0x22143d78b1f106a)) (q (w 0x18dc33b888710fe 0x213a02ec0fb088e 0x358c22386770936 0x19dc1cb42398e22) (w 0x9ae4fd89c4848b 0x1a8432986f50ea9 0x1c4c2108b588537 0x5fc2688bbe8607)))) (q (q (q (w 0x191c44387af0fb6 0x1b42d98c030d32 0x23fc4ef8a250492 0x18fc50f87230062) (w 0xec51186790c6e 0x283a124c22f0e26 0xc447f8101169e 0x341a1a3c9ff0e46)) (q (w 0x1eec39e832b031e 0x63e57d896d0eae 0x1a6405e86db0dad 0x214c68d87db0f0a) (w 0x1834683850307a6 0x237c29b818f0be2 0x277c512817f0802 0x288c33c8afb0b22))) (q (q (w 0xd1c4ff87130076 0x248c1248727021a 0xf5c1ec83e107c6 0x1c8c01888ff0406) (w 0xd1c08683bd143e 0x288c33c87130492 0x23fc50f82030076 0x1c8c01887270b22)) (q (w 0x248c1f083d907ae 0xe34507418f87c6 0x2bdc56283010256 0x63c07e81d10f4e) (w 0x37c451086790e26 0x80c01d8a2307ae 0x1c9c2c888ff143e 0xd5a095c7230062))))))) (q (q (q (q (q (q (w 0x181a030c0fd00c2 0xd643fd8883191e 0x38dc095803b1446 0x9fc6f88a210e26) (w 0x40422b857a831f 0x1c8c01888ff031e 0x1d344e3418f955a 0xdd45108e370606)) (q (w 0x4042bd8a0f0c26 0xec511896d01fa 0x1c8c018827f11fe 0x4ea124c18f0256) (w 0xd2c6b9839d0886 0x17ac15582811246 0x1ffc39481bb14ee 0x5e429b8133062a))) (q (q (w 0x2c4c46f89ff021a 0x1ff4033806d0f5a 0xec4b6835906ae 0x164447f8a1f0406) (w 0x1c8c018827f0e4e 0x436124818f0256 0x1acc1ae86e50cc1 0xa0c42986cd0f0a)) (q (w 0x1574256888b050e 0x173c38a82e718d6 0x110c2b48635141e 0x52c32c86530be2) (w 0x4341138e370d42 0x1c9c2c8812b0492 0x287c101803b1446 0x1c8c01888ff04fe)))) (q (q (q (w 0x15a40a885ce821b 0x1a844b686590e4e 0xc447f86190296 0x43413f8a1f0e46) (w 0x4ee00681508257 0xc447f861912da 0x5460868a1f0e46 0x63e10c830d0e51)) (q (w 0x63c30786290051 0x1f445378d111286 0x89c0a889ff06de 0x52c4e382590256) (w 0x9fc0868619071e 0xc447f803b1446 0x23a014ca1f0e46 0x4ae014810d851a))) (q (q (w 0x4ac1eb838d1559 0x1d4c44182b08297 0xd6c33b82170ff6 0x1c4c4ff8033006e) (w 0x288408d824f0c6e 0xce42ab803b1446 0xa40478e5b138e 0x4ac0a58aad05ca)) (q (w 0xa404780f7044e 0x29bc5e682c68067 0x341c1ac811b8fea 0x184c30786090af6) (w 0x4ac19c814b0066 0xec511871f044e 0xa40478e5b138e 0xce391803111fe))))) (q (q (q (q (w 0xec511871f0235 0xa40478e5b138e 0x46e391803111fe 0xd72095c45105b1) (w 0xe342bd87130236 0xc472d89c70672 0x183c68386130e46 0xcc0958a210c12)) (q (w 0x23c1468029011e 0x1b0c0c240338052 0xca4118803f807e 0x396c01d863d057e) (w 0x2d3c62f86a7051a 0xcc3a98029011e 0x46c2a581aa8257 0x15ec1e5835d0e02))) (q (q (w 0xc44b682ab0502 0x396c4e383390e46 0x2884389803b0c7a 0x1d5c014808f051a) (w 0xcc3a986a90d4e 0x87c01f87008297 0xafc194812b000e 0x18f43a986a70296)) (q (w 0xcc1468e5b0076 0x362439d8029011e 0xa4047803301ee 0x185430681c0800f) (w 0x29cc1f189431246 0x271c01d8a230e3e 0x16ac014808f1cb6 0xc447f8007141e)))) (q (q (q (w 0xf5c5568a1f0e46 0xce014808f051a 0x19441f784590b9d 0x1cf406487271b4e) (w 0x1ca201fc6a10dea 0x13c416c8d37052e 0x642b540c989ea 0x2c4c0bf81b91ae6)) (q (w 0x50409b84990f6e 0xee42e787fd0f4e 0x1c9c38a8a6905ce 0x3ec2d58203051a) (w 0x1c8c01888ff143e 0x341a07bc63f141e 0x3dc49184650c1a 0xfc69885f10192))) (q (q (w 0x396c4e387230062 0xcc0038029011e 0x1e9c58983d2807f 0x40453482e70ffa) (w 0x18346838503051a 0x271c1018a250c2a 0x16ac014808f1cb6 0xc447f8007141e)) (q (w 0x28840198a1f0e46 0x10ba064c5f1007e 0x394405f8097098a 0x5fc0dc8d130eee) (w 0x4dc24c87b71626 0x1ff440987a70282 0x29a417383b90b9e 0x248c07d828d0e4e)))))) (q (q (q (q (q (w 0x277c51285f10192 0x23c72d89c70406 0xc447f85ab0052 0x1c440198a1f0e46) (w 0x1c507803f1442 0x46c3118d06807f 0x29cc53486a71286 0x1c7c1468a850672)) (q (w 0xa40478e5b138e 0x283c2d5803b1446 0x1c8c01888ff000e 0x1e01f8033143e) (w 0xa638a81010391 0x17c019c0450945 0x11612084b2807f 0x12ca04bc2a9011d))) (q (q (w 0xed2064c4f709e6 0x3de609837d1a82 0xc5a03cc079011d 0x396207dc22f0d92) (w 0x17a428f8d7909de 0x12fa08dc9710df6 0xc4c2c785310a3e 0x11bc31086251cb2)) (q (w 0x102c1c186ef16fe 0x96438d850912e2 0x4cc500888b1006 0x6c09e89011572) (w 0x4ae40182591a0a 0x288a0a0c6a71cb1 0xde438f8dd70076 0xe5413282ae8297)))) (q (q (q (w 0x30e14982ed0186 0x24f404e807f018d 0xe540ad8155061e 0xabc16a80c317ce) (w 0x253424f8351044a 0xe8c07383ff0ec2 0xd1417183c511a2 0x5460d782ed06f2)) (q (w 0xed404e802b1a91 0x5841a083511136 0x5bc08e83950766 0xae20d82ed0476) (w 0x184403580cd0209 0x18a428e81d880d7 0xac3b3890a819b 0x5445a888cd02ea))) (q (q (w 0x7840fe81f3040a 0x416480802b835e 0x63404f80e3034d 0x71c15440e38576) (w 0x54604582e3065a 0xac1a281e71289 0x9f44924161820a 0xbec0aa8161114a)) (q (w 0xb8c01581af02a2 0x7c20a8c10507da 0x62c4f983930186 0x48411f808504c2) (w 0xb8c1a281e105da 0x22a40f7893c830b 0x554088840e831b 0xfb41a28185031a))))) (q (q (q (q (w 0x54608281af02a2 0x35520c2c3451289 0xb545f3839517da 0x39c04e80e300fe) (w 0x55449288e1114a 0xd140d782ed02b6 0x5840c281ef05c6 0x784015810502a2)) (q (w 0x62c073892480ff 0xe641d58279008e 0xb8c0a8816100fe 0xae0f0802b020a) (w 0x284000806b1421 0x28d472c8a1f0082 0x47431483a10c4e 0x251420d8d9d0c46))) (q (q (w 0xbb4492897111c2 0x80c0ff817303c2 0x11e01581f503d6 0xdcc0588361018d) (w 0xbb41c88d5f04f2 0x177c04e812702ca 0x40668a1080d7 0xe5411d8a350082)) (q (w 0x49c20d82ed00d6 0x59c50f85df013a 0xa4c061828e8003 0x25142ef841b0002) (w 0x27fa000c92511c2 0x402340418206 0x7fc10181eb03ea 0x2402000c1e10056)))) (q (q (q (w 0xae5a8894503d6 0x28d2023c15f02ce 0xec101806b8092 0x6da03fc001008e) (w 0x72c03f890b0ece 0x401d83790056 0xda412b87c480ff 0x106413482af06ce)) (q (w 0xb8c02683a301ce 0x784176807f068a 0xd60238001006a 0x11e0fe81f3121d) (w 0x11c0db81e71249 0xd41bc8173068a 0x5d460a8900808f 0xd601a8047009b))) (q (q (w 0x27c14280d51135 0x24041d98205119a 0xac1da81e10352 0x49c06a4047855e) (w 0x238404f8285114a 0xabc02381ff0406 0x105c6ce8221076a 0x134015841b046a)) (q (w 0x401a81e105da 0xb8c0738224808f 0x5c0f3893c80ff 0x1fc11281210222) (w 0x11c1a282e301ca 0x61768001006a 0x238200bce0d06e1 0x240201ac8cd0406))))))))) (q (q (q (q (q (q (q (q (w 0x712023c1ff040a 0x251203fc1a1022a 0x2761c7894d0ece 0x27e30a860d0155) (w 0x27da055c6130cdd 0x30e60480b184e2 0x2eca063c3270875 0x13dc27a88a5150a)) (q (w 0x1d9445240d588da 0x35421d840901c7 0x6bc21d40e590f2 0x31c5a789828207) (w 0x5da063c0d50876 0x256c52f88b30476 0x21f410e816d105e 0x218421d84430076))) (q (q (w 0x41608180e501aa 0x21d4082876113ed 0x229406388650036 0x1d8443a40c781ca) (w 0x41607288a50036 0x22a40348b4f12c9 0x338c02b82a30666 0x23c06a81030442)) (q (w 0x10ec0828983018e 0x21ec0a283f28223 0x3945a78e5b10ca 0x31c04780d50206) (w 0x4144c1803b10fa 0x229410181110876 0x38c43a40c78206 0x110467180c71b4e)))) (q (q (q (w 0x76c00d8878818f 0x39630c88a481ab 0x10544308865081a 0x21e406181af018e) (w 0x23c06a8869009e 0x185418240d590ea 0x13643538e390ea6 0x374146873b0c4a)) (q (w 0xae422083271306 0x35443a82c30446 0x21d206ac87506fe 0x2e0406f41038036) (w 0x37e0818879114a 0x135c1e080c30fcd 0x21d406a84d3099a 0x1c7c4f740c381be))) (q (q (w 0x9644308339177a 0x23c1f485730b1e 0x31c2208ded0b86 0x6f4434843f087a) (w 0x37c1e0827111b6 0x134c266887509ae 0x17c421a410381aa 0x4041778c690f4e)) (q (w 0x41610184470b5e 0x1c7c53986271279 0x10340478e5b10f6 0xf0413888db037a) (w 0x134c266887509ae 0x21a406185af01aa 0x2184081889b01be 0x21d406384411596))))) (q (q (q (q (w 0x21a402780e48187 0xa3404786011136 0x133426b80df0782 0x21d406180d509a6) (w 0x356390814a8187 0x2cfa06fc01b000d 0x11c01a40e584e6 0x11e38d8a80806b)) (q (w 0x60a057c209015d 0x1c5421541038b36 0x4562d3812e8223 0x90a08ec7150549) (w 0x166c0a641218b82 0x45e2d78116824f 0xc1a066c1290199 0x1c7c0be412f8e2a))) (q (q (w 0x1ce10580728297 0x23a0a6c3b1011d 0xe9c0474151865e 0x56e199808e82ab) (w 0x23a0b0c329011d 0x22c04741658532 0x246048808e8117 0x23a042c085011d)) (q (w 0x1d404740818102 0x59e11f808e80eb 0x23a0bbc3a5011d 0x9b4047417d84ca) (w 0x61611e808e8307 0x23a0c5c297011d 0x10c047418d8522 0x23e153808e8087)))) (q (q (q (w 0x9da0d3c27f04f5 0x9fc13c41a984fe 0x6be13f824c8357 0xcd20dbc27f0495) (w 0x9fc18441bb84fe 0x70613f85ea837b 0x2c20e2c27f0615 0x31c56540b18186)) (q (w 0x2c605888750882 0x492061c05f1485 0x2c2063c2ed05c6 0x55439440b181c6) (w 0x4960bb8bfc81c7 0x9d20e3c15b0845 0x260c1eb831114d2 0x21b431941c98f0a))) (q (q (w 0x138c2748d73158a 0x16ac1eb85f90372 0xf3c313894c83b3 0x2fc21741db8aae) (w 0x26600c83d70132 0x76404c82cf085d 0x2f543c681db039a 0x6e40da801901ae)) (q (w 0x5fc0bc80390bfa 0x1ee40e4892d10ce 0xf5c0b9881b0f5e 0x1bc42b140998b56) (w 0x7400f80190ff2 0x1bb41db40198e2a 0x1c5468d855f0de2 0x584140401d845e)))))) (q (q (q (q (q (w 0x260c67c401f82a2 0x2efc0618b70817f 0x17c405f40c38d0a 0x274c1f28a5107ae) (w 0x30c6398a4505e6 0x3d41ec83e10fa6 0x35e14e81091492 0x20f42818d0d017d)) (q (w 0x29441eb8107125a 0x291417989d307ca 0xf843e980c318e6 0x42452480f507b2) (w 0x1a7c45e40bf853a 0x2fc685884f1106 0x1a14223871501ae 0x107444a83e107ca))) (q (q (w 0x149c01e40bf853a 0x383c41580bf097a 0x31cc4178685088e 0xf641f087d30186) (w 0xa740848a4901ea 0x29241ec80c3007e 0x42407a8685088e 0xfe41787d3053a)) (q (w 0x1f4c02f80330515 0x51c1ad4033905e 0x141419d893b1746 0x129c2518d010a4e) (w 0x8bc2238715062e 0x4243bb8e0f0d0a 0x1a7a02fc29d01ea 0x279c45e8481097a)))) (q (q (q (w 0xd6c3fd815d1106 0x111c38a82ad0676 0x1e2a05fc685045e 0x18d434c86730d7a) (w 0x29445bc88bd1a1a 0x260c3fd815d1106 0x35e342822f088e 0x57c17c81d701c1)) (q (w 0x274c0a98263066e 0x291406b86cb06b6 0x130c239850d033a 0x24b438a80310a06) (w 0x1e7c3d887bd020e 0x944237876f0f92 0x383c41580bf0186 0x1a14019841d112a))) (q (q (w 0x1f4c01f8447045e 0x292414e80f50212 0x2e5a05fc17311da 0x220c42787fb0d0e) (w 0x2fc5d1803d1166 0x383c4158715093a 0x1a14019805f053a 0x20bc01f8447045e)) (q (w 0x5cc4768a490fa6 0x220c746835a807b 0x156c429884f0f0a 0x454291893b1746) (w 0xcc707803d0942 0x5cc476882f007e 0x8bc22387151492 0xce14e81090d0a))))) (q (q (q (q (w 0x12e201ec3e51b91 0x118c32c403f8122 0x2e2447d405f8d46 0x30e3108e58817f) (w 0x35e3a385b50f31 0x396406b884d146d 0x287c50086250c42 0x16c42d285b71422)) (q (w 0x3863128e5881af 0x2b6402480f58c42 0x35c4808591023e 0x3a60d280e88213) (w 0x1544074801f0dad 0x116c27b81570162 0x14c424584bb021e 0x3a6048897109de))) (q (q (w 0x2c431083c30625 0x90401f410f92e2 0x25c408786210786 0x240408485a901d2) (w 0x3962087c59101ae 0x122c310803f0a5a 0x24042c880e9021e 0xfe08485a901ae)) (q (w 0x21c22d858d0089 0x28b2022c62102ae 0x1f5c44682b31222 0x2512043c2590cfa) (w 0xffa087c6270816 0x1d8c191842f0bb6 0x189c0878a53002e 0x24044b8812111c2)))) (q (q (q (w 0x12245178087102e 0x2014480804508de 0x1224517846f010e 0x21e2358798802f) (w 0x5e4b880171392 0x15c40ee820b0799 0x714073410f82d2 0x1ce105807301a6)) (q (w 0x43c03980a70169 0x116c27c80b100aa 0x1bfc28f80c90966 0x189c189858f18f2) (w 0x3842988045002e 0x16444b8803f0c42 0x16a406b89010e46 0x29c0d440178212))) (q (q (w 0x46c0648971010e 0xc4c2c78c790a3e 0x3a4022853112e2 0x122404381a6807f) (w 0x25c4074803f0916 0x4242d4801701ea 0x5e06b89010b22 0x240450f8dcd0f31)) (q (w 0x8450085ad1422 0x164455b80d7002e 0x860a68aba802f 0x22201fcb331469) (w 0x320c72c40458d66 0x1d8c51b862500ab 0x287c3108a3500e7 0x21e24c8bef04de))))))) (q (q (q (q (q (q (w 0x18843cc884d1cb1 0x2fbc03540898c4a 0x28045f78a350112 0x1d8c51a4087810e) (w 0x398205ac03b0113 0x13c43ac40c98d72 0x2d40648a3681a7 0x280431086251cb2)) (q (w 0xec51a85a90b5a 0x4c205ac0871422 0x25c471c85310d4e 0x2bdc3ec80e10e76) (w 0x25143b18a370256 0x1884517867d0c4e 0xbc471c40c99402 0x25c41718763146e))) (q (q (w 0x303206bc9c901ea 0x12cc516846f0436 0x1bec2a8851f1596 0x1f7451640e192e2) (w 0x1bf47428acb0fea 0x11bc3ae82fd066e 0x384684858f0356 0x1d4c05b84f50d66)) (q (w 0x24940838a2f1c72 0x3d429886a7014e 0x19f438b873b02be 0x35c3b18a37145e) (w 0x16b450080c91392 0x5c49285910b52 0xfc05a80871422 0x1d8c0108a34810f)))) (q (q (q (w 0x189c50f801b146e 0x864a280870b22 0x124039c62100e5 0x1245f78a348093) (w 0x2d629a80ca8093 0x1c7c064c03b145d 0x29bc0238385146a 0x1f6420583390fea)) (q (w 0x11e099815f1392 0x12ec02584f90195 0x14cc265815b011e 0x24407a8193041e) (w 0x28d42d68a010197 0x72c0438591194e 0x24940108a11008e 0x28da023c049002e))) (q (q (w 0x3d418c87631cc6 0x2724500840b05a2 0x11c59381770b5a 0x79c0438715020e) (w 0x284400b89250042 0x56c04b40478092 0x55c1b58167041e 0x16b450080910196)) (q (w 0x5c2c883df146a 0x12450880210396 0x5e0238087031a 0x190c51a8b270e5d) (w 0x284400b8a1f0b52 0x2ada00bc0870092 0x24042c88a010b6e 0x213407a4021802e))))) (q (q (q (q (w 0x28dc5c08088808f 0xfa010c021008e 0x24040108a1f0b4a 0x16c401f4021802e) (w 0x5c48080211422 0x23c1a5801e802f 0x2a9200fc177024a 0x9c4f3402188b2)) (q (w 0x5f4140403f845e 0xbfc16a834b0736 0x1260a88096808f 0x2dea043c14d0e51) (w 0x9640d684c50582 0x1fd2044c04f0672 0x5243bb80891b0e 0xce4097829507aa))) (q (q (w 0x19fc00b8a3113c6 0x14f401d8a2f08ea 0x28045f78a1104a6 0x2722043c08717d6) (w 0x28ca043c0871b06 0x22618f8d01098a 0x1ae2bb808700d5 0x364c19e8eb315c5)) (q (w 0x157c34e85f50e92 0x2c7c4418b130c0e 0x113c3fa87fb0ffa 0x8bc5858359089a) (w 0x14f438e86370cf2 0x3b2a043c04f0e1a 0x1c740a1847d0cce 0x18943108054811f)))) (q (q (q (w 0x1b3425780d280ab 0x1ae43108e590d4e 0x1424065c62512e2 0x315a069c763146e) (w 0x1a8425786c10556 0x12d206bcdf112e2 0xd240b284bb0b0e 0x35c29884590826)) (q (w 0x19f40ef87991556 0x34c517867b1402 0x1d8c51b850900e6 0xb7427880a680e7) (w 0x1cec3538e390ea6 0x30a06bc0c301a7 0x2494312897108d6 0x1a7c1228a008187))) (q (q (w 0x29c20e88950a62 0x28441eb82ab119e 0x136c64186a715f6 0x120c4f686211cb2) (w 0x249406189c90672 0x189439d897113c6 0x297c45a87851012 0x1c944558b1f115a)) (q (w 0x18dc00b87090e2e 0x28dc28480cb145e 0x3740a087528187 0x41c19b82e70be2) (w 0x18f406183e31d0a 0x2844312873b145a 0x22b445a878500aa 0x32c51787170e4a)))))) (q (q (q (q (q (w 0x5c3848a370a12 0x249436082aa8187 0x1a846f88023095e 0x22b43c28ac50186) (w 0x25c43848725116a 0x32c5178717002e 0x28dc28480551422 0x28dc284862501ae)) (q (w 0x8e4b880730ec6 0x91439a840505ad 0x188400840558c6e 0x8a039c6251906) (w 0x5405840238ece 0x26a005c00b0022 0xdc0db401184be 0x1a940a886d6802b))) (q (q (w 0x28742fd890c806f 0x291c0b689d48187 0x35e09e89488197 0x1e603c80850161) (w 0x152035c06b143d 0x5dc75440559a52 0x376353800a810b 0x2a070c6230015)) (q (w 0x3c05840b38166 0x2a004c0130012 0x1cec31286210302 0x4e310800a801f) (w 0x2434073c46b0c4a 0x4f421b40e991ea 0x1ae035890081eb 0x4a084c4531555)))) (q (q (q (w 0x2c2009c62501a6 0x1d404081c30342 0x56c5ca86110142 0x7c0b1807880eb) (w 0x2cc06740798306 0x2a040c209172a 0x56c5ca80810a5e 0x2ce11785068103)) (q (w 0x1e2040c2090101 0x1af452240798012 0x2bec33b82ab095e 0x236c50580d38d4e) (w 0x18940078621147e 0x236a087c0091556 0x18943108a3f01a6 0x11fa069c0091556))) (q (q (w 0x188406e41159906 0x17c406ec625150a 0x5ea08fc3bb0237 0x291c071826b0e3e) (w 0x2e0450e8b370076 0x15bc696890c8243 0x47c3b28c090242 0x9c459411f8236)) (q (w 0x4545284027845e 0x1a8409141218eca 0x2bdc562863b0e2a 0xe2c20687a7147e) (w 0x48e08082031416 0x48c007c009001d 0x1d94528811f148a 0x286c2fe892d07a2))))) (q (q (q (q (w 0x12a451f41238242 0x48c0738aab13a6 0x286c2fe8101125a 0x294408f85f10242) (w 0x2c2091c0090eca 0xd346b4811300e6 0x15dc50d85490b7a 0x242c3b28a510be2)) (q (w 0x1ad457d40738246 0x11fc50584470066 0x43c555800f147e 0x47c2f885770c5a) (w 0x48c485876514a2 0xce03985fd125a 0x1d942f880dd148d 0x2872039c0330076))) (q (q (w 0x43e2f88b8101ba 0x1bd46d380150ca1 0x43c01940159a62 0x1a8400a410f8eca) (w 0x2b8468088a2802b 0x18bc25284730fd2 0x1f5c4198593063a 0x5fc3d387ab15ee)) (q (w 0x1c9c062867f00da 0xfe448682030b56 0x17cc08d89f9149a 0x1bc42fb40c58bf2) (w 0x44e33c822f0a56 0x1cc0878be90189 0xce08f87650066 0x1034516407383a6)))) (q (q (q (w 0x1c7c53940c5802a 0x1bd43528044821f 0x3acc32a86590cc2 0xd7422186e50dde) (w 0x1e9457b897b163e 0x89c114822d0f4e 0x189c015835702fe 0x19fc51687290382)) (q (w 0x16fc500840d00da 0x28dc1f287150e4e 0x28bc4f18a31002e 0x2448082130076) (w 0x2514087836c808b 0x5c022811f8c4e 0x46c480803b145e 0x1165f4803300e6))) (q (q (w 0x28b43a986f50efd 0x2804062840d0d52 0x11451a40739812 0x103451f40338066) (w 0x31618c833e808b 0x46e459806d1851 0x48e2a0853f08f1 0x18e224806312cd)) (q (w 0x496308860b0015 0x33c27e81bf078d 0x1a9c29a81c70da2 0x1894310820d11b6) (w 0x4cc02b815b0c4e 0x3cc177817f11ca 0x1d941738a510f4e 0x3e40908a1b0baa)))))))) (q (q (q (q (q (q (w 0x80c019892d07c6 0x33e5058a351216 0x28fc04c88531ac5 0x286c5558afb0202) (w 0x4543108d0d11b6 0xcc3b28a510c4a 0x282c51a820313ea 0x76a04cc90b019e)) (q (w 0x1ed40dc40cf81ea 0x18cc29280c102e2 0x189c4a68c931ca2 0xbbc0bf80390032) (w 0x1c5408e82e70f4e 0x1d9452881151436 0x292401983e301f2 0xe624c820313ea))) (q (q (w 0x3e3b2800f14a1 0x242c04c8039125a 0x4841e84039946a 0x28d448580390133) (w 0x8b40cd8b668073 0x1ecc1ab81b50372 0x5fc3d38af701b2 0xd2c17f40c181f2)) (q (w 0x14dc6f887ff060a 0x73476b40d98012 0x1ff43db81b50332 0x1ddc06c8a3f181a) (w 0x274c313894d1926 0x33c09988e500b6 0x3314177820102fe 0xb9c40987a70716)))) (q (q (q (w 0x6f452881151436 0x292401983e30eca 0x28d40fb803913ea 0x264485892d01f2) (w 0x11202dca351216 0x4546868a1b1556 0x282c3b28a510c4a 0x16c01c8a351216)) (q (w 0xe651a805b001e 0xaaa022c0090501 0x24157405b8012 0x33e00482d48133) (w 0xed206cc00905e1 0x243a640f38012 0x4ae004813a81eb 0x12ba097c0090a8d))) (q (q (w 0x2407b41318012 0x39e00480e681ef 0x3a200fc009003d 0x2402340e98012) (w 0x260048012808f 0x148c58980110705 0xb9c31987fd1006 0x1c7c19c811d0222)) (q (w 0x462d381070e2a 0x42009c29d147d 0x2924313894d0816 0xcc50583e303fa) (w 0x28d449681211436 0x28c05a4011948a 0x214023820f02a2 0x28d2042c15f02ee))))) (q (q (q (q (w 0x22c29c40a38242 0xdc0c2809709e2 0xefa01bc1511556 0x13b4659808b8a46) (w 0x6d40dc8ccd0336 0x213c3dc88331106 0x358c223867710a6 0x189c4a68037147e)) (q (w 0x169c4fa87470c4a 0x11c1648a351416 0xf8c1dd815f02ee 0x41c38a81fd148a) (w 0x274c51a80a31436 0xcc01c892d0022 0x140db8658806f 0xd2c27a82fd0356))) (q (q (w 0xe40678045192e 0x3252022caab0d42 0x18ca04bc0d109e2 0x62404b40b58a52) (w 0x14424a4097830e 0x1bf437d858f0eba 0x13d42788657016e 0x18940af86210016)) (q (w 0x1466f88aab0d42 0x195c05b875d01e1 0x25c64a84f509e2 0xb9405a88e500a2) (w 0xe7c02282e105d6 0x18943508aab1be2 0x444e9815f03fa 0xfc51f811d0072)))) (q (q (q (w 0x169c0198037148a 0x41c1f18a351416 0xeec49680a31436 0x3146024011946a) (w 0x286c23f84030e2a 0x4408a86b91c8a 0xeec4968a3503fa 0x5dc03c4037946a)) (q (w 0x4401c803713a6 0x41c2d38012806f 0x24b408a8a1b0212 0xdc0088a351416) (w 0xc92008ca350776 0x1f843f68771012a 0x97c21782cf056a 0xe1c2058199032e))) (q (q (w 0xce4669871f07c6 0x204c0da81b90027 0x1ff457b8a6f0f6e 0x286c08387d90fea) (w 0x29244fa80330242 0xde49681fd07c6 0x1884025808511b5 0xdc4e9801f0c4a)) (q (w 0x17040488627129a 0x28d452280390022 0x23417281ba803f 0x841a48df10826) (w 0x1dd418d8b708043 0x6640cb889318e6 0x6d40dc82db0d3e 0x1f5c44187b70c0e)))))) (q (q (q (w 0x9c3fd87fd089e 0x28fc1178679181a 0x1cec35380a70042 0xf8c52489f50e8e) (w 0xeec38a810709b6 0x346446d81211436 0x189c3128621129a 0xcc52281fd003e)) (q (w 0xe400885c1125a 0x346410a401f946a 0x33ec67686210df6 0xe4008801f0912) (w 0x2c7c41880548023 0x21ac4378ac514be 0x29c290863310da 0x2bec353844700b6))) (w 0x236c38f8a3f09b6 0x18844e980d31556 0x1cec31280e71a1a 0x7e3b289f514a2)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12281348129),(1,16979255381),(3,139104932773974),(4,16980303924),(5,14631420108),(6,15369674953),(7,9150553444991277924449),(8,1117010915557834805),(9,29233489506420669334359497256067024318846178910221),(10,9335083946569523175465),(11,786521),(12,1866192151478474986872263139205125),(13,2072663),(14,2190757759251323307425931385446420),(15,2765585073541882870293642307304905702992584736),(17,121),(20,217903138801741746367543582742),(21,10604445729),(24,117658012811350),(25,118205553811509),(26,10201727009),(29,2040039),(30,1387177408398270484),(32,64684910501922991736430617),(33,136901613223976),(35,828762948294066216),(36,828757450198941736),(38,10470228001),(39,8322211925),(41,591788537418144567137638875270),(44,846777896961876020),(45,139100905914525),(46,485940834323382555624576922151641522872345),(47,125908377247908),(48,217895582757060687011158106117),(49,3579051196402100281349),(53,14362083352),(55,138548733771828),(56,117108525670452),(57,5132066190362289347784151084113945),(58,527424420087501509101635117096),(61,139104865665144),(62,2535519104199723463555937063870484),(63,66497856775239681491230772),(64,8043496574799511093288),(67,144296839433664913013340230195304942870548),(68,1000349247847516409075345989670),(69,812120101642985617424204243012),(71,255042247670922645007635742727),(73,16644751480),(76,103915527053364),(77,56494542842844045061542538519756570630),(78,100615917568030),(79,9335047910076594757686),(82,8117504253867792375965),(83,137454792868015),(84,136903492632648),(85,1139532215585316948),(86,1540295949653041219),(87,7564070381167729320071),(88,9798992004),(89,8458022326779689468425633375100969),(90,106389051208817216156074001),(92,250090486997141690403250184197),(93,76473007694823683738017956),(94,3434472669206327475006964134113043764199104516),(95,7379409281793667956759),(96,649846959939390548634513842311206539354088266737444323336),(97,623990696393653794982947364905),(99,959370087005102132),(100,16710942816),(101,623991299749632836744430034969),(102,7859029134062818263173),(103,12819292332),(106,14362271799),(107,8486213898726302490647),(108,1139514621923090484),(109,583943817470738052515207732173487128944665),(110,16980345047),(111,16980582614),(112,13826097311),(113,16711606312),(114,954873082366664793),(115,139102650818717),(116,7932807100407810015256),(118,138552828133473),(121,783720903834050612),(122,139100905988253),(123,62870046294222966287826996),(125,250085953045702788528489005064),(127,2048741269480584727788373781192724),(129,99135754568063921825587208),(130,5131707151780999972821623965425686),(133,139103590645924),(134,16710533160),(135,31133086864869882583048217),(137,255046176716743406344040947732),(138,1139547059596730488),(139,10330559527381406785553),(140,14362320982),(141,17115859187000273001780137285059289108),(143,5050852336659540675383425686110233),(144,1117010919383040097),(145,32040334631918460255920197),(146,121510330744989),(147,255046177048793809618980880415),(149,139103590490164),(150,257522661258232982507327135769),(151,12819341489),(152,139104194756797),(154,14647012049144898576388),(156,287228688692211925017509961747),(165,255042247154292218702101422087),(170,136901614297128),(172,8783169758512061568340150718996521),(173,11879456808),(181,963857191877664901),(182,3800421132487614603289),(183,1121500773101920308),(186,85772108308513),(197,101716705189928),(199,76473745600614878980382772),(200,4280036485001132613657),(202,30528623810939681727782920),(207,1121515618522071112),(209,9187442435589269807188),(213,1035923583015108649),(215,1026915284114505769),(216,124824837894019089818902550),(217,1035880694544670759),(219,774709854475821097),(221,797232803100098601),(224,833265996822650921),(231,99139185689483229163495449),(232,84628054238694337497210885),(234,819740898182479925),(241,11363649258601207734313),(242,28320028682343657189770624113516424199377566875652),(244,139101979672721),(252,9298190405637694103591),(253,114912857423888),(259,421967749342211455522458759613479662010372),(264,954848893110493205),(265,684599925623136277),(268,1139536614034833596),(270,99135717629532080812924953),(274,828762946817654836),(281,828760198978109492),(283,419247151880939454853230208444748456411142),(284,255046177048816334215395442708),(285,136901614297140),(290,13134568225872584286281),(291,125905692565556),(307,160630559239959010684460686725998973337622),(309,9298113876332685008950),(313,954873078675611673),(322,56825417196149820548546612),(330,255042247670882120309248696342),(333,139103590383780),(334,30528623955072463600427028),(335,7181353014),(336,217903743264651543786324959254),(347,138551150108828),(350,1139547057448484916),(354,3247018808625449869320),(361,108202661339699891323461673),(369,101717107744820),(371,126033911292098154500366356),(372,35667259745789626152296489),(374,12282388532),(378,2109588500407897883215809248133128),(379,1207024624592855044),(386,851282595698409525),(392,139100905775156),(398,1387137825308483604),(400,567607605159135185196445648264706773909510),(417,255046176679795866753950859272),(420,125907840344228),(424,828760199582089268),(427,217895582757038166813528195080),(428,1387141674136010772),(433,3246865667546287382536),(445,9187437916044307701812),(448,1396149973036613654),(452,10330573038178409824273),(455,16711606324),(470,702645110458195989),(471,16980295833),(476,287231408812208562625474404374),(477,138555109081185),(487,1139547059529613432),(495,136903694426164),(499,136903694671924),(501,623988277066311086771828523061),(504,1121512867729973332),(505,31133049917325893372657672),(507,959370087072161844),(511,138546787024920),(515,31133049917337438513209366),(518,3726625148993387438105),(520,564561109960881122918252380185),(521,125907840344240),(530,116556286443604),(536,1491011),(540,16644022392),(554,54504919585414888494128210767748595716),(563,1031444175731146949),(564,954875284611965060),(568,130855776682129),(575,136353871921272),(582,136347495702615),(585,138552828133500),(587,1035945575865442438),(610,1819512527802261548),(611,14499438108649850052614),(649,125909249663172),(651,10330793722806488186900),(652,12214837302),(686,12544200349672429617172),(691,13023838213587014688797),(714,60450091442404039577640985),(715,1139532216055480348),(720,1906517999721711573969727810007613245279563958229842255897),(742,139103657705574),(747,89464348038147043164749831),(750,257518126310462718574099349521),(759,10330568541176254898196),(780,8412152194057900466201),(781,138553297895580),(789,125358553669749),(796,125909249663177),(806,12618036865563303231561),(817,217903743264651545985482432532),(883,1819512527668027438),(885,3247018808627060711455),(919,136902688047257),(955,1823994134176776196),(957,1842008532686258180),(962,3547445),(982,3514649),(983,3547417),(987,3514653),(988,3547421),(1003,3481897),(1004,1387155418165714973),(1005,3547433),(1007,14352044320389790793794),(1028,3547447),(1029,26598397344524330000916488),(1049,3481929),(1094,3481959),(1120,6715317487940734992405),(1142,548888),(1216,13691510880),(1231,31133566511758590756855849),(1256,11363649245956354228265),(1267,107598198429891477224464425),(1317,10920940921525658525704),(1328,26599578080260235085398024),(1333,3383639),(1335,3383607),(1338,55010736870343955689414681),(1354,1067469668241670228),(1358,977347095474798616),(1365,16980418780),(1366,16980345020),(1378,3416405),(1389,15348087403687419478024),(1403,3416373),(1405,139101979771037),(1410,272378244514564321168350298134),(1417,3514709),(1423,3383655),(1433,2039897),(1437,9187433413538822389784),(1441,138552692973652),(1447,16711852233),(1448,86871619936289),(1456,103064763441275221303656456),(1462,3514711),(1463,15436062822),(1470,138548666441752),(1472,16711868629),(1483,102762421323925919114084425),(1494,8412616117598292582454),(1498,11474406286437831090198),(1504,67963718123630520544414784668303507460),(1510,11437512780695877181465),(1521,89464237222577360865640473),(1524,16711868569),(1527,16711852185),(1537,1139540462392541341),(1538,15973589168),(1540,16711868617),(1542,11363649242107258052628),(1544,1130507972356915350),(1575,13208332683068834390054),(1579,121510263619740),(1580,9298185943824139460677),(1588,227807566732794247322431307796),(1589,227807566732794247322431291400),(1592,136903627808952),(1594,10921224683490514436137),(1600,7424248315671788772765056908181550),(1601,16980287693),(1603,7674633752569565028492),(1605,16778649759),(1621,8052809885671217246535492279984153),(1630,812120101089506725772176728089),(1637,138552894521374),(1647,812120101089506725772310945817),(1653,2109588490735310581555671108583432),(1659,138551887667272),(1663,8782753830911025701930268279209992),(1682,12618036865012607426579),(1708,126456051982423),(1710,15301845092),(1712,13422796872),(1713,102762421346446116274118676),(1717,3579051193653321211926),(1719,10201571352),(1741,108207678930658481849253958),(1750,1121513969188143256),(1786,1022438075987951764),(1812,31133418915280303409061913),(1816,1121515609998917656),(1826,16980435134),(1842,9335047910074916995096),(1845,108203214782563847118413862),(1846,139103590547632),(1858,1387155418031472669),(1861,11437373172956055117849),(1867,93695551328666361425813529),(1881,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7a010c1211435 0x7cc01087150b4e 0x440198627129a 0x7e51a8a0b148a) (w 0x7c51a800f0021 0x2bec0978c04801f 0xeec35c8e4508fe 0x3e0078a350022)) (q (w 0x337a008cb610ab9 0x2b14419855f0246 0x1b400887a70f56 0x214c3c287d88023) (w 0x861738ada803f 0x9e08083e303ea 0x2f8a01bc3f11389 0xb343d58eb30fae))) (q (q (w 0x33ac0bf80ff0896 0x1b4117811b06ae 0x28b42068a108073 0x11620689ca807f) (w 0x12e3128c830015 0x2712028c1ed0071 0x1444a04045808a 0x14633f89db1426)) (q (w 0x1b0c08b81fb0d99 0x1834173800b0f4e 0x1cc1eb805b0c2a 0x9c49282190d42) (w 0x5c5088a0100da 0x1ce28c89d480ab 0x196203cc62701ad 0x13c427a8e6d0316)))) (q (q (q (w 0x4c4360805b18ae 0x2e0406e82190d42 0x1d94523405b8e52 0x1d94087894e810b) (w 0x1cc04286271686 0xec394815500b6 0x31a202dcb8101ca 0x2854080844700f2)) (q (w 0x80c5028a39139a 0x1c4c09e83b880f3 0x27144a080ab1242 0x1e140f2408d9426) (w 0x24642981371012 0x19dc6b180b9020a 0x24fc4a3894b0296 0x4041018339021e))) (q (q (w 0x25e17b81b8812b 0x91409a87b90f1e 0x1746b5885300d2 0x7546b1802700c6) (w 0x24e404f8919175a 0x25414f89cb1386 0x1e4313808d0202 0x189406e81550862)) (q (w 0xec10185770e52 0x2e40488c6880bb 0x29045268c591ac6 0xce40a581010eca) (w 0x10c40398b430406 0x11a031ccf701ca 0x89c02b81330092 0x316411c8c6b18d2))))) (q (q (q (q (w 0x2d0c08087651482 0x33dc042806302aa 0x80c01d805b00ba 0x302023cb8101ca) (w 0x110c65e808b0a4e 0x20cc43b8659016a 0xd5c3d587af044e 0x2484036867f02fe)) (q (w 0x27f450a89db1282 0x1b9473540498406 0xc7474280bd050e 0x247c06d87fd06b2) (w 0x5fc03689d7140a 0xb9c3d3888b03a2 0x84435980490e2a 0x1a8407383d70262))) (q (q (w 0x394101803b0432 0xa7c313863f1702 0x11c39481c106f2 0x175c04d40498aee) (w 0xb9c3eb85230852 0x1e9c3d58011158a 0x2d0c38a810102fe 0x33dc042806d0cfe)) (q (w 0x7041bc829f0092 0x80c01d85770e52 0x460238b8101ca 0x37431286270119) (w 0x25402289c28093 0x10c403c80490c4e 0x11c5c080e50076 0x11600780330022)))) (q (q (q (w 0x1264fe80511429 0x1ff43c787b7012d 0x19e400e8c0d1956 0x275c5028a03127e) (w 0xb9c033806d0f4e 0x10441f180270032 0x39c14f82110092 0x15dc02283790c4e)) (q (w 0x2e0407282030076 0xcc0078011008e 0x33dc3b280c28033 0x2e0402380110032) (w 0x47a008c033001e 0x28bc50887270b22 0xf9401040198076 0x1543138a370056))) (q (q (w 0x2804109801900da 0x2e0439385911422 0x665c08018803b 0x7400c803f1401) (w 0x3c0198b810022 0x666b7890c8023 0x23aa00ec6210096 0x6e40da80130c4e)) (q (w 0x204c40187fd0f6e 0x5d447482e706ba 0x86473283d70422 0x241c476862501ba) (w 0x23f438a803b120a 0x23d419c801d01ca 0x4e5be872902aa 0x844474801f1ac5)))))) (q (q (q (q (q (w 0x3740aa8e6511ea 0x2df447e87290c4a 0x7447d80131206 0xc6463a86588027) (w 0xd2c0f484f5073a 0x33c182858918ae 0x14a00fc0e70d42 0x19642348005005a)) (q (w 0xb8417282eb03d2 0x1f4c05a88cd003e 0x23a410682e70ace 0x39c1eb81310422) (w 0x23f406e82190d42 0x23ec33f801d01ca 0x2d44393803b120a 0x4c39481c10c4e))) (q (q (w 0xf940f1400596fa 0x56458980e9172e 0x221c442888b0f0a 0xa744f380b3075a) (w 0x4c33f80051206 0xec482890701ca 0x7447e871511f6 0x3c01980111202)) (q (w 0x3c5f4800f1812 0x167c1f182a0800b 0x14049400f8406 0x184c07a8aac8023) (w 0x4400280de8027 0x7e1168060803b 0x28aa010c03111fd 0x1d940354007800e)))) (q (q (q (w 0xb601b88fc804f 0x2c2338df50a25 0x1a018c6230c52 0xce00880050232) (w 0xec00285cd148d 0x20447340378022 0x188c530805700d2 0x253a01fc475028a)) (q (w 0x24bc101803f0dd6 0x101c23a801d146e 0xde0198145006e 0xfe008819f0e4d) (w 0xdc01f80df1439 0x20201bc011000a 0xd43d686230a2e 0x1f43fe804d0056))) (q (q (w 0xf940a28173007a 0x313c12e8324807b 0x22342178389046e 0x201440887a50fea) (w 0x5142628e8b0362 0xfe19c814b08ea 0x15c034808111c1 0x10ba022c62314c2)) (q (w 0x2bdc408835b0596 0x2f34205880314de 0x1fb401f8045128a 0xce40a584c70eee) (w 0x28c407780fd028a 0xfe23a80f9124a 0x1d400586bf08e1 0xac01a862302b6))))) (q (q (q (q (w 0x28bc492803f03c2 0xf407580f90eca 0xcc6ac843102e6 0xf9438780110076) (w 0xd45a78d60806b 0x2d0c50840358022 0xd601b8747006a 0x275201bc59f002d)) (q (w 0xd4008800501be 0x27243b28033006e 0x38c0198037006a 0xf9453a40358022) (w 0x38c01a8033009e 0x119c28940358022 0x1d9406540378016 0x7043948010807b))) (q (q (w 0x5201fc173006a 0x1a843098c0307f6 0x1160068a00802b 0x20943ef85431781) (w 0x20cc6928455103e 0x1eac293852314d6 0x7c0bf82f50f4a 0x1b407c81f70072)) (q (w 0x12d2023c4750cfe 0xcc424b81b70106 0x104c057834908b2 0x1431486230016) (w 0x14dc00880350076 0x2c64180848093 0x4401d86290c46 0x24a400a80848097)))) (q (q (q (w 0x12c4a4813f001e 0xec01a80331472 0x4c042404b8022 0x285402581951252) (w 0x1b401f80110076 0xf8c023404b806a 0x2aac31480ba808f 0x89c4a58a3b0536)) (q (w 0x1d941b18047149a 0xd40258e2900da 0x18a42cb40478066 0x136487892f1556) (w 0xbd40db85210149 0xc402f80eb0252 0x18a423381250016 0x13400a894f0c46))) (q (q (w 0x249a00ac03500da 0xfc00a8a410026 0x1d947148203008e 0xd4025867f08ea) (w 0x440028dad0066 0x274200ac49902e6 0x1f6c3c28a4b1d66 0x22440818c808063)) (q (w 0x227c3738031106e 0x96c07e877b0eee 0xba401c813904aa 0x1c4c11786370686) (w 0x1c74101806d002a 0x12c23a80350cfe 0x29ac05640158066 0x54219821d105a))))))) (q (q (q (q (q (q (w 0xd4019804b0e3a 0x540648010802b 0x4cc67f88908073 0x89c3598b050cbe) (w 0x1bf431a805f0ebe 0x18a401b800b0dea 0x1c744a2841b0c46 0xe423a867f145a)) (q (w 0xcc01a803f00da 0xd403682c5002a 0x2844019803908ea 0x366c3af4037802a) (w 0x4cc0188c111122 0x18dc33f83f3003e 0x94438e847505d2 0x7e1f2806d0686))) (q (q (w 0xc40528837039d 0x19fc07580fd07d6 0x11d4174806d0686 0x10b407d40318e3a) (w 0x14d405081250062 0x7840ff88e1124a 0x320c51b83e5003e 0x106c31186290016)) (q (w 0x126401f80050346 0x5401c8037032a 0x44019803500da 0x7c1628944803f) (w 0x11d401a801500da 0x544f180330072 0x440028dac802b 0x542ab849902e6)))) (q (q (q (w 0x2c6418cf6802b 0x445a786230c52 0x4c67b401f802a 0x7c05f800f123e) (w 0xfc00a8173169e 0x6ea007c0110066 0x1a8c16f86f5014e 0x12420983490c72)) (q (w 0x18a40058531006a 0x7407640138c46 0x2a2007c005001e 0x28440078011002a) (w 0x54500400f801e 0x3c019804f0eca 0x6dc0178500803f 0xd2422c861b05be))) (q (q (w 0x28b435180130826 0x28bc51889e3010e 0x18a4005801f0a62 0x155c01a803b0c46) (w 0x1d941f281010006 0x440078033009e 0xa419087a68007 0xac4a2813f0bde)) (q (w 0xf94080817313c6 0x21a009c04f0eca 0x44c33184331296 0x3240478013045e) (w 0x4041f287650006 0x54007804f0a7a 0x2ccc00880350066 0x18a407040038022))))) (q (q (q (q (w 0xc00e8b7c801f 0x3b2009c01117de 0x14008801301be 0x4e54e87268023) (w 0x14001801100d5 0xd2400540038046 0x2e0018008800b 0x1ba008c00300de)) (q (w 0x460018011075e 0x240118b8114a1 0x294403d80158006 0xc086401d8046) (w 0x32a014c01d003f 0xec0068a0d071e 0x243400a801d000e 0x37c00180290022))) (q (q (w 0x1d94006c015003a 0x560118a350023 0x4450f401d9702 0x43400a4011803a) (w 0x1bc4133401d8006 0x11d412c82950dde 0x15dc013800c8053 0x1d9402240318022)) (q (w 0x74018800d02da 0xec0068b6f0022 0x14640064011802a 0x94251400d8022) (w 0x20b43e880650516 0x341c780148023 0x82407b400d8006 0x2451440158006)))) (q (q (q (w 0x286c3b2804f14a2 0x760118003001a 0xc0068b3b0e51 0x8400483fe804b) (w 0xc3918025009e 0x18e40074025803a 0x963b280248063 0xc006812b1439)) (q (w 0x13c60480068067 0x315a019c01d0066 0xc44085865909ea 0x2a5450e8219031e) (w 0xd6001800d0c7e 0x283201bc44318d5 0x332a01cc0030012 0x1b400481f91016))) (q (q (w 0x9cc101801f0072 0xd40278007001a 0x1b401b40098006 0x19642f888c10406) (w 0x63c08583110086 0x275410c87290d42 0x9cc00489c51386 0x940b9800d0066)) (q (w 0x322a004c003003a 0xc01880f30dea 0x263b28008803b 0x2c2003c04f000d) (w 0x286a012c0770106 0xc11940318046 0xd600182848067 0xbb201bc00300e1)))))) (q (q (q (q (q (w 0xc12340398006 0x10e0018b3a807f 0xe3a022c0030131 0xc1a840478006) (w 0x12e00180d88093 0x5ba026c0030c31 0xc02c404f8006 0x14e001837a80a3)) (q (w 0xf9a02ac0030579 0xc1fb40578006 0x16e001822480b3 0xb8a02ec00307fd) (w 0xc11d405f8006 0x18e00183de80c3 0x1fa032c0030139 0xc00040678006))) (q (q (w 0xe00180c68003 0x28d2034c0231469 0x24035802317d2 0x202a035c0091202) (w 0x5c0b989450056 0x28040368627002f 0x1ac00f82591812 0x8c51a803b145e)) (q (w 0xfc002406f8012 0x251400e86290c46 0x2ed41c040058816 0x9640b68a01000a) (w 0x1c7c0c88925003e 0x514386803b145e 0x287c00680091422 0x8c51a806f000e)))) (q (q (q (w 0x1ac004800d1422 0xf3a002c0091392 0x2492004c493000e 0x2200eca1f0322) (w 0x2c52840098046 0x8c21c8023007f 0x16023800480d7 0x8c21c406b80d6)) (q (w 0x34018800900df 0x6aa002c00500d6 0x1440584009856e 0x1240d7400d80b2) (w 0x1465f788fa8093 0xce00280490065 0x13c1ca80090019 0x2603080390076))) (q (q (w 0x8c006c1150041 0x3a024c05d0036 0xfc514400f9906 0x8c528801b0046) (w 0x7c01fc0690eca 0x1245a78050803f 0x27f4021872e8093 0x122021c03111fa)) (q (w 0x10e03480430eca 0x4e02187230025 0x5629b80250029 0x9600f83230bb9) (w 0x10e00f80050099 0x4c0218b4f0919 0x2d3c51a40438046 0x132021c0230086))))) (q (q (q (q (w 0x6e002801f0036 0x10c500801319ee 0xbc066816a8027 0x14c01b803300b6) (w 0xbe00f80610072 0x284401880df1685 0x4c01889fd1812 0xce037805c8027)) (q (w 0x3401bc76500b9 0x365f78069091a 0x49c010800b006d 0x242c01d890504b2) (w 0x240c48088f511d6 0x36002801f001a 0x3c02e8bef00dd 0x34007805d1ade))) (q (q (w 0xca006c0130046 0x17c0018bef0096 0xc023890a8007 0x132001c00d0046) (w 0x36002801f091a 0x134006803b0079 0x7c00280130043 0x5c01d81b28067)) (q (w 0xcc01bc9c9146a 0xce00f801300da 0x1b4019801b006d 0x7c00180130046) (w 0x7c00280208037 0x28bc0b68a1e8043 0x272451a803b0c4e 0x8c00d800f0042)))) (q (q (q (w 0x3e00f80030026 0x1d940328e29148d 0x7c026800d0076 0x11c02a401b800a) (w 0x287c09f83f28043 0xec0308a2f18e2 0x1b400d8a35128a 0x600f80210002)) (q (w 0x34004c02f0011 0x840b9804d0aee 0x1400f80010836 0x28d43138008801b) (w 0x84000841b001a 0xc0b9800f0046 0xe0a000c01f0026 0xa24378822b040e))) (q (q (w 0x443bb80890c9a 0x2c7c40487db16da 0x5240a78891111e 0x38c401482d308ea) (w 0xc447e80630b22 0x284c33b89db142e 0x8c212871f04b2 0x132001c005003e)) (q (w 0xc002801f02da 0x132001c023084a 0x271401681a30aee 0x40188a110006) (w 0x7c00280130932 0x19a001c5570003 0x112004c03509fa 0x8240508009190e)))))))) (q (q (q (q (w 0x11ec2d04009802a 0x166433c812d1d2e 0x23ea006c01f0002 0x1400f8a01009a) (w 0x272412c8016801f 0x7c026806d145e 0xec3138019000a 0x15dc6048be9001e)) (q (w 0x2e01f800b008e 0xfc0058d5d000d 0x1a007c0050002 0x1c9c2e5800b1ade) (w 0x32008c001007e 0x28c401589450816 0x1c315801c801b 0xc000803f0016))) (q (q (w 0x14c40044013800a 0x34012898111c2 0x1d9450f8013028a 0x1c33c82590022) (w 0x3c00580d50b22 0x1c9c2e580470862 0x2dbc000801f007e 0xfc00580070076)) (q (w 0x1c02385190002 0x26000803f0016 0xfc0058027000d 0x1d942ca400d8002) (w 0x1c006800f0082 0x7c004803f0016 0x1c01d8b6f0002 0x3e000803f0016)))) (q (w 0x271c4e1826b133d 0x173c02b89cb1392 0x1c3a3800d02e6 0x3c004803f0016) (w 0x14001801f0002 0x2c003803b16de 0x1007e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h64 h111 h112 h116 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751765 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z795,(R Z4105 u112 112),Z795,Z795⟩,(R Z1550 u96 96),Z2346⟩,⟨⟨Z179,Z3776,Z179,Z179⟩,Z990,Z1791,Z2661⟩,⟨⟨Z475,(R Z3931 u112 112),Z475,Z475⟩,(R u21 Z1144 21),Z1957,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z595,Z4011,Z595,Z595⟩,(R Z1362 u28 28),Z2194,Z3335⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4125,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u32 Z1608 32),(R u127 (R u111 Z2420 111) 127)⟩,⟨⟨Z288,Z3830,Z288,Z288⟩,(R Z1037 u116 116),Z1839,(R u120 Z2790 120)⟩,⟨⟨Z499,Z3950,Z499,Z499⟩,Z1194,Z2011,(R u57 Z3015 57)⟩,⟨⟨Z645,Z4031,Z645,Z645⟩,Z1423,Z2231,Z3425⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z924,Z4146,Z924,Z924⟩,(R u101 (R u65 Z1704 65) 101),Z2551⟩,⟨⟨Z366,Z3874,Z366,Z366⟩,(R u85 Z1068 85),(R u37 Z1876 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z520,Z3970,Z520,Z520⟩,(R u57 Z1251 57),(R u57 Z2074 57),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z718,Z4052,Z718,Z718⟩,(R u21 Z1456 21),Z2258,Z3467⟩⟩,⟨⟨⟨Z155,Z3735,Z155,Z155⟩,Z959,Z1754,Z2616⟩,⟨⟨(R u65 Z441 65),(R Z3909 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨Z550,Z3992,Z550,Z550⟩,Z1313,Z2141,(R u64 Z3276 64)⟩,⟨⟨Z777,Z4084,Z777,Z777⟩,(R u32 Z1511 32),(R u111 (R u101 Z2304 101) 111),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z805,Z4109,Z805,Z805⟩,(R u32 Z1558 32),Z2361⟩,⟨⟨Z183,Z3784,Z183,Z183⟩,(R Z1011 u28 28),Z1799,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z479,Z3935,Z479,Z479⟩,(R u85 Z1157 85),(R u37 Z1962 37),(R u57 Z2950 57)⟩,⟨⟨Z611,Z4017,Z611,Z611⟩,(R Z1366 u28 28),(R u111 Z2203 111),Z3351⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z894,Z4130,Z894,Z894⟩,(R u64 (R u32 Z1621 32) 64),(R u127 (R u111 Z2428 111) 127)⟩,⟨⟨Z305,Z3854,Z305,Z305⟩,(R Z1041 u116 116),Z1846,(R u120 Z2794 120)⟩,⟨⟨Z503,Z3954,Z503,Z503⟩,(R u120 Z1215 120),Z2029,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨Z671,Z4037,Z671,Z671⟩,Z1430,Z2235,Z3434⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z929,Z4156,Z929,Z929⟩,Z1727,Z2565⟩,⟨⟨Z401,Z3889,Z401,Z401⟩,Z1076,(R u37 (R Z1888 u5 5) 37),(R u120 Z2888 120)⟩,⟨⟨Z528,Z3974,Z528,Z528⟩,(R u121 Z1271 121),(R u121 Z2093 121),Z3166⟩,⟨⟨Z723,(R Z4056 u112 112),Z723,Z723⟩,(R u85 Z1475 85),Z2265,Z3500⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,Z969,Z1760,Z2639⟩,⟨⟨Z455,Z3918,Z455,Z455⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u57 Z2924 57)⟩,⟨⟨Z558,Z3996,Z558,Z558⟩,Z1325,Z2154,(R u64 (R (R Z3285 u56 56) u63 63) 64)⟩,⟨⟨Z781,Z4088,Z781,Z781⟩,Z1517,(R u111 (R u101 Z2313 101) 111),Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3614,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4115 u112 112),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,Z1591,Z2373⟩,⟨⟨Z187,Z3792,Z187,Z187⟩,Z1016,Z1811,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z488,Z3941,Z488,Z488⟩,(R u85 Z1168 85),(R u111 (R u101 Z1986 101) 111),(R u57 Z2954 57)⟩,⟨⟨Z615,Z4022,Z615,Z615⟩,Z1375,Z2223,Z3380⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,(R Z4135 u112 112),Z899,Z899⟩,Z1659,(R u64 Z2454 64)⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,(R u21 Z1050 21),(R Z1865 u116 116),Z2804⟩,⟨⟨Z507,Z3961,Z507,Z507⟩,(R u120 Z1224 120),(R u120 Z2049 120),Z3105⟩,⟨⟨Z689,(R Z4041 u112 112),Z689,Z689⟩,Z1440,Z2239,Z3445⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3713,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z936,Z4165,Z936,Z936⟩,Z1734,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z405,Z3897,Z405,Z405⟩,(R u21 Z1080 21),(R u101 Z1892 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z533,Z3981,Z533,Z533⟩,Z1282,(R u121 Z2106 121),Z3204⟩,⟨⟨(R Z747 u47 47),Z4060,(R Z747 u47 47),(R Z747 u47 47)⟩,(R u85 Z1484 85),(R Z2272 u112 112),Z3508⟩⟩,⟨⟨⟨Z164,Z3761,Z164,Z164⟩,Z980,Z1770,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z463,Z3922,Z463,Z463⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R u57 Z2928 57)⟩,⟨⟨Z564,(R Z4000 u112 112),Z564,Z564⟩,(R Z1337 u122 122),(R Z2167 u122 122),Z3321⟩,⟨⟨Z786,Z4092,Z786,Z786⟩,Z1533,Z2329,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3618,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4119,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u127 Z1597 127),(R Z2377 u112 112)⟩,⟨⟨(R Z270 u5 5),Z3821,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1027,Z1818,Z2753⟩,⟨⟨Z495,Z3945,Z495,Z495⟩,Z1182,(R u101 Z1997 101),(R u57 Z3002 57)⟩,⟨⟨Z621,Z4026,Z621,Z621⟩,(R Z1391 u123 123),Z2227,Z3399⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3661,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z908,Z4141,Z908,Z908⟩,(R u37 (R u1 Z1678 1) 37),Z2511⟩,⟨⟨Z353,Z3868,Z353,Z353⟩,(R u85 Z1061 85),(R Z1869 u116 116),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z516,Z3965,Z516,Z516⟩,(R u57 Z1239 57),(R Z2059 u112 112),(R Z3129 u63 63)⟩,⟨⟨Z697,Z4045,Z697,Z697⟩,(R Z1445 u96 96),Z2251,Z3458⟩⟩,⟨⟨⟨Z147,Z3721,Z147,Z147⟩,Z945,Z1750,(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u1 Z420 1),Z3904,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1085 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2914 57)⟩,⟨⟨Z544,Z3985,Z544,Z544⟩,(R Z1309 u28 28),Z2135,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u111 Z757 111),Z4080,(R u111 Z757 111),(R u111 Z757 111)⟩,(R u32 Z1501 32),(R u37 Z2284 37),Z3514⟩⟩,⟨⟨⟨Z175,Z3765,Z175,Z175⟩,Z985,Z1775,Z2651⟩,⟨⟨Z471,Z3927,Z471,Z471⟩,(R u21 Z1140 21),(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨(R Z588 u28 28),Z4004,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1341,Z2179,Z3326⟩,⟨⟨(R u32 Z791 32),Z4099,(R u32 Z791 32),(R u32 Z791 32)⟩,Z1545,Z2340,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3574,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u32 Z796 32),Z4106,(R u32 Z796 32),(R u32 Z796 32)⟩,Z1553,Z2347⟩,⟨⟨Z180,Z3780,Z180,Z180⟩,Z992,Z1796,Z2662⟩,⟨⟨Z476,Z3932,Z476,Z476⟩,(R u21 Z1145 21),Z1958,(R u57 Z2947 57)⟩,⟨⟨Z596,Z4012,Z596,Z596⟩,(R Z1363 u28 28),(R Z2195 u47 47),Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u85 (R u65 Z873 65) 85),Z4126,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u32 Z1609 32),(R u127 (R u111 Z2424 111) 127)⟩,⟨⟨Z289,Z3833,Z289,Z289⟩,(R Z1038 u116 116),Z1842,(R u120 Z2791 120)⟩,⟨⟨Z500,Z3951,Z500,Z500⟩,(R u32 Z1199 32),Z2016,Z3052⟩,⟨⟨Z647,Z4032,Z647,Z647⟩,Z1424,Z2232,Z3428⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z925,Z4149,Z925,Z925⟩,Z1712,Z2557⟩,⟨⟨Z377,Z3875,Z377,Z377⟩,(R u85 Z1069 85),(R u37 Z1879 37),(R u120 Z2842 120)⟩,⟨⟨Z521,Z3971,Z521,Z521⟩,Z1256,(R u57 Z2076 57),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z719,Z4053,Z719,Z719⟩,(R u21 Z1462 21),Z2259,Z3488⟩⟩,⟨⟨⟨Z156,Z3742,Z156,Z156⟩,Z962,Z1755,Z2618⟩,⟨⟨(R u65 Z443 65),Z3910,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1106 85),(R u37 Z1909 37),(R u57 Z2921 57)⟩,⟨⟨Z554,Z3993,Z554,Z554⟩,(R Z1314 u28 28),Z2142,(R u64 (R u32 Z3277 32) 64)⟩,⟨⟨Z778,(R Z4085 u112 112),Z778,Z778⟩,(R u32 Z1512 32),(R u101 Z2307 101),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z814,Z4111,Z814,Z814⟩,(R u32 Z1559 32),Z2362⟩,⟨⟨Z184,Z3786,Z184,Z184⟩,(R Z1013 u28 28),Z1800,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z480,Z3937,Z480,Z480⟩,(R u85 Z1159 85),(R u37 Z1970 37),(R u57 Z2951 57)⟩,⟨⟨Z612,Z4018,Z612,Z612⟩,Z1367,(R u111 Z2207 111),Z3352⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z896,Z4131,Z896,Z896⟩,(R u64 (R u32 Z1622 32) 64),(R (R u111 Z2430 111) u112 112)⟩,⟨⟨Z308,Z3858,Z308,Z308⟩,(R u21 Z1044 21),Z1849,(R u120 Z2795 120)⟩,⟨⟨Z504,Z3955,Z504,Z504⟩,(R u120 Z1218 120),(R Z2034 u56 56),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z677,Z4038,Z677,Z677⟩,Z1434,Z2236,Z3436⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,Z4157,Z930,Z930⟩,Z1728,Z2566⟩,⟨⟨Z402,Z3892,Z402,Z402⟩,(R u21 Z1077 21),(R u101 Z1889 101),(R u120 Z2895 120)⟩,⟨⟨Z530,Z3975,Z530,Z530⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R u64 Z3174 64)⟩,⟨⟨Z724,Z4057,Z724,Z724⟩,(R u85 Z1478 85),Z2269,Z3501⟩⟩,⟨⟨⟨Z160,Z3758,Z160,Z160⟩,Z970,Z1761,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z459,Z3919,Z459,Z459⟩,(R u85 Z1110 85),(R u37 Z1913 37),(R u57 Z2925 57)⟩,⟨⟨Z560,Z3997,Z560,Z560⟩,Z1326,Z2156,Z3317⟩,⟨⟨(R u32 Z783 32),Z4089,(R u32 Z783 32),(R u32 Z783 32)⟩,Z1518,(R u111 (R u101 Z2316 101) 111),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3615,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z829 u96 96) u112 112),Z4116,(R (R Z829 u96 96) u112 112),(R (R Z829 u96 96) u112 112)⟩,(R u127 Z1592 127),Z2374⟩,⟨⟨Z188,Z3810,Z188,Z188⟩,Z1020,Z1813,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z489,Z3942,Z489,Z489⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R u57 Z2955 57)⟩,⟨⟨Z616,Z4023,Z616,Z616⟩,Z1384,Z2224,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z901,(R Z4136 u112 112),Z901,Z901⟩,(R u37 (R u1 Z1666 1) 37),(R Z2457 u47 47)⟩,⟨⟨Z335,Z3863,Z335,Z335⟩,(R u21 Z1057 21),Z1866,Z2806⟩,⟨⟨Z512,Z3962,Z512,Z512⟩,(R u120 Z1227 120),Z2050,(R u57 Z3111 57)⟩,⟨⟨Z690,Z4042,Z690,Z690⟩,(R Z1441 u96 96),Z2241,Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3715,(R u65 Z130 65),(R u65 Z130 65)⟩,Z941,Z1735,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u1 Z408 1),Z3899,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1081 21),(R u101 Z1894 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z536,Z3982,Z536,Z536⟩,Z1288,(R u121 Z2109 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z748 u47 47),Z4062,(R Z748 u47 47),(R Z748 u47 47)⟩,(R u85 Z1487 85),(R Z2274 u112 112),Z3509⟩⟩,⟨⟨⟨Z172,Z3762,Z172,Z172⟩,Z982,Z1771,(R Z2646 u123 123)⟩,⟨⟨Z466,Z3923,Z466,Z466⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u57 Z2929 57)⟩,⟨⟨Z565,Z4001,Z565,Z565⟩,(R Z1338 u122 122),(R Z2168 u122 122),Z3322⟩,⟨⟨(R u32 Z787 32),Z4093,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1536,Z2330,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3619,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4121,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R u127 Z1598 127),(R Z2378 u112 112)⟩,⟨⟨(R Z272 u5 5),Z3823,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1029,Z1822,Z2770⟩,⟨⟨Z496,Z3947,Z496,Z496⟩,(R u32 Z1187 32),(R u111 (R u101 Z1998 101) 111),(R u57 Z3003 57)⟩,⟨⟨Z622,Z4027,Z622,Z622⟩,(R Z1392 u123 123),Z2228,Z3412⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,Z4142,Z920,Z920⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2516 121)⟩,⟨⟨Z359,Z3870,Z359,Z359⟩,(R u85 Z1062 85),(R Z1870 u116 116),(R u120 Z2838 120)⟩,⟨⟨Z517,Z3967,Z517,Z517⟩,(R u57 Z1242 57),Z2064,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z709,Z4047,Z709,Z709⟩,(R Z1446 u96 96),Z2252,Z3460⟩⟩,⟨⟨⟨Z149,Z3722,Z149,Z149⟩,Z946,Z1751,Z2594⟩,⟨⟨(R u1 Z421 1),Z3905,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1086 21),Z1905,(R u57 Z2916 57)⟩,⟨⟨Z546,Z3986,Z546,Z546⟩,(R Z1310 u28 28),Z2138,(R u127 Z3252 127)⟩,⟨⟨(R u111 Z763 111),Z4081,(R u111 Z763 111),(R u111 Z763 111)⟩,(R u32 Z1503 32),(R u37 Z2285 37),Z3515⟩⟩,⟨⟨⟨Z176,Z3773,Z176,Z176⟩,Z986,Z1782,Z2655⟩,⟨⟨Z472,Z3928,Z472,Z472⟩,(R u21 Z1141 21),(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨⟨(R Z589 u28 28),Z4006,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1353,(R Z2191 u47 47),Z3327⟩,⟨⟨Z792,Z4100,Z792,Z792⟩,Z1546,Z2341,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z797 32),Z4107,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u32 Z1554 32),Z2348⟩,⟨⟨Z181,Z3782,Z181,Z181⟩,Z999,Z1797,Z2663⟩,⟨⟨Z477,Z3933,Z477,Z477⟩,Z1154,(R u37 Z1959 37),(R u57 Z2948 57)⟩,⟨⟨Z603,Z4013,Z603,Z603⟩,(R Z1364 u28 28),(R Z2196 u47 47),Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4127,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u64 (R u32 Z1610 32) 64),(R u127 (R u111 Z2425 111) 127)⟩,⟨⟨Z293,Z3835,Z293,Z293⟩,(R Z1039 u116 116),Z1843,(R u120 Z2792 120)⟩,⟨⟨Z501,(R Z3952 u112 112),Z501,Z501⟩,(R Z1205 u56 56),Z2020,(R Z3076 u28 28)⟩,⟨⟨Z650,Z4034,Z650,Z650⟩,Z1428,Z2233,Z3432⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z926,Z4151,Z926,Z926⟩,Z1723,Z2562⟩,⟨⟨Z396,Z3879,Z396,Z396⟩,(R u85 Z1073 85),(R u37 Z1880 37),(R u127 Z2849 127)⟩,⟨⟨Z522,(R Z3972 u112 112),Z522,Z522⟩,(R u121 Z1265 121),(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨⟨Z720,Z4054,Z720,Z720⟩,(R u21 Z1464 21),Z2263,Z3491⟩⟩,⟨⟨⟨Z157,Z3743,Z157,Z157⟩,Z967,Z1757,Z2619⟩,⟨⟨(R u65 Z447 65),Z3915,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨⟨Z555,Z3994,Z555,Z555⟩,Z1317,Z2143,(R u64 (R u32 Z3280 32) 64)⟩,⟨⟨Z779,(R Z4086 u112 112),Z779,Z779⟩,(R u32 Z1513 32),(R u101 Z2310 101),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3608,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z826 u96 96) u112 112),Z4112,(R (R Z826 u96 96) u112 112),(R (R Z826 u96 96) u112 112)⟩,(R u32 Z1561 32),Z2365⟩,⟨⟨Z185,Z3789,Z185,Z185⟩,(R Z1014 u28 28),Z1801,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z484,Z3938,Z484,Z484⟩,(R u85 Z1166 85),(R u37 Z1971 37),(R u57 Z2952 57)⟩,⟨⟨Z613,Z4020,Z613,Z613⟩,Z1368,(R u111 Z2214 111),Z3372⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z897,(R Z4133 u112 112),Z897,Z897⟩,(R u64 (R u32 Z1626 32) 64),(R u64 Z2447 64)⟩,⟨⟨(R Z323 u5 5),Z3859,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1046 21),Z1855,Z2796⟩,⟨⟨Z505,Z3958,Z505,Z505⟩,Z1220,(R u120 Z2043 120),(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z678,Z4039,Z678,Z678⟩,Z1435,Z2237,Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z932,Z4158,Z932,Z932⟩,Z1729,Z2567⟩,⟨⟨Z403,Z3895,Z403,Z403⟩,(R u21 Z1078 21),(R u101 Z1890 101),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨Z531,Z3978,Z531,Z531⟩,(R u121 Z1277 121),(R u121 Z2100 121),Z3178⟩,⟨⟨Z736,Z4058,Z736,Z736⟩,(R u85 Z1481 85),(R Z2270 u112 112),Z3505⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,Z971,Z1763,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z460,Z3920,Z460,Z460⟩,(R u85 Z1111 85),(R u37 Z1915 37),(R u57 Z2926 57)⟩,⟨⟨Z561,Z3998,Z561,Z561⟩,Z1331,(R Z2164 u122 122),Z3318⟩,⟨⟨Z784,Z4090,Z784,Z784⟩,Z1525,(R u111 (R u101 Z2317 101) 111),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z830,Z4117,Z830,Z830⟩,(R u127 Z1595 127),Z2375⟩,⟨⟨Z258,Z3813,Z258,Z258⟩,Z1023,Z1814,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z491,Z3943,Z491,Z491⟩,(R u85 Z1170 85),(R u111 (R u101 Z1995 101) 111),(R u57 Z2956 57)⟩,⟨⟨Z617,Z4024,Z617,Z617⟩,(R Z1389 u123 123),Z2225,Z3388⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z903,(R Z4138 u112 112),Z903,Z903⟩,(R u37 (R u1 Z1672 1) 37),Z2488⟩,⟨⟨(R Z350 u69 69),Z3864,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1867 u116 116),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨Z513,Z3963,Z513,Z513⟩,(R Z1229 u96 96),(R u120 Z2053 120),(R u57 Z3112 57)⟩,⟨⟨Z694,Z4043,Z694,Z694⟩,(R Z1442 u96 96),Z2242,Z3454⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,Z943,Z1737,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u1 Z411 1),Z3900,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1082 21),(R u101 Z1895 101),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z541,Z3983,Z541,Z541⟩,Z1294,Z2112,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R Z749 u47 47),Z4063,(R Z749 u47 47),(R Z749 u47 47)⟩,Z1496,(R Z2275 u112 112),Z3510⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,Z983,Z1773,Z2649⟩,⟨⟨Z469,Z3924,Z469,Z469⟩,(R u21 Z1132 21),(R u101 Z1936 101),(R u121 Z2939 121)⟩,⟨⟨Z566,Z4002,Z566,Z566⟩,(R Z1339 u122 122),(R Z2169 u122 122),Z3323⟩,⟨⟨(R u32 Z789 32),Z4097,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1543,Z2335,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4122,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,(R u127 Z1599 127),(R Z2379 u112 112)⟩,⟨⟨Z284,Z3824,Z284,Z284⟩,Z1032,Z1825,Z2771⟩,⟨⟨Z497,Z3948,Z497,Z497⟩,Z1188,(R u111 (R u101 Z1999 101) 111),(R u57 Z3013 57)⟩,⟨⟨(R Z643 u5 5),Z4028,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1393 u123 123),Z2229,Z3417⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3665,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z4143,Z922,Z922⟩,(R u101 (R u65 Z1698 65) 101),Z2537⟩,⟨⟨Z360,Z3871,Z360,Z360⟩,(R u85 Z1064 85),(R u37 Z1873 37),(R u120 Z2839 120)⟩,⟨⟨Z518,Z3968,Z518,Z518⟩,(R u57 Z1245 57),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨⟨Z714,Z4048,Z714,Z714⟩,Z1447,Z2253,Z3462⟩⟩,⟨⟨⟨Z150,Z3724,Z150,Z150⟩,Z954,Z1752,Z2610⟩,⟨⟨(R u65 Z434 65),Z3907,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1102,(R u37 Z1906 37),(R u57 Z2917 57)⟩,⟨⟨Z547,Z3989,Z547,Z547⟩,(R Z1311 u28 28),Z2139,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R u111 Z770 111),Z4082,(R u111 Z770 111),(R u111 Z770 111)⟩,Z1507,(R u37 Z2296 37),Z3517⟩⟩,⟨⟨⟨Z177,Z3774,Z177,Z177⟩,Z988,Z1785,Z2656⟩,⟨⟨Z473,Z3929,Z473,Z473⟩,(R u21 Z1142 21),(R u101 Z1940 101),(R u121 Z2943 121)⟩,⟨⟨(R Z590 u28 28),Z4007,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1355,(R Z2192 u47 47),Z3328⟩,⟨⟨(R u32 Z793 32),Z4103,(R u32 Z793 32),(R u32 Z793 32)⟩,(R Z1547 u96 96),Z2342,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z804,Z4108,Z804,Z804⟩,(R u32 Z1556 32),Z2353⟩,⟨⟨Z182,Z3783,Z182,Z182⟩,Z1005,Z1798,Z2667⟩,⟨⟨Z478,Z3934,Z478,Z478⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u57 Z2949 57)⟩,⟨⟨Z610,Z4014,Z610,Z610⟩,(R Z1365 u28 28),(R u111 Z2201 111),Z3341⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z883,Z4128,Z883,Z883⟩,(R u64 (R u32 Z1615 32) 64),(R u127 (R u111 Z2427 111) 127)⟩,⟨⟨(R Z298 u69 69),Z3841,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1040 u116 116),Z1844,(R u120 Z2793 120)⟩,⟨⟨Z502,Z3953,Z502,Z502⟩,Z1214,Z2022,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R Z670 u69 69),Z4036,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1429,Z2234,Z3433⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3696,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z927,Z4152,Z927,Z927⟩,Z1726,Z2563⟩,⟨⟨Z400,Z3881,Z400,Z400⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1885 37),(R u127 Z2850 127)⟩,⟨⟨Z525,Z3973,Z525,Z525⟩,(R u121 Z1268 121),(R u57 Z2083 57),Z3158⟩,⟨⟨Z721,Z4055,Z721,Z721⟩,(R u21 Z1467 21),Z2264,Z3495⟩⟩,⟨⟨⟨Z158,Z3749,Z158,Z158⟩,Z968,Z1758,Z2636⟩,⟨⟨(R u65 Z450 65),Z3916,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨Z557,Z3995,Z557,Z557⟩,Z1319,Z2144,(R u64 (R u32 Z3283 32) 64)⟩,⟨⟨(R u32 Z780 32),Z4087,(R u32 Z780 32),(R u32 Z780 32)⟩,(R u32 Z1514 32),(R u101 Z2311 101),Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z827 u96 96) u112 112),Z4114,(R (R Z827 u96 96) u112 112),(R (R Z827 u96 96) u112 112)⟩,(R Z1579 u63 63),Z2372⟩,⟨⟨Z186,Z3791,Z186,Z186⟩,(R Z1015 u28 28),Z1808,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z486,Z3940,Z486,Z486⟩,(R u85 Z1167 85),(R u101 Z1985 101),(R u57 Z2953 57)⟩,⟨⟨Z614,Z4021,Z614,Z614⟩,Z1372,(R Z2220 u123 123),Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,(R Z4134 u112 112),Z898,Z898⟩,(R u32 (R Z1627 u28 28) 32),(R u64 Z2449 64)⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,(R u21 Z1048 21),Z1862,Z2797⟩,⟨⟨Z506,Z3959,Z506,Z506⟩,(R u120 Z1221 120),(R u120 Z2047 120),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z684,Z4040,Z684,Z684⟩,Z1436,Z2238,Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z934,Z4159,Z934,Z934⟩,Z1732,Z2586⟩,⟨⟨Z404,Z3896,Z404,Z404⟩,(R u21 Z1079 21),(R u101 Z1891 101),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨Z532,Z3979,Z532,Z532⟩,(R u121 Z1280 121),(R u121 Z2102 121),Z3183⟩,⟨⟨Z741,Z4059,Z741,Z741⟩,(R u85 Z1482 85),(R Z2271 u112 112),Z3506⟩⟩,⟨⟨⟨Z163,Z3760,Z163,Z163⟩,Z972,Z1765,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z462,Z3921,Z462,Z462⟩,Z1129,(R u101 Z1932 101),(R u57 Z2927 57)⟩,⟨⟨Z563,(R Z3999 u112 112),Z563,Z563⟩,(R Z1336 u122 122),(R Z2166 u122 122),Z3319⟩,⟨⟨(R u32 Z785 32),Z4091,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1532,(R u101 Z2320 101),Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3617,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4118,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1596,(R Z2376 u112 112)⟩,⟨⟨Z261,Z3817,Z261,Z261⟩,Z1026,Z1817,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z492,Z3944,Z492,Z492⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u57 Z3001 57)⟩,⟨⟨Z619,(R Z4025 u112 112),Z619,Z619⟩,(R Z1390 u123 123),Z2226,Z3390⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3660,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z906,(R Z4139 u112 112),Z906,Z906⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2490 57)⟩,⟨⟨(R Z352 u69 69),Z3866,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1060 85),(R Z1868 u116 116),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z515,Z3964,Z515,Z515⟩,Z1235,(R u120 Z2056 120),(R u57 Z3124 57)⟩,⟨⟨Z695,Z4044,Z695,Z695⟩,(R Z1443 u96 96),Z2243,Z3456⟩⟩,⟨⟨⟨Z141,Z3718,Z141,Z141⟩,Z944,Z1749,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z417 1),Z3901,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1083 21),(R u101 Z1898 101),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z542,Z3984,Z542,Z542⟩,Z1296,Z2117,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z750 u47 47),Z4079,(R Z750 u47 47),(R Z750 u47 47)⟩,Z1500,Z2276,Z3512⟩⟩,⟨⟨⟨Z174,Z3764,Z174,Z174⟩,Z984,Z1774,Z2650⟩,⟨⟨Z470,Z3926,Z470,Z470⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨Z567,Z4003,Z567,Z567⟩,(R Z1340 u122 122),Z2170,Z3325⟩,⟨⟨Z790,Z4098,Z790,Z790⟩,Z1544,Z2336,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z4124 u112 112),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1600 u96 96),(R Z2381 u112 112)⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,Z1036,Z1828,(R Z2777 u56 56)⟩,⟨⟨Z498,Z3949,Z498,Z498⟩,(R u32 Z1193 32),(R u101 Z2000 101),(R u57 Z3014 57)⟩,⟨⟨(R Z644 u5 5),Z4029,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1422,Z2230,Z3424⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z923,Z4145,Z923,Z923⟩,(R u101 (R u65 Z1703 65) 101),Z2541⟩,⟨⟨Z365,Z3872,Z365,Z365⟩,(R u85 Z1066 85),(R u37 Z1875 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨Z519,Z3969,Z519,Z519⟩,(R u57 Z1248 57),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨⟨Z716,Z4051,Z716,Z716⟩,(R u21 Z1449 21),Z2257,Z3465⟩⟩,⟨⟨⟨Z151,Z3733,Z151,Z151⟩,Z956,Z1753,Z2615⟩,⟨⟨(R u65 Z440 65),Z3908,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R u57 Z2918 57)⟩,⟨⟨Z548,Z3991,Z548,Z548⟩,(R Z1312 u28 28),Z2140,(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z771,Z4083,Z771,Z771⟩,Z1510,(R Z2299 u47 47),Z3519⟩⟩,⟨⟨⟨Z178,Z3775,Z178,Z178⟩,Z989,Z1788,Z2657⟩,⟨⟨Z474,Z3930,Z474,Z474⟩,(R u21 Z1143 21),(R u101 Z1941 101),(R u121 Z2944 121)⟩,⟨⟨(R Z591 u28 28),Z4008,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1358,(R Z2193 u47 47),Z3331⟩,⟨⟨(R u32 Z794 32),Z4104,(R u32 Z794 32),(R u32 Z794 32)⟩,(R Z1548 u96 96),Z2343,Z3570⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)

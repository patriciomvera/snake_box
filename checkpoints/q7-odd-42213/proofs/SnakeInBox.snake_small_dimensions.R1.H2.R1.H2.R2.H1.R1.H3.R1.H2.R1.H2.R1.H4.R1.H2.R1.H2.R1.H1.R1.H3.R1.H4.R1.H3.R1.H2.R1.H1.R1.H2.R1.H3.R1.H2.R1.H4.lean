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
private def s2753261 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1053944579064430754) (lf 972894631594852500) (lf 3211591)) (node (lf 25840603766799) (lf 1499191) (lf 139103322218653) (lf 3391869)) (node (lf 47832446984199) (lf 12819226783) (lf 130857723101360) (lf 10604036126)) (node (lf 6509830173) (lf 1053962173398220994) (lf 3514795) (lf 15772074038))) (node (node (lf 2483200005) (lf 15906349229) (lf 48934106603593) (lf 3178833)) (node (lf 10134659219) (lf 101717107974297) (lf 1794263) (lf 9664512016)) (node (lf 10330320810210796666888) (lf 1630403) (lf 2056371) (lf 14228414548)) (node (lf 319523) (lf 13758931085) (lf 3244315) (lf 1925315))) (node (node (lf 4765048839) (lf 3288719401) (lf 14564368537) (lf 3318163)) (node (lf 46732801187861) (lf 4094074925) (lf 6913040483) (lf 123155503644696)) (node (lf 10404368998033204142098) (lf 116561454579844) (lf 8255135803) (lf 548904)) (node (lf 88255274378863047984037892) (lf 53331750363153) (lf 3522857) (lf 15772319828))) (node (node (lf 40133852274697) (lf 6863008549520194945170) (lf 68725718556749) (lf 3539303)) (node (lf 6641530511650192507012) (lf 851282596235411612) (lf 2056427) (lf 123155772080156)) (node (lf 10551816850933027094542) (lf 48933166948361) (lf 2056383) (lf 117659824472116)) (node (lf 26940786663461) (lf 14430150867) (lf 3408183) (lf 16912449636)))) (node (node (node (lf 1597573) (lf 3288702989) (lf 48934106488855) (lf 3408201)) (node (lf 113809185431687) (lf 11437512784544503578646) (lf 139103053652125) (lf 3342721)) (node (lf 100615582834823) (lf 4228259873) (lf 958515) (lf 327715)) (node (lf 123705863954589) (lf 7315529805) (lf 3195149) (lf 14227767363))) (node (node (lf 9463472261) (lf 4228243495) (lf 48934106505241) (lf 3391829)) (node (lf 15944596496403) (lf 101717040857240) (lf 1695903) (lf 85772107743256)) (node (lf 10330573015638421438472) (lf 46734412161093) (lf 8389566517) (lf 15033720928)) (node (lf 1368227) (lf 5436465223) (lf 3522845) (lf 14362001480))) (node (node (lf 11208351879) (lf 3288670225) (lf 1810651) (lf 3514795)) (node (lf 99516071190675) (lf 8389107757) (lf 13134604253569890156580) (lf 15771828248)) (node (lf 981886983952621714) (lf 56630151028807) (lf 2056379) (lf 14362001448)) (node (lf 30239724216359) (lf 14027448465) (lf 3309867) (lf 14362132566))) (node (node (lf 83572078723204) (lf 11363716799950764785700) (lf 105181121531399715726917660) (lf 3211631)) (node (lf 30238247673875) (lf 4228341815) (lf 13429788191944845393964) (lf 10603487262)) (node (lf 18144022470681) (lf 12101460473106039078920) (lf 25770819680) (lf 12080472116)) (node (lf 1333091880732508168) (lf 1744981) (lf 3359035) (lf 16912449643)))) (node (node (node (lf 1335443) (lf 7315365933) (lf 103367511405016791359471638) (lf 3539273)) (node (lf 7674566190327676371080) (lf 105015777091763) (lf 1843419) (lf 9664004112)) (node (lf 100615985488007) (lf 401441) (lf 974899) (lf 12214255651)) (node (lf 88521223381137) (lf 7315628109) (lf 3178773) (lf 15033172035))) (node (node (lf 13221601413) (lf 91277957943850287122137102) (lf 53332287234073) (lf 3539285)) (node (lf 46732801122323) (lf 12819341499) (lf 12986944727638820388896) (lf 10200875032)) (node (lf 101715631349909) (lf 55530236715013) (lf 7986798679) (lf 1335398)) (node (lf 29140078370853) (lf 1712335) (lf 3227941) (lf 876616))) (node (node (lf 1122313) (lf 3691421747) (lf 1810525) (lf 3457381)) (node (lf 99516339658901) (lf 95509714816837451367415836) (lf 13208400238163494748198) (lf 10940022812)) (node (lf 85837127663781805736230924) (lf 56630687948871) (lf 8389501021) (lf 876584)) (node (lf 56627600613383) (lf 15101206673) (lf 3309873) (lf 15033204832))) (node (node (lf 9887797121271134814221) (lf 11363716799950764670996) (lf 139103053766869) (lf 3482023)) (node (lf 47830836387863) (lf 4228243487) (lf 1957999) (lf 100066161770526)) (node (lf 18144022437905) (lf 12175328519692063703106) (lf 3227907) (lf 13087719478)) (node (lf 1433773) (lf 102762974726248130400632852) (lf 3375425) (lf 1433773)))) (node (node (node (lf 872488965) (lf 12685025453) (lf 14564384919) (lf 3260747)) (node (lf 7674638256168252833928) (lf 855785096552530070) (lf 15101255839) (lf 9664266256)) (node (lf 1253401) (lf 581699) (lf 811059) (lf 1597603)) (node (lf 725166411895472272) (lf 14832771277) (lf 3424537) (lf 835651))) (node (node (lf 4764803079) (lf 12819226791) (lf 15101272279) (lf 3490135)) (node (lf 29138736029701) (lf 1548349) (lf 15101272273) (lf 13087473688)) (node (lf 7969822190145161560200) (lf 97926681079912863791333380) (lf 1769656) (lf 16912449571)) (node (lf 55528088969221) (lf 1712209) (lf 3408169) (lf 123159530176596))) (node (node (lf 22541666164741) (lf 3691405331) (lf 68725718605853) (lf 3408231)) (node (lf 99516339626117) (lf 103915996946589) (lf 876643) (lf 13087506460)) (node (lf 8117414155484147122316) (lf 113263053914246) (lf 139105000063196) (lf 12080144436)) (node (lf 88859811120685952352403462) (lf 5704933395) (lf 3473717) (lf 138553498501216))) (node (node (lf 112710479093893) (lf 846777897163571348) (lf 139103322218709) (lf 3252619)) (node (lf 47832446984211) (lf 12819325087) (lf 1958063) (lf 116558836432926)) (node (lf 6509830175) (lf 1695939) (lf 3326211) (lf 123157516910646)) (node (lf 1532079) (lf 121510599237843) (lf 3178821) (lf 1532079))))) (node (node (node (node (lf 1106053) (lf 1417261) (lf 990909030104334484) (lf 3293511)) (node (lf 43432789811215) (lf 34638307581975) (lf 139103053717709) (lf 3416479)) (node (lf 84023517546408279781031942) (lf 860289795624386718) (lf 974965) (lf 10604077086)) (node (lf 2214797329) (lf 1679437) (lf 3522821) (lf 138550679928886))) (node (node (lf 4630683653) (lf 3288719399) (lf 48934106603545) (lf 3211601)) (node (lf 10403111059) (lf 12416639157) (lf 1794207) (lf 9664552976)) (node (lf 10330573015638421454868) (lf 1728707) (lf 137454121795762) (lf 14362001443)) (node (lf 417827) (lf 14832738445) (lf 3391773) (lf 16912449603))) (node (node (lf 10134560903) (lf 3288703017) (lf 15101272217) (lf 3408225)) (node (lf 46732801122309) (lf 4094074909) (lf 128658095751330) (lf 10201366552)) (node (lf 10404369013426366930962) (lf 954875284410613892) (lf 2072827) (lf 1597480)) (node (lf 99517413499013) (lf 12396644407632502292496) (lf 3162411) (lf 138552693194836))) (node (node (lf 40134926016521) (lf 1482805) (lf 51132995575837) (lf 3178861)) (node (lf 7822122132367603810436) (lf 1135011022429913260) (lf 1941613) (lf 10469802012)) (node (lf 10805829783) (lf 12101460473106039095364) (lf 1958079) (lf 123157382692916)) (node (lf 22542605918217) (lf 14698586323) (lf 3473719) (lf 876646)))) (node (node (node (lf 1204359) (lf 7315267629) (lf 12618104419557713788998) (lf 3424585)) (node (lf 96217938927759) (lf 11437512780695877238806) (lf 8265136760400524181660) (lf 83572547584016)) (node (lf 118209782161559) (lf 516145) (lf 1007735) (lf 1335336)) (node (lf 88521357598865) (lf 6241755205) (lf 3244301) (lf 14228676692))) (node (node (lf 11074084997) (lf 7449468967) (lf 53332287332425) (lf 3424597)) (node (lf 29138736029715) (lf 4228358203) (lf 1008926177661403294) (lf 86871619387416)) (node (lf 101715094462613) (lf 55530505183301) (lf 7852564565) (lf 819235)) (node (lf 1466531) (lf 7449747535) (lf 3490079) (lf 15033172040))) (node (node (lf 11208417415) (lf 11215841098488869093392) (lf 14832853147) (lf 3539297)) (node (lf 99516339626131) (lf 8389107741) (lf 13134604257418382180388) (lf 138548666662936)) (node (lf 1286173) (lf 56630687899719) (lf 2072701) (lf 15033172008)) (node (lf 56628003282983) (lf 15101206733) (lf 3326251) (lf 14362173526))) (node (node (lf 24740957921293) (lf 11363716799950764785684) (lf 123709890978005) (lf 3285391)) (node (lf 47830433718291) (lf 4228341791) (lf 16980484301) (lf 10940039198)) (node (lf 18144022470673) (lf 647245) (lf 3162371) (lf 15772057652)) (node (lf 1333091880732491784) (lf 51132995510293) (lf 3522875) (lf 16913358972)))) (node (node (node (lf 1597587) (lf 7315234829) (lf 12618104419557713690646) (lf 3162443)) (node (lf 7674638247921714299016) (lf 101717107957911) (lf 15101288607) (lf 98965710602256)) (node (lf 118209782145159) (lf 1441185969645944864) (lf 1007715) (lf 12215148598)) (node (lf 123705863938201) (lf 7315496973) (lf 3277079) (lf 15033983072))) (node (node (lf 11074183301) (lf 11879702695) (lf 123709622509781) (lf 3359063)) (node (lf 15944596496389) (lf 12685107379) (lf 15101305049) (lf 98966247473176)) (node (lf 6789122479188201341064) (lf 55531042086981) (lf 7986798647) (lf 1925155)) (node (lf 55528357437477) (lf 1695943) (lf 3211559) (lf 1925192))) (node (node (lf 22541666164743) (lf 3959857203) (lf 53332555817045) (lf 3506533)) (node (lf 117108525703317) (lf 103916399665309) (lf 13208400242012120989734) (lf 10469310492)) (node (lf 6936696433977169445004) (lf 56630687883271) (lf 68726792364093) (lf 1925160)) (node (lf 56628540203047) (lf 1728595) (lf 3375413) (lf 15033221216))) (node (node (lf 86321394720901) (lf 101716973740181) (lf 121510733455517) (lf 3359091)) (node (lf 30238247673863) (lf 34638307647519) (lf 61029808201775) (lf 10603749406)) (node (lf 2214846489) (lf 1695949) (lf 3252619) (lf 12214403126)) (node (lf 1417379) (lf 102762974708232082422267924) (lf 3440961) (lf 1417379)))) (node (node (node (lf 1409359877) (lf 12684992677) (lf 972895731106496662) (lf 3293515)) (node (lf 1543675923) (lf 828762948696850582) (lf 1843407) (lf 117657408552976)) (node (lf 18143619768341) (lf 680003) (lf 679987) (lf 589859)) (node (lf 1008894837821505688) (lf 15906513101) (lf 3473689) (lf 1597542))) (node (node (lf 4764852231) (lf 11745419407) (lf 14564384921) (lf 3539287)) (node (lf 46730922074117) (lf 4094124085) (lf 15101272225) (lf 10201137176)) (node (lf 17044376608787) (lf 97926681115943859833552900) (lf 2056315) (lf 16912769148)) (node (lf 55528894341157) (lf 53331750412361) (lf 3424553) (lf 14227898452))) (node (node (lf 40133852209157) (lf 12282405043) (lf 53332555767885) (lf 3424615)) (node (lf 117108525670533) (lf 139100905971885) (lf 1941739) (lf 10469572636)) (node (lf 8117414157133615890572) (lf 48933166964805) (lf 139105000063164) (lf 13087703092)) (node (lf 100617059360903) (lf 6107619411) (lf 3506485) (lf 835684))) (node (node (lf 112711552966797) (lf 828761849185206420) (lf 123709890928797) (lf 3449251)) (node (lf 30238650327047) (lf 105015642808479) (lf 1958125) (lf 117658348077086)) (node (lf 2214830105) (lf 1925327) (lf 3350935) (lf 12214632502)) (node (lf 1925295) (lf 121510599237781) (lf 3227973) (lf 1925295))))) (node (node (node (node (lf 1204357) (lf 3288703013) (lf 990910679573102740) (lf 3342663)) (node (lf 43433863667727) (lf 11437260579116744491030) (lf 121510330736797) (lf 3441021)) (node (lf 100615582834835) (lf 4228358193) (lf 958563) (lf 15771877406)) (node (lf 6509830169) (lf 5436448837) (lf 3547567) (lf 589891))) (node (node (lf 4630814725) (lf 4228259887) (lf 53332287348809) (lf 3342673)) (node (lf 14161207443) (lf 12416639129) (lf 1761487) (lf 15771762704)) (node (lf 10330573011789929414664) (lf 1859779) (lf 8389566565) (lf 14362632278)) (node (lf 811043) (lf 8707854109071898083468) (lf 3440925) (lf 16913031292))) (node (node (lf 11208302727) (lf 26941055115281) (lf 1008925627905638552) (lf 3440993)) (node (lf 83417800140907063963435012) (lf 8389107765) (lf 13134604257418382426180) (lf 10201382936)) (node (lf 102815008792731) (lf 1630279) (lf 16980599003) (lf 589864)) (node (lf 94569074278532) (lf 15101206735) (lf 3195179) (lf 123159664394326))) (node (node (lf 40134926082057) (lf 29140480991253) (lf 68725718556701) (lf 3244397)) (node (lf 1237015) (lf 1135011022429847708) (lf 68726792429645) (lf 10469818396)) (node (lf 10671579287) (lf 12101460469257547055112) (lf 16779165886) (lf 12080414772)) (node (lf 1333091880732508196) (lf 14295916691) (lf 3506487) (lf 1925222)))) (node (node (node (lf 1335431) (lf 4094009381) (lf 12617969311018801217558) (lf 3457353)) (node (lf 927837191354310790) (lf 11437512784544503480342) (lf 9298167940976811278492) (lf 86871082516496)) (node (lf 100615985488019) (lf 499761) (lf 974947) (lf 12080021539)) (node (lf 123705863954585) (lf 7315497029) (lf 3326221) (lf 14362001475))) (node (node (lf 13221568645) (lf 7449600047) (lf 53332287332377) (lf 3473749)) (node (lf 46730922074131) (lf 8254906427) (lf 1843297) (lf 10200834072)) (node (lf 119307280507029) (lf 55531042054213) (lf 7852564533) (lf 1335396)) (node (lf 1859747) (lf 7449731143) (lf 3522847) (lf 819272))) (node (node (lf 13355901063) (lf 11879686289) (lf 1794259) (lf 3375461)) (node (lf 117108525670547) (lf 33538661785629) (lf 13208400242012121219142) (lf 86871887822876)) (node (lf 33537051025429) (lf 47833655336967) (lf 8389615725) (lf 819240)) (node (lf 30239321546759) (lf 123709085556881) (lf 3391789) (lf 15772336214))) (node (node (lf 42333143965709) (lf 11363716796102272647188) (lf 139103322218715) (lf 3309935)) (node (lf 17044108140551) (lf 4228309039) (lf 16980484269) (lf 10603528222)) (node (lf 2214846493) (lf 745549) (lf 3187075) (lf 138550545711156)) (node (lf 483375) (lf 102762974726248130400632900) (lf 3244349) (lf 483375)))) (node (node (node (lf 873787397950718084) (lf 90673421238059478307602444) (lf 12618104419007622332438) (lf 3195211)) (node (lf 7674638256168252850316) (lf 101717107859607) (lf 15101255887) (lf 100065222246416)) (node (lf 6715326495144419672198) (lf 1597507) (lf 1007667) (lf 1597475)) (node (lf 123705863938193) (lf 100344827939109294114897932) (lf 3375385) (lf 819267))) (node (node (lf 13221666949) (lf 12819243183) (lf 14564384981) (lf 3408215)) (node (lf 29139004497941) (lf 12685107355) (lf 15101305041) (lf 100065759117336)) (node (lf 7969822190145161576596) (lf 55531042021381) (lf 7986667575) (lf 1335403)) (node (lf 29139809902597) (lf 1958095) (lf 3309863) (lf 16912449608))) (node (node (lf 40133852209159) (lf 3557187603) (lf 68725718605909) (lf 3539301)) (node (lf 99516071190661) (lf 139100906021045) (lf 893035) (lf 98966515908636)) (node (lf 8117288054694580748428) (lf 98530627489893313900199942) (lf 114852565098911132447113276) (lf 16912449576)) (node (lf 56628540137479) (lf 5839167571) (lf 3391797) (lf 15033262176))) (node (node (lf 95118293082253) (lf 103916265447573) (lf 139103053766813) (lf 3391859)) (node (lf 47830433718279) (lf 105015911309471) (lf 1648378493627121710) (lf 13087522846)) (node (lf 53328528793625) (lf 1679555) (lf 3260675) (lf 116560447045686)) (node (lf 1532077) (lf 102762974726246480931749908) (lf 3522881) (lf 1532077)))) (node (node (node (lf 2483101701) (lf 11611185293) (lf 1777753) (lf 3342667)) (node (lf 5570207763) (lf 855785096552431766) (lf 15101190303) (lf 123154966773776)) (node (lf 48929945346057) (lf 811075) (lf 111830139851395718072385586) (lf 1335368)) (node (lf 1335331) (lf 14832738501) (lf 3490073) (lf 1925187))) (node (node (lf 2617434119) (lf 16040452263) (lf 15101272277) (lf 3391835)) (node (lf 46732801155093) (lf 8389107771) (lf 15101206689) (lf 116558433779736)) (node (lf 32437673631771) (lf 117111747289221) (lf 8389615707) (lf 12080021544)) (node (lf 55528894275589) (lf 53331750395977) (lf 3457321) (lf 14227914836))) (node (node (lf 40134925950981) (lf 12550840499) (lf 68725987057749) (lf 3457383)) (node (lf 117110136348821) (lf 139100905971869) (lf 1958123) (lf 116558702215196)) (node (lf 86440483642843358226989070) (lf 40136939708425) (lf 139104999932092) (lf 12080185396)) (node (lf 100067236438178) (lf 5839151123) (lf 3522869) (lf 876644))) (node (node (lf 918828892453707908) (lf 846776247694688404) (lf 139103322218701) (lf 3187075)) (node (lf 47830836371463) (lf 12819292335) (lf 1941713) (lf 123155906297886)) (node (lf 53328528777241) (lf 1794243) (lf 3416479) (lf 12214648886)) (node (lf 1532067) (lf 990910679573217476) (lf 3293509) (lf 1532067))))) (node (node (node (node (lf 1335429) (lf 4094042157) (lf 1761367) (lf 3375433)) (node (lf 9961593105863934074886) (lf 11437512784544503578662) (lf 139103053717661) (lf 3383707)) (node (lf 100615985504407) (lf 516157) (lf 958547) (lf 138549069316126)) (node (lf 6509830161) (lf 6241787981) (lf 3383707) (lf 1597512))) (node (node (lf 78582687194285503361908741) (lf 7449485359) (lf 53332287348761) (lf 3375445)) (node (lf 1220629) (lf 12416622745) (lf 1761439) (lf 138548129792016)) (node (lf 10330573015638421454856) (lf 1613893) (lf 8389566549) (lf 15033172003)) (node (lf 1351843) (lf 1695823) (lf 3490077) (lf 14227767368))) (node (node (lf 10134610055) (lf 3288702993) (lf 12765696388745191374874) (lf 3473761)) (node (lf 83418980732527781374738436) (lf 4094009373) (lf 13134604257418382426148) (lf 10201423896)) (node (lf 120409073885339) (lf 47834058006599) (lf 16980598971) (lf 14227767336)) (node (lf 1368103) (lf 123709085573265) (lf 3244331) (lf 14362116182))) (node (node (lf 84122371432581) (lf 11363464594523139899412) (lf 68725718491165) (lf 3342701)) (node (lf 17044108140563) (lf 1564735) (lf 68726792429613) (lf 138548935098396)) (node (lf 1318945) (lf 12101460473106039095304) (lf 1024097) (lf 12080431156)) (node (lf 1333088032240467976) (lf 8043744303020015894674) (lf 3522871) (lf 16912449638)))) (node (node (node (lf 1597575) (lf 7315234853) (lf 12618104419557713788950) (lf 3490121)) (node (lf 6493974569610265067656) (lf 93696104730988573316399126) (lf 15101288663) (lf 9663963152)) (node (lf 118209782145171) (lf 499745) (lf 974931) (lf 12080930868)) (node (lf 123705863954577) (lf 5167947789) (lf 3293455) (lf 14362894422))) (node (node (lf 11074117765) (lf 7449468943) (lf 48933972287513) (lf 3490133)) (node (lf 29139004465171) (lf 94905178124558541550665754) (lf 6510321745) (lf 10939990040)) (node (lf 101715631349911) (lf 46734143692805) (lf 7852433461) (lf 835619)) (node (lf 1351717) (lf 5302181903) (lf 3178789) (lf 835656))) (node (node (lf 13356032135) (lf 1466419) (lf 1794203) (lf 3391845)) (node (lf 117110136283283) (lf 68723570810909) (lf 13208400242012121219110) (lf 10469269532)) (node (lf 85837127663781805736280084) (lf 56629748359175) (lf 68727732019293) (lf 835624)) (node (lf 56628540153895) (lf 14027432081) (lf 3440943) (lf 138552827412566))) (node (node (lf 9887797121270329483268) (lf 93091568025196665124454420) (lf 123709890977949) (lf 3342703)) (node (lf 30238650343447) (lf 4228309023) (lf 15906480301) (lf 98966650126366)) (node (lf 53328528793629) (lf 745551) (lf 3195139) (lf 12214362166)) (node (lf 10994736881380318609442) (lf 102762089264516544363790356) (lf 3350935) (lf 10994736881380318609442)))) (node (node (node (lf 1089541) (lf 11879686309) (lf 14564384979) (lf 3244363)) (node (lf 7674638256168252850312) (lf 855785096552530086) (lf 1843415) (lf 9664225296)) (node (lf 7895918115861830975622) (lf 565315) (lf 811091) (lf 1335363)) (node (lf 123705863905425) (lf 14027432133) (lf 3408153) (lf 1597540))) (node (node (lf 13221798021) (lf 11879702671) (lf 119311441764505) (lf 3473751)) (node (lf 46731190542357) (lf 9224227824150620029082) (lf 15101304993) (lf 10201096216)) (node (lf 7969822190145161576584) (lf 97926090784102505085681668) (lf 1777849) (lf 1925283)) (node (lf 55528894308389) (lf 1695887) (lf 3375401) (lf 117661971955796))) (node (node (lf 40134925950983) (lf 3959873587) (lf 51133398294557) (lf 3359079)) (node (lf 117110136316053) (lf 139100906021021) (lf 909419) (lf 100066027552796)) (node (lf 8117414157133615939724) (lf 98531217821735768159698950) (lf 139105067049149) (lf 100067638165556)) (node (lf 88858040197222780681601030) (lf 6107603027) (lf 3424565) (lf 15772418144))) (node (node (lf 112710479126669) (lf 846777897163571364) (lf 123709890928845) (lf 3539315)) (node (lf 47832447000599) (lf 12819325111) (lf 1958095) (lf 10603790366)) (node (lf 2214846481) (lf 1794253) (lf 3293443) (lf 117659958689846)) (node (lf 1925293) (lf 102762974726248130400518164) (lf 3547567) (lf 1925293)))) (node (node (node (lf 4630585349) (lf 15906218149) (lf 53332287348821) (lf 3391821)) (node (lf 1812127763) (lf 855784546461073558) (lf 1843359) (lf 9664495632)) (node (lf 48929945329673) (lf 1614019) (lf 2056403) (lf 14227767331)) (node (lf 303139) (lf 15906480325) (lf 3522841) (lf 1597547))) (node (node (lf 4764917767) (lf 1450033) (lf 123709622493337) (lf 3277149)) (node (lf 29139004465157) (lf 68723570860085) (lf 1013430876934635680) (lf 117657945423896)) (node (lf 50029859676187) (lf 112163408068740) (lf 8389615675) (lf 12214255656)) (node (lf 88253503491431971867082756) (lf 44535388905489) (lf 3506473) (lf 14227955796))) (node (node (lf 22541666230281) (lf 12148170899) (lf 53332555767837) (lf 3506535)) (node (lf 117110136283269) (lf 139100905906333) (lf 1925347) (lf 117658213859356)) (node (lf 10551816850933027127318) (lf 44535120453641) (lf 139104060407996) (lf 116560312827956)) (node (lf 95668720124038) (lf 6107586579) (lf 3359031) (lf 1925220))) (node (node (lf 1171471) (lf 846777897163456660) (lf 123709890863261) (lf 3219847)) (node (lf 47832447049751) (lf 12819292319) (lf 1941681) (lf 10604019742)) (node (lf 2214830097) (lf 1925339) (lf 3482023) (lf 12214689846)) (node (lf 1925307) (lf 990910679573217428) (lf 3342661) (lf 1925307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fb61a584250815 0x9fa3f7c3510815 0x70e06c81c305b2 0x103a3f8c25b0531) (w 0x1a0c32747f387aa 0x104c287840c8feb 0x16542c38633081b 0x109c3fbc1270827)) (q (w 0x1fee34386328ff3 0x146414547fd8c0e 0x160432e85e509a2 0x103431b86390afe) (w 0x14d42bfc34b039e 0x200634385de8fff 0x48c14488038b2a 0x1a02402c0bd04a2))) (q (q (w 0x108c09146818d06 0xd419f480781ee 0x20261f183fd07fe 0x5540ad82b50291) (w 0x20363fd85949017 0x146c207480f881e 0x147c1ff48118a22 0xa2240ac5591027)) (q (w 0x156240bc0ff04a2 0x10841f848198a86 0x3fc208481b87aa 0x20761ea85350842) (w 0x141c16180b504d5 0x20643b6481f8a36 0x208e26084cc9043 0x209635d84410f4d)))) (q (q (q (w 0x1aec413c4430f55 0x168e34185a29053 0x20ae31986870c4d 0x175e2eb867b0b49) (w 0xfca416c5430ab9 0x19cc28e482f9056 0xb6c2ae46738b0e 0x19c431b48318a86)) (q (w 0x20042e948338cba 0xa7617f829c906b 0xa6241bc5170991 0x1a0c314483985fe) (w 0x5442eb826e9077 0x18ae33d862a8baf 0x16960a883f50b4a 0x156a41ec2a70e79))) (q (q (w 0x20042f8483f8a86 0x210e2ef82869083 0x99a422c25104d9 0x169a133c2710a12) (w 0x190430d42718b02 0x16060f783710b92 0x97e067825f04f1 0xfbe1f7850707ed)) (q (w 0xfde0f7857b0b95 0x15722d3c5190991 0x121c1ff45cb85ba 0x212610b8200908f) (w 0x157a425c6830ba9 0x176a426c48909d6 0x2146317884f8c92 0x21561f9885384da))))) (q (q (q (q (w 0x215e32886710c59 0x80242cc4c907e6 0x146c1fa485b85ee 0x1924317426f84de) (w 0x217e297885490bb 0x195a430c4e30abd 0x219632688638d0e 0x146c1f9486789a2)) (q (w 0x17262e481ee90d3 0x52435c4810b95 0x1c4a37ac6eb0dea 0x21b60d481ab0536) (w 0x1f0a437c5670f9d 0x1d7a438c7b50856 0x148a439c75d0856 0xa9c3af487584e6))) (q (q (w 0xa8c35a48778d7a 0xa9c3ab48798d66 0x1dd243cc879054a 0x1af243dc7730856) (w 0x1d1a43ec6bb0856 0x1a0c2dc487f8856 0x19ec2f948818baa 0x161431d48838b76)) (q (w 0x9aa442c5e7082a 0x5e435548878a36 0x182e33d860a9113 0x15c2445c0630d15) (w 0x42e3888d8cf2 0x224616d8200911f 0x22422ddc67b0b75 0x223430b489185aa)))) (q (q (q (w 0x9a2446c3710002 0x96c13d489384a2 0x18a43418608912b 0x22661288286912f) (w 0x80244dc0770121 0x132216bc2d705be 0x15ec2bc489d836e 0x15ee28b84c48af3)) (q (w 0x15f4314864f07da 0x18e2327c6090afb 0x22862f2889f8c92 0x1fc2451c1b703c9) (w 0x229635a86b310f2 0x14bc22f80c107e1 0x22a62b386ca914f 0x22ae1ea85350815))) (q (q (w 0x205a456c8a10819 0x152410048178a6a 0x22be450828a8a93 0x183a3fcc0f10ff1) (w 0x22ce2df88b18c92 0xfb22cfc5850b3d 0x2dc36a48b5865a 0x18ae3158684916f)) (q (w 0x15c62b985710001 0x4a22b9c5871085 0x1941b246858b2e 0x1d7419687649087) (w 0x1dec19687729173 0x1b4c03286da9177 0x22fe12d8276917b 0x7a42e0c5850b81)))))) (q (q (q (q (q (w 0x16142f348c18c22 0x211605e88448bcf 0x7ba2c2c5850bb9 0xa8c44a45dd911e) (w 0x171e2e381ee911f 0xdc244ac519050d 0xb4c10046178c2e 0x1a0c2cb42d385b2)) (q (w 0x230e09485d58baa 0x1b6a462c7f50c11 0x1fd42dc48c7816e 0x232e01982789193) (w 0x9e2466c02b00d1 0x2f413648cf8436 0x19c430648d18a5e 0x22de05e88b68c1b))) (q (q (w 0x1a42469c2a3117d 0x1fc246ac06500c2 0x20ec2cb48d78546 0x236e22d83ec91b3) (w 0x15ae2b6856b0001 0x166c2b6c6710b79 0x237640684108b7b 0xf5429a80f7100e)) (q (w 0x237e4578410900f 0x1522470c58511a1 0x2364091454989c2 0x68c46848e387e2) (w 0x3cc09348d1833e 0x1fe60ba87f891cb 0xa322ccc67b0b31 0x1592473c53505de)))) (q (q (q (w 0x144414248e98a86 0x117c36b4285851a 0x23ae07886f0851b 0x1042476c5670ea9) (w 0x159c3c148ef8a36 0x23ce05c812891e3 0xa2a47ac1b703cd 0x9aa2c3c5870bbe)) (q (w 0x140c2efc59d109e 0x213e03287f68a07 0x25247bc0f10ded 0x19437648f9849a) (w 0x19447a48fb8dee 0x23fe343860691fb 0x240632486530995 0x16da481c0670121))) (q (q (w 0x92435349058d0e 0x237e29a88de920f 0x23a484c2ef1131 0x1cc481490b8476) (w 0xad615a82e29207 0x14d414788a10821 0x86e10d82e4851f 0x9aa052c0a507cd)) (q (w 0x22cc1b242e3906a 0x194196842f03d2 0x243619384049167 0x1312487c3e10801) (w 0x1a1c326450d8a1a 0xa9408382989223 0x9b428c84c69227 0x7a42de8128922b))))) (q (q (q (q (w 0x201e2118806922f 0x148a48cc06503d1 0xdfc26f87a1014a 0x3408b40a589c2) (w 0x2dc36b47a18022 0x247621e85389237 0xfc248fc4390a71 0x4fc2c0492188ca)) (q (w 0xc08b4923827a 0x225c1b44925800a 0x96c46588d2912f 0x1fcc41583f09197) (w 0x19402f8698924f 0x24ae324865e9253 0x1042496c52b07e5 0x24ac307492f9066))) (q (q (w 0x9740e282768c1f 0x1a0c32c492b83ea 0x134027829a9263 0x24ce4628364809b) (w 0xd9249ac51709a1 0x11409b49378ffa 0x206c4158410826f 0xf54298834b0842)) (q (w 0x192432f84d09273 0x9ba31cc6390a32 0x9be06082cf08ca 0x14c42088639051d) (w 0xfd43158554851f 0x18e632486528c57 0x197249dc4e30ab5 0x24c4314465d8ce2)))) (q (q (q (w 0x22e421083f29263 0x241432b493d87aa 0x8cc08481de920b 0x24fe14b82990352) (w 0x18ba040c0811245 0x1764137462f9202 0x39414d426f8c5a 0x19c43284901838e)) (q (w 0x9e4158821a8ca3 0x34413f421b84f6 0x157429082788ce3 0xfb41f98451014e) (w 0x148449d84ca9247 0x250613f8279035e 0x18ca0a2c145056d 0x104426486339222))) (q (q (w 0x2446260834b065a 0x2424c2351091 0x18c1b445798af2 0x25161a5828e9287) (w 0x102a4a3c34b09a5 0x18a434189498c6a 0x216e17e885a8c53 0xa5a4a5c1f905c9)) (q (w 0x150c17e8565047a 0x1fc411c829a847b 0x8f4100423984b6 0x14023f8c2db05aa) (w 0x1304267494d89c6 0x233e467827a929f 0x13422fac5f70be9 0x2546298834b0982))))))) (q (q (q (q (q (q (w 0x16723f8c25b0fe1 0x12404746398c72 0x23fc1b24953808a 0x12c14b46578cae) (w 0x255621087f291ff 0x14e232dc67b0cb5 0x11e41ff467b8886 0x14bc060892092af)) (q (w 0x249e1ea892692b3 0x16b24adc34b0815 0x18bc1f645ad8bee 0x1ed416586da8c5f) (w 0x96c083883892bb 0x1c0407f877c9073 0x1ed419687e092bf 0xbc10e81c492c3))) (q (q (w 0x6a40ee4963834e 0x9860d5826083bb 0x130a1acc32106b1 0xc8c1f344c3864a) (w 0xd0e18f834287cf 0xd0219fc31f067d 0x6a40ef4341863e 0x7160d381c483bf)) (q (w 0x212241cc2a11071 0x13542744849834e 0x75e0d081d689d3 0xcea0ecc1a103b1) (w 0xc5c19c433b862e 0xd5618c83548673 0x6fa1abc31906ad 0x135c27a41bf833e)))) (q (q (q (w 0xcde18b833689eb 0x21120e0c19f0381 0xa8c46548458a5e 0x6460c889029197) (w 0x1fba3f6c5310fd9 0x14b444e47ef8a62 0x239e07f88e6913b 0x9ba481c5271241)) (q (w 0x7f4495426f8a4e 0x20261be88089243 0x2488c5311221 0x15bc00045778aee) (w 0x62ba80008adf 0x7ba013c583004d 0x17140f745758b86 0x8562e6821483df))) (q (q (w 0xaba118c5cf0461 0x17ac15745838bd2 0x170e3098370855f 0xdc22e2c61506e1) (w 0x186c1b845cd8c32 0xdc630e83708b9f 0x111a1cac61f0729 0x19d428e44478c7a)) (q (w 0x147633b851c8bd3 0x8522c1c6870b05 0x1a0c1ca42158d06 0x111e3418446872b) (w 0x16722f4c6830bd1 0x19242d5459d8c92 0x16a62fb85a88b57 0xaba013c5f7004d))))) (q (q (q (q (w 0x19f42ba42af8bee 0x170e33e85c28aeb 0x15ba2c4c67f0b11 0x19fc0f7456f8cfe) (w 0x171633f85c483df 0x17ea2d8c6790b61 0x19ac00045eb8cf2 0x173633585cc8003)) (q (w 0x17f22c7c6410b1d 0x190430145f78c82 0x15de32085768bf7 0x16322e7c6410b9d) (w 0xde400a458d8bde 0xc8e191801486f3 0x5218fc31f0029 0x1e7c00a45ef8e2a))) (q (q (w 0xc5618a80148bfb 0x52190c3210029 0xdd400a4325864a 0xdf61be801486eb) (w 0x52301c7430029 0x1e1c00a46138f2e 0x18663c580148c2b 0x5230dc7a50029)) (q (w 0x1dc400a461d8f1e 0x18f63cd80148c3f 0x52320c6b90029 0x1d6c00a46498f26) (w 0x5636c80148cd7 0xe02009c0130701 0x241c046758e32 0x3e00783808013)))) (q (q (q (w 0x130a1c0c7370ce9 0x6742f744c3835a 0x17f639a85fc8bdf 0xc9218ac7170629) (w 0x1c2c3014325835a 0x184e39686128c07 0x186233ac71d0c29 0x1cec30d46198e42)) (q (w 0x1876392861c8c37 0x18f230fc7130c3d 0x1abc320463d8e62 0x192639486488c83) (w 0x52335c70f0cd5 0xddc40440158da2 0x19e60db89148cef 0x19f600780090645))) (q (q (w 0xbbc40b88410625 0x1a0e0db84ca8cff 0x169e0db85a704d1 0x136c275849b0cf9) (w 0xffc40a83e507c6 0xb14373467d88f2 0x94c2ee46878586 0x9ac0da86b984aa)) (q (w 0xac0e246d984ce 0x169a38ac27b119e 0x169e296884b0fea 0x1c5e17780ff0511) (w 0x256238cc5e70511 0x18a61a583d50c52 0x1cde248849b001d 0x16023a1c85b0531)))))) (q (q (q (q (q (w 0x132426a820b071a 0xd2c3b34581898e 0xefc1ca475b8eba 0x1394233832b00da) (w 0x1bdc177877280db 0x10842988628872b 0x57c04081608c53 0x19fa040c1610106)) (q (w 0xb8c40b40838586 0x19fe17782e384a2 0x1dc62ec8651098d 0xa6a3c3c3270805) (w 0x39420d478b92a6 0x1e4e01982768f1f 0xcda3cbc92104ba 0xf5c446479b8bf2))) (q (q (w 0x2dc1f7479f87b2 0x202646c83ee8f4b 0x117c05b88418252 0x20ec434826a911b) (w 0x10d429c48699096 0x72c0e885dc922b 0xcc10f81c49243 0x1574290827704f2)) (q (w 0x1e5c13c40338abe 0x3a42b8479784ba 0x27e04f81409257 0x5124acc1cf129d) (w 0xa0c0f4414584ba 0x95c2ee4965824e 0x259e0f382870372 0x25a60d0819f03c9)))) (q (q (q (w 0x25962e0859f12c9 0x608180010b25 0x2ec05680f30af1 0xa22081c129024e) (w 0xfb22c9c0e904b2 0x39c091496b88a6 0x143c144496d815a 0x20ec40083f10a36)) (q (w 0x3bc09185970b2a 0xe861d0807c92df 0x25c607480a90245 0x13044b9c1cf09a1) (w 0x25de06e83fe92eb 0x2a42bb4979890e 0x19419683688153 0x25f60e6828a92f7))) (q (q (w 0x25fe02980ed024d 0xffa495c0f31255 0xc5c1f64981814e 0x198c27449838636) (w 0x261e26a85c3130b 0x13a2310c5c30c41 0xc5c42144e98416 0x136426349898632)) (q (w 0x263628c84d09317 0x263e0d0819f03cd 0x264627283330af9 0x253a4c9c03f09a1) (w 0x4a24a7c2270446 0x264a4cac0590176 0x129c383403d807a 0x265e1c484e89327))))) (q (q (q (q (w 0x13124ccc2e7050d 0x1940f3499b8982 0x3c009861e933b 0x14842ae499f8012) (w 0xe4426249a184fa 0x269627484ca9347 0xd9a4d3c4e30ab1 0x13544c549a980ca)) (q (w 0x26ae1dd83669317 0x79a472c05311c9 0x3c30949ad8042 0x7aa4d7c0090026) (w 0x7aa4d8c1b900b2 0x15f24d9c1290b7a 0x13122bec3850712 0xa2a4dac4d509b2))) (q (q (w 0x13b441f49b781de 0x1e5c10049b985b6 0x90412185c89377 0x24007861c937b) (w 0xfb24dfc7cd0026 0x22444dd49c187ae 0x270e29989589377 0xda24e2c90503d1)) (q (w 0xd924e3c59b0c1a 0x23240f349c98662 0x13040e784c91397 0x25641d684d0939b) (w 0xeb60e785330982 0x95c12c82f30bb9 0xbce07789b7050a 0x7944acc20b098d)))) (q (q (q (w 0x26dc17985090366 0x19642f385c10fea 0x4ec2b742f38cc2 0x273e1518914936f) (w 0x106411c89b91375 0x1c742b387b50a72 0x26ee03287b30546 0x19d24e8c39d067d)) (q (w 0x200c2c949d38026 0x18044b8856e93ab 0xeb42f283550b3a 0x73c179828509a2) (w 0x22f43d784c10a66 0x10d42b387b512f2 0x1c6c029805907c2 0x3bc03287850f62))) (q (q (w 0x117c2e588bc92e3 0x3c4e949d788a2 0x22f42e584890012 0x12944eb896f016e) (w 0x1ed43d985430942 0x25c43d3852b0ace 0x1943b988fb072a 0x1943d689bb094e)) (q (w 0x18044db815e92df 0xeb42f283550b56 0x73c179828509a2 0x22f43d784c10a66) (w 0xe542b387b512f2 0x1c6c029805911f6 0x1dcc1f087850f62 0x1e9c4e784a700ca)))))))) (q (q (q (q (q (q (q (w 0x25bc20e842d023a 0x1ed208ec0650f5a 0x150c29142f38ace 0x18e631c812886ab) (w 0xa8c45f88cb0389 0x15b418581e8917b 0x159c3f048bf8b36 0x2244276855a91f7)) (q (w 0x26542b8496f8402 0x148a4b8c97f12da 0x130c46b89798ac2 0x96c29c84170832) (w 0x105c29144198546 0x106429c84e109be 0x23c220bc2a304b6 0x100413985230a86))) (q (q (w 0x1066004833e84e7 0x9d42b3883f0f05 0x10641cf839d07fe 0x129448a84c304e6) (w 0xf8421a87810942 0x10041ce841884e7 0x12244cf497f87fe 0x1e0425084a5105a)) (q (w 0x1b5c2b3878305ba 0x9cc3ba88bb111a 0x1982139c11d082e 0x200c142499f8bce) (w 0x27540934803824e 0x25aa4dbc92b0ae2 0xef42e789bb87ae 0x7a44bd89bd0776)))) (q (q (q (w 0x166c41d856d0c1a 0x173e196852b0b2e 0x18441ab83bb12f5 0x6cc4598965139a) (w 0x24ac30285c70616 0x49c47289950206 0x265c4bd45cf8b9e 0x178c3fa860d098a)) (q (w 0x171c12b82870bc2 0x27340dc89b70cca 0xcb429584c10a66 0x16da495c80301e6) (w 0x7a412b85738ae6 0x26dc0d9892b0b8e 0x14ac19689cd0372 0x24ae299880301e6))) (q (q (w 0x7a4441c8830625 0x24ac0f6824105a2 0x6e40d989b70bda 0xcb42958533139a) (w 0x13220f6c80301e6 0x67c0d2898f1192 0x26f40d981ea85a3 0xd5c30085fb03de)) (q (w 0x18344bd83650776 0xa0c093859b0ada 0x14ac19682d105d2 0x7be0e681c9039e) (w 0x1be2141c0ef1005 0xc2c48b45ed894e 0xf8421a8401014e 0x20fa2fdc2ef0bda))))) (q (q (q (q (w 0xd64007860189b6 0x24544c982750906 0x106c22485670766 0xf8421a83fd0802) (w 0x200c07280ef0bda 0xe522fdc3270bf6 0x10d41ff4917894e 0xd143c7492b87c2)) (q (w 0x18442ce8843024e 0x10d40f489650b7e 0xc2c48b85ed07c2 0x1bda3c7c28105de) (w 0x27444954965894e 0x167c09480a70802 0xc4b288430c22 0x106c1a283b306b2))) (q (q (w 0x3bc2f683e1086a 0x17ec3c7880301ca 0xbbc25386fe8bdb 0x150c43a897e8bf7) (w 0x1f9c25084a50986 0xf8421a89150fca 0x17b40e785670f7a 0x210a2f6c273023a)) (q (w 0xd5c27484530c9e 0x14ac302866706e2 0x129c381464f865a 0xa0e17782828f1f) (w 0x173a43ac4a70de5 0xcb416882e905da 0x14344b345cf8a56 0x1fd40f4824309d2)))) (q (q (q (w 0x184430485e70b82 0xb441b583bb12f6 0x12c2286c52b065a 0x183422d83bd0c8e) (w 0xd5c45988430c9e 0x2302327c605065a 0xeec286897b0482 0x3cc07486670c9e)) (q (w 0x15b40f3450d9006 0x40c2bc859b0372 0x200c07480f30a1a 0x22342b385cf03da) (w 0x7b6295832d05a2 0x26820f0c1e11349 0x7ac18981af0572 0x191c258845103c2))) (q (q (w 0x18342fa85c10fea 0xeec4bd86110c12 0xcb4295856706d6 0x116c1de84b083c3) (w 0xdc43cf896a86d7 0x183441d864706d6 0x7841ab88430c12 0x40c05386050cce)) (q (w 0xcb41688129132a 0x7bc0e681cf0a56 0x1e7a081c26303da 0xeec42083ed0176) (w 0xda41b581e1895e 0x166441d860d0c8a 0x73408185970b36 0x264c19682d103da)))))) (q (q (q (q (q (w 0x98c4b2878f10ea 0xda2081c52b0ace 0x26241b589b503c2 0x183432287af065a) (w 0x73c0e6883b0fea 0x165c2cd85990342 0xbbc07781271006 0x1f6a081c52b0206)) (q (w 0x1bfc0778803039e 0x40e08185fb094e 0x17b20f0c2dd1099 0x40e08e82730206) (w 0x14cc0e789c509a1 0x167409041ed8982 0xa1405381ef8bca 0x129407781cf12fe))) (q (q (w 0x245c4b287af0942 0x273c3b983e10f66 0x107421684310f4e 0x49a081c11d0206) (w 0x9da08ec1e90b7a 0x9ea139c1ab034e 0x11743c1436b8a42 0x37406f80148a1b)) (q (w 0x40e0c281028b33 0x25ca2e7c7f50989 0x33c2cc45ed8a66 0xc8423983808b33) (w 0x159c30d45fb802a 0x130e26f84c28c8f 0x1b5a327c79304f1 0x199e228845f0b96)))) (q (q (q (w 0x21ba3c7c2b91275 0x120c40c47938206 0xc042b2487589d6 0x1fc445e48b389f2) (w 0x13ec2b248bd8546 0x25bc44882f9107e 0x73c14186fb1166 0x150c4dc88bd0eee)) (q (w 0x1c943e687c90f26 0x1ea40328431030a 0x87c46941038206 0x150c3f888bd0ab6) (w 0x107429c47938546 0x230607786fa917b 0x240a1abc60506ad 0x13942624605816e))) (q (q (w 0x1e22195c5250656 0xe7c19f49039306 0x24ee27a84cc922f 0x2596329885d07d9) (w 0x14cc17681d3050d 0x25ae0ea828a92cf 0x26261d583a90999 0x1b924c9c66909e9)) (q (w 0x83c0df49958982 0x3bc1778284837f 0x269621d8538932f 0x25404b802900f9) (w 0x1f625b855c8053 0x10124dac3e70a45 0x145c31549b788f2 0x21741fa45138a26))))) (q (q (q (q (w 0xe3e1c7815087eb 0xd62315c0670271 0x17e419c49c58766 0x233c0e243398ad6) (w 0x24d43f649cf84f6 0x18be196862e926b 0x20ac45ac52b1169 0x8cc04749d18fda)) (q (w 0xf8420d49d38116 0x2c071821a93ab 0x14c43f940e38006 0x96c47f88d693af) (w 0x150c3f8855c91ff 0x1e9619687a493b3 0x261a4edc04b03bd 0x20cc26649dd841e))) (q (q (w 0x20cc26849df881a 0x8ce11981de93c3 0x1e924f1c4790abd 0x44c4ea47a5885e) (w 0x10ac19683ee93cb 0x58c0b2815493cf 0x6840d1828682c7 0x27a607b841082cb)) (q (w 0xd61fe803507fd 0x48a446c17d1119 0x149c4c148099012 0x2d409149eb88ba) (w 0x27be0c2812293db 0x27c609380650e81 0x1d024f9c4230f11 0xc7418c879912e6)))) (q (q (q (w 0x108c4f449f58cba 0x27de29a831b0632 0xc5203cc0791015 0x9aa4fcc0130012) (w 0xc644b949fb8182 0x150c4354973863a 0x1c6638c863a93fb 0x22ca455c7fb1155)) (q (w 0x120441649ff8a86 0x280e2c286549403 0x9e21d9c3b30835 0x174c1354a05854e) (w 0x10f44ab46738ce6 0xffc1ce840092af 0x28262208538940f 0x13324b9c53312e5))) (q (q (w 0x14d44424a0b89e2 0x1e3417780ff102e 0xc6424f84970de6 0x14e415387590636) (w 0xc6407b8414910b 0x12c20d4a0d8636 0x22ae455864c941f 0x18dc32e89730e81)) (q (w 0x1adc21e878913ee 0x18409349f78886 0x197c44f87ec9423 0x285606988469427) (w 0x1e3250bc3e1086e 0xf941ff4a19892e 0x1e7400789f89437 0x27e611a85008f3b))))))) (q (q (q (q (q (q (w 0x156250ec17b0245 0xe5c1cd83fd0a3e 0xe6e1538538872f 0xbbc50680f70e31) (w 0x127c3c686f30a6a 0x1bce44286b7092e 0x114423b89f31205 0x27c64f887849207)) (q (w 0x59c4f884290f09 0x167c41d8903097e 0x283407b863b0c6a 0x144450c88850d6e) (w 0x1e62379c6f30a12 0x1bcc3b7488592e6 0x124424d879c8de7 0x12443ce46f38de6))) (q (q (w 0x1bcc1e586f30762 0x1e344fb87988de7 0x1bce379876f0872 0x1d623cec2c504d1) (w 0x19643fa889d0736 0x1d0418e876f110a 0x1fb2481c3170f2a 0xc6c4fa87990c6e)) (q (w 0x14d43c286f30f22 0x1dbc481843b0f1a 0x19432b88849207 0x10c43b783170632) (w 0x1e443c289030d6e 0xa2a32bc7410de6 0x1fec20546f381ca 0x131422889a68edf)))) (q (q (q (w 0x150c2958983110b 0x28243c489eb0f46 0x1934313831d062e 0x14c418d83190ede) (w 0x1dbc21287848edf 0x195c15287950f32 0x269415286568edf 0x1e423b7c76f0f1a)) (q (w 0x195c152876f0cf6 0x240e12481ea8edf 0x20624b9c47907f9 0xa9429c498388f2) (w 0x27c61528a0893d7 0x27ce3e385310fb5 0x18624fac8110515 0x1f0400780090026))) (q (q (w 0x51617c814493ef 0x32606480d50c31 0x283623f807702a9 0x25441a581e306c9) (w 0x134411581d69433 0x37413d41d7899a 0x222250fc25b0546 0x30c2bc4889830a)) (q (w 0x4c3204a218162 0x288e3648009001e 0xa22512c85b11d1 0x200407b85351022) (w 0xac41004a278ff6 0x8862ae85590442 0x9aa4f6c16913d9 0x25f40e046b98d72))))) (q (q (q (q (w 0x171c2bb85b10202 0x62c09941c18b92 0xfcc07286e9014e 0x179c42e828b0e2e) (w 0x18c32a86530d1e 0x14ac16884c900a2 0x68c0d0872b065a 0x1c7c1ea81a5033e)) (q (w 0x107421d84410e46 0x67c0d1879c8317 0x179444f895485a3 0x16c629a881701fe) (w 0x2442168c52905a1 0x20cc206479d87aa 0x1e4a488c34b12a2 0x14e24aac19d0e66))) (q (q (w 0x159c393497d8546 0x24be49784d09453 0xf5439785310696 0x2474391871f0e36) (w 0xa8c0d281a1123e 0x1ce415188bd1452 0x263a515c0e512aa 0xd2c3fc45bd8b7a)) (q (w 0x38c0ef4a2d80ca 0xb4c14d811907d2 0x1ccc4aa88d704b6 0x6741518a2b0472) (w 0x1942de812881c7 0x10d44f245bd8852 0x13438d85bd0e46 0x1c7c06780df0bde)))) (q (q (q (w 0x5ec053870901c6 0x67416986cf0436 0x96c11c89550e66 0x33e51588d70546) (w 0x16fc2ce88bd0251 0x1c6c0538065131e 0x17bc10e895281c7 0xbd406582011092)) (q (w 0x60c37486cf0d1e 0x6740b3817302f6 0x38c384419d8e66 0x232c13b829b033a) (w 0x8e412d80cf04f2 0x33e51588d70546 0xa8c29c84431451 0x33c35689550e72))) (q (q (w 0x14c41a584d0819f 0x106a071c1a50342 0xcb4264419d8216 0x8760d2819f0437) (w 0x16f61e88197012d 0x20fa2dfc05f0251 0x127c374484989d6 0x16dc40088e70dd3)) (q (w 0x4c2f748cb8342 0xe8c2248009001e 0x16f404c84bf076e 0x924347819707a2) (w 0x263c4b48051047e 0x1c8c38487331196 0x110c0678711092e 0x20044cb86e88747)))))) (q (q (q (q (q (w 0x1c6c03281e70b6e 0xe8c356819f0342 0xe8e38480cf0e22 0x15b40f380650e35) (w 0x68407b828b0bc6 0x14d4384819f0346 0x1c6a2dec0cf0e22 0x1c6a071c72f01c6)) (q (w 0x14d438485390316 0x1ab415380cf0e22 0x40c35640cf8b7a 0xe8c39389a50317) (w 0x16f606787230e12 0x33c2de82a70315 0x33e1d187270e12 0x28220c5c2a71349))) (q (q (w 0x6844ce43a3854e 0x219410e45bd833e 0x1c6c395872f12a2 0xae443045ef8342) (w 0x1c6c10e872a8d1f 0x25a418282688dd3 0x179c2e0858502ca 0x1c9e152867a82cb)) (q (w 0x33c386852f0bdd 0x1cce053890c8bdf 0x1c7a465c5850cc1 0x25422f7c5ef13e2) (w 0x1c6c39785bd120a 0x17bc35681a10e56 0x68c0b245ef8e12 0x1c44067870d033e)))) (q (q (q (w 0x38a0b2c7090bde 0x1c3429681650cc2 0x1572071c72b019e 0xec425f4165890e) (w 0x38c298872e8bdf 0x243642883f081c7 0x14bc2ec86510dd1 0x25a2374c0cf0e1a)) (q (w 0x179c2e08899060a 0x1cbc10e85330caa 0xa94388872b0e36 0x9a446886ad134a) (w 0x67c0d181a10dd2 0x1c2429780e30e46 0x1c4210ec0cf0e1a 0xd7415284d10a66))) (q (q (w 0x79c2de84c90d5a 0x1764431856d0ca2 0x6940cf81a10ba6 0x686067870d0a5a) (w 0xb0c05388470d9d 0xb44134826d0e72 0x1c6c397852d0342 0x67c0d189150e56)) (q (w 0x10d41f080cf0e1a 0x38c391821d0e3e 0x1dbc35b40cf8e12 0x67e15188fe81c7) (w 0xe5a064c0d70191 0x65450640d78732 0x68e23886768343 0x1c5a0d2c42d1119))))) (q (q (q (q (w 0x14b4341421d8a6a 0x20e0b6808285a3 0x1e72182c53513d1 0x14bc43443978842) (w 0x19de29389908b7b 0x144a2bec52b0af9 0xa8c4ec45058a0a 0x19e629686788a27)) (q (w 0xe5a341c53513e9 0x10bc4bd43978a56 0x19de23086768d5b 0xdc22bec3870af9) (w 0x227235bc45308b6 0x2cc05446cf8982 0xdc0e240a9819e 0x157c28f821f0806))) (q (q (w 0x37416e85cb1342 0x222c35d4037890e 0xf42ee40b39252 0x9a411282ab0136) (w 0x226414581e504da 0x9442f385c10b0a 0xaae06781cf0a66 0xaac0f2820704d1)) (q (w 0x73c12885c10b0a 0x8b42b981e48557 0x270c0e78533129e 0xf404d85768ae7) (w 0x9b4264828b0046 0x16dc42587f51002 0x195c128852d0b72 0x6dc29984c10502)))) (q (q (q (w 0x9b204dc0cf039e 0x9442c282ab0036 0x1472155c2810cae 0x15dc19b853d07b2) (w 0x7c1ae838d09d2 0x195426484c70b02 0x79c0f280390556 0x15d42fb86630136)) (q (w 0xa0432b852d0b92 0x14cc0e784d1075a 0x6dc12885730982 0x26e06789c309ae) (w 0xf7e2a083df0a39 0x14fc19b879f0a39 0xe3430b89870bd6 0xf5c3cd4573819e))) (q (q (w 0x15041ef851d0ad6 0xe34105809b0ae6 0x195426484c706ba 0xa0432b852d0556) (w 0x7944e184d7075a 0x73c26881e70072 0xe606784c10a66 0xfb204dc1bd04d9)) (q (w 0x14c0f3435d912e 0x33c19c438d83a2 0xfc442882668673 0x15642ad84510572) (w 0x140c4814887bf 0x258c0e2815902b6 0x151423a85ca82b3 0x150649889508a3b))))))))) (q (q (q (q (q (q (q (q (w 0x18343288a190991 0x22d4313862d10c6 0x14ac260842107aa 0x15ce1cf855e8a8b) (w 0x160640087fb0d05 0x22d41f98a210d6d 0x10422eec0cf0a5e 0x10a42f5c3dd01d6)) (q (w 0x13222fbc5310696 0x198e296826d1406 0x1a0e091880d0fe5 0x89c1128895099d) (w 0x89e1a584cc844b 0x3dc09244cd8982 0x1c263ef89ae8dd3 0x1c22386c46d08fa))) (q (q (w 0x1c342ac84eb0922 0x1042386c5430936 0xa2a388c5310696 0x1c5e29a8951133e) (w 0x1c6e07c82590515 0x33c2b585910189 0x35606a862a818b 0x3dc07c81010189)) (q (w 0x1c7e21989728c57 0x49a391c0f1081d 0x1b62395c0f102e6 0x33c49046d9819e) (w 0x15ae067856a8e5f 0x1e7a2b7c0cf0add 0x33c2bc4739819e 0x15c606785708af3)))) (q (q (q (w 0x17222bbc0cf0aed 0x33c04045c9819e 0xfde06783f68103 0x15d22e3c0cf0b8d) (w 0x33c0004575819e 0x1dbe06789bc8003 0x1ae23cdc0cf12e1 0x33c51046b9819e)) (q (w 0x33e06781c08f3b 0x1afa0e0c4490955 0x1af23cfc4350882 0x1722423c7b70876) (w 0x1e7c42348698aee 0x1f1c0db87488f3f 0x14d407b8682908f 0x2400786489117))) (q (q (w 0xdc2446c7d70026 0xd1c1b148958af2 0x126c51148978776 0x15ce1ce857291a3) (w 0x156247fc1b704d9 0x10bc3a249218a42 0x2d436e49318e8e 0x24cc262494f817a)) (q (w 0x8e615082389267 0xb824aac4230fe5 0x27ea0fcc1f103f2 0x22524b1c52f0586) (w 0x6dc0f549698652 0x25ee07f828e92e3 0x22624c7c6010fd5 0x3bc1424899839e))))) (q (q (q (q (w 0x247c3eb4991839e 0x26be0b88126933b 0x4924dec0bd0249 0x276c14c49d98b3e) (w 0x284c4a84299852e 0x28243e087b307aa 0x27a6196854493b7 0x1562427c34b109d)) (q (w 0x4da4fac4db09c2 0xb144c7404b8096 0xf8438f41378572 0x83410884c68e3f) (w 0x96c052829a841b 0x8464fa87ea814b 0x9dc13d80d105c9 0x94c12a872e931f))) (q (q (w 0x283619686ce93eb 0x84249ac34b1269 0x1f32108c45108ba 0x73c29984a7126a) (w 0x7fc0fd87810606 0x286643187fb0fca 0xa9417f89a50955 0x13842b2837f06f6)) (q (w 0xa9c3b54a2189ba 0x7943e681b713b6 0x28640e784a70b6e 0x7fc51087810606) (w 0x159425687e5047e 0x137427081fb0fbe 0x6dc20b876a93b7 0x16ec17f81eb0956)))) (q (q (q (w 0xdec2f885f31432 0x1f7c256823f06fe 0x20fc3f545bb80ca 0x16ec18982b90ace) (w 0xb9c11f84db030a 0x16ec4ed86c88b77 0x1ecc26e84e10aca 0xb9c2b245bb8ea6)) (q (w 0x1ffa2f9c4dd09c2 0x263414349db81fe 0x102c3198a0c931b 0x29421083d50ed6) (w 0xd2c298891d0f82 0x3c43fb4a198f9a 0x10a40328a2182e6 0xd2c50c82a50d92))) (q (q (w 0xc0c3a987b30fbe 0x1f342b2849f0e0a 0x13842dd87d7092e 0x1f940ff81fb09ba) (w 0x1dac05e88408b77 0xcb40c2810300ca 0x13c4f24a198fbe 0x283a514c1df03ba)) (q (w 0x218c49a4a0f809e 0xfdc3374a2b8ff6 0x13e027835887ef 0x1f7c50688c91145) (w 0x71c3f2823f0f66 0x28a2464c7530b76 0x62c4da4a29886a 0x1f04464876b04b6)))))) (q (q (q (q (q (w 0xdfc27082a51412 0x7740ef800b09be 0x267226fc5bb03f6 0x23243b582a30206) (w 0x25443e68a290f82 0x1b2448c85b710c6 0x8fc3d987df09be 0x7743a981c70fca)) (q (w 0x1c420eec1fb0b76 0x15dc2da41fb8ff6 0x2f42de41d783ae 0x34c24644df885e) (w 0x1fb2246c3fd0802 0x179c44f82870a36 0x73c4a886610cbe 0xb9c25582ff0f02))) (q (q (w 0xdec26e84e10aca 0x1f7c3d9875306fe 0x12b43f287cd0a62 0x71c052876a86f7) (w 0x17043fa81e9141a 0x10841b186110c12 0x1e0448e87c1065a 0x1a94031824903da)) (q (w 0xd2c1bd87d707a2 0x1f943d987530f9a 0x137428083b90fbe 0x1b22052c1dd09b6) (w 0x22f41088a19134a 0x1f043a984070f66 0x2944ce80a5122a 0x84641a8268814b)))) (q (q (q (w 0xdee0db852d04d1 0x11442438a190f81 0x7dc300855905c2 0x10c426d81ff09c2) (w 0x14b410841f78206 0x182c4d441ff836e 0x7dc258834b0c8a 0x12d43eb81850862)) (q (w 0x1f94270855908a2 0x136c26e85010772 0x7763a987b303ba 0x1c14214834b1441) (w 0x1f5c24b849f0f9a 0x1f940ee87eb0ace 0x7763a987b300ca 0x4dc0fbc25103fd))) (q (q (w 0x1dac2f985331132 0x1b2415282a70f02 0x1d4c3f287df03ba 0x6fc26240a5814a) (w 0x94c13441378992 0x77612b8286837f 0x84605e832d0b79 0xdfe19684551381)) (q (w 0x7aa25ac72f09a1 0xf0a26dc1b30486 0xcd426444dd8c42 0x7342b844e18372) (w 0x3d42bc45b58b8e 0x204410e45bb81d6 0x4042b845f381fe 0x8a411684ce8c03))))) (q (q (q (q (w 0x130415581e68453 0xcb441b422d836e 0x258c28d88a68557 0x15c2267c5851076) (w 0x3d4092460b8186 0xd4c208462180a6 0xfb22ddc5bb0af2 0x1c1a322c3331346)) (q (w 0x127c37646a5893e 0x173431f84688d93 0x7ac11181d888d3 0x127c3b141d983ce) (w 0xb0c13342238dde 0xd1c1b845cd836e 0xb040dd82668c7f 0x1d4e07886c88e0b))) (q (q (w 0x17223b5c49f0ded 0xa8414d478184ae 0x6e00d89ac8f67 0x1b323d9c25b0f65) (w 0x16cc0ec47c1893e 0x6c4160826683b3 0x1f3624f86fe8b67 0x115430b47d78fa2)) (q (w 0xafc0df47df88c2 0xbac17885c6837f 0xfcc1c583388fcb 0x534189433987e2) (w 0xe2e2b88664829b 0xb360d882cd04cd 0x19961a6805706c9 0x802269c1cf09a5)))) (q (q (q (w 0x29416b4201814a 0xb4e05282d285af 0x22423f5c0a510b5 0x2943f84837814a) (w 0x1d0e05287428fe3 0x3a004c0a50011 0x294009400f814a 0x1cde05287368027)) (q (w 0x25fa42dc0a512dd 0x29420c4891814a 0x1e4e05287928833 0x882289c0a50a25) (w 0x2945124221814a 0x22f6004866a814b 0x232636b88390d99 0x187a4b7c2ed0b91))) (q (q (w 0x186a4bfc0090026 0x3c31e499d8026 0x1c424d1c0090026 0x3c45e482b9056) (w 0x4c30149a98026 0x130426349ad8012 0x286618082009383 0x2676004800f1339)) (q (w 0x289615d82c10b91 0x1d8a514c2cb0da5 0x1042517c6c1017a 0x69c13d4a31869a) (w 0x13042644a338356 0x28de38687d0946b 0x22dc35480c10d65 0x6a43d0829a916f))))))) (q (q (q (q (q (q (w 0x1e8616b882c8353 0x28c24f6c0f113d9 0xbd410040fd81fa 0x94410e42f585f6) (w 0x23a41da84aa85f7 0x28e627688189463 0x24009800f0029 0x246e48d86b49477)) (q (w 0x1aa406580d90c81 0x111e29e8446947b 0x14f625184a91119 0x26b219cc0250671) (w 0x3c4bf49ad801e 0x28fe27184c692ff 0x19224b4c32f12d1 0x15e2520c10d0222))) (q (q (w 0x1912521c0ad0176 0x29163fa883b0982 0x291e1a589370815 0x1c3a524c21f0401) (w 0x2542525c1a7111e 0xd92419c7111066 0x110c09a4a4d8c12 0x2dc36041358326)) (q (w 0x2dc3554a4f8dc2 0x150449e4a518d9a 0x15240a2493d8eca 0x278418241458402) (w 0x29561e884be94a7 0x20ae1ea882b1169 0x18aa338c2dd0ce1 0x215c4914a578042)))) (q (q (q (w 0x132242bc52b1282 0x14ac260834b1156 0x259426448ab865a 0x290c1b849238a56) (w 0x25964ec863a9283 0x222a4ecc2dd10ad 0x24dc3884a5982f6 0x296e3ae87670eb6)) (q (w 0x2216295888507d9 0x49a49bc9370609 0x18341b349c7938e 0x7ee0fd859494bb) (w 0x28fe32884c1147d 0x27622e7c5510b9d 0x112424549d981a2 0x297e2a884c48917))) (q (q (w 0x1d8a2e7c5cf0c69 0x173c3884a618ace 0x13222e7c4c11056 0x1fd42f483f304ca) (w 0x48a132c52f1076 0x134190482b8baa 0x27461ea89d0809b 0x944453885112c5)) (q (w 0xcb441787ec94c7 0xbbc2d84a6587aa 0x29a62b887e494cf 0x48a535c3cb097d) (w 0x14d43be4a6d82e6 0x228410e4a6f8a62 0xbbc402481d903a 0xbfc489480582e6))))) (q (q (q (q (w 0x244e2b387d29143 0x1b02538c5670fa1 0xd4444a4a738ace 0x1c643f9489586a6) (w 0x25be174896e8e33 0x20ec2de833904cd 0x1f4a19cc52f1096 0x221253ac77d0e4e)) (q (w 0x20ec3fa82650a76 0x14ee0788a6c84cb 0x221625184a912fd 0x1b024bfc2d70ab9) (w 0xcb41324a6d893e 0x18d43f642658982 0x218c01c4a7784ca 0x22be457840e94f3))) (q (q (w 0x14bc0db832d10a9 0x214e42983f090ab 0x29e21e0c3c11285 0x131c32a864d0b82) (w 0x250e12884c1036e 0x26d600881ab1369 0xed62a183b50ac9 0x151242bc32d10ad)) (q (w 0x24f22a2c7651172 0x134a49ec7650a56 0x150c2b284f11426 0x2162269c34b0a62) (w 0x215642a8a138a32 0x21523f9c9650fe5 0x215629781b7065a 0x25a24b2c9650e21)))) (q (q (q (w 0x14244574969862e 0xf5407b81cf124e 0x161432886788a13 0x131a493c6310c5a) (w 0x249c32888a7132a 0xf7c13384e30bb2 0x1b624cac52f036e 0x161413342cd859a)) (q (w 0x99c347867894f3 0x89e29882268cf3 0x14bc061890d0135 0x14bc06183351426) (w 0x197427080388d1f 0x17842f187f50ada 0x9440db84c10a56 0x240078674921b))) (q (q (w 0x17541334a138026 0x1a3c4a1877294f7 0x13b427d8451014a 0x150c41f855d09c6) (w 0x1c743d687af036e 0x1a3e3ae83d50a5e 0xb5c16f84f90149 0x1b6c060899485bf)) (q (w 0x1c743d6854305be 0x17624cac2b907aa 0x6dc13383df147e 0x1ebc51b8a3f8a5e) (w 0x20a64148543017a 0x1ebc05e8543147d 0x14e415286bb0f5a 0xae41ea89951052)))))) (q (q (q (q (q (w 0x27fc16b48298d1e 0x298c10e86db0dee 0x1ebc3b98251121a 0x26561ea871d0f5a) (w 0x24343b5c21d0ed5 0x1ebc3b987ab04a2 0x1a3c41489950f5a 0x13ec052468f8eba)) (q (w 0x1c6c17480ce89f7 0x6d42f3889912ce 0xfc442986310362 0x73c128852f07aa) (w 0x1a3e34787448e37 0x12d227dc4ed09f5 0x9ac28c825504a6 0x18c4313858510c6))) (q (q (w 0xae40d881b51036 0x156441f83df08a2 0x27cc1a5854309f6 0x1f7439687950fb6) (w 0x14bc1ea840710aa 0x1cb44e8873087bf 0x20fc2ae84fb08a2 0x11341f3481b8a86)) (q (w 0x13ec00881ab0a46 0x27a437148298a86 0x11d44da48538dca 0x1564228885305be) (w 0x3042a1881b1052 0xfa420384c307be 0x14bc0db862e87bf 0x114441488208c5f)))) (q (q (q (w 0x130c1ef87670a8a 0x1a3c2a5840707d2 0x114438d87da87bf 0x1bfc45982d70aba) (w 0x14d45318a670dc6 0x1f74396877b0a86 0x1c6e32b83d510aa 0xf5431784511059)) (q (w 0x1bfc17c8a189037 0x1dec3ed8a6709a6 0x138c276881b0e5a 0x1dfa40dc83f07aa) (w 0x199413485dd04a2 0x18242c2885d112e 0x132c2d386550ca6 0x195c1ea81b7065a))) (q (q (w 0x27fc37f44cb8a5e 0x1dec3718a6705ae 0x146413448298e5a 0x18c435b85851246) (w 0x225c33285dd0af2 0x132c2d384d50c12 0x195c1ea81b7065a 0x20a405880c30a5e)) (q (w 0x206c38d80c10572 0x24f452b88328997 0x15140e788ab08be 0x1d5c32b83d50ece) (w 0x1a3c1ef84cb0eca 0x1c9c50088b687bf 0x135627d883e8997 0x215438645dd8e52))))) (q (q (q (q (w 0x132e1ea85dd0996 0x22da2eeca750d89 0x1b8235bc6af05be 0x1adc393872905be) (w 0xf5442a80bd0182 0x18ba265c4cb146e 0x20fc2ae84e308a2 0x15a2317c3d50a86)) (q (w 0x19943ce86890a96 0x18bc15c85a70c12 0xf7c2658657065a 0x28dc1ea868f10aa) (w 0x3c452d44cb87be 0x1c9c35980650446 0x88e3b188b907aa 0x1fd42b589850989))) (q (q (w 0x196408080f908c6 0x24f44a888330c56 0x13040e781b30372 0x1d5c3b385451156) (w 0x1d9445c852b0446 0xf541ef84cb0eb2 0x29da111c68f0a96 0xf7e1ea874f0a62)) (q (w 0x18c42cf853b0d91 0xcb429780bd07e6 0x1d2c39386b107aa 0x9944a443df87be) (w 0x1cfc29a874f0696 0x1d3439e83d507be 0x29e2111c68f0446 0x269c26342658572)))) (q (q (q (w 0x17c0c189b287bf 0x128c2548a128997 0x15a60c2888a8a8b 0x12fa317c4a31345) (w 0x256a344c4430326 0xac4170468f8a62 0x1c6e12889628e1b 0x52240dc80d12a9)) (q (w 0xc41d0444f889e 0x1ce618d87388743 0x312391c3db0e45 0x14b404d40c581c6) (w 0x133629884cc8137 0x1382414c5331131 0x14ac1bf44e18a56 0x6a60d581a886ff))) (q (q (w 0x14f20a2c2d30289 0x108c445453d893e 0x21562988a2a90a7 0x2252108c42f0421) (w 0x3bc402488b8632 0x225629889de900b 0x892341c4230d05 0x14ac42c422583a6)) (q (w 0x225e298893490b3 0x2592322c52b0c89 0x14d445748998852 0x1c6629a8718915f) (w 0x16ea01cc1b70071 0x5ac04045bb8a62 0x33e29a80ce8103 0x250a0b5c5330449)))))))) (q (q (q (q (q (q (q (w 0xa9c33d42258a5a 0x1ba603286e89247 0x1fce03280f70fe5 0x6a2496c32d1259) (w 0xa04525886d025a 0x8f414c82ff0f26 0x96c15182630a72 0x6a61118407025b)) (q (w 0x1b82436c5690fa5 0x142422885cb14b2 0x214e0bd88528a13 0x29bc43685690a11) (w 0x214c36d45098a86 0x1dcc284854310d6 0x117c2e586a88a13 0x142435d485388a2))) (q (q (w 0x142611181a90e8a 0x23a4436c2f910b5 0x270c37b84f11166 0x189c2f3886311ce) (w 0x73c38e85430c62 0x117c2e586da926b 0x24d41f8493d88a2 0x1ebc1ea87ad0a56)) (q (w 0x209c3a28773127a 0x150c28482a70a72 0x1dea284c2230352 0x1de2413c66713d2) (w 0x3c43788827093e 0x150c1ea80651132 0x19ec41387789133 0x1df444c86b510f2)))) (q (q (q (w 0x1fca413c54304c6 0x216a3f9c82714de 0x226645988370f2e 0x179c3fd85f30e02) (w 0x1f6c49686310c4e 0xa9c398854307aa 0xc0443649358d8a 0xc062a1872d0dfe)) (q (w 0x15061ea85411259 0xb9c14780ff0601 0x15041a583d509a6 0x1f42147c935039e) (w 0x25ea269c6c31246 0xa3c269486d85de 0x1fcc49a81cf0a82 0x21ac369428f904e))) (q (q (w 0x15a4403874b02f6 0x14ac53244d38a86 0xa9c33d874b0e9a 0x1cfc1a584d30d62) (w 0x6a4284828f0e9e 0x120401941a98446 0x108435d403385ba 0x1c9c3b9428f8846)) (q (w 0x174c400876a89a7 0x1d740db825104da 0x14ac14784d30e8a 0x10843d587ad0842) (w 0x20a2269c1a9083e 0x15b401c4509906a 0x1024268454190c6 0x14c42f08659050a))))) (q (q (q (q (w 0xa3e14781a88ad3 0x13423b5c41d0735 0x1dac14747f39116 0xa7a0d4c1a909a6) (w 0x267c268428f8a42 0x20fc3cb8a4889a7 0xa8411e87f104ee 0x9de2c38594847b)) (q (w 0x1aa211ec25b0479 0x237a290c181030a 0x3dc29a8a530a32 0x1dae0e788328b0f) (w 0x201e20f84210f55 0x22ec4f489d90519 0xf543b9877d0ef6 0x199c4f4877c851b))) (q (q (w 0x11144be877b0ee6 0x199e2a183e9080e 0x27fc0a284a90701 0x209e0f0851d1372) (w 0x7141f3c00507cd 0x1c64127827d0a46 0x14744138a3105ce 0x150c1f4840705ba)) (q (w 0x1b4249ac9b9083e 0x1aea49ec6af016e 0x3dc07f830113d2 0x24d4518845112be) (w 0x150c28e85cb104e 0xc0620384c30502 0x1b0c35d89e90d89 0x1dac37245cb90a6)))) (q (q (q (w 0x2dc07b86db0dc6 0xf5433383010b96 0x6a420f8543014e 0x18aa180c41f0446) (w 0x19c449a81c5002e 0x38c13180a70296 0xa9c26189b90232 0x18ac01088aa8b97)) (q (w 0x38c37186db0dca 0x20dc42485448ccf 0x1e5a338c6f713fe 0x117c4f442d585aa) (w 0x199c4af86710dfe 0x199e131841f01fe 0x148c0e2844d07cd 0x199c38c824f04f6))) (q (q (w 0x27fc27c856505ce 0xa3426185cb10b6 0x150c1f484071372 0x28cc11e8119083e) (w 0xa3615382d5014e 0x80441f821f04fd 0xc021f3ca33106e 0x107c11181a9051a)) (q (w 0x1cfc2618934851b 0x1cfc05b80f70da6 0x29c203812d0d62 0xa3420f82230352) (w 0x17cc4ff86ec8603 0x18c431385e70ff6 0xb74369845f116a 0xb5439f885707ce)))))) (q (q (q (q (q (w 0x107c1ea823d0e9a 0xc0415387450e16 0x88c0d480a7051a 0x26443e9423d883e) (w 0xb9c4aa863b0bce 0x14744138a310dfa 0x101c3608a4f01ee 0x1bf2146c7790a6a)) (q (w 0xd2c4ff81cf10da 0xb543d5885b0fa6 0x150c1ea828d054e 0x1ca43c987790e96) (w 0x201c111823d0352 0x151c10f8158847b 0xb7428e855f1342 0x1aea0acc48110d6))) (q (q (w 0x2dc369421f918e 0x73c4a2428d8d62 0x179444f840e8603 0x127c52843e78a6a) (w 0x73c1f388e7089b 0xf5405b80f70dca 0xd2c436844c87cf 0x87c1f386c5039e)) (q (w 0x24f414687931236 0x150c43583d51246 0x88e11e81a90446 0xf9e36d80c10eb9) (w 0x1b8a226c0c10dc9 0x1adc154451d8182 0x1a222a3ca010a72 0x12042ac854709fa)))) (q (q (q (w 0xac418145478a86 0x8f42a383e68b97 0x88c2108423083a 0x248c10f45478352) (w 0x8f4053854702b2 0x6a60d482230842 0x16ac2f8814d02bd 0x5360b685e51002)) (q (w 0x18dc2f3865d1319 0x4c45e42238c76 0x8f624d84910e6e 0x23422a3c0130de9) (w 0x3c440746678922 0x1fd433c46b78a76 0x9b233cc1b71096 0x3ae12a80eb1056))) (q (q (w 0x1ae2136c4130245 0x14b43828267037a 0x157424386da8827 0x35c24987088e33) (w 0x5cc25f85ef0dfe 0x1c6206bc47902ce 0x1aa238cc2b90586 0x11f44fb416582ca)) (q (w 0x8d4100446d88da 0x1dae52e859a88fb 0x1e5e23884831475 0x9aa407ca250825) (w 0x14b447f482784a6 0x592429c5851057 0x25fa0b2c2b90586 0xc8c2014857890e))))) (q (q (q (q (w 0x3c00484190026 0xd343fb44198702 0x15bc0ec486b80aa 0x6dc0d880ce83b3) (w 0x6c60c18a10819f 0xa0432b8251019d 0x213616f884c819f 0x12aa436c0f711d5)) (q (w 0x31a455c37306ee 0x31e071856b0b22 0xe04191831f12e5 0xf2c00780090026) (w 0x11e425f85ef0346 0x29c3c34591887e 0x99a3c3c6790b4e 0x25ca399c5a70e66))) (q (q (w 0x220413348bd867e 0x231e128837a9103 0x228a0ffc1ff102d 0x212c2b685690616) (w 0xdec26081cf0bb2 0x150c3a287190f5a 0x1aec4f5877304a2 0x1094213841d0f5e)) (q (w 0x1aec1d1875c8ad3 0x15a621384250ad2 0xe22c0c1cf0b01 0x15b432e882b017e) (w 0x9442f085e31096 0x165c425881e8e33 0x1ade05a89ed0d6e 0x141c1e9898105c5)))) (q (q (q (w 0x205c2f2889f081e 0x141c13542e381fe 0x212c3fd840f1022 0x204609185970b2a) (w 0x1fec16685070fd9 0x4a42cb85951096 0xb360be80b500ca 0xd52283c0ff0b01)) (q (w 0x28e426182e10566 0x8722c0c47107c6 0x1fb612880ff115a 0x1dba40bc8550ba5) (w 0xebc01d80870b1e 0x57c0b0840d027a 0xc4c2d5889f0492 0x141c47385f10bca))) (q (q (w 0xee17780ff039e 0x21e40087fb0be5 0xec27a82c707ed 0x57c0b0813d045e) (w 0x179432e85ab1386 0x3fc0e788e70bc6 0xf8c291403b85de 0x6ac0d6838102c3)) (q (w 0x1bb411286fe845f 0x291a163c2e30e02 0x1cfc3b9869500c6 0xc02171ca6f0efa) (w 0x1bbc3b3873d01fe 0x64417182c70eba 0x138c1938917002e 0x2854280840507a6))))))) (q (q (q (q (q (q (w 0x7e411a848701a6 0x29bc15c82b10606 0x646173844113d6 0x1bb43a2834b0fd9) (w 0x1b6c0b7803a858f 0x225c37b87ad0f62 0x178c2f2865d113e 0xee16381cf1052)) (q (w 0xb0c0b7c5d306f5 0x1b943a787db010e 0xee128803b0e02 0x1fec1bd851b0d1d) (w 0x270432a864d0b0a 0x1dcc29681b70586 0x1dec3be873f0dae 0x276c3ab403b8076))) (q (q (w 0x1d7437787670e7a 0x157427184870076 0xedc1d88191107e 0xb9c25583a709ee) (w 0x11044f581a31462 0xee2a184ad080e 0x1406689170805 0x148c159826105c2)) (q (w 0x11c41f18a391032 0x6462a184c30956 0x12aa171c5811461 0xb8c110830188e2) (w 0x101c0c882df03f2 0x150c43a822f095a 0x8be15985228323 0x101c0c883010ab9)))) (q (q (q (w 0x14020c8c543095a 0x1eb2159c4ed0432 0x197444f837b112e 0x17842f185e51096) (w 0x94416381cf1052 0x1f6c043816e8603 0x94418087010e9e 0x2224078884e82df)) (q (w 0x1bc435a873f0ee6 0x5be173816f0efa 0x14c44e08633081d 0x3c429681b707a6) (w 0x1c2c39685230c7a 0x340d686eb0d5e 0xb7c00881ab000e 0x121c40c84e302de))) (q (q (w 0xae415882b305c2 0xec41da803b0a86 0x7a2180c19109ee 0x2cc2f1856d061a) (w 0xb1e16381cf1052 0x1b92186c2c30dad 0x5bc18682c70586 0xb9c43a84ff0052)) (q (w 0x6441d883b7076a 0x121c0cd883f09da 0xec2a183010aba 0x1ada014c4ad0ad2) (w 0x1b4435787310a62 0xec01487eb0dd6 0x20fc2768191076a 0x15a4180855d090e))))) (q (q (q (q (w 0x215c17140298a86 0x23a423884f90aba 0xaca0b7c5431462 0x26a427b81918762) (w 0x7e4170822108e2 0xac438788750a86 0x1d5c3ff87668337 0x20fa163c73d0eba)) (q (w 0xbf427688570336 0xb1c38785430fd6 0x1bbc35980f102de 0x101c01d80290e1e) (w 0xc0a014c569095a 0x140a01dc1f103ea 0x66e40881230a22 0x3c1008323045d))) (q (q (w 0x130c1c080130012 0x27fc2a184a90946 0x21d42a18a390aba 0x218c1138674845f) (w 0x13c4260837b0ba6 0xb0c291824f0e12 0x268c4d68323064a 0x4c004800f0f2e)) (q (w 0x150c25488e90702 0x8bc238848710ea 0xbe417f8260844f 0xe041918523044e) (w 0x150c004800f064a 0x8bc23884a90026 0x11c425489a910ea 0xa60148875045e)))) (q (q (q (w 0x156401a891707f9 0x161400d882a844f 0x8944e086550b82 0x73c128852d036e) (w 0x98605a819a844b 0xb1e3788a2d0ee5 0xdea170c76b0251 0xb8e12882250f1e)) (q (w 0x1614414830706f5 0x26ca17cc2510bce 0xb0c05a82cd0482 0xd2c3fb80f5036e) (w 0x23d2166c065030a 0x4a2180c951120a 0xb0c05a830394f6 0x2d42ef89ee860f))) (q (q (w 0x134a186c2510586 0xc9646f828b0a2e 0xebe358883d1411 0x8bc25484711445) (w 0x1b121fbc8750d56 0x98c1d780ff0ffe 0xebe1d183f70d76 0x1abc1d787930d69)) (q (w 0x5844d643af8746 0x13d414483a7049e 0x179c474866d05ce 0x18ec278822b0152) (w 0x103444a826d1222 0x3dc29a854310d6 0x130c1a582810cae 0x1ffc369874d0982)))))) (q (q (q (q (q (w 0x3dc01b818510ea 0x4f43b74161875e 0x16ac054814d02be 0x16542f2805313de) (w 0xbbc04389971006 0x1ec436d81cf0ce2 0x6140b087450e3a 0xebc32b80f7006e)) (q (w 0x18bc38040538502 0xb9c513414d876a 0x49c2ca8087029a 0x61443a874f00ca) (w 0xebc02987af01ee 0x1cfc44282c680a7 0x1df2043c407025a 0x14c04387310f26))) (q (q (w 0x200a029c3af10ea 0xc92043c127117e 0x14a0a6c5870a36 0xb42014c0290ad2) (w 0x147c2718403064e 0x147c28c83de80a7 0x1fd423c878706f6 0x14c2ae415f836e)) (q (w 0x29c0af82b913c6 0x14e3fa84790cf2 0x99a0afc51f07f9 0x1fac0b741619406) (w 0x5be43a87290a7a 0x5bc3bc82250fa5 0x101c51c881909c6 0x644052416f8ec6)))) (q (q (q (w 0x212c02940a589ee 0x19439540538a5a 0x9b60e789508323 0x1322163c4911359) (w 0x1062168c1b90662 0xe9e0d1881509d6 0x22f20cdc0f10335 0x5321d7c479006a)) (q (w 0xf7e0e7814d81ee 0xfde0e7834b0299 0x1caa201c0a101c1 0x10a40328a270b2a) (w 0x5bc1d186c1081b 0x1f4411786fd05de 0x1984136422f8e96 0x1d8c3e9840f85f2))) (q (q (w 0x1066014874b0746 0xa43d58029045d 0x1ca4289816e845f 0x1f4411787790e96) (w 0x73c3e9416f8052 0x10a40328087045f 0xa420c86c101ee 0x1064360817b0e96)) (q (w 0x21e01484870dc2 0x10660bd81b7060d 0x130c13c85570a45 0xa8c12d83fb07f2) (w 0x10a420c876312fa 0x27c43a586c100ca 0x1b843e880870ef2 0x1eac0b78029090e))))) (q (q (q (q (w 0x14c41ef40878052 0x9e628f83ae82df 0x157448b851f12e5 0xf7e13a80df13c6) (w 0xe9a1fcc2490105 0xaa42c881310936 0x10f448e84790502 0x4c4389867c87f7)) (q (w 0x247421e859113e2 0x1abc21e867c8957 0x13b627d898289a7 0x147c2c2816504cd) (w 0x13ac4e083af0caa 0x5960db852d09c6 0x176419386510d9d 0x147c20984f787fa))) (q (q (w 0x5944f185590572 0x72c0e884d3014e 0x1aec029865912a2 0x177425586b10d8e) (w 0x11e401483fb10f2 0x38c043891d087a 0x59638584ec8053 0x92434b86a30e5d)) (q (w 0x7ac0f3825304aa 0x1614059826909b6 0xae41db86550126 0x270400b802d0062) (w 0x138c27f89170aba 0x20544db851f078a 0x10f423c8957074e 0x14c2dc81b70a5a)))) (q (q (q (w 0x147c132807c802f 0x27041d784bf0caa 0x11e427184eb09fa 0x99a018c1b70a5a) (w 0x156415c851f09ee 0x5c053803113c6 0xaa423c8165036e 0x5e21e891d0232)) (q (w 0x9240c48a550d41 0x1b9439581eb0e02 0x14c20c85970b72 0x1d3c2148065036e) (w 0x10f423c80170f5e 0xf4c1938a46802f 0x14c421e8957136e 0x5c38784ec8063))) (q (w 0x247401481190552 0xedc0494017810e 0x245c1d08199005a 0xf142f7849d09fe) (w 0x11e41d38815136e 0x53 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945636025492529259076435972),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1139527815793516631),(13,1333088032240345093),(19,130868728892618215167950853),(20,626465669925708543121660510356),(24,5132006767122311633026326731497480),(25,1139534413132374173),(26,990910679573217413),(27,139102516584605),(28,7261835529744121302002566739337220),(29,105015575683230),(30,13208400238163494363143),(37,7969822193993922060423),(38,60150848751903525773131908),(39,13826056359),(54,126035128835749417312296977),(60,4462669916623847844076646281920645),(64,47522050972915565068371924547673440273),(65,3209981195945246973981),(67,139103255044183),(77,11363649242107861958661),(79,10404368998033204142103),(82,1139524517863284898),(84,14942159953224739758086),(89,83572547723273),(98,15717068780756244143063044),(99,25388475337673277540712452),(100,815235655193903188),(103,421967749017621098016838501415330152333316),(106,65288783476248604302254213),(107,76472860098353088809934873),(113,548888),(117,2352977417766600089743441606639635),(126,846786653429897554816993058823),(129,815204864639705113),(142,217891955536866472356229595144),(150,139102583709877),(154,8301863581822666064020),(155,7221260810945512785523048309915652),(162,6678505075586893078685),(166,292184982358223630204502589465),(172,1139534412930850964),(175,1130524467246309572),(176,1607818055877165076),(177,8117283551094752051340),(181,13209264929289064030255),(183,31133086873885328309297177),(197,14429888665),(200,84628054391834317617881113),(205,217903743264651543786459176980),(206,7969961829224420925593),(207,104465887043719),(208,8301958157414907936913),(209,139102919524565),(210,3579051193653321211912),(212,16979255381),(216,10330573038178409824273),(223,11363757363134139375652),(224,1008927826928844958),(225,828761848849604741),(226,11544076420),(235,487303957633052553771136813886989861437444),(236,49183504813245866964854251157456994308),(238,11437512784544772055078),(239,11678310534),(240,139101979713693),(246,31133566412661804285370376),(247,11474018942780788867080),(251,11474329710398745780265),(252,103915929854108),(253,84930839253571485158678550),(255,2048738790276218430029222100934687),(256,102266259734690),(262,13134604253569890099245),(264,126034243319974085320417305),(266,126034501461787381667758092),(269,107598678045244541303857188),(270,1396163716932059167),(271,702645110458351637),(272,9335178522162974015650),(273,103669742927465095872569382),(274,3984960646211910934569),(275,9335178522164652056786),(276,13208400238163494690863),(278,589428548463757270514220623110592853778470),(279,1008859096780447783),(280,126941269622481847775969294),(281,11879637126),(284,824258249356419222),(286,123708749807668),(303,959370087072440467),(304,217903743264651543786324959254),(307,1387141674136010772),(310,108202661339699891323461673),(311,128150748948012475185659933),(312,3514653),(313,103366442524835),(315,10367601624420723245078),(316,9335183028513058496716),(321,26598397344524330000916488),(322,1396149973036613654),(326,702645110458089493),(327,1130507972356915350),(332,855785096552530094),(334,828762947891486870),(341,107598678045237394344058916),(343,130870721258093759498174490),(345,1139541561568633005),(346,1135011022027194523),(355,123708884221992),(358,1182079708640765511568200830555760111340724249),(360,107598678045244540498288645),(361,851279847053607069),(362,139100771778741),(363,1139514621251829917),(367,1139514621855809693),(368,217901628124159125295114387464),(369,762647537981720837778584281129),(377,16912228424),(378,860288145685758111),(380,15975344294123119484969),(381,1396163716932083743),(384,255046176679795866753950859272),(385,217895582757038166813528195080),(386,103366404595866019574505497),(387,26598323548540835773751304),(390,287231408812208562625474404374),(394,80273342496835),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,2393579375478567978635286018310166),(405,13134644785966536564809),(411,11953868503918762827780),(412,4649841501463635461889897146413960515029188614),(413,11953940565911115702276),(415,13691822212),(416,14228693124),(417,116561924366468),(426,139103389237426),(427,15053002578593220976646),(428,13826056326),(430,2352987321590326626501989864341512),(437,1130504673687797908),(440,15053020595190753755202),(442,923326993851793540),(444,932334193106534532),(445,11363649245956354228265),(446,986377388634980484),(447,102763306808175503287689289),(448,119860593524899),(453,1643850149081956356),(454,10920936384940078211079),(455,703177750449056501326776868884),(458,100066161918015),(459,31133566489239492302766102),(461,14496997529),(464,108313439338637),(465,14295670937),(470,13208332683068297371689),(473,972895731106570390),(474,16980238526),(480,99135496273106795925676049),(495,626465670073296029052153798805),(499,810733700538499093),(503,12544200349672429617172),(506,129661574212671980068962324),(507,292184982358223631853770055705),(508,26296165957179614920155153),(513,6641530511650326749316),(518,26296830080506362362847257),(519,31133566489232894025179177),(523,14429905077),(524,30528623810939681727782920),(547,15385147558010829815834),(550,702617622667501589),(551,102265185853586),(564,2515281263158786803703400460992540),(566,9335065932723455115348),(574,860289795288826018),(581,1008927826794610844),(582,5111721883152247919017177722159257),(602,3991994021428528500286366058657115210604756996),(609,227),(613,26598139103620295569866769),(614,13208364209366677250121),(615,130881604994738629999239197),(618,139100838879394),(621,1333121018059104264),(622,262472305868950137102397882384),(623,126033652970117782307250201),(624,13134536697925339521029),(628,1639378441399271473),(630,1139534415078547618),(634,201218077605934),(637,139104127213730),(642,309517654471344368206515503124),(644,11400551742402673942569),(646,9297978721614351212598),(654,702616523155873813),(656,85772108308513),(669,10330573045875393896468),(672,8621046651157975999391358970568708),(674,13691510856),(675,65894058146376852752597022),(676,138000387637410),(693,1751936540138848260),(694,3481897),(695,1769950938648330244),(696,1787965337157812228),(697,139101979844796),(698,1751958533056086060),(699,1823994134176776196),(700,1842008532686258180),(701,13134604257418382303300),(702,15385039469420347007053),(703,292184982358223631853770055702),(705,124826092160020613624643610),(706,3547445),(708,3219725),(710,3350797),(712,1139534415078359193),(713,11437512784544503373843),(716,959366236432547868),(718,3514649),(719,3547417),(721,3416349),(722,19275672131039408277628379748389519372),(723,15385039458423552778281),(724,3547421),(725,3514655),(726,3547423),(728,26297272851907576523563039),(729,1387137825308483604),(730,17613609726801645310645872814238875652),(733,67963718123630520544414784668303507460),(734,126033763704625420093005844),(735,84628054184646193696636945),(736,3547433),(737,14352044320389790793794),(738,14499618272979467206722),(739,1783483730447679532),(740,1819512527466643500),(741,860291444891828382),(742,11363649242107258052628),(743,170160459355746392675480257242075184529430),(746,2531609),(747,19275672069133640936976286897315938316),(751,10367592619970448998420),(755,3547447),(756,126035018231867610875183154),(757,103367511405016790553796627),(758,13208332681418425950249),(759,1013430876934627488),(762,3547457),(763,12618036865012607426579),(765,4482939947130961613721524744781852),(766,80273342496875),(768,119989097627488584571437060),(769,80273342496808),(770,102763306749625409193877529),(773,119989023840511190087385094),(774,3481929),(775,2941257),(777,80273342496868),(778,729663412976517192),(779,14610298737421724516418),(780,954843394345042004),(781,1134987379439861884),(782,963850593599782998),(783,819735405523927094),(784,84628054391816724358004743),(788,37782732284096247601995805),(789,215421516141055859897210675204),(796,13171371602989692387336),(798,80273342496870),(799,1010191111911895880212456988738),(800,684627416702812184),(802,881516070392541703245054754893),(803,1134987379439861857),(804,1008886589873487968),(807,846777897163571333),(808,3481957),(811,1491011),(813,3449191),(814,3481959),(817,30528992813381748808515604),(818,99135164227209869526376455),(819,123708749578264),(821,810728206269186100),(825,2474746160557239841457292339200020),(826,80273342496840),(827,15385147562958430838861),(829,15101001881),(831,35062058772539289297477652),(832,3416445),(833,35666521794923948306251796),(834,15348087403687419478024),(835,138548934582325),(836,1013430876397346969),(839,12618036865563303231561),(850,138553565610014),(854,99135643833552435346219033),(860,419247152002633912475140212974032112369668),(868,15099822110),(871,13134545706772720951337),(876,419247152002633912475140212974033521770502),(884,693273021577906737622934560788),(889,11437661434118532382758),(890,711649014467035166),(898,1387164214124453908),(902,860291444757594268),(904,103366958002694580072947734),(906,828761849185075337),(907,255046176679795867854066466838),(908,93997782959210404992327709),(909,1387155418165714973),(911,1139534415213011140),(913,103367511418528140332621849),(915,15100993689),(917,10330573045875393896456),(919,2150190453584585897409895756611588),(921,69292256807205571728195901653097193508),(923,15101165703),(924,32039670540121858879045636),(929,6789226075725002719382),(937,1013357747598729239),(941,98961885552692),(951,1819512527466668073),(952,11400610314489684574244),(960,14905446623357811671084),(965,3732416506929978754610264835981447),(969,139100503318690),(973,8052809885671217246535492279984153),(974,15089819494550180372486),(975,119302783664152),(976,1139531663682060445),(978,102762421323924269040902169),(985,824258248752439446),(992,123705527353372),(998,15100313630),(1003,6711672862),(1007,119688268305299409180672066),(1010,1783483730783207455),(1013,105015642783906),(1015,12618036865563303231567),(1016,9334903782793958301858),(1017,487303957693912170445851008618103142760452),(1018,3416421),(1019,26599578080260235085398024),(1020,3579060201952221798408),(1021,3383639),(1022,2810185),(1023,31133086873886977576738838),(1024,3383607),(1026,35666558688424741988196377),(1027,123151275712597),(1028,227807566732794247322431307796),(1029,544759509646406076895413289100),(1030,2810137),(1031,8194856082979735404881305390972934),(1033,1130524467246309524),(1034,9335115471769868869780),(1035,11400551761646275076134),(1036,16980476124),(1037,10367601642015257993238),(1038,26297272851911974570049567),(1039,1387154318519672857),(1040,1062970470419103796),(1041,13208400242012121243718),(1042,119302649348120),(1043,11363716799951167463444),(1044,11437445230550093045801),(1045,11363649242107862130708),(1046,16980345020),(1047,103669669072943054303297556),(1048,139102986346669),(1049,255046176716752421241219235862),(1050,2548021),(1051,1139514621721690274),(1052,100617461948569),(1053,3416405),(1054,101715093651496),(1055,16980476092),(1056,227807566732794247322431291400),(1057,99135164164157825475747865),(1058,11363577185613537116185),(1059,117653515968549),(1060,16980222140),(1061,3416373),(1062,1139523417948831901),(1064,2793781),(1065,15975335260535250034708),(1066,15237474528977861812262),(1068,250093509865237181970151407636),(1069,9335178503470605254818),(1070,3514709),(1071,217903139613466041255649902612),(1072,139102986403949),(1073,3383655),(1074,2941285),(1075,13171506750016075644966),(1076,262463237744553761983627837444),(1078,819741999438700567),(1079,138552827191382),(1080,1135023662652203097),(1081,954862083559333940),(1082,16980287693),(1083,954864831465685016),(1084,101708449873944),(1085,954863183070961718),(1086,954846690396545048),(1087,954816453289779240),(1088,1337602078234935316),(1089,1337603178216423456),(1091,11363716812595618291732),(1092,86871619936289),(1093,262474421489161483201370275844),(1094,1008926177124515936),(1095,100617461989524),(1096,8043753310768959438996),(1097,11363716799950899028004),(1100,9335178502371093528735),(1101,62871706505693199774892168),(1102,13134536697924198768681),(1103,3514711),(1104,100617260621977),(1105,10920927384338698674214),(1106,7010447377619986317336),(1107,102762273731957281459183645),(1108,138548666441752),(1109,123159665287326),(1111,26599578134316076675416086),(1112,3514697),(1113,16778649759),(1114,102762421323925919114084425),(1115,810733705034899477),(1116,98961751318580),(1117,100061262946358),(1120,7895918079571503816727),(1121,11400484171913575432200),(1122,2924873),(1123,11363649245956488470569),(1124,6678424000340991131676),(1125,2941237),(1126,90719910961286),(1127,828761849185280148),(1129,103366375415972),(1130,79169736351753),(1131,104465887043734),(1132,2793753),(1133,841834289141892124979080306756),(1134,84931392655893696445202454),(1136,15975263202941212065817),(1137,2352987321590326626475598363672596),(1138,84628054247701536751951879),(1139,1396163716931960863),(1140,16980492478),(1142,16912228392),(1143,103367511405016790554009622),(1144,138550679707702),(1145,84628054238689389224984581),(1146,10920927384338228887560),(1147,711616574712389655),(1148,7674624745369370738828),(1149,16912253025),(1150,89464237222577360865640473),(1152,828762948695810071),(1153,1333088032106094600),(1155,1134986279256465449),(1156,11437512780696078565407),(1157,53199193175658590463164552),(1158,93997782959226897801060393),(1159,972895731307806868),(1160,31133566493744191441780758),(1161,15033409638),(1162,14430150840),(1163,15906414724),(1164,10920801280799883444249),(1166,15101239480),(1167,15101255864),(1168,139104060407987),(1169,15100977305),(1170,963857191877664901),(1171,12581165902558564524052),(1172,79167588868105),(1173,120960709206164),(1174,102762421305909871135760404),(1175,2393579378500919497736044788629526),(1176,116554205560857),(1177,2353026939601072314781997174652936),(1179,1785067471473855495499211239268360),(1180,287233222348656069942127542292),(1181,906280311971649396575673303086),(1183,7010591510958326554777),(1184,2150158272886700134584116373004294),(1187,108203214782563296289038374),(1189,1135011021691650204),(1190,130855843790957),(1191,954848886466486293),(1192,13208332683068834390054),(1193,6494006103054195196039),(1196,107598678045244538887708708),(1198,138548934672445),(1200,138546787295301),(1203,1396172513025081391),(1204,262470492295739760873408970758),(1205,93696104915636158038458375),(1206,84628054382804577703632915),(1207,1819512527802261548),(1208,10920927384338698674184),(1209,9335065929974743187652),(1210,108203214751036998244818985),(1211,8117540287063797440669),(1212,124258908364978),(1214,14497013941),(1219,37480722203628425615786028),(1220,13208400238163494838351),(1221,1603345246199783460),(1223,623978001639660807331530440857),(1224,93695551328666361425813529),(1225,215511728767022),(1227,1396146123605008409),(1228,11437841578103627202598),(1229,13134604257418516668484),(1230,1135026966690889852),(1231,2941239),(1233,119860593524838),(1234,14429913241),(1236,981897982156111924),(1237,99135496273110094796341256),(1238,119860593524776),(1239,84628054139606348930883592),(1240,10920927381589449711621),(1241,217891955536857465156974837768),(1243,9335065929974743072916),(1245,102762974748767778006278212),(1246,84628054382816122173046792),(1247,981902380337037398),(1248,13134604257418516668452),(1249,13208364209366676987945),(1250,1630342),(1251,217901628124150118095859662856),(1252,99135643847059385736036357),(1253,1607807609510068232),(1254,287233222680611878381157646344),(1255,828761849185075332),(1257,52896666541324006669254792),(1258,972895731307823254),(1259,12618036865563303256086),(1262,37480722203628425615786021),(1264,12654997915952208199718),(1266,7969961830873688367239),(1267,102762421346446116274118676),(1268,31133566511758590756855849),(1269,14497013913),(1270,84628054391823321830498329),(1272,14295687321),(1274,2150190453584401461496005454520324),(1275,981901280825409620),(1276,1071986467646464175),(1277,93091568137790504300855325),(1278,139103321890973),(1279,16979976351),(1282,846776247694598292),(1283,972894631594926228),(1284,14295695513),(1285,13208945181965079560262),(1286,107598198429891477224464425),(1287,972895731106242695),(1291,1139528917520195737),(1293,990910679572709523),(1294,10330573013989154013204),(1295,959367338091905181),(1296,3247018808625449869320),(1297,981897982155882520),(1298,1819512527668027438),(1300,85770296074280),(1302,31133418915280303409061913),(1303,8264952076524132671509),(1305,101167217795220),(1306,13134604254669603110948),(1308,16980345005),(1310,6678405983748827086872),(1312,8264965591174996852832),(1313,15089819494548301324294),(1314,1032477055413260164642684682317),(1318,15348087426230428139528),(1322,1013430876934242449),(1327,107599010154193512626364484),(1328,123157382930484),(1332,262463237929012188374643032068),(1333,1013430876934611104),(1334,87421375741976),(1335,12214788183),(1336,15033409636),(1337,123155503882264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753261,get4 s2753261 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753261 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2029c47907bd 0xdc1d180531062 0x247423c80170053 0x1b8a00bc087087a) (w 0x1dec37f869f07f2 0x27c40c681970326 0xf4c34740538b22 0x18341b2832712e6)) (q (w 0x4a42ca859b0ff6 0x10a40328031014e 0x1d9402986c301ae 0x1eb421e87db0696) (w 0x10f448e84790052 0x5e04380170e9a 0x662014c3810645 0x2262018c3b70126))) (q (q (w 0xbe437c875f10ee 0x5bc3ff866101fe 0x1d1c212872104da 0x6a400b87bb0a86) (w 0x101c0e040538696 0xdec0e3881680fb 0x2284083824f053a 0xb3435e4087854a)) (q (w 0x29436e807d010e 0x15642ad82b905be 0x1dd409684fb0ebe 0x1e2420387bd00a6) (w 0x1eec21287210f7e 0x1ee42a187470f4e 0x7fa029c0170352 0x14d41fb407d84a2)))) (q (q (q (w 0x12444fb40878852 0x126c236855909d6 0x14c0d480170a86 0x17040e7822c802f) (w 0x1f6177807c80a7 0x240a052c50905c5 0x8fc28040d780c6 0xc6c20541078772)) (q (w 0x57c2ae412d8632 0x596139870e82bf 0x23ca0e0c4f10999 0x146c1bd41ff80b2) (w 0x15dc4b3880e845b 0x9ce07c860084cb 0xa7626b84cd0fc5 0x25442e2822b1325))) (q (q (w 0x210a115c29d099a 0x92434c429d8696 0x15dc139896a859b 0x9ce174896f0b8e) (w 0x75a17cc05b1391 0x9a0ebc34b0bee 0x218c0eb43198372 0x125c3ea41d78ff6)) (q (w 0x3c00985fa8637 0x281c250841b0012 0x12941f0843507fe 0x29c05e80b50f7e) (w 0xebe21d89ea874f 0xcb4331851b10b1 0x10c43d843b9836e 0xf7c1d786c687bf))))) (q (q (q (q (w 0x1f2c18d877f0f96 0xfde2b387e887bf 0x1d441fcc3b90fb9 0x24543df80bd0f62) (w 0x1fc426a43fb89b2 0xfec3b483f70817 0x1dfc39a891f0faa 0xfe21fdc3df0f96)) (q (w 0xfe63d880bd09b2 0xa4c32a83a710a5 0x6dc1aa898b049e 0x1d443ee84c30a5a) (w 0xf841fb82a30ed2 0x1d443b483f90f7e 0xf7c3bf87cb0546 0x1f2c18d86c707f6))) (q (q (w 0x2694152877e8527 0xfc2149c7cb0526 0x21944c5431b910e 0x135c29681b71046) (w 0x10b405e812286ab 0xf7e0e485b4874f 0x185c3ef8459018d 0x9a2063c0e30ae2)) (q (w 0x9442f38585019e 0x1be1c9806e819f 0x149c1968a5f1169 0x146c12a83388727) (w 0x6ac0d685228673 0x60c0b9868c835b 0x1d7c0d4876087ef 0xfee196899a87f3)))) (q (q (q (w 0x1d12209c7711055 0x26ba236c8d50166 0x6a44fb44ab80be 0x126408a44d3937e) (w 0x43c18f41158836 0xd4c0a6410f8226 0x135224cc53503aa 0x220c0f544d585be)) (q (w 0x1e7a26bc24900c6 0xa9429c8119002e 0x1c9c3dc85670f86 0xdec16889f489b3) (w 0x16dc2e9864d09b6 0x10a43fb44f78982 0x127c37c44fb8696 0x19427d81730a07))) (q (q (w 0x141e26c86bd0e8e 0x1af428380f10a05 0x28408b450389b2 0x140e28187bc822f) (w 0xa3c43181c10ac9 0x13ec16280e509ee 0xbfc0c280170f86 0x1fe418086f9038e)) (q (w 0x1d7c296874700ca 0x11143de834b12fa 0x1efc3c485030f72 0x101c3dd84d90d7a) (w 0x1fec40f87108383 0x28742cb85951096 0x24b227bc429016a 0x26a2281c3b90a2e)))))) (q (q (q (q (q (w 0x1d82283c4a50942 0x7cc4c74509802e 0x14460fe81a70356 0x1bd417780a50e59) (w 0x19ac3018543094e 0x2694152861f054e 0x1cc4008800d000e 0x212c1bd872c8a27)) (q (w 0xb1412889090bc2 0x14f425386ea8a7b 0x187c153866b0c06 0x440068007054a) (w 0x73c29985130e76 0xa94301861f0e62 0x340038011134a 0x20a44cf826c8a27))) (q (q (w 0x14440d480c88a7b 0x340d582a704f6 0x3262898725034e 0x169c288c6350d1d) (w 0xcb41ea84210c06 0xb1450486750e42 0x3433580170e76 0x33a2abc011000e)) (q (w 0x198407c805d058a 0xc0439d82ed05d2 0x5c29e826d0e2e 0x187c12881cf0cea) (w 0x1cd42ab82a50c06 0x19ac29685130e4a 0x44003800d0192 0x326357872d0e62)))) (q (q (q (w 0x33e2a183e10359 0x26240d6c34906c5 0xbb6067873a85d3 0xe06247849b0701) (w 0x9f2289c0b10c15 0x140a13ec70f0b32 0x15042ec4503817a 0x140a29ec2510ba6)) (q (w 0x21444224503885e 0xb922a0c1b70a06 0x7cc0b2827b01ba 0x1c3c0fe81a70356) (w 0xb14165827c82cb 0x69c00681ab0572 0x6ae0c185be834f 0x15da0f9c8610989))) (q (q (w 0x10020fec0ad0176 0x1944de427d886a 0xb9623d83fc8597 0xf5437488d91259) (w 0x110424644c58842 0x108c05e819a891b 0x1fd415583ec8337 0x75a155c52b1076)) (q (w 0x75e02d80550a62 0xc0a183c17b060d 0xc922abc185058a 0xc9629a81cf0696) (w 0x1540ea8277024d 0x9f61f0827c8ab7 0x15a624284730011 0x29aa2c0c4c10cc5))))) (q (q (q (q (w 0x28c0a9458788ee 0x112c0a4458f8142 0x55415a815a8293 0xad61c2833a82ab) (w 0x7ca19dc1b70b01 0x137c1f982b90a2e 0x7ce297883b0fea 0x219a1c2c47307fd)) (q (w 0xfce26086cf039e 0xdec1f983310a79 0x190a225c53304a2 0xa72267c64b099e) (w 0x11fc03c429d8852 0x1c9c3ab407986ee 0x1d6c3ae806303da 0x92439e87650ece))) (q (q (w 0x1cf425f81970d26 0xdde3b084430796 0x1d943b389e90eb9 0x11dc3af873d0ec2) (w 0x126c4d4837708a2 0x26a21bbc491092e 0x21242ae8471094a 0x129c50b803b0e1a)) (q (w 0x1db448a8543054a 0xec15489148077 0xa4426185228077 0x1db448a85430076) (w 0x120c113403b87c2 0xec1da84a11352 0x1db42a1843507c2 0x69201dc76d0a12)))) (q (q (q (w 0x129c2e541a580ca 0x125c1fc422791d2 0x141a148c76d0076 0x89c42443b58912) (w 0x22d2113c5070ac6 0x179c41d82870a36 0x11c64e186610cb2 0xec3b6822707f1)) (q (w 0x1acc43c89a4844f 0x1b541138281034a 0x8841da875d1172 0xfe43af85430e1e) (w 0xa443b1876d0076 0x13ac41041a58e7a 0x141c42481f90912 0x1db401d83f9034a))) (q (q (w 0xfec4ee821a834b 0x4fc3b383bb0982 0x1944321814f0962 0x18c4316883b0b52) (w 0x1b5445b845f0f4a 0x21cc35984f905ae 0x1d6438789a50eba 0x23a43af87650a56)) (q (w 0x141c42482b90706 0x1d8c25386ef02f2 0xec1fc81a5092e 0x19439e41f98eda) (w 0x5e43b2832d1082 0x10b422f84a70dde 0x1db41fc84970ec6 0x1acc45b803b0ebe))))))) (q (q (q (q (q (q (w 0x212416b86d50ebe 0xfe43ae870f0a0e 0x11c2110c76d0076 0x21e40e782ef0a66) (w 0x1d9c1108119107a 0x1b5422f875d10e6 0x1d7c3b2870f05ae 0x141c42488e909e2)) (q (w 0x125c3b184a70dde 0x1db401d83f9034a 0x69447484f903f2 0xc070403b8eda) (w 0x13443078842834b 0x9240f441f98982 0x89e1a783648443 0xf7a148c0f10ddd))) (q (q (w 0x73413b42d784ae 0x143c28d88e501e6 0xed61d6873884ef 0x15602d80550ae1) (w 0x27721fcc03d12d5 0x1fd410d83fb148a 0x120e19488da88e3 0xfb605d873907d9)) (q (w 0x6920f6c24903d9 0x15ec49641a58016 0xac410c847c89bf 0xac623681248433) (w 0x11b635f80b50dbd 0x267219bc01f066d 0x3b4534447d8926 0x233c3a140ed81ce)))) (q (q (q (w 0x6a435f450784b6 0x6a43a445098d7a 0x11dc4d645638e8e 0xfb41f7457b88d6) (w 0x1be109806e87db 0xfea109c43d05c9 0x14ac10d42e58a56 0x1600280788437)) (q (w 0xfca03cc42f0595 0x10ac24142cb8a66 0xe6128803887e7 0xaaa111c5330445) (w 0x28cc28342ab865a 0x120e12484ca87f7 0x532075c0ab01d5 0x10a449b414d8a62))) (q (q (w 0xfe629983f88997 0x156a158c1190561 0x1940eb450781e6 0x7ce05e81f283af) (w 0x232139c53104e5 0x23604c8091046e 0x267204cc46511c5 0x7c44a542378922)) (q (w 0xc8c0ce861e83e3 0x13bc1d2419d8642 0x814263407b80f6 0xe9604387aa840b) (w 0x286a2adc9230eb9 0x1c8c30b40cd819a 0x19dc2ce889f0f36 0x1f222c0c5e10bca))))) (q (q (q (q (w 0x166624b8591802e 0xd922dac113053d 0xea15ac367056a 0xf144ce43678736) (w 0x8da2dfc39908d6 0xf2c25e84430bde 0x15411342378b7e 0xf6417486170e72)) (q (w 0x89e217850f07ae 0x12f61ea882f0e21 0x16fe1ea84211259 0x20a206c2ef0819) (w 0x12fc3738197120e 0x1f0c11b84770d12 0x1b2c22183670b62 0x1c1c4ce82ef081a))) (q (q (w 0x1d5424f849b0922 0xd2c111868e846f 0xd9e21083d5039e 0x6cc2dc87f50435) (w 0x146412b83df09b6 0x1ed2206c289050a 0x19ec1528783046e 0xfd22d8c4970f9e)) (q (w 0x125c3e743f58a2e 0x8de3da82370b8f 0x212c41580b90071 0x178c32e856d0bc2) (w 0xe5c3f345cb8516 0x223c0d783fb01ca 0xec15187cf014e 0xa743f345dd8fc2)))) (q (q (q (w 0x17742df862d0c1a 0x1d543da87e112c2 0x10e43e785b10d96 0x8dc3c1843d0f86) (w 0x1c4440680788bbb 0x1fec347407987aa 0x1e407886a48be7 0x1f3c20e87550fce)) (q (w 0x1f0c2d886cb0872 0x17763da85dd087a 0xee4318851911c1 0x10bc05e81b70a06) (w 0x140c4be803a8a07 0x1d543da82370f06 0x1f842ee85b10d96 0x2274462829c8bf7))) (q (q (w 0x24ac20287cf064e 0x130405a86e708f6 0x1d544be87e70eda 0x8dc3c185b10d96) (w 0x1f0c3f085dd0f6a 0x11f2300c0a70bf6 0x12fc2f78707079a 0x59c0b986a708f6)) (q (w 0x10644d984830dce 0x1944be876d036e 0x1d543f085b10d96 0x17742fd87c30f6a) (w 0x11f630082370f06 0x18061e8847b097d 0x106435386e7032a 0x25f423e876d0492)))))) (q (q (q (q (q (w 0x1b2c3aa87b500ca 0x17ec3e187e10b62 0x8de11b87830bba 0x1ed411b84290b8d) (w 0x14ea11bc5b10d96 0x146442c447d8846 0xab42f445b190be 0x15ac12b809d0b26)) (q (w 0x83c09b85af0aea 0x130451a899b0042 0x259c13940218fea 0x131c27481e4813b) (w 0xa1411485c90366 0x95c2f3865d0aee 0x22bc31d863704b2 0x14d43d187e913ae))) (q (q (w 0x19142db852b039e 0x189c11b87d9083e 0x1d5432684e107aa 0x256209bc7e70982) (w 0x83e3f4896f0366 0x83c0f281b312dd 0x14ac3aa81cf0fd2 0x16dc3f387e10982)) (q (w 0xd9c3da420f8c9a 0x1e8c07c8577041e 0x13043aa864d09c2 0xe2a107c7e10fce) (w 0x83c457813704b2 0x1f6420f83d50f46 0x193427081cf046e 0x1f9c3f084c10eaa)))) (q (q (q (w 0xd4c080892e826f 0x21543da420f8a6a 0x1f84260820f026e 0x107c3f38755039e) (w 0x4de1ea82370fb2 0x223c07281af072d 0x117c37380d107f6 0x1f9c3da844513d2)) (q (w 0xfa4203897d0fc2 0xa8c3aa82370fb2 0x4de09b87830076 0x1fec43187ef0455) (w 0x27a4326845308b6 0x1ed43f387e1141a 0x107c1ea87a3026e 0x4de3aa82370fb2))) (q (q (w 0x1f62107c83b0b7d 0x62c3e74229846e 0x9ce1d187c3026e 0x118c22b873908e1) (w 0x4a4420859708ca 0xd3c1a481b902f6 0x1940fc80b7139a 0xcb429587cb0f1a)) (q (w 0xab629981cf0982 0x41e0f4810706d1 0x138c083835f0961 0x270c26882e509e2) (w 0x218c30686510c86 0x189c316883b0b82 0xcb420e89e70c62 0xd7e29981cf0982))))) (q (q (q (q (w 0x9ec2b2824f1331 0x6041af436786d6 0x29c06886df08be 0xcac39c839286bf) (w 0x26fc22489210f9e 0x20ec28083b1079e 0xd9c2b285e10432 0xd7c13f836b04f6)) (q (w 0x13242718761035e 0x197417482e5141a 0x1f2c392860d0ca2 0x14cc0e784c10a56) (w 0x1a6c35f87c50433 0x140403180650972 0xb9427084e3020e 0x18342b6841d065a))) (q (q (w 0x14cc32e84d1069e 0x1fd411a84c1039e 0x17842f182d30aca 0x6bc1b3827f06d6) (w 0x19415689cd0dbe 0x14cc0e7841d0e4a 0x86211ac32d0a56 0x1384268869b069e)) (q (w 0x1834328865d0782 0x130429981cf083a 0xd7c1b34219865a 0x283410d8761035e) (w 0x178c2608533039e 0xf641f943698432 0x13d4334856f0b8a 0x79c0f2805d02d6)))) (q (q (q (w 0x1d841af8367035e 0xeb42688053069e 0x19342e088631386 0x18b44dd83690caa) (w 0x110c3e282190bc6 0x73c20e87cb0f1a 0xcb429584c10a66 0xe1c113416b8f8e)) (q (w 0x217435683ef125a 0x193432988631162 0x1ce210cc32d0982 0xcb41f7892d0722) (w 0x17043068106844f 0x138c11386310c5a 0x6e4053821905ca 0x27341a78349046a))) (q (q (w 0x150403281f90ec2 0x14ac196816b0d7e 0x73c20e87cb0f1a 0xb92083c7c70a66) (w 0x20ec3fa80a7044e 0x270c169865904fe 0x13c427c86df069e 0x14cc08382ad03f2)) (q (w 0x10743e58725039e 0x1d840dc81af065a 0x2102083c537036e 0x18720b5c46502f6) (w 0x36406582fd033e 0x1f3c0b586df05a6 0x223c469840b014e 0x107439281070eee)))))))) (q (q (q (q (q (q (q (w 0x6dc3b081af065a 0x14ac51a80650a6e 0x107442186ad0752 0x163403840cb865a) (w 0x17044d884830412 0xdfc013846106e2 0x86442e81b907de 0xea406586550ca6)) (q (w 0x19419686ad1086 0x1f2c20e87c90296 0xed400040278f1a 0x5cc28783d9007a) (w 0x4a4092892d09c2 0x20ec3fa867710c6 0x184430486070b3e 0x1e343e484c1004e))) (q (q (w 0x6032841d0f96 0x1d8400080330f9d 0xfa408c84450a06 0x1fd427184de8003) (w 0x165c22885591076 0x5ec09488410a86 0x14ac20e80010dbe 0x1ce2013c065065a)) (q (w 0x9dc1d4803389c2 0x24b435688430a2e 0x118c41d87f50c1a 0x4a442085970b36) (w 0xf6032832d02f6 0x1ddc01e89fd0dbd 0x1f2c3e780270546 0x11142818761083a)))) (q (q (q (w 0x1372013c3e90232 0xdfc1d480cb88c2 0x6ac356884307de 0x194c2cf88b110ba) (w 0x297a083c32d0caa 0x5ae1f7892d0a2e 0x12b4083832d0a56 0x32a104c78d0f96)) (q (w 0xc3c28240cb88aa 0x866196832b0712 0x16242b780710631 0x32c10c83c30c46) (w 0x4151877701d2 0x5ec01f83a90dbe 0x6ac26d86ad1086 0x17043068129024a))) (q (q (w 0xcb4318862d0b3e 0x41c281876100ca 0x46422284ad004e 0x1e343e5841d07d2) (w 0x464222841d0412 0x28d2000c02707d2 0xa5c3e481c71396 0x233c0d7892505ea)) (q (w 0x96c44783fb139e 0x2462013c7250546 0xd72038c76f07be 0xdb422a80cb8786) (w 0x10340a0850f06de 0xcb4295811b02e6 0x189405b8065085e 0x2b42b885a11486))))) (q (q (q (q (w 0x32a083c2490176 0xdbc1b6845507ae 0x41c09380ef013e 0x10bc196852b0492) (w 0x189405b859f0bce 0x2b42b885a11486 0x170426d896f0176 0x1f2204fc1fd00ca)) (q (w 0xabc04f8919039e 0x25bc038853f04ae 0x140c3b081030f96 0x2b403285c109b6) (w 0x27e3c681fd0176 0x27c065c0270eed 0x19408c832d0a56 0x27e05385030ec2))) (q (q (w 0x27c15e80710195 0x14ac3e5878d03fa 0x140c3b08119065a 0x29c03285c109b6) (w 0x2462038c0bb015a 0x23940e682850612 0x1c4013877701e6 0x464196852b014e)) (q (w 0x140c3b08065085e 0x9e2e0859f0bce 0x11fc237849d137d 0x1a6c36f86fb14aa) (w 0x6ac0b3817b02e6 0x10bc01380010252 0x1d8408187c500ca 0x2952013c59f0a06)))) (q (q (q (w 0x5ec34d86df0902 0x409481ab02ce 0x40c3e28065085e 0x1f3c2cf85030ec2) (w 0x56436f4071804e 0x1f3c03880a7016e 0x1d8408187c5004e 0x5643e240278a06)) (q (w 0x2dc3b086df0206 0x11a2038c0a7017a 0x210c1eb83a9077e 0x20ec306892d0d5a) (w 0x4a442085970b36 0x12b4032842f065a 0x1c43e5878d0306 0x295204fc7cf0296))) (q (q (w 0x27c34d80cb832a 0x1f3c03880010902 0xf44be8776813f 0x40c3e2809f0dbe) (w 0x1f2c3e780710002 0x62818761085e 0x9c318865502d5 0x4217832d0a56)) (q (w 0x145c195803280e3 0x15c43ef88b48067 0x210c1d4803f0066 0x184431886550d5a) (w 0x1e3405680bb004e 0x4217832d0f96 0xd3c19589408067 0x290c1ab403f8982)))))) (q (q (q (q (q (w 0x118428b88b4813f 0x92408e40f38656 0x171431183c30306 0xfc04f804101e6) (w 0x1ab4421837f0752 0x40c30886310caa 0x40388033004e 0x10bc03285030ec2)) (q (w 0x619687cb0f1a 0x8f2013c567026d 0xd1c4d540338b0e 0x1fec4778288807f) (w 0x1012038c5351002 0xa443fb409f867a 0xc9c14e40f3893e 0x1acc214875c820f))) (q (q (w 0x2374395411b86ee 0x17cc303411d81e2 0x46c1ea88b9053a 0x1d9c39e83770d66) (w 0xcc0b380f2824b 0xddc35980650236 0x1d7c21e875b0e7a 0x1d82019c75d024a)) (q (w 0x1722019c033092e 0xcc53040f383fa 0x1dc04a40338076 0x25624d89be8077) (w 0x6cc122806b0429 0x1ae3fa84e7041a 0x1eda04ac4910129 0x96416b411b8002)))) (q (q (q (w 0x1f3c09b87c2824b 0x5660e785ca8283 0x562055c0ab0e5d 0x820acc2510a66) (w 0x216c01940218bce 0x6ae13986ca82d7 0x12fa0d7c1c10f4d 0x12042af41c1879a)) (q (w 0x7f613182a8839b 0x1ea20c5c18b0065 0x1f1c28487b70a06 0x212c39942098ac6) (w 0x290c31f420d836e 0x1b8a10ac6651086 0x1f8210cc6db0a06 0x230c41542278a06))) (q (q (w 0x40e0818032846b 0x8f61dc85170b61 0x1eda0a4c14902a5 0xfd444e4153835e) (w 0x9bc13386510bb6 0x11940db82cf0182 0x149c29287ba835f 0xcb40db823c848b)) (q (w 0x11d424489f6847b 0x9e0d4802684df 0x9ce12881b70cc5 0x9de1f0843507f9) (w 0x27e0048569013d 0xe1213fc39b0065 0x2814019429187c6 0xab62b688a28553))))) (q (q (q (q (w 0xa2157c0f71181 0x28a43aa40298012 0xf605b803c857b 0x1f1a05bc4a70df9) (w 0x6540e0411b8236 0x10b421887a68383 0xa6007802885af 0x16c47985d50135)) (q (w 0x26e032823480b7 0x50202dc0b900b5 0x207437641418ace 0x9443a7834b093e) (w 0x8d4393873e846b 0x24e211ac44304fe 0x149c17ac4650ea6 0x1d3c25681a90452))) (q (q (w 0x32c1584309817a 0x24e431d84510b3e 0xc2436987530822 0x8a429383d50a62) (w 0x1d3c1a584ad0352 0x1bb2158c0bd0842 0x167c091849f02e6 0x14c43a984110c76)) (q (w 0x1d3c1a583d50842 0x23403b89ac8613 0x127c25d8691119a 0x67c24d84910972) (w 0x96c46787eb0362 0xcc151897d111e 0x167c18480a7017a 0x1c2c3a984110c76)))) (q (q (q (w 0x1d3c1a583d50a62 0x702184c6b10842 0xe8c01941c188fe 0xcd40de8662861f) (w 0xc663278032837b 0xcae25f849b0af5 0x161c19583c5058d 0x74c0ea80f2858f)) (q (w 0x37606e803281e7 0x820eac2b10d61 0x18ec31a84bd03a6 0xc1407b8499029a) (w 0x754019897d0e7e 0x1d041a583d50a62 0xcb4358874f0ea2 0x8424b87488043))) (q (q (w 0x1d1c49885270e9a 0x159c3a587450d62 0x863a480170eaa 0x174412584e70409) (w 0x1934189853b0152 0xbbc03885f10b2a 0x63c36982bd0dda 0x74c03088d5032a)) (q (w 0x3dc24c814d09f6 0x59c1a584290e82 0x1d3c26087550a4a 0x1b4c0ca88d480c3) (w 0x1bb407884f709f6 0x1cfc4be8033093e 0xb1c0b3874d00c2 0x1d3c35887450042))))))) (q (q (q (q (q (q (w 0x202010c749002e 0x1794123806d0b56 0xbbc07f80830bc2 0x1bb434886d305f6) (w 0x6340cb81930e9a 0x1d443a082c70e8a 0x19ec152873f107a 0x1d1c11a874480c3)) (q (w 0x5c3aa802100c2 0x50c0ae40218e92 0x25c2aa807f08aa 0xb24189823f0416) (w 0x14402a80f30b42 0x11f44b6851504ae 0x2074177811d11ce 0x3dc293853102e6))) (q (q (w 0x16b42cf85e70bea 0x20ec30286810c76 0xf541a583050c6a 0x1b4c1e881950d92) (w 0x20ec0d886050d22 0xc1431d86350b3e 0xd2c3a8874101ee 0x1d243a383d50e9e)) (q (w 0x1b4c14682f480ab 0x149c02a873f0612 0x110c3a287470d62 0x1d54010841d087a) (w 0x125c3a78749002e 0x13e44fc85648043 0x1594159870c80ab 0x4fc4c340618a86)))) (q (q (q (w 0x1944382814f05ca 0x18c431685850b52 0x1d34060818113ce 0x129c37684b10776) (w 0x15441b8033099e 0x12241cc86d30302 0x1d1c40c82b908a2 0xe0c43a84eb1092)) (q (w 0x152c3a7870b0e82 0x843a587450a86 0x26b2036c0170e92 0x5c3a484a50942) (w 0x21d443f806c80e3 0x843a5874500e2 0x86010874b11da 0xca036c0d10065))) (q (q (w 0x3fc192407191ae 0x20616c803280ff 0xca041c2a70065 0x70c019409784f6) (w 0x3ce151803281a3 0xca070c26301c1 0x9d401940d981b2 0x37e06f8032823b)) (q (w 0xca0a1c2a10065 0x974019414d84b6 0x6c616e803282bb 0xca0e1c2db0065) (w 0xb4c01941d391a6 0x816447803283ab 0xca105c8390065 0x20dc0194235919e))))) (q (q (q (q (w 0x92e38a8032848f 0xca0f0c1e10065 0x67c0194257882e 0x96e3c98032833f) (w 0xca12eca1f0065 0xdc01940d581aa 0x8e611c8032806f 0x28ba13ac7b30065)) (q (w 0x98c45b427b84c6 0xa8651e8032851b 0xca0a2c1450065 0xb5401942a39192) (w 0xac613183e6854f 0x100a159c97d0065 0x98c0aa42bd84c6 0x97e12f803282ab))) (q (q (w 0x692163c3fb0065 0x6ac01941a584c6 0xce4bb80328357 0x27ea030c26300c1) (w 0x242a3426384a2 0x6a43e442c9801e 0x232c17142d38f7a 0xb6607f891085ab)) (q (w 0x56a09bc1a9026d 0x177c09141498292 0x212c41d831a8247 0x1c9c3bb415b8a5e) (w 0x1b7c0e687ce85b7 0x73615c82c3058a 0x19440f3801f0d9d 0x231c2ec853d0ada)))) (q (q (q (w 0x73c11284e3039a 0x1f243a4884705b6 0x20c33d41cd8f8e 0x122a0e6c1cd044b) (w 0x6c641f88190362 0x8f406084d50dbd 0x14e420e87250f8e 0x1b3c011803885b7)) (q (w 0x1762011c2511056 0x294171830b055a 0xb6c3cf4039839e 0xe43bb82a513d6) (w 0x4643d485430f8e 0x1f1443787490f92 0x6c0624039839a 0x3ec45a892d08be))) (q (q (w 0xa1c142851b04b2 0x194c2f385c110ba 0x6c427182e50caa 0x23a437d82e71156) (w 0x13e44598533039e 0x150c12d816b0eee 0x1ea421587c7054e 0x1c943e7830f0f6e)) (q (w 0x7343e287c90232 0x159c01c80830e92 0x1dda00dc1cd0f8a 0xa2062c86d055e) (w 0x1592014c3e507c6 0x154c1f740fb8fd6 0x6c604387a682d7 0x9664a7828d0d79)))))) (q (q (q (q (q (w 0x9e2153c49f0df5 0x11e40af855d0ae6 0x12fc24e803082bf 0x13fc27e89bf005a) (w 0x20541d0839f122e 0x70c08e81a3136e 0x10f40af81fd006e 0xc623c8017123a)) (q (w 0x142408d808705a5 0xc601082810062 0xc601880170399 0x1ea20e1c50d0ee9) (w 0x13b408d41cd8062 0x7343bb80210f52 0x73600d86bf0e4a 0x106436f872505bd))) (q (q (w 0x1ea403284310f8e 0x1f1400d86bf0206 0x14f44494279839a 0x9e441642ad8a5a) (w 0x82420c86df090e 0xc0c05c82ad0eee 0x1ea403281850862 0x7343e28103108e)) (q (w 0x1f2400d86bf0f8e 0x7fc05588f484f3 0x19542cf85c10252 0xb042af84e3098e) (w 0x121c13c82b90576 0x19421884190dbe 0x130410488470a5a 0x1f2c3e381030f52)))) (q (q (q (w 0x1f140c287c90f1a 0x2ae00d86bf039a 0x73605c80590605 0x48a055c0ab0041) (w 0xd92091c52f017a 0x267c2f640418082 0x5760ae82b683ff 0x82636b844b0dc5)) (q (w 0x9e630f844b0c25 0xab63bc844b0fa1 0xabe0db888112e1 0x1c0215bc5330f91) (w 0x23a15dc6c50416 0x8ec37a807300ce 0x24fc14b8109020a 0x8d416381d50fd6))) (q (q (w 0xa8c346806d0552 0x534140820b0286 0xac4e942a38192 0x8d4320814500e6) (w 0xa5c150810d040a 0x534079819f00e2 0x15a40b1402b85fe 0xac290410d8952)) (q (w 0x61c15188890d16 0x3240b3818102f2 0x516079891c8057 0xea0b1c02b14d9) (w 0xa04452403b879a 0x606079829a82f3 0x5340bc82fd03be 0x3cc10b878a82f3))))) (q (q (q (q (w 0x1fac040807503a6 0x9344a94187829a 0x226c00741d380ea 0x5740a3849b07a2) (w 0x7540e985490402 0xa7c022804903b6 0x3240a68179030e 0xf3439b41478d52)) (q (w 0x24403b873682bb 0x11c021809182ba 0x1a2c0a386a90087 0x58c355816d02ee) (w 0x11e0b3802b0d82 0x20403a858f0291 0x125c492414983ea 0x28c0d0866682bb))) (q (q (w 0x11c150815d0c82 0xac3608167028e 0x5dc345816d0d52 0x12a023c1630d56) (w 0x8e413a81df0886 0x110c06a41478286 0x51c08481050dea 0x5fc0b686fd0d1a)) (q (w 0x50c105802b02ce 0xf5437c40d5808e 0x107421f86f71066 0xa5c0e382b30dfa) (w 0x1bd406886ff0fd6 0x42c08481050df6 0xaec366814701ca 0x82c064814d0dfa)))) (q (q (q (w 0x110c15940d18286 0x242c14c410b808e 0x19c3f5893f052e 0x192403680730292) (w 0x41408586e10d3a 0x82c064814d0212 0x35406881770286 0x19e0b3802b008e)) (q (w 0x4cc03684430dc1 0x9d40ef80450096 0x50c06a80670472 0xae0b3802b008e) (w 0xac0bd81730f81 0x126c01d82c8808f 0x77c119823b0922 0xfdc0b38181093e))) (q (q (w 0x5cc0a68047093e 0x22447c403b8056 0x11bc23f800f078e 0x113c0ab404b80ea) (w 0xbdc04080750096 0x2c24f86eb0fd6 0x11402480908097 0xfdc01d804b053e)) (q (w 0x5cc0b3814d093e 0x1c201dc0470056 0x61401d86fd05fe 0x23a01dc02b02e6) (w 0x8cc0ef808b0496 0x364088814d052a 0xa5a022ca4100e6 0xbfc0a6804501e6))))))))) (q (q (q (q (q (q (q (q (w 0x116370869d0dfa 0x112000c0010f51 0x5cc0bd803b093e 0x59c0158183030a) (w 0x124424d82c8808f 0x1bd408b80a30342 0xfdc24b8043124a 0x5ec01d8045008e)) (q (w 0x4640c1818502e6 0x1143e081670056 0x6140b9817b0076 0xae0b3802b0306) (w 0x222437e81730d81 0x10e03682c68077 0x40c37d891f0df9 0x1c1c0798021002e))) (q (q (w 0x11e243826e808b 0x1cc2024c4970c91 0xc7c0108675010e 0x182414e404b8c3a) (w 0x10f43988021041a 0x184c1ce8327028a 0x5c30d81a70192 0xc7c24b861d0cea)) (q (w 0x19c025861e80cf 0xcfc18f84970192 0x2064323404b8682 0xe7c1ce804b0c92) (w 0x159c32440678686 0x19c18f82ed0096 0x32418f404b8c3a 0x1b3c079816480db)))) (q (q (q (w 0x21c30487130fea 0xc7c193863d053a 0x1b402580670c26 0x840258675002e) (w 0x19e00b861c8097 0x7841c0406d819e 0x3cc30f803d002a 0x140c0818649123e)) (q (w 0x184c2fe8675085e 0x186409b861d0192 0xf630d802100da 0x243c4d2812b0835) (w 0xc8c190804b086e 0x19e30d8067007a 0x382036c0170c35 0x1ce20083fd090e))) (q (q (w 0x10d403981030041 0xf419180670c82 0x186c025871f0c92 0x1852033c06d0c3a) (w 0x14cc379406d807a 0x73c3098251121a 0x10ec010819d0836 0x268c30c83230642)) (q (w 0x186c1be806709a6 0x1ce01e837906ea 0x20242cb845103e5 0xcb421780bd074e) (w 0x140c0104075830a 0x1904033861900da 0x1922036c61300e6 0x186409b891f0206))))) (q (q (q (q (w 0x134c010818b0c82 0xde41ba837d00ce 0x1ce30d806d007a 0x40c32484390229) (w 0x1904010807301e6 0x134c19183210316 0xde41ba861b06fa 0x19c30c8137007a)) (q (w 0x14d415b403d80da 0x1b600b80aa80cf 0x252039c2d710f9 0x36c04f4081892e) (w 0x22e29481be8113 0x98a01fc425007d 0x18a409b408f8a5e 0x1e621480788123))) (q (q (w 0xb6204ac0c30379 0x36c086409f884a 0x33e29985068147 0x1aa068c529035d) (w 0x10842e7406b8a4a 0xcb409b852707aa 0x3662b3803c81ab 0x13044a888650435)) (q (w 0x11744f4861281b7 0x187432486750c32 0xf421d84430882 0x9fc082c0210c7a) (w 0x29c09a86488213 0x542d8845d01ca 0xf544f480d50842 0x27c430c832d01a2)))) (q (q (q (w 0x18f41a58279054a 0x6dc01e82c50cea 0x34630980210212 0x231c30c80950a79) (w 0x125c0ce848d04a2 0x42416280d10072 0x8408286130982 0x18f4191837506fa)) (q (w 0x152c02581190192 0x140c33a4039807a 0x32630980390c82 0xcb4172816b0421) (w 0x3463fa883b017a 0x19d2064c0c90041 0x190424b86490862 0x1942ab41058072))) (q (q (w 0x8430981b70cea 0x29c07082130c92 0x1904025803d04fa 0x32430c83e10072) (w 0x10a418340c9820a 0x19d430981b700ca 0xe432080150042 0x19ca00ac0c90c3a)) (q (w 0xbe44fa872f0a7e 0x130430486350bd6 0x90c214834b0602 0x184c032820d055e) (w 0xf4c29880210cea 0x17f418a82130c7a 0xb14064861d0a52 0x29c01c8641007a)))))) (q (q (q (q (q (w 0x12c00a847b080a 0x3643244015887a 0x1bd200ac0150097 0x14c42118805093e) (w 0x1924064861d0c7a 0x190400a86190ace 0x293206cc03d0072 0x3441a5862703ae)) (q (w 0x19d42df84c1065a 0xc5431e80d90c26 0x186421180bd007a 0x1904064861d002a) (w 0x24040fc40158072 0x3cc309832d01aa 0x54043861f029a 0xe432084230a62))) (q (q (w 0x8431e86750696 0x840438674807b 0x34631e80390c82 0x1864079891d0095) (w 0x54068861f007a 0x840818048807b 0xf430e80390c82 0x146c2d24015802a)) (q (w 0x7400f80190bae 0x145c20940198a5e 0x14bc49383f10a36 0x1040f3401d836e) (w 0x7e30485b900ae 0x288a01cc8f70d75 0x223201ec46b08ee 0x19740114041894a)))) (q (q (q (w 0x178c42587f50ada 0x8441480238bc2 0x1de2024c7d305de 0x9fc3e8804913d6) (w 0x12620e84a70dfa 0x93c3bc89790b69 0x130c010833b0596 0x3741fe83270fa2)) (q (w 0x22345038485014e 0x12941a2804f06b2 0xf8425087d313aa 0x130413980208097) (w 0xc9c08787d10ef2 0x281c24280a707fa 0x1ca4252888d0112 0x12c25083e10fa6))) (q (q (w 0xcc24280408097 0x1ee41f084a10096 0x12436087ab085e 0x10a43d54033883a) (w 0xcc3e286c10093 0xa2c20485ec8097 0x73c298880110c6 0x20c15c82ac809f)) (q (w 0x121c41682a50042 0x15e3e982290a72 0x9fc16289eb0559 0x201c3dc80570042) (w 0x1f4c01987c50696 0xce20e804b0f56 0x944463804f0ba5 0x27c43bc404b8982))))) (q (q (q (q (w 0x19441688394809f 0x176429e8287094e 0x12c46387190f8a 0xb0c29487d10982) (w 0x94429982810dc2 0x1f4c019804f039e 0x12c25280aa80af 0x21d40d187d1111a)) (q (w 0x1b8416187d3083a 0x13c02b82290066 0x2da027c41d04fe 0x1c6c2e988011212) (w 0xa943bc8533039e 0x107440387c50a72 0x13c3dc80330dc2 0x1d2c20e827f0fa6))) (q (q (w 0x15e4e289d4809f 0xdcc50381a506b1 0x10625083e10082 0x165c42585cd0fa1) (w 0x1044ea80e50242 0x194370817b016a 0x2642020c7ab0d82 0x2794400877905de)) (q (w 0x28409086490b2a 0x1bf450380a701be 0x129407284a7111a 0x2263e983e113aa) (w 0x73c07781ef132d 0x3cc0a6804c8143 0x1bf405380a10ef2 0x2c00184a7140e)))) (q (q (q (w 0xf843948359111a 0x1eac03280890fa6 0x5ec02084a50942 0x107401086c10dc2) (w 0x562001c04f0066 0x1243e2403381ee 0xe02786c10006 0xc3dc842f0f55)) (q (w 0x20a2001c04f0d82 0x584506404183fe 0xba40634049836e 0x7c43188b1009b) (w 0x118432686530fea 0x283419680c30162 0x1ee411e813713d2 0x6dc207877913e2))) (q (q (w 0x14c408c80030faa 0x1f4c26080210f56 0x39402186e08113 0x1ee44f480d508ca) (w 0x1ca412d89f10fb2 0x20c3d580210fa6 0x119431540438112 0x27a406a85bf09c2)) (q (w 0x1fd441d84c1026e 0x1ee2041c26d0cb2 0x10c3bc8083061e 0x843e987910112) (w 0x3f2021c7d10f56 0xd2c29881d113c2 0x22615f88268107 0x90c3b7896f03b9))))))) (q (q (q (q (q (q (w 0x9544fa87f28143 0x139c22a854f0ce6 0x194442e89c107e2 0x174c2ec85db10c6) (w 0x21641338333066a 0xf5429884c1036e 0x188205bc1370a4e 0x14c407a835311ba)) (q (w 0x139c0dd84c681a3 0xe6402a40d98a52 0x13ac4248559048e 0x4c00a40558a86) (w 0x174a004c009001e 0x94c045813d0b06 0x89c365400f859e 0x21c3c140138f86))) (q (q (w 0x3bc380408b8fce 0x3861e2800881bf 0x3d61e584ef0a01 0x125424785870011) (w 0x127400441058866 0x124400441098926 0x10c3e2410b8936 0x6540c4868c8087)) (q (w 0x43e2758008821b 0x22088c47f0011 0x3400a41158946 0x22003c011000e) (w 0x2134252800d8942 0x45e35a86cb0023 0x22021c0430d81 0x154006412b8796)))) (q (q (q (w 0x144c35c400d894a 0x1a6034808c80ab 0x15617880550fc9 0x2363f080110dc5) (w 0x202088c46f0221 0x88434c40818382 0x1f6450b86e08267 0xaaa09ac2c50586)) (q (w 0x12240044143836e 0x2064250810e828f 0x526228810f894a 0x1b3a0abc3490c2d) (w 0x1f9a0acc1b702c2 0x5762b38451021e 0xa7a0b0c10f0f85 0xcec12785230ac2))) (q (q (w 0x44c50784c3011a 0x29c06980c903fa 0xd40668915064e 0xf8413b84351256) (w 0x236003814b02c2 0x574010856708a2 0x33608787e08193 0x24ac19380a702b1)) (q (w 0x43c3e1868704ee 0x8422880c9019a 0x16c2064c15d0ace 0x3360db833b0a36) (w 0xfa40a480130f69 0xd8c289815681a7 0x1fd4458801f095e 0x21c436780cd0ca6))))) (q (q (q (q (w 0x38c1f489610f6a 0x1f840db87e90232 0x34c0a4845308b6 0x842b3815d0192) (w 0x2362a5808c8193 0x82066c5990fa5 0x32422880cd011a 0x34e24b87d0811b)) (q (w 0x1ebc0ca80d70d41 0x1f4c2ec81050ada 0x34c0db815904ce 0x9dc4958327014e) (w 0x125c3dc4113858a 0x8a401081130297 0x2360648451011a 0x1eaa089c5331009))) (q (q (w 0x8a416287d10092 0x524010827b0fa6 0x1f42024c0c9011a 0x14cc0e78909121a) (w 0x129c37e83af0ef2 0x32402480210fa6 0x8a2024c497011a 0xaf402b408d821e)) (q (w 0x10d44958035034a 0x23201ac14b07c2 0x125c22886e108ca 0x324228803500af) (w 0x5643e840358092 0x1d2c19381350fa6 0x1ee413b892b014e 0x12401a8057092e)))) (q (q (q (w 0x18e201ac0c908a2 0x202a024c6cf00ca 0x11cc004400b8016 0x1c3d04057890a) (w 0x32600382de811b 0x96a09ac00709d9 0x1c07d4149800e 0x46003801081f7)) (q (w 0x3208bc007022d 0xd2439c4007800e 0xca428b83f909a2 0x21741f788a7065e) (w 0x23c2f086590bb6 0x304299825102b6 0xeec0d6400d8856 0x5ec0ad8684811f))) (q (q (w 0x1dd20a5c0bd0586 0x140c3de415789b2 0x15b447e415d8fb6 0xcc4103859b13ea) (w 0xc0c4d981290136 0x12603281b70092 0x26e3e885030f71 0x220b0c5030ef5)) (q (w 0x1220b1c4a510ea 0x5843ba416582ea 0x1eec0b286f882c3 0x24743bc41658f12) (w 0xecc448416b83fa 0x1f9c3d1804882eb 0xbcc21885670fc2 0x1e44001804882ef)))))) (q (q (q (q (q (w 0x5dc3e887ab0fa6 0x125c448803b014e 0xa0425384a50526 0x128401081fd02c6) (w 0x101c1f08435122a 0x37e25380de82ef 0x20220bcc5670fcd 0x1ef405e832d01be)) (q (w 0x6143d787db0efa 0x14b4077830c81bf 0x1dd437c80470dba 0x161413240ef8f76) (w 0x1d431880e90bce 0x1c0c06789e700b6 0x94408986f70dfe 0x54202dc0bd030a))) (q (q (w 0x129c077406f80de 0x1dca03ac10f094a 0x1d4253805b02c2 0x5dc039865701be) (w 0x1ef202dc0350042 0x1ba03ac7a702ca 0x1e6c2ed858b04e2 0x1eb437b801d0b9a)) (q (w 0x17c03285970f0a 0xb0c0a5801902b6 0xa4c12c80750432 0x16c14084a70022) (w 0x5dc0398185080e 0x4a008c0350042 0x8400882f30ace 0x26c3d5401182ee)))) (q (q (q (w 0x5dc0088021092e 0x1b2c24b8a728023 0x8b2009c4a102c6 0x217408b88b5058a) (w 0x194c32c858500a6 0x28340a1828d0caa 0x1cc01086c3047a 0x14bc35d86c50d8e)) (q (w 0x1b02009c0130d7a 0xd40088013092e 0x4e45486c08023 0x2474097813102e9) (w 0xf8421d848f020a 0x1f8401189088033 0x159c29981cf0e0e 0x840bc88f1003b))) (q (q (w 0x128425383af02c6 0x12940a3810e8047 0x10ac11e844d02f2 0x12843d787bd0fb6) (w 0x1b8a029c0210046 0x1eb43ee87bb001a 0x3416a89c2801b 0x212415c806109e2)) (q (w 0x43c00483990912 0x73c25084a50a86 0x34253801c801b 0x3602980210046) (w 0xdc41c184a50011 0x21743ce808f1376 0x50c329801f0c12 0x8f445d8a0d036e))))) (q (q (q (q (w 0x38c43d87730ef6 0x14c01084a10232 0x55c29784070526 0x20a2006c023001a) (w 0x1de417782c503ee 0x1bf411487d30fa2 0x128425381630032 0x1f4a00cc3af0042)) (q (w 0x304370401d892e 0x1f443dc8489047a 0x125c004804f0f56 0x6425084a5021e) (w 0xb443d340238042 0x176429e8651012a 0x13e2608251118e 0x34c02784970ef1))) (q (q (w 0x8c1148529058a 0xebc0068019003a 0x3601a80110042 0x61421382c304c1) (w 0x121c064882c8023 0x7609f84468033 0x8e4b8820d0b71 0x136201ac00d00d9)) (q (w 0x6d40e6404f93e2 0x6e00d86be80a7 0x1fa02dc0ab0f9d 0x159c021405f84a2) (w 0x1be0ab86bc80c3 0x1ce006856700b5 0x8c12480810d35 0x10f402d82c508f6)))) (q (q (q (w 0x142c0074075801a 0x39c07688230e5e 0x127c28086fb09e2 0x270409083d109c6) (w 0x19442ce869b11fa 0x90c12488630ada 0x174c2ec85db047e 0x5ec183835b0662)) (q (w 0x1b7c0ac8267055e 0x1e34032807508da 0x6dc29487c90f96 0x46402d82c50f8e) (w 0x343db80730f8a 0x3e00687a90042 0x3c1f4811b0041 0x3e00687a9001a))) (q (q (w 0x1ce00685910fcd 0x23203ac5450729 0x11e25489ff008e 0x1e0a03fc4270005) (w 0x127c062408180da 0x10f42c38108811b 0x1b5c3008694811f 0x23c378816902e2)) (q (w 0x1ca04ac167087a 0x159c04540738ace 0x106436b80470117 0x1bc40b0877b07d2) (w 0x10a40398087145a 0x11e0108065001e 0x843e9891d02b9 0x21c0b581608157)))))))) (q (q (q (q (q (q (w 0x4640fe80470156 0x1ebc023c021001e 0x1eb401987728157 0x2ac0108047001e) (w 0x11e1e780088067 0x18243fa889d0f29 0x3c18b831d053a 0xf6c2dd40ab8042)) (q (w 0xad42fc85ff0b86 0xeec3fd860d0bee 0xb842ca859b077a 0x5f402480530252) (w 0x3061a58065016a 0x1064372801902f1 0x19401987bd0fb6 0xb0c06040c58042))) (q (q (w 0x3c01080c50fba 0x1f8400c86e28183 0x54c2b380c10066 0xdea060c033001a) (w 0x17042c284db13ea 0x198401f893a8193 0x19bc51280c90c22 0x74405c85790aee)) (q (w 0xd5402480eb0396 0x14b40db84c10602 0x14c40c280650182 0x3c062834b0042) (w 0x181c3fd812c807f 0x14c401f8317053a 0xfe010800f018a 0x1c0410685970321)))) (q (q (q (w 0xb14372849f08f6 0x3343ed82290832 0x3c3de87d3087a 0x12601f802100ca) (w 0x194510803f0fad 0x3c024834b0042 0x198450585648183 0x14c07280c9051e)) (q (w 0xd2c1aa84c109f6 0x19418081c70a62 0x18440834053858a 0x2e40aa80c900f6) (w 0xd540328301014e 0xaba03dc5310696 0x1dc02b807b0622 0x23c34e86e1079e))) (q (q (w 0xb1402981670306 0x12a400488750452 0x340a982ff0946 0x12406084190066) (w 0x3c0108065007e 0x1a340868a5480a7 0x8a416280230492 0x1b3421e801908f6)) (q (w 0x8403280330dfa 0x10640a980531442 0x194019800d0182 0x1241a58021007e) (w 0x8e02480ab001e 0x127c38081730335 0x4dc2b382c50fa6 0x26a01fc023001e))))) (q (q (q (q (w 0x159c1f48021093e 0x3c437f800f026e 0x2f411e803f00f2 0x8e010800f0046) (w 0x12a4004887505e5 0xbca01fc0230946 0xe400886db0032 0xcc0118119007e)) (q (w 0xd40a04011801e 0x1732008c00d0022 0x6605a89ed0baa 0x165c25580cb0d31) (w 0x6436d847b041a 0xb1424f86f70072 0x1eac21e81350452 0x8400781190f5a))) (q (q (w 0x1e9c00880330046 0x127c3d540118046 0x3c09b85670046 0xce42cb40198022) (w 0x2dc0b9847d0246 0x1e1437b803901a2 0xf5408c87af0f62 0x6409b82c5017a)) (q (w 0x8400780230022 0x9542a686728023 0xcdc2fc856b07ba 0x270409084e500b2) (w 0x15b4328859d071a 0x56413385d90bb6 0x6dc29681730a62 0xb3200cc2c50982)))) (q (q (q (w 0x16e400481eb0382 0x11ec148820d0936 0x29c05a811f0db6 0x4d411482c50032) (w 0x1bdc01c87ad036e 0x8408c87850f4e 0x1fc213849f0f5e 0x107400784290846)) (q (w 0x452007c0330022 0x12a400440118952 0x3c01a88a88033 0x21d40d180188047) (w 0x1dec02f86ff11f6 0x13c006800f0036 0x8403980230882 0x103c2b380808033))) (q (q (w 0x6c011804f0032 0x1cc010800d001e 0x6403681408033 0x1d40524019801a) (w 0x8e3b9854310ea 0x1aec3d682a505e6 0x6441285390f5e 0x643d38021001e)) (q (w 0xce0c6808e8033 0x1c0201ac83505f5 0x3c00d87db00fa 0x103c37f403f801a) (w 0x7f4019803f00be 0xa040188229058a 0x3400780430036 0x21d408540498042)))))) (q (q (q (w 0x1b0c25b820c80a7 0xba202bc00f087a 0xf6c1fe822b064e 0x24347838307a6) (w 0x1304298849b0922 0x182431a8659096e 0x3400d80e300ae 0xb14362843d0d86)) (q (w 0x161c0854057801e 0x15e21e805700b3 0x2bc05f806b10d1 0x16e417882eb03a2) (w 0x35c26b8301055e 0x82434a80630492 0x38c0b38193032e 0x6c1a5877f058a))) (q (q (w 0x13040db800d001e 0x1bc402c877d0ef6 0x15c027803300c7 0x14e402480530452) (w 0x64021843d0042 0x1bda024c00d001e 0xb140198893006a 0x1aec114852d036e)) (q (w 0x6c02987ad0042 0x3400780190086 0x13c3b940198092 0x3c02480190d76) (w 0x33 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,7895661374394757095449),(1,15033172057),(2,68009641239055924328562821),(3,16980303924),(4,14631420108),(5,544759509646406076895413239943),(6,1761333),(7,434201),(8,1671327),(9,138553498730520),(10,9798992004),(11,2072663),(12,117103894626357),(13,14362001432),(14,126035128795224717851353117),(15,125731532195678565995675655),(16,40),(17,626462041893375667224575385641),(19,6510272597),(20,117112150016204),(21,12281348129),(24,1139534415144755255),(25,123709353615513),(27,139102516387892),(28,711652309847310359),(29,123155906756641),(30,8302030245798761136152),(31,5829630527443250356265),(32,31133455732201210788618281),(33,123159664394264),(34,6752219967892031258649),(35,119860794867857),(37,255046176753645897292802596905),(38,147289129761537673622656429061307128200951194944394399562443309060),(39,12282175572),(41,16980386005),(42,3434472669205962391637121308944305590364061700),(44,123709555384480),(45,14362312790),(47,255042247670882120309450022943),(48,123159664631832),(49,306290023705334713355926369654543508480041),(51,14362271799),(52,4219251277218595665193613262897284),(55,116553870131224),(56,104465886789684),(65,2089330852023400122526418786836487),(67,3800421132487614603289),(68,11363757363134139375636),(69,76169041687461465793306649),(70,1013427576116551703),(71,123709353623711),(72,3800421139085892427805),(74,8301994199949110419481),(75,828760198978109492),(76,20771540411556473721195061671276757012),(78,421967749342211455522458759613479662010372),(79,255046177048793809618980880415),(80,1000349247847516409075345989670),(81,7859029134062818263173),(84,14942159953224739758086),(89,83572547723273),(91,144296839433664913013340230195304942870548),(99,20771337599837721755763337266649415684),(101,1013430876934217873),(106,3800484190580992712726),(107,1333105624627838993),(108,13134644785966536368173),(109,31133566489239492302782500),(110,117108525670452),(112,123709689569484),(113,548888),(121,12416639028),(122,1071980420131061933),(125,137454926880940),(126,846786653429897554816993058823),(129,436896446344929305),(136,123709890871453),(142,103916265185332),(146,262463237633895815541051154436),(149,123709689569486),(153,10921121049567566282760),(155,8322211925),(162,123709353812020),(164,16980041780),(166,12282388532),(169,117661972750420),(172,31133566403657354145243156),(175,1139534415280119996),(183,31133086873885328309297177),(197,14429659188),(200,84628054391834317617881113),(207,104465886666804),(209,139102919524565),(212,16979255381),(213,138546787024920),(216,64076868860713881187983385),(225,9298113876332685008950),(226,11544076420),(236,49183504813245866964854251157456994308),(239,11678310534),(246,31133566412661803815411720),(248,138551150108828),(253,84930839253571485158678550),(254,101717040627765),(262,1032508491654038715962998825001),(263,15385039468870591127572),(266,29961965627295307310473629681826997943126997540885),(270,1396163716932059167),(271,702645110458351637),(273,12654930343813439741990),(274,15100747828),(276,16912449632),(279,1008859096780447783),(280,126941269622481847775969294),(282,828760199582089268),(283,16913277052),(286,30528623955072463600427028),(290,14228103285),(299,14429904948),(302,959367336950997044),(303,959370087072161844),(310,108202661339699891323461673),(312,3514653),(319,14496768052),(321,26598397344524330000916488),(322,1396149973036613654),(339,123709420126238),(344,702608275946250261),(345,14497013812),(355,828762946817654836),(360,107598678045244540498288645),(372,7261914762440181370545341903478852),(377,16912228424),(391,14295441460),(396,846777896961876020),(415,13691822212),(426,35667259745789626152296489),(445,11363649245956354228265),(447,102763306808175503287689289),(455,703177750449056501326776868884),(458,100066161918015),(464,108313439338637),(466,67703646360091814625878041),(470,13208332683068297371689),(502,462803294968578417144156475555498315423750),(519,31133566489232894025179177),(550,702617622667501589),(602,3991994021428528500286366058657115210604756996),(610,250090185208498719256916205588),(613,215426352508498191853126098952),(614,13208364209366677250121),(621,1333121018059104264),(634,201218077605934),(637,31133049917325893372657672),(648,15348154988472316870729),(654,702616523155873813),(685,123705326370868),(694,3481897),(696,1787965337157812228),(699,1823994134176776196),(702,15385039469420347007053),(703,292184982358223631853770055702),(704,232729248012904244370627367086894252386934724025901081),(706,3547445),(721,3416349),(723,15385039458423552778281),(729,1387137825308483604),(734,126033763704625420093005844),(735,12544240881519320178708),(736,3547433),(738,14499618272979467206722),(742,11363649242107258052628),(755,3547447),(759,1013430876934627488),(774,3481929),(789,215421516141055859897210675204),(808,3481957),(811,1491011),(813,3449191),(814,3481959),(818,99135164227209869526376455),(827,15385147562958430838861),(831,35062058772539289297477652),(833,35666521794923948306251796),(835,138548934582325),(836,1013430876397346969),(839,12618036865563303231561),(871,13134545706772720951337),(876,419247152002633912475140212974033521770502),(915,15100993689),(917,10330573045875393896456),(951,1819512527466668073),(960,14905446623357811671084),(975,119302783664152),(998,15100313630),(1007,119688268305299409180672066),(1018,3416421),(1022,2810185),(1024,3383607),(1033,1130524467246309524),(1034,9335115471769868869780),(1037,10367601642015257993238),(1042,119302649348120),(1053,3416405),(1061,3416373),(1073,3383655),(1082,16980287693),(1084,101708449873944),(1093,262474421489161483201370275844),(1103,3514711),(1139,1396163716931960863),(1161,15033409638),(1162,14430150840),(1166,15101239480),(1167,15101255864),(1170,963857191877664901),(1172,79167588868105),(1177,2353026939601072314781997174652936),(1187,108203214782563296289038374),(1190,130855843790957),(1192,13208332683068834390054),(1198,138548934672445),(1204,262470492295739760873408970758),(1207,1819512527802261548),(1208,10920927384338698674184),(1210,108203214751036998244818985),(1224,93695551328666361425813529),(1227,1396146123605008409),(1229,13134604257418516668484),(1249,13208364209366676987945),(1251,217901628124150118095859662856),(1268,31133566511758590756855849),(1272,14295687321),(1274,2150190453584401461496005454520324),(1302,31133418915280303409061913),(1308,16980345005),(1335,12214788183),(1336,15033409636),(1337,123155503882264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753261 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1ef4037840f0f75 0x3c010800d0036 0x6600c87a7006b 0x3400780270035) (w 0x17bc09540278032 0x1f32024c4430d12 0x8400d87db00be 0x3400780270086)) (q (w 0x17e24f803e80af 0x10c0108057081e 0x6409b82c5004e 0x15e006800f0036) (w 0x13cc3b780850461 0x15dc36c80550cb6 0x27d404184d112d2 0x224197851904aa))) (q (q (w 0x212c2de826b0b66 0xb141ea852f01c6 0x14c43638019026e 0x1b14006801b0696) (w 0x144202ac021001e 0x1ff4332406b87aa 0x9a2036c53101fa 0xeac28c894703c6)) (q (w 0x19741b1836505d2 0x31c34786370c1a 0x2c406183eb00da 0x1aac035884b00aa) (w 0x14bc2308455093e 0xb14013804307aa 0x14c43638019026e 0x1b14006801b0696)))) (q (q (q (w 0x1b0a02ac021001e 0x1544f4406d801e 0x6c00c86c500da 0x156010800d001e) (w 0x16e409c805103b1 0x11342d3801f0326 0x6dc05380b10186 0xa943ed823d065a)) (q (w 0xb1401080e30efa 0x15c00d8019026e 0x9c02180550886 0x122028c00d001e) (w 0x126c08881930922 0x6c04886e30093 0x9c02180550032 0x9e028800d001e))) (q (q (w 0x118430486590099 0x2c406185a7003e 0x6dc26089e906aa 0xd2c013823d065a) (w 0x8416280510a62 0x3c00d8019026e 0x3c35d801f801a 0x640308136804f)) (q (w 0x136006800f0036 0x2da028c01f0f5d 0x38c3d887ad0562 0x4dc1628021003e) (w 0x34007801b0032 0x9c026804900a2 0x8fc07a80fa8033 0xd841fe89710a3e))))) (q (q (q (q (w 0x10c010841d064e 0x3c00c801b084a 0x80c4fa401f801a 0x1614409837b01f6) (w 0x56432a80a7017e 0x1334278801f0d9e 0x16e432c800912a2 0x38c24d820d0922)) (q (w 0x14c11482c50d8e 0x1b0c362891d03fa 0x108435e8021083a 0x6400d84250086) (w 0x7e00786a9001a 0x1af400f849b0079 0x6c21280430842 0x7e007800d0032))) (q (q (w 0x16e406b80cb0d15 0xb1400f847b041a 0x14c0108229036e 0x109421080430d7a) (w 0x1074361800d0036 0x3c35d800f0032 0x1eb401187b4803f 0x1ebc00f804f0042)) (q (w 0x3c00d8425083e 0x10943d38019001a 0x3c00d8019083e 0x12c3d64023801a) (w 0x7c02780210ee6 0x6c212841f0f5e 0xb1400c800d001e 0x145c20a40238046)))) (q (q (q (w 0x3fc17780410446 0xd2c02581cf0dfe 0x13c5378021007e 0x1a1c019801b0842) (w 0x10c024801900a6 0x7c006800f0046 0xcc029822900c6 0x8c021841d0042)) (q (w 0x6c00c8421009e 0xd400f800d001e 0x3c00c801b0842 0x25740254027801a) (w 0x27c402987af0ee6 0x64010801b0f5a 0x3c01180430092 0xce013801f001a))) (q (q (w 0x1eec36e82c30095 0x64010801b0f5e 0x3c01180430092 0xcc013801f001a) (w 0x1a1c02f8020806b 0x12400d80350352 0x3400780230086 0x19fc37f403d803e)) (q (w 0xf4025851d093e 0xd429781a90d0e 0x12400c80210036 0x3400780230086) (w 0x222c25a4019803e 0x53c09f813b027a 0x9c437b80d902da 0x176c24f88630ca2)))))) (q (q (q (q (q (w 0xcd419985d30bb2 0xac423281590b9a 0x4dc07187b10db6 0xcc03781a90d0e) (w 0x14c401180430092 0x1304006800f0036 0x643d680210f5e 0x1a2006c027003e)) (q (w 0x1603b80050016 0xe3a005c3cb01c1 0x340c5400f88ce 0x1e00680068033) (w 0x1e0200fc00d061d 0x8e14282890392 0x761ed84590039 0x1740f3802506c9))) (q (q (w 0x16a012c6070b6e 0x3404b4027826e 0xd600680dc8067 0x53201ec00d0239) (w 0x34038403f801a 0x10e00688788083 0x95a024c00d0469 0x34081404b801a)) (q (w 0x13e006819e809b 0x972028c00d0631 0x343154053801a 0xde006803680ab) (w 0xaca02bc00d0291 0x3412f405d801a 0x18e00682c680bf 0x6aa034c00d0ab5)))) (q (q (q (w 0x34079406d801a 0x1ce006822480e3 0x11203ac00d04fd 0x340154045801a) (w 0x3600681448057 0x46437e803b0505 0x6c43db40038006 0x1de0fd81908077)) (q (w 0x11a034c0690d75 0x77a023c0930792 0x14400a407983e2 0x1240e2401580be) (w 0x14626d81248093 0x149441d867707d9 0x160ca800480bf 0x49a019c0490065))) (q (q (w 0x16fa024c4231036 0x11940dc883b00aa 0x3544f480db0cb2 0x11c0cc405584da) (w 0xe8424e83b7005a 0x13ac27f8029067e 0x12fc40a83ff080a 0x57c51c800b007a)) (q (w 0x247423c80370346 0x1e400a400b887a 0x1c401f804f052e 0x4643a8010802b) (w 0xa641280750d75 0x5e01080170099 0xb63d5802905e6 0x18c01780a31249))))) (q (q (q (q (w 0xfc02980350066 0x24a4099402f80e2 0x2a400740338042 0x19a4336899b0b8a) (w 0x90428084f509c6 0x257400e8313047e 0xcc1e881950db6 0x270c1d6835309e2)) (q (w 0x15b432e85f112ea 0x178c40085a30fea 0xe540b988e70bc2 0x73c3c287b10dee) (w 0x1eb429287730a66 0x1ea402c849f0042 0x2c3d78237092e 0xb40148119087a))) (q (q (w 0x2e3d3802d001a 0x1c007c56700d9 0x1b140e7809f0036 0x1b0c36086b50d56) (w 0x29ca00ec021003e 0x74008806d003e 0x15c007401d8016 0x3e00e801f0d82)) (q (w 0x2c00ec08b0099 0x8bc001401f8042 0x19400f80038ef2 0xa00fc0210016) (w 0x2c032801f002e 0x8200bc021001e 0x21c3e2401d803a 0x743bc84a70fa6)))) (q (q (q (w 0x3c00580170022 0x28b43f340118042 0x840268567008a 0x1f1407884fa802f) (w 0x1bf403887d3122a 0x15c0158065002e 0xbc00a40178042 0x15c00b82ff094e)) (q (w 0x2c00781190022 0x6cc04e8286801f 0x28434781e50a36 0x170444f80250aee) (w 0x198432f88630bce 0x9b41a580f90202 0x1d420e879f0afe 0x1eec3c487bf0d7a))) (q (q (w 0x843de8533039e 0x84043804c8023 0x132008c7bd0022 0x1dd40378153080e) (w 0x2c00787b90022 0x125c00d400f8042 0x5603986bc8023 0x63c34580b303d9)) (q (w 0x179c47386ab011e 0x73c136834b0cc2 0x1cc36186b50d8a 0x3c00580150022) (w 0x3400a40118042 0x2532008c00f0022 0x13c434d899b07a2 0x270c11f824906b6))))))) (q (q (q (q (q (w 0x15b432e81e912ea 0x265c2f085e30fea 0x19c03281730506 0x1f1c02d8525039e) (w 0x1ddc3e482a70042 0xb440284015892e 0x20042b6821d0a32 0x165c2ca859b0fea)) (q (w 0x5cc141872b0a4a 0x10a403287010fb6 0x127c01080870fc6 0x5e25680310452) (w 0x2543be808d09f5 0x19424b8015002e 0xea00ac0210cae 0x543de8775092e))) (q (q (w 0x8400780110016 0x2c006800e8017 0x54c038891e801b 0x2e007800b001a) (w 0xd442c0400d87d2 0x2c211816f1322 0xdfc10a400f8042 0x15f441d860d0b7e)) (q (w 0x464e385970b36 0x843d5804d0d75 0x1340328002802b 0x5425380130042) (w 0x1c02584070032 0x29c40134003892e 0x9a003c00b0006 0x4e005800300c2)))) (q (q (q (w 0x1c00085670749 0x8400180270026 0xc01389130016 0x70c4f440078016) (w 0x1dec3bc87770ee6 0x4c08c844500ba 0x1c00180270a96 0x244c00680210016)) (q (w 0x1e0058003004e 0xc00d80010f8d 0x1eb2000c00b0042 0x1f6c03986c3010e) (w 0x4e0108001000e 0x15200ac073000d 0x2c0e782810cae 0x5cc00740178042))) (q (q (w 0x1ec424f86f7072a 0x195c033800700d2 0x400980170502 0x3e0058003004e) (w 0x16e426d896f0045 0x15c43ef805f0bc2 0x2ec1a3834d0aee 0x19426284cb015a)) (q (w 0x19c1ea8027065a 0x4c14086570006 0x1b1407b84230fc6 0x4007800700e6) (w 0x3c3d7800b0042 0x1bfc0788076801f 0x107436187ad093e 0x1c3bd805d0e4e))))) (q (q (q (q (w 0x84007800107aa 0x83c03540138016 0x3540728063014e 0x1a402186b50842) (w 0x4c0078015000e 0x24ca00bc00b0002 0xd2c19680650aa2 0xc013824513d2)) (q (w 0x5c21180130982 0x3400580210002 0xe417f80408033 0x5407280190ee6) (w 0x1200cc001001e 0x126c0048683014e 0x16005849107a2 0x2600384b300b9))) (q (q (w 0x127c00280b30091 0x3c3b9802b0012 0x2c0108001000e 0x1b6c10f8098800b) (w 0x3543b9802b000a 0x5400b84230032 0xc01382450026 0x4298800f07aa)) (q (w 0x642002c00d0016 0x127c38080f10022 0x10743d7832d00ca 0x1cc015805d0d8a) (w 0x1e643f187db0efa 0x9c000800f000a 0x8400580070006 0x0)))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  intro h28 h32 h64 h111 h116 h120 h122 h123 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u120 (R u116 Z2678 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2684 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2690 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2691 116) 120) 124)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753261 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 (R Z1075 u69 69) 85),(R Z2167 u122 122),Z3644⟩,⟨Z308,Z1341,Z2371,Z3874⟩,⟨Z532,(R u127 Z1599 127),(R (R u120 Z2909 120) u128 128),(R Z3974 u115 115)⟩,⟨(R u32 Z793 32),(R u101 (R Z1904 u69 69) 101),Z3337,Z4060⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1111 85),Z2225,Z3689⟩,⟨(R u65 Z434 65),Z1423,(R u127 (R u111 Z2420 111) 127),(R Z3911 u115 115)⟩,⟨(R Z586 u28 28),(R u101 (R u65 Z1698 65) 101),(R u121 Z2941 121),Z3996⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),Z3445,Z4094⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1187 32),(R u124 Z2265 124),Z3756⟩,⟨Z478,(R u32 Z1511 32),(R u57 Z2490 57),Z3931⟩,⟨(R Z640 u5 5),(R (R Z1762 u100 100) u114 114),(R u57 Z3124 57),(R Z4020 u84 84)⟩,⟨Z906,Z2029,Z3515,Z4119⟩⟩,⟨⟨Z159,Z1282,Z2346,Z3792⟩,⟨Z506,(R Z1547 u96 96),(R u101 (R u85 Z2746 85) 101),Z3952⟩,⟨(R Z749 u47 47),Z1833,(R u127 (R u111 Z3253 111) 127),Z4040⟩,⟨Z990,(R u121 Z2093 121),Z3574,(R Z4146 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1079 21),Z2179,Z3653⟩,⟨Z333,(R Z1364 u28 28),Z2375,Z3892⟩,⟨Z546,(R u32 Z1614 32),(R u57 Z2918 57),(R Z3981 u84 84)⟩,⟨Z807,(R u37 Z1908 37),Z3373,Z4081⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1140 21),Z2232,Z3708⟩,⟨Z460,(R (R Z1441 u84 84) u96 96),(R u127 (R u111 Z2428 111) 127),Z3918⟩,⟨(R Z591 u28 28),Z1723,(R u57 Z2953 57),Z4000⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1959 37),Z3458,(R Z4104 u100 100)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1199 32),(R u111 (R u101 Z2304 101) 111),Z3763⟩,⟨Z488,(R u32 Z1515 32),(R Z2565 u52 52),Z3935⟩,⟨(R Z670 u69 69),Z1771,(R u127 (R u121 Z3144 121) 127),(R Z4024 u84 84)⟩,⟨Z941,(R u120 Z2047 120),Z3524,(R Z4126 u115 115)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z1310 u28 28),Z2353,Z3820⟩,⟨Z515,(R u32 Z1554 32),(R Z2777 u56 56),Z3961⟩,⟨Z778,(R Z1844 u52 52),(R u64 (R (R (R Z3285 u56 56) u60 60) u63 63) 64),Z4044⟩,⟨(R (R Z1014 u28 28) u52 52),Z2117,Z3589,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1085 21),Z2194,Z3660⟩,⟨Z401,Z1368,(R u127 (R u111 Z2411 111) 127),(R Z3900 u84 84)⟩,⟨Z555,(R u64 (R u32 Z1626 32) 64),(R u57 Z2922 57),Z3985⟩,⟨Z814,(R u37 Z1913 37),Z3412,Z4085⟩⟩,⟨⟨(R u65 Z68 65),Z1154,Z2241,Z3715⟩,⟨Z469,(R u85 Z1475 85),(R Z2457 u47 47),(R Z3922 u84 84)⟩,⟨Z603,Z1728,(R u57 Z3013 57),(R Z4004 u115 115)⟩,⟨Z894,(R u111 (R u101 Z1986 101) 111),Z3491,(R Z4108 u100 100)⟩⟩,⟨⟨Z141,(R u57 Z1239 57),Z2329,Z3780⟩,⟨Z497,Z1525,(R Z2618 u52 52),Z3942⟩,⟨Z697,Z1782,(R u64 Z3172 64),(R Z4028 u84 84)⟩,⟨Z946,(R u120 Z2057 120),Z3550,(R Z4133 u114 114)⟩⟩,⟨⟨(R Z271 u5 5),(R Z1314 u28 28),Z2361,Z3830⟩,⟨Z519,(R u32 Z1561 32),Z2806,Z3965⟩,⟨Z782,(R u37 (R Z1888 u5 5) 37),Z3321,Z4052⟩,⟨(R u85 Z1060 85),Z2140,Z3614,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1104 85),(R u111 Z2203 111),Z3666⟩,⟨Z405,(R Z1390 u123 123),(R u111 Z2415 111),(R Z3906 u100 100)⟩,⟨Z565,(R u37 (R u1 Z1672 1) 37),(R u57 Z2927 57),Z3992⟩,⟨(R Z824 u96 96),(R u101 Z1933 101),Z3434,(R Z4089 u115 115)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),(R u124 Z2255 124),Z3722⟩,⟨Z473,Z1500,(R u111 Z2466 111),Z3927⟩,⟨Z617,Z1735,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z4013⟩,⟨Z899,Z2011,Z3509,Z4115⟩⟩,⟨⟨Z155,(R u57 Z1251 57),Z2339,Z3786⟩,⟨Z502,Z1543,(R u37 (R u21 Z2719 21) 37),Z3948⟩,⟨Z722,(R (R Z1814 u100 100) u115 115),(R (R Z3205 u122 122) u128 128),Z4036⟩,⟨Z962,(R u57 Z2074 57),Z3568,Z4139⟩⟩,⟨⟨Z291,(R Z1337 u122 122),Z2367,Z3854⟩,⟨Z528,(R u127 Z1595 127),(R u127 (R u120 Z2841 120) 127),Z3970⟩,⟨(R u32 Z787 32),(R u101 Z1894 101),Z3327,Z4056⟩,⟨(R u85 Z1066 85),Z2144,Z3632,(R u85 Z1066 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1076,(R Z2168 u122 122),Z3649⟩,⟨Z309,Z1358,Z2372,Z3875⟩,⟨Z538,(R Z1600 u96 96),(R u57 Z2914 57),Z3975⟩,⟨(R u32 Z794 32),Z1905,Z3338,Z4063⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1130 21),Z2227,Z3690⟩,⟨(R u65 Z443 65),(R u124 Z1424 124),(R u127 (R u111 Z2424 111) 127),Z3912⟩,⟨(R Z588 u28 28),(R u101 (R u65 Z1703 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3997⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1940 101),Z3452,Z4099⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1193 32),(R u124 Z2268 124),Z3759⟩,⟨Z479,(R u32 Z1512 32),(R (R Z2537 u114 114) u115 115),(R Z3932 u114 114)⟩,⟨(R Z643 u5 5),(R Z1763 u114 114),(R u127 (R u121 Z3132 121) 127),(R Z4021 u84 84)⟩,⟨Z926,(R Z2035 u56 56),Z3517,Z4122⟩⟩,⟨⟨Z160,Z1288,Z2347,Z3810⟩,⟨Z507,(R Z1548 u96 96),Z2753,(R Z3953 u114 114)⟩,⟨(R u111 Z757 111),(R Z1839 u52 52),(R u127 (R u111 Z3257 111) 127),Z4041⟩,⟨Z992,(R u121 Z2096 121),Z3577,(R Z4148 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1080 21),(R Z2191 u47 47),Z3654⟩,⟨Z334,(R Z1365 u28 28),Z2377,Z3895⟩,⟨Z548,(R u64 (R u32 Z1615 32) 64),(R u57 Z2919 57),(R Z3982 u84 84)⟩,⟨Z808,(R u37 Z1910 37),Z3375,Z4082⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1142 21),Z2234,Z3710⟩,⟨Z462,(R u21 Z1449 21),(R u111 Z2430 111),Z3919⟩,⟨Z594,Z1724,(R u57 Z2954 57),(R Z4001 u114 114)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z3465,(R Z4105 u100 100)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1205 u56 56),(R u101 Z2311 101),Z3764⟩,⟨Z491,(R u32 Z1516 32),(R Z2567 u52 52),Z3938⟩,⟨Z671,Z1773,Z3158,(R Z4025 u84 84)⟩,⟨Z943,(R u120 Z2051 120),Z3525,Z4127⟩⟩,⟨⟨Z261,(R Z1311 u28 28),Z2356,Z3823⟩,⟨Z516,(R u32 Z1556 32),(R u120 Z2793 120),Z3962⟩,⟨Z779,(R u37 Z1873 37),Z3317,Z4045⟩,⟨(R (R Z1015 u28 28) u52 52),Z2135,Z3596,Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1086 21),(R Z2195 u47 47),Z3661⟩,⟨Z402,Z1370,(R u111 Z2412 111),Z3901⟩,⟨Z558,(R u32 (R Z1627 u28 28) 32),(R u57 Z2923 57),Z3986⟩,⟨Z816,(R u37 Z1915 37),Z3427,Z4086⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),Z2250,Z3716⟩,⟨Z470,(R u85 Z1478 85),(R u111 Z2462 111),Z3923⟩,⟨Z612,Z1729,(R u57 Z3014 57),Z4006⟩,⟨Z896,(R u111 (R u101 Z1995 101) 111),Z3500,(R Z4109 u100 100)⟩⟩,⟨⟨Z149,(R u57 Z1242 57),Z2330,Z3782⟩,⟨Z498,Z1532,(R Z2619 u52 52),(R Z3943 u84 84)⟩,⟨Z718,Z1785,Z3178,(R Z4029 u84 84)⟩,⟨Z954,Z2064,Z3563,(R Z4134 u115 115)⟩⟩,⟨⟨Z284,Z1317,Z2362,Z3833⟩,⟨Z520,Z1570,Z2825,Z3967⟩,⟨(R u32 Z783 32),(R u101 Z1889 101),Z3322,(R Z4053 u100 100)⟩,⟨(R u85 Z1061 85),Z2141,Z3616,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1107 85),(R Z2220 u123 123),Z3668⟩,⟨(R u1 Z408 1),(R Z1391 u123 123),(R u127 (R u111 Z2416 111) 127),Z3908⟩,⟨Z566,(R u37 (R u1 Z1677 1) 37),(R u57 Z2928 57),(R Z3993 u100 100)⟩,⟨(R Z826 u96 96),(R u101 Z1934 101),Z3436,(R Z4090 u115 115)⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1167 85),(R u124 Z2259 124),Z3724⟩,⟨Z474,(R u32 Z1501 32),(R u111 Z2468 111),(R Z3928 u100 100)⟩,⟨Z619,Z1737,Z3105,Z4014⟩,⟨Z901,Z2016,Z3510,(R Z4116 u114 114)⟩⟩,⟨⟨Z156,(R u121 Z1265 121),Z2340,Z3787⟩,⟨Z503,Z1544,(R u101 (R u85 Z2736 85) 101),(R Z3949 u100 100)⟩,⟨Z723,Z1820,(R (R Z3206 u122 122) u128 128),Z4037⟩,⟨Z979,(R u57 Z2076 57),Z3569,(R (R Z4141 u114 114) u115 115)⟩⟩,⟨⟨Z293,(R Z1338 u122 122),Z2368,Z3861⟩,⟨Z529,Z1596,(R u120 (R u116 Z2886 116) 120),Z3971⟩,⟨(R u32 Z789 32),(R u101 Z1896 101),Z3328,(R Z4057 u114 114)⟩,⟨(R u85 Z1068 85),Z2156,Z3635,(R u85 Z1068 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u21 Z1077 21),(R Z2169 u122 122),Z3651⟩,⟨Z320,(R Z1362 u28 28),Z2373,Z3876⟩,⟨Z541,(R u32 Z1608 32),(R u57 Z2916 57),Z3976⟩,⟨(R u32 Z796 32),(R u37 Z1906 37),Z3339,(R Z4079 u100 100)⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1131 21),Z2228,Z3696⟩,⟨(R u65 Z447 65),(R u124 Z1430 124),(R u127 (R u111 Z2425 111) 127),Z3913⟩,⟨(R Z589 u28 28),(R u101 (R u65 Z1704 65) 101),(R u57 Z2951 57),Z3998⟩,⟨(R u21 (R u1 Z849 1) 21),Z1957,Z3454,Z4100⟩⟩,⟨⟨(R u65 Z117 65),Z1194,(R Z2271 u100 100),Z3760⟩,⟨Z480,(R u32 Z1513 32),(R Z2562 u52 52),(R Z3933 u115 115)⟩,⟨Z647,Z1765,(R u121 Z3137 121),(R (R Z4022 u84 84) u100 100)⟩,⟨(R (R Z932 u84 84) u114 114),(R u120 Z2045 120),Z3519,Z4124⟩⟩,⟨⟨Z161,Z1296,Z2348,Z3813⟩,⟨Z512,(R Z1550 u96 96),Z2770,(R Z3954 u115 115)⟩,⟨(R u111 Z763 111),(R Z1842 u52 52),(R (R u127 (R Z3259 u123 123) 127) u128 128),(R Z4042 u114 114)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u121 Z2100 121),Z3578,(R Z4149 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1081 21),(R Z2192 u47 47),Z3656⟩,⟨(R Z352 u69 69),(R Z1366 u28 28),Z2379,Z3897⟩,⟨Z550,(R u64 (R u32 Z1621 32) 64),(R u57 Z2920 57),Z3983⟩,⟨Z810,(R u37 Z1911 37),Z3380,Z4083⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1144 21),Z2236,Z3712⟩,⟨Z463,(R u21 Z1462 21),Z2435,Z3920⟩,⟨Z595,Z1726,(R u57 Z2955 57),(R Z4002 u114 114)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1970 37),Z3467,(R (R Z4106 u100 100) u114 114)⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1224 120),(R u111 (R u101 Z2313 101) 111),Z3775⟩,⟨Z492,Z1517,(R Z2615 u52 52),Z3940⟩,⟨Z677,Z1774,(R u64 Z3160 64),(R (R Z4026 u84 84) u114 114)⟩,⟨Z944,Z2052,Z3528,Z4128⟩⟩,⟨⟨Z262,(R Z1312 u28 28),Z2358,Z3824⟩,⟨Z517,(R u32 Z1558 32),(R u120 Z2794 120),(R Z3963 u84 84)⟩,⟨(R u32 Z780 32),(R u37 Z1875 37),Z3318,Z4048⟩,⟨(R u21 Z1050 21),Z2138,Z3601,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1102,(R Z2196 u47 47),Z3663⟩,⟨Z403,Z1375,(R u111 Z2413 111),Z3902⟩,⟨Z559,Z1659,(R u57 Z2925 57),Z3990⟩,⟨Z818,Z1931,Z3432,(R Z4087 u114 114)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),(R u124 Z2252 124),Z3718⟩,⟨Z471,(R u85 Z1481 85),(R u111 Z2463 111),Z3924⟩,⟨Z614,Z1732,(R u57 Z3015 57),Z4007⟩,⟨Z897,(R u111 (R u101 Z1998 101) 111),Z3505,(R Z4112 u100 100)⟩⟩,⟨⟨Z150,(R u57 Z1245 57),Z2335,Z3783⟩,⟨Z499,Z1533,(R u37 (R u21 Z2710 21) 37),Z3944⟩,⟨Z719,Z1787,Z3183,(R Z4032 u84 84)⟩,⟨Z956,(R u57 Z2067 57),Z3564,Z4135⟩⟩,⟨⟨Z287,Z1326,Z2365,Z3835⟩,⟨Z521,Z1591,(R (R Z2830 u56 56) u63 63),Z3968⟩,⟨Z784,(R u101 Z1890 101),Z3323,Z4054⟩,⟨(R u85 Z1062 85),Z2142,Z3619,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1108 85),Z2223,Z3670⟩,⟨(R u1 Z415 1),(R Z1392 u123 123),(R u111 Z2417 111),Z3909⟩,⟨Z574,(R u37 (R u1 Z1678 1) 37),(R u57 Z2929 57),(R Z3994 u100 100)⟩,⟨Z830,(R u101 Z1936 101),Z3437,Z4092⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R u124 Z2261 124),Z3735⟩,⟨Z475,(R u32 Z1504 32),(R u111 Z2470 111),Z3929⟩,⟨Z621,Z1756,(R u57 Z3111 57),(R Z4017 u84 84)⟩,⟨Z903,Z2022,Z3512,(R Z4117 u115 115)⟩⟩,⟨⟨Z157,(R u121 Z1268 121),Z2341,Z3789⟩,⟨Z504,Z1545,(R u101 (R u85 Z2742 85) 101),Z3950⟩,⟨Z745,Z1822,(R (R Z3207 u122 122) u128 128),(R Z4038 u100 100)⟩,⟨(R (R Z984 u84 84) u115 115),(R u57 Z2080 57),Z3570,(R Z4142 u114 114)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1339 u122 122),Z2369,Z3866⟩,⟨Z530,(R u127 Z1597 127),(R u120 (R u116 Z2897 116) 120),Z3972⟩,⟨Z790,(R u101 Z1898 101),Z3331,(R Z4058 u115 115)⟩,⟨(R u85 Z1069 85),(R Z2164 u122 122),Z3639,(R u85 Z1069 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u21 Z1078 21),Z2170,Z3652⟩,⟨(R Z323 u5 5),(R Z1363 u28 28),Z2374,Z3881⟩,⟨Z544,(R u64 (R u32 Z1610 32) 64),(R u57 Z2917 57),Z3979⟩,⟨(R u32 Z797 32),(R u37 Z1907 37),Z3341,(R Z4080 u100 100)⟩⟩,⟨⟨Z61,(R u21 Z1133 21),Z2230,Z3707⟩,⟨Z459,(R u124 Z1436 124),(R u127 (R u111 Z2427 111) 127),Z3916⟩,⟨(R Z590 u28 28),Z1712,(R u57 Z2952 57),Z3999⟩,⟨(R u85 (R u65 Z862 65) 85),Z1958,Z3456,(R Z4103 u100 100)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 Z1196 32),(R Z2299 u47 47),Z3761⟩,⟨Z481,(R u32 Z1514 32),(R Z2563 u52 52),Z3934⟩,⟨Z654,Z1770,(R u121 Z3138 121),(R Z4023 u84 84)⟩,⟨Z936,Z2046,Z3521,(R Z4125 u114 114)⟩⟩,⟨⟨Z178,(R Z1309 u28 28),Z2349,Z3817⟩,⟨Z513,Z1553,Z2771,Z3959⟩,⟨Z777,(R Z1843 u52 52),(R u64 (R u32 Z3280 32) 64),(R Z4043 u115 115)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2112,Z3579,(R Z4152 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1083 21),(R Z2193 u47 47),Z3658⟩,⟨Z400,Z1367,(R u111 Z2409 111),Z3898⟩,⟨Z554,(R u64 (R u32 Z1622 32) 64),(R u57 Z2921 57),Z3984⟩,⟨Z812,(R u37 Z1912 37),Z3388,Z4084⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1145 21),Z2238,Z3713⟩,⟨Z465,Z1470,(R u64 Z2449 64),Z3921⟩,⟨Z597,Z1727,(R u57 Z2956 57),(R Z4003 u115 115)⟩,⟨Z883,(R u37 Z1971 37),Z3488,(R (R Z4107 u100 100) u115 115)⟩⟩,⟨⟨(R u65 Z130 65),Z1235,(R u111 (R u101 Z2317 101) 111),Z3776⟩,⟨Z495,Z1519,(R Z2616 u52 52),Z3941⟩,⟨Z694,Z1775,Z3166,(R (R Z4027 u84 84) u115 115)⟩,⟨Z945,(R u120 Z2053 120),Z3539,Z4131⟩⟩,⟨⟨(R Z270 u5 5),Z1313,Z2359,Z3825⟩,⟨Z518,(R u32 Z1559 32),(R u120 Z2795 120),Z3964⟩,⟨Z781,(R u37 Z1879 37),Z3319,Z4051⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2139,Z3613,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1103 85),(R u111 Z2197 111),Z3665⟩,⟨Z404,(R Z1389 u123 123),(R u127 (R u111 Z2414 111) 127),Z3904⟩,⟨Z560,(R u37 (R u1 Z1666 1) 37),(R u57 Z2926 57),Z3991⟩,⟨Z821,(R u101 Z1932 101),Z3433,(R Z4088 u114 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1158 85),Z2253,Z3721⟩,⟨Z472,Z1496,(R u111 Z2465 111),Z3926⟩,⟨Z616,Z1734,(R u124 (R u116 Z3098 116) 124),Z4008⟩,⟨Z898,(R u111 (R u101 Z1999 101) 111),Z3508,Z4114⟩⟩,⟨⟨Z151,(R u57 Z1248 57),Z2336,Z3784⟩,⟨Z501,Z1536,(R u37 (R u21 Z2716 21) 37),Z3945⟩,⟨Z721,Z1791,Z3194,Z4034⟩,⟨Z957,(R u57 Z2070 57),Z3566,Z4136⟩⟩,⟨⟨Z288,(R Z1336 u122 122),Z2366,Z3841⟩,⟨Z522,(R u127 Z1592 127),(R u127 (R u120 Z2840 120) 127),(R Z3969 u100 100)⟩,⟨(R u32 Z785 32),(R u101 Z1891 101),Z3325,Z4055⟩,⟨(R u85 Z1064 85),Z2143,Z3620,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1109 85),Z2224,Z3672⟩,⟨(R u1 Z417 1),(R Z1393 u123 123),(R u127 (R u111 Z2418 111) 127),(R Z3910 u114 114)⟩,⟨Z580,(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),Z3995⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),Z3439,Z4093⟩⟩,⟨⟨(R u1 Z103 1),Z1182,Z2262,Z3746⟩,⟨Z476,Z1507,(R Z2487 u128 128),Z3930⟩,⟨Z622,(R (R Z1761 u100 100) u114 114),(R u57 Z3112 57),(R Z4018 u84 84)⟩,⟨Z904,Z2024,Z3514,Z4118⟩⟩,⟨⟨Z158,(R u121 Z1271 121),Z2342,Z3791⟩,⟨Z505,Z1546,(R u101 (R u85 Z2745 85) 101),Z3951⟩,⟨(R Z747 u47 47),Z1825,(R (R Z3210 u122 122) u128 128),Z4039⟩,⟨(R (R Z985 u84 84) u115 115),(R u57 Z2083 57),Z3572,(R Z4143 u114 114)⟩⟩,⟨⟨Z300,(R Z1340 u122 122),Z2370,Z3868⟩,⟨Z531,(R u127 Z1598 127),(R u120 (R u116 Z2898 116) 120),(R Z3973 u114 114)⟩,⟨(R u32 Z791 32),(R u101 Z1901 101),Z3335,Z4059⟩,⟨(R u85 Z1073 85),(R Z2166 u122 122),Z3641,(R u85 Z1073 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)

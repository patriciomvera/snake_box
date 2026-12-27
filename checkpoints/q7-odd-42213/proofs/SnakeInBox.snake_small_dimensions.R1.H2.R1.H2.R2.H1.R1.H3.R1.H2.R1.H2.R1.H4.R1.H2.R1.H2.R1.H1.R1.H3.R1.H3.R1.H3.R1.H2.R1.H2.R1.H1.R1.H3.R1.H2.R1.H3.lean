import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (lf 1106053) (lf 9076770979996205891734) (lf 15772450916) (lf 1106053)) (node (lf 18144022437905) (lf 1925347) (lf 18144022437905) (lf 18144022437905)) (node (lf 34638307581975) (lf 139105000063164) (lf 34638307581975) (lf 34638307581975)) (node (lf 125907571875973) (lf 1925283) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 40133852274697) (lf 8265118743802991411352) (lf 40133852274697) (lf 40133852274697)) (node (lf 7084274890716363292816) (lf 1958063) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 16711590041) (lf 3522841) (lf 16711590041) (lf 16711590041)) (node (lf 119311039013061) (lf 105565196386356) (lf 119311039013061) (lf 119311039013061))) (node (node (lf 46731190542357) (lf 1062977070778040516) (lf 46731190542357) (lf 46731190542357)) (node (lf 8560081976655523119240) (lf 1126035161941164210) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 106115557073053) (lf 11275468816) (lf 106115557073053) (lf 106115557073053)) (node (lf 14027448519) (lf 125357211287616) (lf 14027448519) (lf 14027448519))) (node (node (lf 47832447049751) (lf 16712016103) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226767) (lf 2023639) (lf 12819226767) (lf 12819226767)) (node (lf 12819226783) (lf 10940039198) (lf 12819226783) (lf 12819226783)) (node (lf 14698586323) (lf 117661971955796) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 1335431) (lf 119311441764505) (lf 16644923512) (lf 1335431)) (node (lf 53328528777241) (lf 15906676909) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819292327) (lf 137455464202430) (lf 12819292327) (lf 12819292327)) (node (lf 8412634141899923931268) (lf 12215189558) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 112710479126669) (lf 53332690001951) (lf 112710479126669) (lf 112710479126669)) (node (lf 1859747) (lf 130857723298000) (lf 1859747) (lf 1859747)) (node (lf 16711491737) (lf 3457353) (lf 16711491737) (lf 16711491737)) (node (lf 8560262142083443753096) (lf 125356405981236) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 117110136283283) (lf 1612349146718330950) (lf 117110136283283) (lf 117110136283283)) (node (lf 1925293) (lf 991285) (lf 1925293) (lf 1925293)) (node (lf 139100905971869) (lf 10939990040) (lf 139100905971869) (lf 139100905971869)) (node (lf 53331750363153) (lf 13423370312) (lf 53331750363153) (lf 53331750363153))) (node (node (lf 1261025489527685140) (lf 15638241481) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12953460909) (lf 2039929) (lf 12953460909) (lf 12953460909)) (node (lf 12953575585) (lf 138549069316126) (lf 12953575585) (lf 12953575585)) (node (lf 1531274456545656852) (lf 136353669906516) (lf 1531274456545656852) (lf 1531274456545656852)))) (node (node (node (lf 873787397950718084) (lf 136903762043081) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357631633) (lf 139104127590605) (lf 88521357631633) (lf 88521357631633)) (node (lf 16711688375) (lf 8389599329) (lf 16711688375) (lf 16711688375)) (node (lf 113812943986823) (lf 14228455508) (lf 113812943986823) (lf 113812943986823))) (node (node (lf 97317584773257) (lf 15101198496) (lf 97317584773257) (lf 97317584773257)) (node (lf 125906229436549) (lf 2056439) (lf 125906229436549) (lf 125906229436549)) (node (lf 12685107355) (lf 3490135) (lf 12685107355) (lf 12685107355)) (node (lf 1695939) (lf 123157516910646) (lf 1695939) (lf 1695939))) (node (node (lf 117108525670533) (lf 131407143297191) (lf 117108525670533) (lf 117108525670533)) (node (lf 1053944579064430754) (lf 827477) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 35738356211743) (lf 117657945423896) (lf 35738356211743) (lf 35738356211743)) (node (lf 14027448465) (lf 15302418532) (lf 14027448465) (lf 14027448465))) (node (node (lf 120409073901723) (lf 128108474212521) (lf 120409073901723) (lf 120409073901723)) (node (lf 7084346957107568115856) (lf 2072827) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1630403) (lf 12886237248) (lf 1630403) (lf 1630403)) (node (lf 117112082825364) (lf 126458199326806) (lf 117112082825364) (lf 117112082825364)))) (node (node (node (lf 13355786375) (lf 136903762026697) (lf 13355786375) (lf 13355786375)) (node (lf 123705863954577) (lf 1958119) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953493673) (lf 3547567) (lf 12953493673) (lf 12953493673)) (node (lf 8486466154191170060422) (lf 15436415078) (lf 8486466154191170060422) (lf 8486466154191170060422))) (node (node (lf 10134659219) (lf 8634112179769926238370) (lf 10134659219) (lf 10134659219)) (node (lf 6715398561535624495238) (lf 2056419) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 139101174472891) (lf 3482023) (lf 139101174472891) (lf 139101174472891)) (node (lf 1053962173398220994) (lf 109964048269376) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 1237015) (lf 57731273498697) (lf 1237015) (lf 1237015)) (node (lf 15906349229) (lf 16712130791) (lf 15906349229) (lf 15906349229)) (node (lf 12953575583) (lf 10940022812) (lf 12953575583) (lf 12953575583)) (node (lf 14027432081) (lf 116561655005256) (lf 14027432081) (lf 14027432081))) (node (node (lf 88521357615255) (lf 136904835670185) (lf 88521357615255) (lf 88521357615255)) (node (lf 1482805) (lf 2056379) (lf 1482805) (lf 1482805)) (node (lf 55531042054213) (lf 14362632278) (lf 55531042054213) (lf 55531042054213)) (node (lf 188022327394326) (lf 125359358771296) (lf 188022327394326) (lf 188022327394326))))) (node (node (node (node (lf 1204357) (lf 123709622509781) (lf 136354743648356) (lf 1204357)) (node (lf 35736342749209) (lf 2056427) (lf 35736342749209) (lf 35736342749209)) (node (lf 170428463505430) (lf 16980590780) (lf 170428463505430) (lf 170428463505430)) (node (lf 125908377247941) (lf 16644333688) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 110511187370119) (lf 9150593986187843141784) (lf 110511187370119) (lf 110511187370119)) (node (lf 1351843) (lf 16040714415) (lf 1351843) (lf 1351843)) (node (lf 12953395353) (lf 3359031) (lf 12953395353) (lf 12953395353)) (node (lf 8560262142083443769540) (lf 116560312827956) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 46732801155093) (lf 1062977070778040484) (lf 46732801155093) (lf 46732801155093)) (node (lf 1433773) (lf 1024121) (lf 1433773) (lf 1433773)) (node (lf 139101174472877) (lf 13087408144) (lf 139101174472877) (lf 139101174472877)) (node (lf 16040730831) (lf 15772155968) (lf 16040730831) (lf 16040730831))) (node (node (lf 118208171548823) (lf 15638257865) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 2023607) (lf 16040583343) (lf 16040583343)) (node (lf 7084410014100092207262) (lf 11275583518) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14295916691) (lf 123159530176596) (lf 14295916691) (lf 14295916691)))) (node (node (node (lf 1597575) (lf 123709622509769) (lf 16913358972) (lf 1597575)) (node (lf 35736342700049) (lf 16980484301) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819292311) (lf 16779231422) (lf 12819292311) (lf 12819292311)) (node (lf 8412670170696942895236) (lf 12886278208) (lf 8412670170696942895236) (lf 8412670170696942895236))) (node (node (lf 918828892453707908) (lf 1843297) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125905692598437) (lf 130857723297968) (lf 125905692598437) (lf 125905692598437)) (node (lf 864791196094234776) (lf 3391829) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1695949) (lf 136351522422836) (lf 1695949) (lf 1695949))) (node (node (lf 117108525703317) (lf 128108608643271) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433763) (lf 1024101) (lf 1433763) (lf 1433763)) (node (lf 139100905906333) (lf 11275534360) (lf 139100905906333) (lf 139100905906333)) (node (lf 123709085573321) (lf 14228676692) (lf 123709085573321) (lf 123709085573321))) (node (node (lf 1261025489527685128) (lf 15638241449) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953460905) (lf 16712130777) (lf 12953460905) (lf 12953460905)) (node (lf 12953559201) (lf 1376419) (lf 12953559201) (lf 12953559201)) (node (lf 118761551708356) (lf 138552693194836) (lf 118761551708356) (lf 118761551708356)))) (node (node (node (lf 11074183301) (lf 123709622493385) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910173) (lf 139104127590573) (lf 106113677910173) (lf 106113677910173)) (node (lf 12282306713) (lf 8389599297) (lf 12282306713) (lf 12282306713)) (node (lf 127008023109831) (lf 14362673238) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 7674638247921714299016) (lf 123709555343520) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 6641602578041397330052) (lf 2023651) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325107) (lf 3539287) (lf 12819325107) (lf 12819325107)) (node (lf 1794255) (lf 136351656640566) (lf 1794255) (lf 1794255))) (node (node (lf 117110136348821) (lf 9076870068535266394310) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685025453) (lf 827445) (lf 12685025453) (lf 12685025453)) (node (lf 12953575611) (lf 123155503644696) (lf 12953575611) (lf 12953575611)) (node (lf 123709085556937) (lf 15436636262) (lf 123709085556937) (lf 123709085556937))) (node (node (lf 837756402579759250) (lf 16712016073) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12282405043) (lf 16980599003) (lf 12282405043) (lf 12282405043)) (node (lf 1728707) (lf 1597603) (lf 1728707) (lf 1728707)) (node (lf 118761551593620) (lf 15772336214) (lf 118761551593620) (lf 118761551593620)))) (node (node (node (lf 13355901063) (lf 119311307448473) (lf 13355901063) (lf 13355901063)) (node (lf 123708011454623) (lf 16040911055) (lf 123708011454623) (lf 123708011454623)) (node (lf 16711688373) (lf 3375385) (lf 16711688373) (lf 16711688373)) (node (lf 8486466157489704943750) (lf 1925288) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 10403111059) (lf 1876069) (lf 10403111059) (lf 10403111059)) (node (lf 11879653543) (lf 2056403) (lf 11879653543) (lf 11879653543)) (node (lf 139100906021045) (lf 3416479) (lf 139100906021045) (lf 139100906021045)) (node (lf 14027432133) (lf 116561118134336) (lf 14027432133) (lf 14027432133))) (node (node (lf 30238650343447) (lf 15638257893) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 16712130775) (lf 11879702695) (lf 11879702695)) (node (lf 12819325111) (lf 11275567132) (lf 12819325111) (lf 12819325111)) (node (lf 15101206729) (lf 117661166649416) (lf 15101206729) (lf 15101206729))) (node (node (lf 105014166282383) (lf 9150634525732254580904) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685058197) (lf 16846119099) (lf 12685058197) (lf 12685058197)) (node (lf 125907840344261) (lf 15033720928) (lf 125907840344261) (lf 125907840344261)) (node (lf 1540282755446259734) (lf 15772418144) (lf 1540282755446259734) (lf 1540282755446259734))))) (node (node (node (node (lf 1335429) (lf 119311441764553) (lf 136354877866086) (lf 1335429)) (node (lf 53328528793625) (lf 16980484325) (lf 53328528793625) (lf 53328528793625)) (node (lf 170427993604118) (lf 16980476092) (lf 170427993604118) (lf 170427993604118)) (node (lf 125908377182341) (lf 16912769148) (lf 125908377182341) (lf 125908377182341))) (node (node (lf 110512261111943) (lf 137453652033690) (lf 110512261111943) (lf 110512261111943)) (node (lf 1368227) (lf 16040911023) (lf 1368227) (lf 1368227)) (node (lf 16711688361) (lf 3506487) (lf 16711688361) (lf 16711688361)) (node (lf 8560262138234951729288) (lf 117659824472116) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 117108257235091) (lf 1044961022799544484) (lf 117108257235091) (lf 117108257235091)) (node (lf 1417379) (lf 991333) (lf 1417379) (lf 1417379)) (node (lf 139101174472861) (lf 136349106503696) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040714439) (lf 136352327729216) (lf 16040714439) (lf 16040714439))) (node (node (lf 6715326495144419672198) (lf 15638257833) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11879702697) (lf 16577781975) (lf 11879702697) (lf 11879702697)) (node (lf 1581121) (lf 13087522846) (lf 1581121) (lf 1581121)) (node (lf 14698602707) (lf 125358553464916) (lf 14698602707) (lf 14698602707)))) (node (node (node (lf 1335443) (lf 136904298930391) (lf 138555109113976) (lf 1335443)) (node (lf 53328528744465) (lf 16980484269) (lf 53328528744465) (lf 53328528744465)) (node (lf 12282405033) (lf 16779165886) (lf 12282405033) (lf 12282405033)) (node (lf 8412670172895966150788) (lf 1597608) (lf 8412670172895966150788) (lf 8412670172895966150788))) (node (node (lf 113809185431687) (lf 15101264080) (lf 113809185431687) (lf 113809185431687)) (node (lf 125906229469349) (lf 130857454665904) (lf 125906229469349) (lf 125906229469349)) (node (lf 1116998272919437464) (lf 3359063) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1679555) (lf 138550545711156) (lf 1679555) (lf 1679555))) (node (node (lf 117108257235077) (lf 131407277777095) (lf 117108257235077) (lf 117108257235077)) (node (lf 1532079) (lf 1024085) (lf 1532079) (lf 1532079)) (node (lf 7084401006900703232156) (lf 105563317338136) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 14027448521) (lf 14362894422) (lf 14027448521) (lf 14027448521))) (node (node (lf 10805780629) (lf 136904835899593) (lf 10805780629) (lf 10805780629)) (node (lf 11879653521) (lf 16712016089) (lf 11879653521) (lf 11879653521)) (node (lf 869299194305052832) (lf 12080930868) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 118761551708308) (lf 123159664394326) (lf 118761551708308) (lf 118761551708308)))) (node (node (node (lf 13221666949) (lf 136904298930389) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954589) (lf 9298226494919463764140) (lf 123705863954589) (lf 123705863954589)) (node (lf 16711606441) (lf 8389402689) (lf 16711606441) (lf 16711606441)) (node (lf 7896134315035445444742) (lf 15033761888) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 7674638256168252850312) (lf 123709555343520) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8412490009117514285188) (lf 2023635) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325083) (lf 3514795) (lf 12819325083) (lf 12819325083)) (node (lf 1925327) (lf 138550679928886) (lf 1925327) (lf 1925327))) (node (node (lf 117110136283269) (lf 9076870068535266394278) (lf 117110136283269) (lf 117110136283269)) (node (lf 15906250925) (lf 696373) (lf 15906250925) (lf 15906250925)) (node (lf 12953575607) (lf 136349643374616) (lf 12953575607) (lf 12953575607)) (node (lf 14027432137) (lf 16644595832) (lf 14027432137) (lf 14027432137))) (node (node (lf 103914654638229) (lf 16712016041) (lf 103914654638229) (lf 103914654638229)) (node (lf 12550840499) (lf 16980598971) (lf 12550840499) (lf 12550840499)) (node (lf 1859779) (lf 13423108168) (lf 1859779) (lf 1859779)) (node (lf 1761367) (lf 136353804124246) (lf 1761367) (lf 1761367)))) (node (node (node (lf 13356032135) (lf 136903762026649) (lf 13356032135) (lf 13356032135)) (node (lf 106113677893777) (lf 16040911023) (lf 106113677893777) (lf 106113677893777)) (node (lf 12148088985) (lf 3408153) (lf 12148088985) (lf 12148088985)) (node (lf 1646665) (lf 16644374648) (lf 1646665) (lf 1646665))) (node (node (lf 1220629) (lf 130307766132933) (lf 1220629) (lf 1220629)) (node (lf 11879653541) (lf 2056371) (lf 11879653541) (lf 11879653541)) (node (lf 139100906021021) (lf 3383707) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906513101) (lf 117660629778496) (lf 15906513101) (lf 15906513101))) (node (node (lf 47830836387863) (lf 136904835916005) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 16712130743) (lf 12819243183) (lf 12819243183)) (node (lf 12819325087) (lf 136349911810076) (lf 12819325087) (lf 12819325087)) (node (lf 15101206673) (lf 136352864600136) (lf 15101206673) (lf 15101206673))) (node (node (lf 1318945) (lf 1941739) (lf 1318945) (lf 1318945)) (node (lf 846776247694688404) (lf 2072701) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 125908377215173) (lf 15302156388) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108004270019068102) (lf 136354475212896) (lf 1108004270019068102) (lf 1108004270019068102))))) (node (node (node (node (lf 1597573) (lf 136903762043093) (lf 138553901154406) (lf 1597573)) (node (lf 35736342732825) (lf 15906676941) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819292339) (lf 16779231470) (lf 12819292339) (lf 12819292339)) (node (lf 7822338331541218279556) (lf 12080971828) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 110511187370117) (lf 53332555767837) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466531) (lf 15906709713) (lf 1466531) (lf 1466531)) (node (lf 16711688345) (lf 3522871) (lf 16711688345) (lf 16711688345)) (node (lf 8560262142083443769480) (lf 123157382692916) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 117108525670547) (lf 1062977070777794724) (lf 117108525670547) (lf 117108525670547)) (node (lf 1532077) (lf 991317) (lf 1532077) (lf 1532077)) (node (lf 139100905971885) (lf 138548129792016) (lf 139100905971885) (lf 139100905971885)) (node (lf 1071971074416623758) (lf 138551351017536) (lf 1071971074416623758) (lf 1071971074416623758))) (node (node (lf 1253401) (lf 16712016101) (lf 1253401) (lf 1253401)) (node (lf 11879686313) (lf 16577650871) (lf 11879686313) (lf 11879686313)) (node (lf 12953575613) (lf 136350046027806) (lf 12953575613) (lf 12953575613)) (node (lf 1744981) (lf 15772319828) (lf 1744981) (lf 1744981)))) (node (node (node (lf 1597587) (lf 123709622509721) (lf 1597587) (lf 1597587)) (node (lf 53330676293657) (lf 15906480301) (lf 53330676293657) (lf 53330676293657)) (node (lf 16711606453) (lf 16510730430) (lf 16711606453) (lf 16711606453)) (node (lf 56630687899719) (lf 13423149128) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 113810124972175) (lf 15101264032) (lf 113810124972175) (lf 113810124972175)) (node (lf 125906229502117) (lf 129757943038128) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819341499) (lf 3473751) (lf 12819341499) (lf 12819341499)) (node (lf 1794253) (lf 13087719478) (lf 1794253) (lf 1794253))) (node (node (lf 117110136316053) (lf 128108608413863) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532067) (lf 1024053) (lf 1532067) (lf 1532067)) (node (lf 1564735) (lf 116558433779736) (lf 1564735) (lf 1564735)) (node (lf 15101206735) (lf 15033983072) (lf 15101206735) (lf 15101206735))) (node (node (lf 120407194837147) (lf 136904835899561) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953460881) (lf 136905708339416) (lf 12953460881) (lf 12953460881)) (node (lf 1614019) (lf 12215148598) (lf 1614019) (lf 1614019)) (node (lf 972894631594852500) (lf 125358687682646) (lf 972894631594852500) (lf 972894631594852500)))) (node (node (node (lf 13221798021) (lf 123709622493337) (lf 13221798021) (lf 13221798021)) (node (lf 123705863954585) (lf 1957999) (lf 123705863954585) (lf 123705863954585)) (node (lf 16711606425) (lf 8120967233) (lf 16711606425) (lf 16711606425)) (node (lf 8486430125394151096454) (lf 15302197348) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 7674638256168252833928) (lf 15504023779) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 127005338443943) (lf 2023603) (lf 127005338443943) (lf 127005338443943)) (node (lf 16845856923) (lf 3457383) (lf 16845856923) (lf 16845856923)) (node (lf 1794243) (lf 13087801408) (lf 1794243) (lf 1794243))) (node (node (lf 6641530511650192507012) (lf 1908841) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 15906218149) (lf 2040055) (lf 15906218149) (lf 15906218149)) (node (lf 12953575599) (lf 138548666662936) (lf 12953575599) (lf 12953575599)) (node (lf 15101206733) (lf 16913031292) (lf 15101206733) (lf 15101206733))) (node (node (lf 1302559) (lf 15638012073) (lf 1302559) (lf 1302559)) (node (lf 12148170899) (lf 2056411) (lf 12148170899) (lf 12148170899)) (node (lf 1613893) (lf 14228414548) (lf 1613893) (lf 1613893)) (node (lf 188022797295638) (lf 138552827412566) (lf 188022797295638) (lf 188022797295638)))) (node (node (node (lf 1122313) (lf 136904298930377) (lf 1122313) (lf 1122313)) (node (lf 123708011454621) (lf 1958095) (lf 123708011454621) (lf 123708011454621)) (node (lf 16711590057) (lf 3473689) (lf 16711590057) (lf 16711590057)) (node (lf 12101532530700077006856) (lf 16912810108) (lf 12101532530700077006856) (lf 12101532530700077006856))) (node (node (lf 29139004497941) (lf 130307497435301) (lf 29139004497941) (lf 29139004497941)) (node (lf 15637749925) (lf 1859795) (lf 15637749925) (lf 15637749925)) (node (lf 139101174472885) (lf 10939924496) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906480325) (lf 123158187999296) (lf 15906480325) (lf 15906480325))) (node (node (lf 47832447000599) (lf 128108608659625) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819226791) (lf 2023655) (lf 12819226791) (lf 12819226791)) (node (lf 12819292335) (lf 138548935098396) (lf 12819292335) (lf 12819292335)) (node (lf 14430150867) (lf 138551887888456) (lf 14430150867) (lf 14430150867))) (node (node (lf 18144022470681) (lf 1958123) (lf 18144022470681) (lf 18144022470681)) (node (lf 1499191) (lf 16980590828) (lf 1499191) (lf 1499191)) (node (lf 117111478853765) (lf 15436374118) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108004270019068054) (lf 138553498501216) (lf 1108004270019068054) (lf 1108004270019068054))))))
set_option maxRecDepth 65536 in
private def p2712254 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54e0a9815701a1 0x7f20abc22903f5 0xcf4196440f85c2 0xc8e19e8322865b) (w 0xcf603481030636 0x17c03440438086 0xac01680328823 0xb8c0b1402b8372)) (q (w 0xc1a016c307061a 0x622019c2b50576 0x7ac0f68285002a 0x104e0f082f305fe) (w 0x7dc20ac32d0635 0xbfc15d81ec83ef 0x10660308102882f 0x7fa20dc2f105fd))) (q (q (w 0x7ba031c06305c2 0x55a0bfc05502fe 0x4a41c5415780ba 0x8641dd441d878a) (w 0xc0a1dcc3c50772 0x13c0f6441f85e2 0xeac09483868843 0x1096093841c8847)) (q (w 0xe5c213c2850835 0x1094091839c8853 0x76c116441d883a 0x474090839c884b) (w 0xbc40a383028857 0x10be0ac830a885b 0xcbe19b8339065d 0x902195c33b0655)))) (q (q (q (w 0x4941aa433784e2 0xcee20e834b069a 0xc021a6c42b0845 0xf9c0a9441d85e2) (w 0xa14182442386ee 0x10c60a483028857 0xf561c183d50021 0xbba0adc15b01a1)) (q (w 0x25c117443385ae 0xd841b28010812f 0x10d6094839286cb 0xb0221bc17d0489) (w 0x86417742fb85f6 0x10ee17883068873 0x51e09d814701a1 0x342037c06f0449))) (q (q (w 0xcc221ec13d0296 0xb02192c325066a 0x4941c9433185e6 0x70414781b8866b) (w 0xa3e0b882ad0556 0x37c05c80d10176 0xc3c14182f705f2 0x7405282d9060e)) (q (w 0xc3a05cc251049e 0x35415440bb8212 0x2ec05c40d5855a 0xbba05cc25105b2) (w 0xc940fd40bb840e 0xaa406a82948213 0x94617c80d0849f 0xbea14ac3190641))))) (q (q (q (q (w 0xc6419342fb83ca 0x2de05b80d08633 0x1ba190c125070d 0xce4194406f85ee) (w 0xc9e0108340864b 0xc72194c2930485 0x10540fc431d8656 0x942195c05f0822)) (q (w 0xf403442518506 0x104617883088673 0x7ca20ac1850489 0x874177443f830a) (w 0x9140df82428883 0x11160ef81ee8887 0xab2180c2850601 0x56a223c26903b6))) (q (q (w 0x4e4068415b82be 0x8dc12941398286 0x112611e82fe82bf 0xc3c18582a104a1) (w 0x3440ae830a8897 0xac4187415d84a2 0x5c40cd430d861a 0x65e0b881968337)) (q (w 0x65211cc1750471 0x5bc0c6419582e2 0x61e0b78186831b 0x62a0c4c16f0311) (w 0x5c40cc418b82de 0x2d605180b48333 0x2ea059c0a30165 0x32414740bb85b6)))) (q (q (q (w 0xa3e0db84128193 0x42015c00b0055 0x5cc00841b18362 0x5be0b7801082e7) (w 0x420b8c1710021 0x6b4008417582ea 0x6de0db8010835b 0x42187c38d0021)) (q (w 0xf24008438d87a2 0xf2e1e580108793 0x421dbc3b70021 0xf3400843d187ae) (w 0xebe1d78010879b 0x421e9c3d30021 0xd0c00843cf879e 0x3e00781b88023))) (q (q (w 0x6e21a1c3730371 0x2c0dc4007800e 0x6e61c083428017 0x5d211cc0a90471) (w 0xdac18741758152 0xd0e1be838c861f 0xf2a1b9c3750791 0xdc41db438186ee)) (q (w 0xede1c283d0871b 0xeba1e4c3790799 0xdfc1e9436f86de 0xebe1bd83ce86ff) (w 0xa3a008c33f0021 0x401541af835e 0x9a40be81a88057 0x2c00783d4851f)))))) (q (q (q (q (q (w 0x106219fc409000e 0x75c15443cb82a2 0x36418143cd850e 0xb1c16283e4879f) (w 0xc2c071816287a3 0x8b21e9c2f10876 0xb241d443d7839e 0xc740f443e5858a)) (q (w 0xc76178830a83d3 0xbd4181441385c2 0x2c007838c8833 0xa64156444d800e) (w 0x3f415e8302889f 0x114614c830c857b 0xd0a229c01702dd 0x1156003800f0016))) (q (q (w 0x1132229c0a308a5 0xc441e3444d8786 0xa7c21d4457862e 0x112c074816c88b3) (w 0xf22049c1590126 0xfcc00780070016 0x10b40ad830a81d3 0x54c22543f385e2)) (q (w 0xc7c192819e88b7 0xcfa0cfc06b0392 0x5720e4c1cd03aa 0x10b4209843b01c6) (w 0xc960058452863f 0x95222ec0070311 0x98414c83070572 0xc1c15c825288bf)))) (q (q (q (w 0x98422f82990172 0x77c10381ec88bf 0x9fc141830688c3 0x8e6140823888c7) (w 0x93a140c04903dd 0xa2c20d424f853e 0xa840b0830888cb 0xc0c07d81ec8613)) (q (w 0x11a60df818888cf 0xb5c12980b904a9 0x9340e281968173 0x10be16b842e849b) (w 0xbfa235c2e30821 0x8c0b9446d850a 0xa2405782428047 0x11be18a839e815f))) (q (q (w 0x9220a2c145083d 0xc72124c1fb065e 0x5f40f5432f85ae 0x7b2239c21308e3) (w 0x1a223ac1eb002a 0x104044822703d2 0x89e01f806883d3 0xc3223bc21f0849)) (q (w 0x85c21044798542 0x76c105822c8843 0x11ee0ee82308417 0x11f616f8299060d) (w 0x18e0ef820900c5 0x2ca23fc29f0619 0x8fc0f8448181ae 0x7be0be81ee847f))))) (q (q (q (q (w 0xbfa09ac1350615 0xbc418444838516 0xb6c10381fe890b 0x12261398432890f) (w 0x4d2245c21503d9 0x9841774135826e 0x6c0ff413785b2 0x77c103801b83fa)) (q (w 0xb6c177426185b6 0xb6c10682ee891b 0x12461428242891f 0xbba16cc2d908bd) (w 0x105c0f982b5047a 0x124e010806a88bf 0x77c104804b03d9 0x8260e681a88097))) (q (q (w 0xc7a24ac217045d 0xaec00d431f85c2 0x27c11744978562 0x13c0be81f2813f) (w 0x12660f181ec809f 0x8920f7c1e303dd 0x75c116449b85ee 0x127e0e1830c893b)) (q (w 0x12860f582bb05fd 0xa60ec8029006d 0xde17881490601 0xaaa0ecc2e10909) (w 0xa7c15644a38546 0x129e0cb81fc894b 0x7fa027c21b009d 0x120412044a983ca)))) (q (q (q (w 0x7ba240c2bf048a 0x73c1274045808a 0x3c1c041ef8356 0x93e1f3800b000e) (w 0xbba1f3c2df04a5 0x5c05944ab842a 0x72c0e9800a8167 0x11ae0ad846a895b)) (q (w 0xc8c257c05f0205 0x36409780d08963 0x89a259c30305fe 0x84c212407f80fe) (w 0x60008188844f 0x1222212c1bf030d 0x87c17744898432 0x12de16b84aa896b))) (q (q (w 0x8d225cc2a10271 0x2ea25dc1db0426 0xa3418244bd84ea 0x121e0ef8486851b) (w 0x7ba022c21b0089 0xb8c1f941b5836a 0xaf415d823e83df 0x14c0a48303060a)) (q (w 0xa8c0078324847f 0x2fc05e81a1055a 0x5c0df80b50312 0x35c0f681f101a2) (w 0xaec17a82f30146 0x10c415e83050506 0x1a200bc0530292 0x100422a405383ee))))))) (q (q (q (q (q (q (w 0x2f60c781f8816b 0x7aa05fc18903e1 0xb5c21d40d78406 0x1c00583ae8293) (w 0x5b215ec3fb001e 0x12e4208409d813a 0x2de05280b682db 0x14e041805d00a5)) (q (w 0xb8e06180cd0299 0x129a192c25b04a9 0xfce16d826103be 0x902075c0eb0735) (w 0x35a059c2430166 0xa0c17f40d783be 0xf0c189840b04fa 0xb5c23140eb81d6))) (q (q (w 0x3ae07584090507 0x10021e1c01b094d 0xe6c155826b058a 0x1024075827d04fe) (w 0x14421f40eb8506 0xa6416f843a80a3 0x24c0a0844a84fb 0xeb421383a88127)) (q (w 0xa6411b83e684ff 0x109c1e0428384b6 0xa64192439b878e 0x902192c2df046e) (w 0xa9421d43c18572 0x3ac0a943fb85be 0x34607580d082a7 0x10f2015c0eb0055)))) (q (q (q (w 0x3ac0ad440181d6 0x4e6075813882b7 0x5720a3c0eb028d 0x3ac003415d81d6) (w 0x2e075800a800f 0x7ba007c0eb001d 0x3ac18f41ef81d6 0x1026075845a863f)) (q (w 0x12ca205c0eb08b9 0x3ac235443d81d6 0x112e07584ac887f 0x5b205bc0eb016d) (w 0x3c1db40eb81d6 0x2ac144824682db 0x3c187445584d6 0xc240ae445b800e))) (q (q (w 0x11760b084788613 0x3d41e94463828e 0x2c0b642b7856e 0xa840a3416d800e) (w 0x9ac142824688d7 0x118e231841e894f 0x342256c11d073d 0x1fa259c0e501ce)) (q (w 0x48c1df407f80ba 0x76c13b82ac8973 0x12e625c8394897f 0x8c222dc00b08b5) (w 0xa141e04231839e 0xd521e0c46d04d6 0xca2260c35d0082 0xa7412a40ab8156))))) (q (q (q (q (w 0x130e06a8250853b 0x1316142826b0485 0x91412180150849 0xb1c08683b2802b) (w 0x97c00a4243823e 0xf740c78405046e 0xa840728446802b 0x3f407a80d0884b)) (q (w 0x8dc12f81470652 0x2b4202801507f6 0x21c1958403031e 0x10c41ae84c105a2) (w 0xe0c0f383dd05e2 0xc0200ac40d06aa 0x100c1788425028e 0xb34206801505a2))) (q (q (w 0xff41a68119078a 0x5616383830486 0xb1c18a81190789 0xd740bb81e884bf) (w 0xde0568037094e 0xdc0bbc2d10805 0x103408e835500be 0xb1c121801504be)) (q (w 0xb341d64015823e 0x2dc14e4037802a 0xb441d440b781a2 0xdc17e827f0476) (w 0x87c2194015802a 0x90e21e831c806f 0x1a212fc2d50029 0x8a402940838106)))) (q (q (q (w 0xa4e149841c80a7 0x11ea121c2e30485 0x17404140998132 0xca605184c48107) (w 0xc1c18580e30879 0xea617882d706bb 0xe221fdc12506e2 0xb02202c34b022e)) (q (w 0x4441c441338266 0x107c0b3831c883b 0x9b425a416785ae 0x51c149815c884b) (w 0x107a0b0c31d02c2 0x59c1c54293828e 0x97c1ce416787f6 0x59c223c2c707f7))) (q (q (w 0x604058824482cf 0x60608c839c8163 0xeaa091c1230691 0xb7c05b44a78302) (w 0x52c150843e816f 0xb541c3414b8802 0x12d614882fe8803 0xca2260c12f0299)) (q (w 0x81c1f943298152 0x3ce07982b687e7 0x5a049c1590125 0x43c2004017847e) (w 0xade218835a847f 0xa4a263c1210695 0x97411b80b9054a 0x10041b582d1072e)))))) (q (q (q (q (q (w 0x58416883968173 0xdac0b3805306c6 0x14c23b839480a7 0x100416b838f0696) (w 0xada029c4010242 0xbc40b3832b010e 0xe641c4818f098e 0x100405c823f00a6)) (q (w 0x2e6087838880a7 0x10ca029c25f00a5 0x11ac21f410f84f2 0x5862168383083e) (w 0xfea0b3c38308c5 0x21c034405380a6 0x106020835a80d3 0x3c005815d06c9))) (q (q (w 0xa7c15081b9000e 0xd2a043c2d70876 0xab2020c1210082 0x102090c43d01ba) (w 0x14c20082f10862 0xc7409781628083 0x1041ce405385c6 0x57611084328083)) (q (w 0x106163825f0081 0x2de25980c9016d 0x3260a3841901a1 0x7ca023c0470931) (w 0x4e0c284150026 0x88617883cf0835 0x62206ec0dd01a1 0x3c0b7423f8376)))) (q (q (q (w 0x6140c181b90016 0x3c0b981f084bb 0x6e400580070816 0x22e045849284f3) (w 0x7aa149c18903d5 0x7dc03f42a583c2 0xcfa02ec22900ba 0xc3415a829f044a)) (q (w 0x1fe23282f1063a 0x7de21382d30805 0x7da091c12306d5 0x54c23c42258592) (w 0xd2209cc1430272 0x4e420f405d80ba 0x18408483ca8273 0x344098807e80c3))) (q (q (w 0xe0c1788221087a 0x4260d082ac80ff 0x107c09f842707c9 0xbf4162839a8343) (w 0x42215bc3170342 0x7c40f6822304ee 0xc6c041803d0066 0x7d41a683550962)) (q (w 0x12cc0b083b302a2 0xf141ce82a10276 0xeac0a3822b06ce 0xeac0c0841f0706) (w 0xaa01ec2b7044a 0x59c1d5402b8032 0xf601e8225056e 0x20e0a1815301d5))))) (q (q (q (q (w 0x2a40dc81e10581 0x1741ac40eb814e 0xa340a9405d86c2 0xdb2084c2d70106) (w 0x49c18e810900ba 0x17601e82d7028a 0x2c1e981730265 0xbc4075800f000e)) (q (w 0xa7c0a44109863a 0x6bc11c81090267 0x4dc08b827304ce 0x119416b821d0882) (w 0x4de23481f08213 0x424095814b0485 0xbc416b846501d6 0x14c09e83d28213))) (q (q (w 0xb5c084811500a7 0xf409982f10606 0x31c0b1405d80ba 0x130420f40c38186) (w 0x3ac0d98086818f 0xbc4110832f087a 0xb5c242846500ee 0x17602e803d00ef)) (q (w 0x2c0b9805703e1 0x9740dc800f000e 0x11a40f540878522 0x10e2075c2ff08ea) (w 0xbac075410984e6 0x972099c2b1056a 0x4f623683c105e6 0xc64208814f0205)))) (q (q (q (w 0x7ec1248333052e 0xe5c12c818f00be 0x8a41848362828b 0x109c0a2414b86d6) (w 0x10b416b82f10296 0xb5c084838f098e 0x51416c8398828b 0x47c01e805d0172)) (q (w 0x11a201ec03d00ba 0x7ac23a816b0976 0xac415a82ff0606 0x2e601e839480bb) (w 0x4820a2c16b045d 0x84c16f830d04f6 0x73c1eb8459053e 0xe7416483868243))) (q (q (w 0xc02481368297 0x78424d822700e6 0x106c231812108b6 0x5c1b582f108ca) (w 0x52c05c841f0276 0x48411d84288243 0x4de0ac847e8243 0xf41fe82c507f1)) (q (w 0x12cc25180d08277 0xa1415c82f50156 0x4bc25940ab84d6 0xa7c15482ab093e) (w 0x9ac09e80ab0602 0xdec09d80ab850a 0xdb209dc121007a 0xdf209ec1190592)))))))) (q (q (q (q (q (q (q (w 0x4f409c414b858a 0xe0c09c413d8242 0x9e209ec13d0273 0x5860d784170516) (w 0x1cc0018049017d 0x2d205fc1e10936 0x119423180bf058a 0x10b406480cd002e)) (q (w 0x2d415084be816b 0x52c21680c901ca 0x40f840b587ca 0x13040e380750332) (w 0xc34118843d01c2 0xa7c11082b505be 0x6ac178841f08b2 0x8c2000c1f5039e))) (q (q (w 0xa7c0a6802d012a 0x32c06782f1083e 0x66203ac001018a 0x28407081c70056) (w 0x6ac231830d0462 0x32415181cf0366 0xa8c1568265085a 0x7d4015c0c901ca)) (q (w 0x71a04ac42d039e 0xb4118807b0332 0x116414f830d05be 0x2406580cf05e2) (w 0x1d400b811d012a 0xf5a016c1cf03ea 0xa4a016c02d0426 0xb405a407588ea)))) (q (q (q (w 0x4b400b80be805b 0x85c150845d087e 0x126c0d7807f0262 0x107c110833f03c2) (w 0x4ec016838308ca 0x4ec113813d0242 0x1ec1c1800080f7 0x48409d813d005a)) (q (w 0x10b408e802a8003 0xe0c0fa8001002e 0x73c09e8121005a 0x4ec113813b00f6) (w 0x419480aa8003 0x4941ca40018242 0xc0a00bc03d0002 0xb5c03b811f00a6))) (q (q (w 0x2e400080ff05e2 0x4541ca4017802e 0xf400080170762 0xa2c15d8074802f) (w 0xae0a283050606 0x400b82150716 0xf615d81ea805b 0x154182830308d2)) (q (w 0x11640b0405381f6 0x3fc095849500da 0x101410a81650266 0x1d60168001002e) (w 0xdac110815b065d 0x1d4033812b0002 0x582016c02d02ca 0x854016805307ae))))) (q (q (q (q (w 0xbbc13a8001002e 0x400b82150266 0x14e15884aa805b 0x1d610a845f0915) (w 0x1d410a806d045d 0x1de0008017005a 0x1ee17984490549 0xc14181823d0079)) (q (w 0x85425b8145007b 0x97404384a080ff 0x1fe03f838a810f 0x2c04ac1b902e5) (w 0x11c02882bb096a 0x21e12e808703d6 0x21c11681c30291 0x4ac16e82ef00f6))) (q (q (w 0x85403b807f02ca 0x1de0008017005a 0x854181803d00a5 0x1dc1378432807b) (w 0xb403a803d01f6 0xb60008017042a 0x12ec02e806d0255 0xad416e848b08ce)) (q (w 0xb408482150562 0x8540878001002e 0xf60168001002e 0xf423982b50849) (w 0x60008017005a 0x10400083d107d1 0x41bb83a8802f 0x621380170082)))) (q (q (q (w 0xae40a1813f0165 0x5e142846d0856 0xb60be821b03d5 0x120201ec00702e5) (w 0x784037404d809a 0x6a400c81a280a7 0x95400e81948033 0x42c185405d84a6)) (q (w 0x80c0fe406d85ce 0xa6c0af406f83be 0x7cc02681ea80eb 0xfa40ed81ae809b) (w 0x1dc236817680ef 0xfba03bc22d05e6 0x11b4153848d05a2 0xf8203dc2f305fe))) (q (q (w 0x1ec153848d035e 0x417982ff03b6 0xf4203bc22d00ee 0x1dc17981af08da) (w 0xfd203bc22d03b6 0x2a4160407b886a 0x1041d2407f814e 0x41c940878746)) (q (w 0x2ae12582388143 0x2ce0748041049d 0xc9205ac2e10875 0xc3a00ec283003a) (w 0xc541f540b98252 0xc6c19680bc817f 0x1a2070c06b0193 0xe92034c03f0192)))))) (q (q (q (q (q (w 0x3405c40c98002 0xe0c1a48009000a 0x1fe0ef807e8173 0x4072c3130709) (w 0x1fe178807e81d3 0xe3207dc113061d 0x24002800d01d2 0xb8403f40e98172)) (q (w 0x1400680fa80ff 0x104c1c240fb8012 0x83c04b41138626 0x32c0b1831706f6) (w 0x341c683c9019e 0x3a407d8009000a 0xf2408983490172 0x1405c80e9071a))) (q (q (w 0x10da04bc00d0012 0x2e605480a304d2 0x25a067c1c1032d 0x28c22140978246) (w 0x26c11940a38152 0x7fc0fe8065019e 0x7140aa830c8137 0x26e17081970136)) (q (w 0x3a616d820d03f9 0xf9a07dc211021d 0xae417b82f9016e 0x2de23e829904ca) (w 0x1d2087c0010819 0x78c14040758326 0x2ec13783868227 0x12c06180c68243)))) (q (q (q (w 0x12e1d6811700c6 0xbc409580fb01d5 0x4840ef8207075a 0x2ac100404b8096) (w 0x18e083810b0582 0x18c025822102a5 0x2ec17882d706da 0x4840ef8207075a)) (q (w 0xeb406483ad065e 0x18e07180d08097 0x21c06681d907a5 0x10f41d682d70096) (w 0x4541d682f106da 0x21c2098321070e 0x3a2025c04b075a 0x21e15d8497049a))) (q (q (w 0xabc15680d900c5 0xc841d54063825e 0x31e13382ee8157 0x103a03ac2e500e9) (w 0xce0e181c10066 0xb6c10381df03f9 0x8e01380228193 0x2d2013c0ef0139)) (q (w 0x96c03a409d853e 0x33618a83a680eb 0x984243803902e1 0x23424940398192) (w 0x326178835c811b 0x81c23a803908c1 0xb8406440d983be 0xfac00083e101d3))))) (q (q (q (q (w 0x372075c3770626 0xe52069c12f01a6 0x79419840dd8622 0xdc405b838a81df) (w 0x3ee1618384816f 0x407d410780fe 0x54c211810706f2 0x120c0dc40fb858e)) (q (w 0xf2405480a701de 0x3400280090082 0xb8403f809d06ee 0x3417880010792) (w 0x394053c009000a 0x34c03140a986e2 0x26e04d819880c7 0x11f2069c1db089d))) (q (q (w 0x36c12a40e585ee 0x36e16f82b904a2 0x6a077c2cd078d 0x99c247401b85c2) (w 0x42e00083f0820f 0x34404f806d0185 0x4d401d80e300e6 0x126c183830b00f2)) (q (w 0x5b425481e505ee 0x8b401982db070a 0x83411681d7041a 0x123a019c20d045e) (w 0x12dc1f5403b84ea 0xfdc12f839f04ea 0xc2a019c39f0066 0x47c025406d85ee)))) (q (q (q (w 0x1ce223839f05aa 0xe8a03cc1e10841 0xe9c13a84ab002a 0xe8402582d7062a) (w 0x561c382e90156 0xe1a04fc3230205 0x5600a83a50076 0x7b2001c00300c9)) (q (w 0x33201cc1df0072 0x2ac1d0804b002a 0xb1413f401585d2 0x5600a83ab0586) (w 0x12e21382c507dd 0x12e02582c307ed 0x2ba032c1190029 0xf6a055c23704b6))) (q (q (w 0x1cc1f540c38002 0x46c00a40cd87ee 0x45e16a83908207 0xe3c0818489024a) (w 0x2ec1c94119824a 0x6440d141218722 0x4ae16383908247 0xffa096c00107d9)) (q (w 0x30c1ef40338066 0x4ce08f80148187 0x12607b804901f9 0xe4207bc31506ad) (w 0xf209ac38f02f2 0xf60e981cb0896 0x25600580070129 0x30e10c82070185))))))) (q (q (q (q (q (q (w 0xb5c255803707b1 0xde08f801505aa 0xb5c18580870619 0x9d401b4087841a) (w 0xd6c0f48394806f 0x24c0438391026a 0xdac09b815907e6 0xe5c13982db05b2)) (q (w 0xc9c0cf411f84ce 0x10c00a41358682 0x4d4013811b029e 0x7a4042835b0282) (w 0x7741a040858232 0x5a402182330102 0x46c0438015029e 0x5e40428395041a))) (q (q (w 0xe5c08c827304ae 0x102408f836304ce 0xa021c2db06d6 0x81c243803904c2) (w 0x3fc1b580430722 0x52001c11f00ce 0x7d4090811b05aa 0x55c04983628073)) (q (w 0x504204404386d6 0xb5c257814f004e 0xc6414a808d0682 0xb5c1b580430666) (w 0x46416c8399031e 0x9e1ca839300be 0xcbc021c2cf073d 0x5401f833d029e)))) (q (q (q (w 0x9c1ad80890236 0x9e1c9805f072a 0x854133802b0085 0xb5c0ce81170956) (w 0x107408180270232 0x9e17481650676 0x10bc15d82ed03fd 0xc02c805b06c6)) (q (w 0xe41a581110712 0xe16b8027024e 0xdac00080e90725 0xae06f8450804f) (w 0xe601382c3073d 0x13201fc003073a 0x34a021c21b02fa 0xb341c8404d84c6))) (q (q (w 0xdac06c839080b3 0xb6c1b580c880b7 0x16602c839e8103 0x16e02d81e70102) (w 0x1661c9800100b1 0x99c1cb82cb073d 0x416b80590956 0x116a02cc05b0726)) (q (w 0xe7c03b809d093a 0x16e02c839d0626 0x16c01fc03f0715 0x16c101812a80b7) (w 0xfa02dc059073a 0x16c1c9403f8626 0xe7401f839f0002 0x9c237403f80b2))))) (q (q (q (q (w 0xe41ce80030716 0x52001c03f072a 0x3e402b402781fa 0xfe02a80148073) (w 0x5202ac11d0029 0x3d400a4057821a 0x16e056801480b3 0x5203bc1470029)) (q (w 0xc7c00a408183de 0x21e0bf8014810b 0x1202027c04f0029 0x3cc00a408981f2) (w 0x24e0588014811b 0x52056c1130029 0x1e400a40af815e 0x2c6256801480f3))) (q (q (w 0x52024c0490029 0x3e402140158156 0x2ae02583f48087 0xa1c15781bb048d) (w 0x1ce020807281a7 0x5ec14382690481 0x9c402d824681b3 0x3d618a83ec81e7)) (q (w 0xa3a07cc33507e9 0x11405c80230436 0x10c136839c81fb 0x78409481c88087) (w 0xe7a021c04301fa 0x78405c803d01ba 0xf602180fd008a 0x6940de81c10129)))) (q (q (q (w 0x86c0be8271066e 0x2e401181e1057e 0x282011c0fd008a 0x13c011803d03be) (w 0x4c01c4023805a 0x7ac0f982bf03c6 0x4e134802302fa 0x36401282090015)) (q (w 0xafc0f0808902e6 0x2e40f58051008e 0x4e009826902fa 0x8e00581cd0245) (w 0x2b405c817303d5 0x62012c17d0026 0x21a00cc02303aa 0x92011c093057e))) (q (q (w 0x4c011817d0032 0x784238401384d2 0x78404a40138026 0xb3c032401983c6) (w 0x4c10983bf0047 0x81409683ff0626 0x84c1ca80130426 0x81402540258026)) (q (w 0x3ec22b402d8026 0xc22a830b0002 0x5f415982b9004a 0xb2402d4025805a) (w 0x940018269086e 0x4c10c84a6804b 0xc541dc402d804a 0x79c0ce802d0073)))))) (q (q (q (q (q (w 0x864012821307fa 0x67401c402d8026 0x86401283fd03ce 0xe7201cc0130426) (w 0xb4206828501e6 0x4c10c802502fa 0xf600083f4805b 0x941fa8039021d)) (q (w 0xe600982050432 0x103200bc3c1002d 0x9a400b8043859e 0xb40098219004a) (w 0xa009c03902fa 0x407c4017824a 0x4e401d8002804b 0xa012c2c9004a))) (q (q (w 0x96012802d80ca 0xa01cc1010179 0x15c001403b84d6 0x11e08a8002808b) (w 0xea2027c1330005 0x15e055805186f2 0xa032c2650005 0x4a4001405b80b6)) (q (w 0x22618983b6810f 0x2a2049c0a302dd 0x77c101806f0136 0x5bc1708093030e) (w 0x19c08383d50416 0x25c0b780a5064a 0x8b2049c03b02de 0x24c11f818b0406)))) (q (q (q (w 0xb2c1db40938416 0xd0c04983c90002 0x8c00140958306 0x622011c025076e) (w 0x12da012c095044e 0x4044409584ce 0xdc4012809507aa 0x24c1e4816f0046)) (q (w 0x28c23b81868047 0xe04163838304ce 0x69a012c16f0046 0x66c11a80f10062) (w 0x6fc08c8037055e 0x76c10f82730356 0x940c5818d033a 0xe04163838305b2))) (q (q (w 0x32c06280930046 0xc541db402382de 0xdc401183af0836 0x62c0b7819d0232) (w 0xe12012c18d037e 0xc5c188838d0342 0xebc0b7802507aa 0xf2403f80258046)) (q (w 0xebc188816f070a 0x12f400140318046 0xc41c18025006f 0xa018c16f0792) (w 0x25c0b7407f84ea 0x418883b68113 0x24e0188023075e 0x44010848906e9))))) (q (q (q (q (w 0x114c00f80c101da 0x9d40128089014a 0x5bc04983830006 0xdbc02f80e08023) (w 0xb5c084811506e6 0xc01280890062 0x24c1c182d906fe 0xe34047801102de)) (q (w 0xc0498383024a 0x22401183af02de 0xc5400b838c8023 0x12441db8023075e) (w 0x5d4229801104ce 0xe142628002804b 0x5bc008845302ea 0xf5401183af0622))) (q (q (w 0x29c1db4011804a 0x10ac16283428047 0x41e482e10106 0xedc011801707aa) (w 0xc618b83d4804b 0xc2041c001076d 0xe3406b83af006e 0x20c1e48011004a)) (q (w 0x9600080508023 0x1ca011c00d0045 0x39c0014031859a 0x22607680028107) (w 0x2ca001c0550005 0x6b40d881b701d2 0x4600883b70046 0x15601d805b0489)))) (q (q (q (w 0x13c049c2cf0021 0xb41c6409587aa 0x25400880930626 0xa1c0c182468023) (w 0x25600083568127 0x4b41ff83130971 0x26e0c28444812f 0x25e043809707f9)) (q (w 0x8e2050c2c90059 0xf4c160812f0856 0x7942098081011a 0xb240428465057a) (w 0xbc404e82e104fa 0xefc18983ff025a 0x8a040c37b0142 0x324011c0050012))) (q (q (w 0xadc040408585c2 0x2340508456811b 0xac14e40818102 0x3c008402b80ca) (w 0x212003c0070016 0x4025800b85fa 0xa2404182ae801f 0xb1c07540838076)) (q (w 0x21407783ba810b 0xb841e1408d801e 0x77c101820b07ae 0x2c204ec08d0102) (w 0x28e00783130592 0x75c22682c900f1 0x20410b83d7045a 0xd1a03cc0a3011a))))))))) (q (q (q (q (q (q (w 0xf2c04583690132 0x7e41998319052a 0x12c0c7808100be 0x3c1898407013a) (w 0xed416480448133 0x254189800f0132 0x1e4007831307be 0xf1a025c09d0096)) (q (w 0x12e007804b0586 0x23402582270101 0x1d41e6816c8097 0x37c261407984b6) (w 0xc9403c81950382 0x39412d801d0506 0xa64186847d0046 0x80c032805c803b))) (q (q (w 0x3940b681d7045a 0xae404282df0532 0x204025831308fa 0x1940da405d801e) (w 0x12c189801d00ba 0xc1a007c00f0102 0x98c02680d501b6 0xc4c011800f03b6)) (q (w 0x12c16f82990102 0x3c05b804a801f 0x1b4003400f8142 0xbc003401d88fe) (w 0x1c0e784a48047 0xbe01d805b01a6 0x3400280090021 0x2604b8352800b)))) (q (q (q (w 0x72006c05905f5 0xa8403b401185c2 0xd2025c42b016a 0x8e04880290046) (w 0xa401181d1000d 0x141d440078112 0x1e04880068047 0x342005c00b0085)) (q (w 0x1403b4029800a 0x1360028062806b 0x31a002c0050095 0xb541dd404b85b6) (w 0x2c03f80bb002e 0x8c16a80be80bb 0x8e005805d006e 0x1fc24782d507c5))) (q (q (w 0x2e0058023006e 0x92011c1f70085 0xcd201bc0230016 0x2c1de80230016) (w 0x17603d83508087 0x8ac01180250065 0x1441fb40638016 0x5c01283c680a3)) (q (w 0x3d200bc00b0046 0x1fc02182d70956 0x8c00583e100a2 0x42c203404385aa) (w 0x14601182d90016 0x8c00580250769 0x5e167801680cb 0x7c0108007068d))))) (q (q (q (q (w 0x27c01c8104800f 0x1ac18d8323065a 0x1e02f8053000e 0x1c1b4822900c1) (w 0xdc019835f011e 0x8c0288069031e 0x57400b804300be 0x1fc033800b033a)) (q (w 0x30c21940078046 0xfaa00fc02300fe 0x2c003801f004a 0x194003c2cf0046) (w 0x5c00383b1062a 0x5e03f84b6800f 0x11c1678063000d 0x3da003c2d50046))) (q (q (w 0x8c19d8087006e 0x21c1a7401f800e 0x7c00b80088043 0x84011800b000e) (w 0x17401880070046 0x1e007800b000e 0x1c00640038006 0xac02a825d0052)) (q (w 0xb9411b801500ea 0x1c0164009800e 0x1034103804a8017 0x1c002400d801e) (w 0x5e01f809a802b 0x103401e80150019 0x1c027400d801e 0xd52006c00d002b)))) (q (q (q (w 0x5a001c003001e 0xc540064017800e 0x7e01683c4801b 0x1c00783fd001a) (w 0x33c0268048801b 0xb8400d806f07aa 0xec04980090022 0x5c0ef801300b6)) (q (w 0x3c1fa800d0406 0x2bc0144009800e 0xcfc159849b00e2 0x11fc00e845d0032) (w 0x1c0a7815106ce 0x1f419c80268023 0x11ec24d80590262 0xa7c01780290032))) (q (q (w 0x77404182ad0542 0xc6c04583450112 0x2402f83dd013e 0x24c00880030026) (w 0x3c006803b00b6 0x1c007801f000e 0xc02283b28007 0x1c0278007001e)) (q (w 0x103400283f48007 0x2c1e2831500e6 0x3c003800307d2 0xd2002c007009e) (w 0x541fe4007800e 0xfaa002c005001e 0x1032004c003084e 0x140838427001e)))))) (q (q (w 0x3616683e88017 0x140838003001e 0x10400440058016 0x2600180cd00ae) (w 0x2400180150019 0x100a001c005001e 0xc0a001c003001e 0x104c05a80e3000e)) (w 0x3c20682f107ea 0xb2c007840d0002 0x150006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2712254 : (runProg 5 (evenMask 217) (s2712254,get4 s2712254 0) p2712254).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h44 h58 h64 h92 h110 h111 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u65 := Z2
  have u85 := Z1043
  have u28 := (R u92 Z1394 92)
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u128 := (R u64 Z3264 64)
  have u69 := Z3894
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z2220,Z4143,(R u65 Z19 65)⟩,⟨Z782,(R u101 (R u85 Z2745 85) 101),Z782,Z782⟩,⟨Z1358,(R (R Z3206 u122 122) u128 128),Z1358,Z1358⟩,⟨Z1754,Z4008,Z1754,Z1754⟩⟩,⟨⟨Z159,Z2271,Z159,Z159⟩,⟨Z824,(R u127 (R u120 Z2841 120) 127),Z824,Z824⟩,⟨(R u92 Z1436 92),Z3439,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z1855,Z4035,Z1855,Z1855⟩⟩,⟨⟨Z472,(R Z2588 u122 122),Z472,Z472⟩,⟨Z1038,(R (R u121 Z2945 121) u122 122),Z1038,Z1038⟩,⟨Z1540,(R Z3900 u20 20),Z1540,Z1540⟩,⟨(R u101 Z1985 101),Z4071,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z531,(R u120 Z2678 120),Z531,Z531⟩,⟨(R u85 Z1169 85),(R u127 (R u121 Z3037 121) 127),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨(R u127 Z1599 127),Z3962,(R u127 Z1599 127),(R u127 Z1599 127)⟩,⟨(R u121 Z2096 121),Z4114,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2253,Z4157,(R u65 Z26 65)⟩,⟨Z790,(R u120 Z2792 120),Z790,Z790⟩,⟨(R u92 Z1372 92),(R (R u127 Z3259 127) u128 128),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z1761,(R Z4018 u20 20),Z1761,Z1761⟩⟩,⟨⟨Z288,Z2389,Z288,Z288⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u120 Z2906 120) u128 128),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u92 Z1440 92),Z3656,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z1870,Z4042,Z1870,Z1870⟩⟩,⟨⟨Z495,(R (R Z2615 u49 49) u59 59),Z495,Z495⟩,⟨(R u85 Z1064 85),(R u58 (R u57 Z2950 57) 58),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1545,Z3921,Z1545,Z1545⟩,⟨Z2029,Z4080,Z2029,Z2029⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R u120 Z2685 120),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u120 Z1223 120),Z3052,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u92 Z1638 92),Z3979,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R (R Z2139 u41 41) u44 44),Z4121,(R (R Z2139 u41 41) u44 44),(R (R Z2139 u41 41) u44 44)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2257,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z805,Z2796,Z805,Z805⟩,⟨(R u92 Z1427 92),(R u64 Z3276 64),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z1798,(R Z4023 u20 20),Z1798,Z1798⟩⟩,⟨⟨Z396,(R (R (R Z2485 u110 110) u111 111) u128 128),Z396,Z396⟩,⟨Z929,(R u121 Z2935 121),Z929,Z929⟩,⟨(R u85 Z1481 85),Z3722,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z1894 101),Z4056,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z503,Z2639,Z503,Z503⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u58 (R u57 Z2954 57) 58),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1559,Z3930,Z1559,Z1559⟩,⟨(R u120 Z2047 120),Z4088,(R u120 Z2047 120),(R u120 Z2047 120)⟩⟩,⟨⟨Z660,Z2689,Z660,Z660⟩,⟨Z1229,(R u127 (R u121 Z3132 121) 127),Z1229,Z1229⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3988,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2168 u110 110) u122 122),Z4126,(R (R Z2168 u110 110) u122 122),(R (R Z2168 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2263,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z812,(R u127 (R u120 Z2837 120) 127),Z812,Z812⟩,⟨(R u92 Z1431 92),Z3339,(R u92 Z1431 92),(R u92 Z1431 92)⟩,⟨Z1815,(R Z4027 u20 20),Z1815,Z1815⟩⟩,⟨⟨(R u65 Z434 65),Z2537,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z983,(R u121 Z2939 121),Z983,Z983⟩,⟨Z1530,Z3830,Z1530,Z1530⟩,⟨(R u101 (R Z1904 u69 69) 101),Z4067,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z512,Z2650,Z512,Z512⟩,⟨(R u85 Z1111 85),(R u121 Z3027 121),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u127 Z1589 127),Z3942,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u120 Z2053 120),Z4103,(R u120 Z2053 120),(R u120 Z2053 120)⟩⟩,⟨⟨Z751,Z2693,Z751,Z751⟩,⟨Z1288,(R u127 (R u121 Z3144 121) 127),Z1288,Z1288⟩,⟨Z1726,Z3998,Z1726,Z1726⟩,⟨(R (R (R Z2194 u41 41) u44 44) u59 59),Z4133,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2250,Z4145,(R u65 Z21 65)⟩,⟨Z783,(R u101 (R u85 Z2746 85) 101),Z783,Z783⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z1755,Z4012,Z1755,Z1755⟩⟩,⟨⟨Z176,Z2274,Z176,Z176⟩,⟨(R u85 (R u65 Z862 65) 85),(R u120 Z2842 120),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u92 Z1437 92),Z3572,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z1865,Z4039,Z1865,Z1865⟩⟩,⟨⟨Z475,(R Z2589 u122 122),Z475,Z475⟩,⟨(R u85 Z1060 85),(R u58 (R u57 Z2947 57) 58),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1541,Z3905,Z1541,Z1541⟩,⟨(R u101 Z1987 101),Z4074,(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨Z545,(R u120 Z2679 120),Z545,Z545⟩,⟨(R u85 Z1170 85),(R u127 (R u121 Z3038 121) 127),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1600,(R Z3963 u20 20),Z1600,Z1600⟩,⟨(R u121 Z2100 121),Z4115,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2254,Z4159,(R u65 Z27 65)⟩,⟨Z794,(R u120 Z2793 120),Z794,Z794⟩,⟨(R u92 Z1373 92),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z1762,(R Z4019 u20 20),Z1762,Z1762⟩⟩,⟨⟨(R Z298 u69 69),Z2435,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z922,(R (R u120 Z2907 120) u128 128),Z922,Z922⟩,⟨(R u92 Z1441 92),Z3708,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u101 Z1889 101),Z4047,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z498,Z2623,Z498,Z498⟩,⟨(R u85 Z1065 85),(R u58 (R u57 Z2951 57) 58),(R u85 Z1065 85),(R u85 Z1065 85)⟩,⟨Z1546,(R Z3922 u20 20),Z1546,Z1546⟩,⟨Z2042,Z4082,Z2042,Z2042⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R u120 Z2686 120),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u120 Z1226 120),(R u92 Z3088 92),(R u120 Z1226 120),(R u120 Z1226 120)⟩,⟨(R u92 Z1644 92),(R Z3982 u20 20),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2164 u110 110) u122 122),Z4122,(R (R Z2164 u110 110) u122 122),(R (R Z2164 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2260,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z806,Z2797,Z806,Z806⟩,⟨(R u92 Z1428 92),(R u64 Z3277 64),(R u92 Z1428 92),(R u92 Z1428 92)⟩,⟨Z1808,(R Z4024 u20 20),Z1808,Z1808⟩⟩,⟨⟨Z402,(R (R Z2486 u111 111) u128 128),Z402,Z402⟩,⟨Z930,(R u121 Z2936 121),Z930,Z930⟩,⟨(R u85 Z1484 85),Z3724,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u101 Z1895 101),Z4062,(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z504,Z2641,Z504,Z504⟩,⟨(R u85 Z1104 85),(R u58 (R u57 Z2955 57) 58),(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨(R u127 Z1583 127),Z3931,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2048,Z4090,Z2048,Z2048⟩⟩,⟨⟨(R Z665 u69 69),(R u120 Z2690 120),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 Z1265 121),(R u121 Z3137 121),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3992,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2169 u110 110) u122 122),Z4128,(R (R Z2169 u110 110) u122 122),(R (R Z2169 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2264,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z813,(R u120 Z2838 120),Z813,Z813⟩,⟨(R u92 Z1433 92),Z3432,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨Z1817,(R Z4029 u20 20),Z1817,Z1817⟩⟩,⟨⟨(R u65 Z443 65),Z2541,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u92 Z1020 92),(R u121 Z2940 121),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1533,Z3875,Z1533,Z1533⟩,⟨(R u101 Z1932 101),Z4068,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z518,(R u120 Z2674 120),Z518,Z518⟩,⟨(R u85 Z1156 85),(R u121 Z3028 121),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨(R u127 Z1592 127),(R Z3943 u20 20),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u120 Z2054 120),Z4104,(R u120 Z2054 120),(R u120 Z2054 120)⟩⟩,⟨⟨Z758,Z2697,Z758,Z758⟩,⟨(R u92 Z1326 92),(R u121 Z3150 121),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z1750,Z4000,Z1750,Z1750⟩,⟨(R (R Z2195 u44 44) u59 59),Z4136,(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2251,Z4151,(R u65 Z22 65)⟩,⟨Z784,(R u120 Z2790 120),Z784,Z784⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z3210 u110 110) u122 122) u128 128),(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z1758,Z4014,Z1758,Z1758⟩⟩,⟨⟨Z177,(R (R Z2325 u110 110) u111 111),Z177,Z177⟩,⟨(R u85 (R u65 Z868 65) 85),(R u127 Z2850 127),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u92 Z1438 92),Z3578,(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z1868,Z4040,Z1868,Z1868⟩⟩,⟨⟨Z489,(R Z2591 u122 122),Z489,Z489⟩,⟨(R u85 Z1061 85),(R u58 (R u57 Z2948 57) 58),(R u85 Z1061 85),(R u85 Z1061 85)⟩,⟨Z1542,Z3915,Z1542,Z1542⟩,⟨(R u101 Z1996 101),Z4076,(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z559,(R u120 Z2680 120),Z559,Z559⟩,⟨(R u120 Z1215 120),(R u121 Z3039 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z1606,Z3968,Z1606,Z1606⟩,⟨(R u121 Z2102 121),Z4116,(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2255,Z4165,(R u65 Z31 65)⟩,⟨Z795,(R u120 Z2794 120),Z795,Z795⟩,⟨(R u92 Z1422 92),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R u92 Z1422 92),(R u92 Z1422 92)⟩,⟨Z1763,(R Z4021 u20 20),Z1763,Z1763⟩⟩,⟨⟨Z333,(R (R (R Z2482 u110 110) u111 111) u128 128),Z333,Z333⟩,⟨Z924,(R (R u120 Z2910 120) u128 128),Z924,Z924⟩,⟨(R u92 Z1443 92),Z3716,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u101 Z1890 101),Z4048,(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z500,Z2626,Z500,Z500⟩,⟨(R u85 Z1066 85),(R u58 (R u57 Z2952 57) 58),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨Z1547,Z3925,Z1547,Z1547⟩,⟨(R u120 Z2043 120),Z4084,(R u120 Z2043 120),(R u120 Z2043 120)⟩⟩,⟨⟨(R u92 Z603 92),Z2687,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u120 Z1227 120),(R u92 Z3098 92),(R u120 Z1227 120),(R u120 Z1227 120)⟩,⟨(R Z1656 u128 128),Z3984,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2166 u110 110) u122 122),Z4124,(R (R Z2166 u110 110) u122 122),(R (R Z2166 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2261,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z807,Z2804,Z807,Z807⟩,⟨(R u92 Z1429 92),(R u64 Z3280 64),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z1813,(R Z4025 u20 20),Z1813,Z1813⟩⟩,⟨⟨Z404,(R (R Z2487 u110 110) u128 128),Z404,Z404⟩,⟨Z932,(R u121 Z2937 121),Z932,Z932⟩,⟨(R u85 Z1487 85),Z3763,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z1896 101),Z4063,(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z505,Z2642,Z505,Z505⟩,⟨(R u85 Z1106 85),(R u58 (R u57 Z2956 57) 58),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u127 Z1586 127),Z3937,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u120 Z2049 120),Z4098,(R u120 Z2049 120),(R u120 Z2049 120)⟩⟩,⟨⟨Z709,(R u120 Z2691 120),Z709,Z709⟩,⟨(R u121 Z1268 121),(R u121 Z3138 121),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3994,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2170,Z4130,Z2170,Z2170⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2265,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z817,(R u120 Z2839 120),Z817,Z817⟩,⟨(R u92 Z1434 92),Z3433,(R u92 Z1434 92),(R u92 Z1434 92)⟩,⟨Z1818,(R Z4031 u20 20),Z1818,Z1818⟩⟩,⟨⟨Z459,Z2579,Z459,Z459⟩,⟨(R u92 Z1026 92),(R u121 Z2941 121),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1536,Z3881,Z1536,Z1536⟩,⟨(R u101 Z1934 101),Z4069,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z519,Z2675,Z519,Z519⟩,⟨(R u85 Z1157 85),(R u121 Z3029 121),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨(R u127 Z1595 127),Z3958,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u120 Z2057 120),Z4111,(R u120 Z2057 120),(R u120 Z2057 120)⟩⟩,⟨⟨Z777,(R u101 (R u85 Z2736 85) 101),Z777,Z777⟩,⟨(R Z1339 u122 122),Z3158,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z1752,Z4002,Z1752,Z1752⟩,⟨(R Z2217 u111 111),Z4138,(R Z2217 u111 111),(R Z2217 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2252,Z4152,(R u65 Z23 65)⟩,⟨Z789,(R u120 Z2791 120),Z789,Z789⟩,⟨(R u92 Z1368 92),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z1760,(R Z4017 u20 20),Z1760,Z1760⟩⟩,⟨⟨Z182,Z2342,Z182,Z182⟩,⟨(R u85 (R u65 Z873 65) 85),(R u120 Z2897 120),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u92 Z1439 92),Z3579,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z1869,Z4041,Z1869,Z1869⟩⟩,⟨⟨Z492,(R Z2593 u122 122),Z492,Z492⟩,⟨(R u85 Z1062 85),(R u58 (R u57 Z2949 57) 58),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1544,Z3916,Z1544,Z1544⟩,⟨(R Z2009 u111 111),Z4077,(R Z2009 u111 111),(R Z2009 u111 111)⟩⟩,⟨⟨Z565,(R u120 Z2684 120),Z565,Z565⟩,⟨(R u120 Z1221 120),(R u121 Z3041 121),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u92 Z1633 92),Z3978,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2117,Z4119,Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2256,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z796,(R u120 Z2795 120),Z796,Z796⟩,⟨(R u92 Z1424 92),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z1773,(R Z4022 u20 20),Z1773,Z1773⟩⟩,⟨⟨Z335,(R (R (R Z2484 u110 110) u111 111) u128 128),Z335,Z335⟩,⟨Z927,(R (R u120 Z2911 120) u128 128),Z927,Z927⟩,⟨(R u85 Z1475 85),Z3721,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z1891 101),Z4052,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z501,Z2630,Z501,Z501⟩,⟨(R u85 Z1069 85),(R u58 (R u57 Z2953 57) 58),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1553,Z3929,Z1553,Z1553⟩,⟨(R u120 Z2045 120),Z4086,(R u120 Z2045 120),(R u120 Z2045 120)⟩⟩,⟨⟨Z648,Z2688,Z648,Z648⟩,⟨(R u120 Z1228 120),(R (R Z3099 u122 122) u128 128),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3986,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2167 u122 122),Z4125,(R Z2167 u122 122),(R Z2167 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2262,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z810,Z2806,Z810,Z810⟩,⟨(R u92 Z1430 92),(R u64 Z3283 64),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z1814,(R Z4026 u20 20),Z1814,Z1814⟩⟩,⟨⟨Z405,(R u121 Z2516 121),Z405,Z405⟩,⟨Z969,(R u121 Z2938 121),Z969,Z969⟩,⟨(R u85 Z1493 85),Z3789,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z1898 101),Z4066,(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩,⟨⟨Z506,Z2647,Z506,Z506⟩,⟨(R u85 Z1109 85),(R u127 (R u121 Z3026 121) 127),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u127 Z1588 127),Z3938,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u120 Z2051 120),Z4100,(R u120 Z2051 120),(R u120 Z2051 120)⟩⟩,⟨⟨Z724,(R u120 Z2692 120),Z724,Z724⟩,⟨(R u121 Z1271 121),(R u127 (R u121 Z3143 121) 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1712,Z3996,Z1712,Z1712⟩,⟨(R (R (R Z2193 u41 41) u44 44) u59 59),Z4131,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59)⟩⟩⟩,⟨⟨⟨Z141,Z2266,Z141,Z141⟩,⟨Z819,(R u127 (R u120 Z2840 120) 127),Z819,Z819⟩,⟨(R u92 Z1435 92),Z3436,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨(R Z1844 u44 44),(R Z4032 u20 20),(R Z1844 u44 44),(R Z1844 u44 44)⟩⟩,⟨⟨Z471,Z2586,Z471,Z471⟩,⟨(R u92 Z1030 92),(R u121 Z2942 121),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1539,Z3899,Z1539,Z1539⟩,⟨(R u101 Z1937 101),Z4070,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨Z522,Z2677,Z522,Z522⟩,⟨(R u85 Z1166 85),(R u127 (R u121 Z3036 121) 127),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨(R u127 Z1597 127),Z3959,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2093 121),Z4112,(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨Z778,(R u101 (R u85 Z2742 85) 101),Z778,Z778⟩,⟨Z1341,(R (R (R Z3205 u110 110) u122 122) u128 128),Z1341,Z1341⟩,⟨Z1753,Z4004,Z1753,Z1753⟩,⟨(R Z2219 u111 111),Z4139,(R Z2219 u111 111),(R Z2219 u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2712254 ok2712254)

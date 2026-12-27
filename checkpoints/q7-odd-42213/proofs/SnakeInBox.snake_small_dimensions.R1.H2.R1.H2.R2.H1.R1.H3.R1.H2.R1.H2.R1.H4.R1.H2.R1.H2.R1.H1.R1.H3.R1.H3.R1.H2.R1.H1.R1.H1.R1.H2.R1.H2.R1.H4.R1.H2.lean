import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2613037 : Store4 := (node (node (node (node (node (lf 286725) (lf 11437512784544503480342) (lf 66527500754985) (lf 3195211)) (node (lf 46731190509587) (lf 69823216672799) (lf 9372026984762365821102) (lf 14362001424)) (node (lf 99517145063557) (lf 5167947789) (lf 7986798647) (lf 16643981347)) (node (lf 7315365933) (lf 1810525) (lf 1157564759124410608) (lf 1925315))) (node (node (lf 4630618117) (lf 16711622839) (lf 16712016041) (lf 3408231)) (node (lf 12282159251) (lf 811075) (lf 8892402629997261095088) (lf 688156)) (node (lf 127005338443943) (lf 14027448519) (lf 8523833403) (lf 131952670539816)) (node (lf 11879702695) (lf 12913288357382577635358) (lf 3178773) (lf 17046683732))) (node (node (lf 4765048839) (lf 9224227824150620029082) (lf 68727060930605) (lf 3391859)) (node (lf 1269787) (lf 15503909063) (lf 2056437) (lf 1597470)) (node (lf 10920940892388331929608) (lf 5839167571) (lf 139104127525053) (lf 139650057355316)) (node (lf 1080961229026328744) (lf 1892579) (lf 3457321) (lf 16643981419))) (node (node (lf 1384585) (lf 68723570745373) (lf 69826572574799) (lf 3359103)) (node (lf 10551960982613777399822) (lf 12175328519692063703106) (lf 8389566517) (lf 524323)) (node (lf 385059) (lf 122060220809366) (lf 140204578824383) (lf 14362001472)) (node (lf 11363716799950764785684) (lf 108203214782563847118798886) (lf 3424567) (lf 11363716799950764785684)))) (node (node (node (lf 1106053) (lf 100617327796375) (lf 1908967) (lf 3359055)) (node (lf 46732801187861) (lf 105015844192430) (lf 62129856946225) (lf 16643981328)) (node (lf 11611185285) (lf 15906513101) (lf 141303956283577) (lf 17046683683)) (node (lf 12684992677) (lf 68725718556749) (lf 3227907) (lf 16644595832))) (node (node (lf 13221568645) (lf 16711622825) (lf 16175145129) (lf 3178861)) (node (lf 14429905047) (lf 1859779) (lf 974965) (lf 1925148)) (node (lf 127005875364007) (lf 16040714439) (lf 17114816731) (lf 100067638165556)) (node (lf 16040452263) (lf 17114587351) (lf 3391773) (lf 131955757547606))) (node (node (lf 11208417415) (lf 33539064504349) (lf 16175177933) (lf 3424633)) (node (lf 12483518610) (lf 118211393151111) (lf 2056419) (lf 876574)) (node (lf 128104984289447) (lf 14430134419) (lf 9445872513899808129212) (lf 12214501430)) (node (lf 3959857203) (lf 15906709669) (lf 3244331) (lf 17046683755))) (node (node (lf 1543675923) (lf 138551150198956) (lf 110620845065368920025317422) (lf 3506559)) (node (lf 319523) (lf 1925325) (lf 16712114357) (lf 1597603)) (node (lf 1532077) (lf 8120885333) (lf 1153061708313116862) (lf 16107044928)) (node (lf 101716973625493) (lf 131407277777095) (lf 3359035) (lf 101716973625493)))) (node (node (node (lf 1335431) (lf 828762948696850582) (lf 132506789404841) (lf 3359063)) (node (lf 98966046916740) (lf 175926223028284) (lf 13577312605488510992432) (lf 286748)) (node (lf 30239724216359) (lf 15906480269) (lf 140754200461496) (lf 11274813480)) (node (lf 15906218125) (lf 16980353243) (lf 3326211) (lf 17047249022))) (node (node (lf 13221798021) (lf 94905178124558541550665754) (lf 876643) (lf 3211631)) (node (lf 1237141) (lf 13758931077) (lf 1007735) (lf 17046683676)) (node (lf 8486285992611741450374) (lf 1712335) (lf 2072701) (lf 12080283700)) (node (lf 62126769446957) (lf 1827037) (lf 3490079) (lf 15435915366))) (node (node (lf 1122313) (lf 35738221977629) (lf 132507057627309) (lf 3187075)) (node (lf 51129237069845) (lf 13356277897) (lf 1859763) (lf 16912449566)) (node (lf 101716168319113) (lf 6241820693) (lf 69827243663423) (lf 15772074038)) (node (lf 12550840499) (lf 1062977070576468132) (lf 3375413) (lf 139654083887216))) (node (node (lf 10403111059) (lf 35738356211759) (lf 132507192058031) (lf 286736)) (node (lf 1368227) (lf 1794243) (lf 8523817079) (lf 14362632278)) (node (lf 1925295) (lf 16846135515) (lf 17249067261) (lf 688195)) (node (lf 9002839869819446395028) (lf 1071984270166999238) (lf 3440961) (lf 9002839869819446395028)))) (node (node (node (lf 873787397950718084) (lf 12416639157) (lf 16712081641) (lf 3211615)) (node (lf 30238650327047) (lf 1597507) (lf 132507192107217) (lf 12214255644)) (node (lf 56628540203047) (lf 6375989319) (lf 2056315) (lf 117659019165736)) (node (lf 3154436111) (lf 69825364451359) (lf 3547567) (lf 1925204))) (node (node (lf 4764803079) (lf 12819325083) (lf 1925347) (lf 3457393)) (node (lf 1220745) (lf 12027664488512300269574) (lf 1007667) (lf 12080021534)) (node (lf 57727649128487) (lf 16174948557) (lf 14020088513050138345532) (lf 15772057652)) (node (lf 62126769446929) (lf 1810641) (lf 3309861) (lf 138553901154406))) (node (node (lf 11342520455) (lf 68723839311901) (lf 139104127393965) (lf 3416479)) (node (lf 17044242358287) (lf 127557309087880) (lf 8389599349) (lf 12080021539)) (node (lf 8560118009301034123400) (lf 103367511432038389123694614) (lf 14093884496544365527102) (lf 139650191573046)) (node (lf 12550824083) (lf 1892455) (lf 3506485) (lf 12550824083))) (node (node (lf 14161240211) (lf 69823350956063) (lf 140203773452495) (lf 12214255632)) (node (lf 29140078370853) (lf 6241787981) (lf 8523800679) (lf 1335403)) (node (lf 1417261) (lf 14967070875) (lf 141304224751857) (lf 15435874371)) (node (lf 11437260579116744491030) (lf 1071983720075411622) (lf 3178821) (lf 11437260579116744491030))))) (node (node (node (node (lf 286727) (lf 93696104730988573316399126) (lf 66528037642281) (lf 3244363)) (node (lf 46732801122323) (lf 69823216607263) (lf 9372022478413690945710) (lf 15435874320)) (node (lf 12148088997) (lf 7315628109) (lf 7986667575) (lf 16644333688)) (node (lf 11879686309) (lf 68725718605909) (lf 3162371) (lf 16107044931))) (node (node (lf 2483200005) (lf 12416622761) (lf 1908905) (lf 3424615)) (node (lf 14429642899) (lf 1614019) (lf 9445818464107209818288) (lf 14362001436)) (node (lf 100616656707719) (lf 14966989007) (lf 17114833147) (lf 136350717116456)) (node (lf 12819243183) (lf 14967070935) (lf 3211543) (lf 126458199326806))) (node (node (lf 10134560903) (lf 1548349) (lf 13429734148749316948012) (lf 3252619)) (node (lf 17044376608787) (lf 14430036103) (lf 2007267) (lf 688158)) (node (lf 97318121824421) (lf 5704933395) (lf 9445872513900345131228) (lf 12214337590)) (node (lf 131953275027628) (lf 15906709731) (lf 3522857) (lf 16644923512))) (node (node (lf 9887797121270329483268) (lf 139100906021045) (lf 69826572574767) (lf 3383707)) (node (lf 10551960982613777367054) (lf 1695949) (lf 7852433461) (lf 1335360)) (node (lf 10994736881380318609442) (lf 118211594469526) (lf 1153061709118554334) (lf 15435874368)) (node (lf 11363716796102272647188) (lf 108203214755541699262988326) (lf 3473719) (lf 11363716796102272647188)))) (node (node (node (lf 1335429) (lf 105015642742935) (lf 15638257833) (lf 3277139)) (node (lf 10182981046450943836164) (lf 139650796044462) (lf 62129856913457) (lf 16912449552)) (node (lf 12148056197) (lf 14832738501) (lf 141303956185273) (lf 17046986878)) (node (lf 11611185293) (lf 51132995575837) (lf 3252619) (lf 16912449603))) (node (node (lf 11074117765) (lf 1116994424628740264) (lf 16712016041) (lf 3260781)) (node (lf 118209782145171) (lf 1613893) (lf 1007733) (lf 16107044892)) (node (lf 127005338427527) (lf 16040845519) (lf 17114816699) (lf 12080119860)) (node (lf 16040583343) (lf 17114587343) (lf 3440925) (lf 136353804124246))) (node (node (lf 13355901063) (lf 68723570860085) (lf 16175177901) (lf 3449251)) (node (lf 14631002258) (lf 127008023044231) (lf 2056403) (lf 1925150)) (node (lf 101716168335497) (lf 14698569875) (lf 9335178535360133824700) (lf 117659958689846)) (node (lf 3959873587) (lf 15906414757) (lf 3309867) (lf 17047576702))) (node (node (lf 10134659219) (lf 1564735) (lf 110621361578709332567638062) (lf 3539327)) (node (lf 417827) (lf 1695939) (lf 2072821) (lf 688163)) (node (lf 1925293) (lf 23086153812) (lf 1148555359906676926) (lf 16643981376)) (node (lf 6936804533563976614036) (lf 128108608413863) (lf 3391803) (lf 6936804533563976614036)))) (node (node (node (lf 1597575) (lf 855785096552431766) (lf 16712016103) (lf 3490135)) (node (lf 1237015) (lf 1441187619047702576) (lf 13577312605488242360368) (lf 1335324)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 136905574121656) (lf 11274838056)) (node (lf 3288719399) (lf 16980353229) (lf 3350935) (lf 14362001492))) (node (node (lf 7231862348606289805445) (lf 12819341499) (lf 1007723) (lf 3285391)) (node (lf 12416376981) (lf 1613957) (lf 974899) (lf 286750)) (node (lf 8486322024707295297670) (lf 16174948559) (lf 14020088513050675347548) (lf 117659824472116)) (node (lf 35737416572945) (lf 1827025) (lf 3522847) (lf 15772467302))) (node (node (lf 1188959098322862084) (lf 68723839311925) (lf 16980484301) (lf 3219847)) (node (lf 51131384569877) (lf 127557309087940) (lf 1728691) (lf 17046683678)) (node (lf 6789194545579406164104) (lf 102762974726246480931749908) (lf 14093884496544902529118) (lf 131953610063926)) (node (lf 12148170899) (lf 1099005867595432100) (lf 3391797) (lf 138555109113976))) (node (node (lf 12013723795) (lf 35738356211743) (lf 140203907735759) (lf 1335312)) (node (lf 1466531) (lf 1925339) (lf 8121147495) (lf 15435874339)) (node (lf 1532067) (lf 14832853147) (lf 141304358969585) (lf 1597524)) (node (lf 9002857884217955877012) (lf 1071984270166999206) (lf 3473729) (lf 9002857884217955877012)))) (node (node (node (lf 1089541) (lf 136901614297269) (lf 1974505) (lf 3318163)) (node (lf 47832447049751) (lf 565315) (lf 141303419363537) (lf 524316)) (node (lf 56628540137479) (lf 7449731143) (lf 8523849851) (lf 126455112319016)) (node (lf 7449468967) (lf 69825364418591) (lf 3383707) (lf 16107044948))) (node (node (lf 1543626759) (lf 16845889723) (lf 2056427) (lf 3482023)) (node (lf 1515669) (lf 12027736546106338197510) (lf 811059) (lf 12214255646)) (node (lf 10920688686960707141640) (lf 16174948557) (lf 114852565098911132447113276) (lf 131953475846196)) (node (lf 132503030849705) (lf 2105565) (lf 3211559) (lf 139653412798566))) (node (node (lf 11342520453) (lf 33538661785629) (lf 9298240007368015970476) (lf 3441021)) (node (lf 52228882915351) (lf 127557309071496) (lf 8121131093) (lf 12080930868)) (node (lf 8560118009301034107016) (lf 122609976631495) (lf 14093884494345342271550) (lf 548928)) (node (lf 1482805) (lf 61029942616103) (lf 3522869) (lf 1482805))) (node (node (lf 7748434236364146507923) (lf 69823216705591) (lf 140203773452463) (lf 548880)) (node (lf 29139809902597) (lf 7315529805) (lf 8523800663) (lf 1925283)) (node (lf 3288703013) (lf 14698569883) (lf 17249050873) (lf 15436636262)) (node (lf 11437512784544503578662) (lf 1908841) (lf 3211591) (lf 11437512784544503578662))))) (node (node (node (node (lf 286739) (lf 105015777091751) (lf 16175145191) (lf 3293515)) (node (lf 29139004465157) (lf 140200551866551) (lf 1974385) (lf 1925136)) (node (lf 11342749829) (lf 14027432133) (lf 2039929) (lf 16912449571)) (node (lf 12685025453) (lf 51133398294557) (lf 3187075) (lf 16107724912))) (node (node (lf 10000343173) (lf 136901614280873) (lf 16712081641) (lf 3457383)) (node (lf 12282159239) (lf 1630403) (lf 9445818464106941382832) (lf 15435874332)) (node (lf 127005875314855) (lf 16040730831) (lf 16980599003) (lf 138549740404776)) (node (lf 16040468655) (lf 17114587355) (lf 3227927) (lf 14362173526))) (node (node (lf 11208302727) (lf 35738222026805) (lf 13429788191944845393964) (lf 3375481)) (node (lf 32437673631771) (lf 15503777927) (lf 2007251) (lf 14362001438)) (node (lf 101716705222823) (lf 102157552558725185994768402) (lf 9445872513900345131196) (lf 12214362166)) (node (lf 1466419) (lf 15906660549) (lf 3162411) (lf 16912449643))) (node (node (lf 43432789811215) (lf 139100905971885) (lf 69826438291535) (lf 3408255)) (node (lf 1335331) (lf 1679555) (lf 16980582645) (lf 1597475)) (node (lf 1433773) (lf 122060220711062) (lf 1153061709118554302) (lf 876608)) (node (lf 11363716799950764670996) (lf 108203214782563847118569510) (lf 3506487) (lf 11363716799950764670996)))) (node (node (node (lf 1597573) (lf 855785096552530086) (lf 136905372803303) (lf 3391829)) (node (lf 12147925139) (lf 1441187619047702576) (lf 62129722695761) (lf 17046683664)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 140754200461544) (lf 98967321215016)) (node (lf 15906218149) (lf 68725718556701) (lf 3260675) (lf 16913031292))) (node (node (lf 11074183301) (lf 4228358203) (lf 893035) (lf 3309933)) (node (lf 118209782145159) (lf 1459208065340948484) (lf 958563) (lf 16643981340)) (node (lf 127005875298439) (lf 16040714383) (lf 16846119099) (lf 12080144436)) (node (lf 1450033) (lf 140202699612375) (lf 3490077) (lf 138552827412566))) (node (node (lf 13356032135) (lf 68723570860061) (lf 139104396091597) (lf 3473785)) (node (lf 14631256219) (lf 8486466157489704943750) (lf 2056371) (lf 16107044894)) (node (lf 128105521160359) (lf 981902380672499858) (lf 9445872510601273245884) (lf 126456051843126)) (node (lf 3691405331) (lf 1099008067021586628) (lf 3326251) (lf 136355548954736))) (node (node (lf 10403094675) (lf 35738356244535) (lf 140203907735783) (lf 229392)) (node (lf 811043) (lf 1794255) (lf 16980549813) (lf 1335380)) (node (lf 1433763) (lf 6376104027) (lf 141304359002361) (lf 16912449600)) (node (lf 9002857885867424759972) (lf 127008828350631) (lf 3375425) (lf 9002857885867424759972)))) (node (node (node (lf 1335443) (lf 855784546461073558) (lf 136904835915945) (lf 3539287)) (node (lf 30238650327059) (lf 175926223028272) (lf 13577312604388730732592) (lf 11274616860)) (node (lf 30239321546759) (lf 1695823) (lf 140754200363192) (lf 13087604776)) (node (lf 4228259887) (lf 138553297944780) (lf 3416479) (lf 15435874388))) (node (node (lf 1105927) (lf 12685107355) (lf 1941739) (lf 3342703)) (node (lf 1237129) (lf 13758931077) (lf 1007715) (lf 1335326)) (node (lf 1384489) (lf 16174948559) (lf 14020088513050675347516) (lf 126455917625396)) (node (lf 62126769446953) (lf 2105567) (lf 3178789) (lf 131956831289446))) (node (node (lf 11342520455) (lf 35738221912093) (lf 16980484269) (lf 3375485)) (node (lf 10478164998020038606868) (lf 114362498449544) (lf 1126034062429536434) (lf 11274616867)) (node (lf 8560118009301034123428) (lf 1761367) (lf 14093884496544902529086) (lf 136351656640566)) (node (lf 12550856883) (lf 1099008066618687652) (lf 3424565) (lf 139654620758136))) (node (node (lf 14161207443) (lf 69823350956087) (lf 140203907735727) (lf 11274616848)) (node (lf 1859747) (lf 1053962173398220994) (lf 8121147479) (lf 15436374118)) (node (lf 1925307) (lf 14967070931) (lf 17249067257) (lf 14362001475)) (node (lf 9002857885867424645268) (lf 1044962122311188646) (lf 3522881) (lf 9002857885867424645268)))) (node (node (node (lf 1409359877) (lf 12416639145) (lf 16175145129) (lf 3514795)) (node (lf 47832446984199) (lf 581699) (lf 9445818464107210014928) (lf 548892)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 8389615707) (lf 11275165736)) (node (lf 4228243471) (lf 69825364353055) (lf 3178761) (lf 16643981396))) (node (node (lf 2617434119) (lf 12550824091) (lf 1941613) (lf 3539313)) (node (lf 1515657) (lf 14430101703) (lf 679987) (lf 524318)) (node (lf 10920940892388331929636) (lf 1974481) (lf 14020088509751603462204) (lf 136351522422836)) (node (lf 132503030833321) (lf 2105553) (lf 3309863) (lf 16107044971))) (node (node (lf 1122437) (lf 68723570810925) (lf 1957999) (lf 3506557)) (node (lf 52228882882575) (lf 647245) (lf 8121131061) (lf 12214255651)) (node (lf 385069) (lf 118211661586583) (lf 115457101795695841518534718) (lf 1597504)) (node (lf 11363464594523139899412) (lf 61029808365639) (lf 3359031) (lf 11363464594523139899412))) (node (node (lf 1220629) (lf 34638307647519) (lf 9372026984762366017742) (lf 1597456)) (node (lf 10773096719422698307588) (lf 6241755205) (lf 8523800631) (lf 16107044899)) (node (lf 7315267629) (lf 16846119067) (lf 17249050865) (lf 1925187)) (node (lf 11437512784544503578646) (lf 66528037642343) (lf 3342663) (lf 11437512784544503578646))))) (node (node (node (node (lf 9518817198302440767492) (lf 101717107859607) (lf 16712016103) (lf 3342667)) (node (lf 46731190509573) (lf 140200551833775) (lf 62129856946281) (lf 16107044880)) (node (lf 12148121765) (lf 14832771277) (lf 1693419988264583272) (lf 16912769148)) (node (lf 15906250925) (lf 68725718605853) (lf 3195139) (lf 16643981379))) (node (node (lf 11074084997) (lf 16711622837) (lf 136905372803241) (lf 3539303)) (node (lf 14429642887) (lf 1728707) (lf 9445818463007429755056) (lf 876572)) (node (lf 127004935774343) (lf 14966972615) (lf 16980598971) (lf 139649252048936)) (node (lf 12819226791) (lf 14967038159) (lf 3277079) (lf 15772336214))) (node (node (lf 13355786375) (lf 68723839311931) (lf 16980517101) (lf 3408249)) (node (lf 50029859676187) (lf 127008023109831) (lf 2007219) (lf 15435874334)) (node (lf 97318121824393) (lf 14698602707) (lf 9445872513900345000124) (lf 13087719478)) (node (lf 3691421747) (lf 15906660517) (lf 3195179) (lf 16913358972))) (node (node (lf 43433863667727) (lf 103916332548268) (lf 69826438291503) (lf 3441023)) (node (lf 303139) (lf 1794253) (lf 2040053) (lf 1335363)) (node (lf 1417379) (lf 999917328870719638) (lf 1153061709118423230) (lf 1925184)) (node (lf 103916265447589) (lf 108203214782563297027211302) (lf 3522871) (lf 103916265447589)))) (node (node (node (lf 1204359) (lf 855785096552530070) (lf 16175145191) (lf 3490133)) (node (lf 12147925125) (lf 1441187619047702576) (lf 13577312605488510992464) (lf 245788)) (node (lf 1368103) (lf 15906611405) (lf 1153058410180968632) (lf 100066832859176)) (node (lf 15906349229) (lf 68725718491165) (lf 3293443) (lf 17046683715))) (node (node (lf 13221666949) (lf 4228341787) (lf 909419) (lf 3162479)) (node (lf 963870385950048390) (lf 1679557) (lf 958515) (lf 16912449564)) (node (lf 6715398561535624495238) (lf 1712209) (lf 9372081034554964132026) (lf 13087703092)) (node (lf 62126769446959) (lf 140202699579599) (lf 3359007) (lf 139652339056726))) (node (node (lf 7305658333200028598407) (lf 35738221977645) (lf 139104396091565) (lf 3539321)) (node (lf 33537051025429) (lf 14027382981) (lf 1859795) (lf 16643981342)) (node (lf 101716705222821) (lf 6241820755) (lf 2089087) (lf 12214689846)) (node (lf 12282405043) (lf 1099008067021586596) (lf 3457327) (lf 138554572243056))) (node (node (lf 14161191059) (lf 69823350956091) (lf 132507192058063) (lf 245776)) (node (lf 1351843) (lf 1925327) (lf 2007221) (lf 14362001443)) (node (lf 1532079) (lf 6241869907) (lf 141304359002353) (lf 17046683712)) (node (lf 9002857885867424759956) (lf 131407143297191) (lf 3408193) (lf 9002857885867424759956)))) (node (node (node (lf 1597587) (lf 101717107974313) (lf 15638257833) (lf 3211609)) (node (lf 47832446984211) (lf 175926223011888) (lf 141303419363565) (lf 12080021532)) (node (lf 56628540153895) (lf 6376005711) (lf 1153058410180968632) (lf 11274977320)) (node (lf 7449485359) (lf 1826911) (lf 3514795) (lf 876628))) (node (node (lf 1543577607) (lf 16845873339) (lf 1958123) (lf 3441009)) (node (lf 1515671) (lf 1630279) (lf 1007699) (lf 11274616862)) (node (lf 26940786663461) (lf 1712333) (lf 14020088513050675216444) (lf 12080472116)) (node (lf 62125695639569) (lf 17248788689) (lf 3227941) (lf 136354877866086))) (node (node (lf 1122439) (lf 68723839311917) (lf 15906480301) (lf 3391869)) (node (lf 10478164998020038557708) (lf 127556637982856) (lf 2007157) (lf 11275624488)) (node (lf 8560118005452542083208) (lf 6376054807) (lf 14093884496544902398014) (lf 138550679928886)) (node (lf 12282388627) (lf 1099008067021340836) (lf 3473717) (lf 139654889193596))) (node (node (lf 12013756563) (lf 69823350956079) (lf 132507191861423) (lf 12080021520)) (node (lf 1351717) (lf 1679437) (lf 8121147447) (lf 1925155)) (node (lf 1053944579064430754) (lf 16846151899) (lf 17249067249) (lf 14362894422)) (node (lf 1499191) (lf 1071984270166769830) (lf 3547567) (lf 1499191)))) (node (node (node (lf 2483134469) (lf 136901614297257) (lf 2040041) (lf 3359079)) (node (lf 10256777031044682629126) (lf 680003) (lf 9445818464107210014896) (lf 1597468)) (node (lf 100617059377319) (lf 100949364644900102929432590) (lf 8389615675) (lf 15771959336)) (node (lf 91277957943850287122137102) (lf 12913148743045081579550) (lf 3293453) (lf 16912449620))) (node (node (lf 4764917767) (lf 16845856923) (lf 68727060930637) (lf 3359091)) (node (lf 101165137297544) (lf 15503843527) (lf 111830139851395718072385586) (lf 548894)) (node (lf 10920940888539839889416) (lf 1728595) (lf 141304224522429) (lf 138550545711156)) (node (lf 97318457409704) (lf 140752388325584) (lf 3424553) (lf 16108052592))) (node (node (lf 11342520453) (lf 68723570810909) (lf 69826572574823) (lf 3539325)) (node (lf 10551960982613777399830) (lf 745549) (lf 8389566549) (lf 12215148598)) (node (lf 368675) (lf 122060220809414) (lf 141304358887647) (lf 688192)) (node (lf 11363716799950764785700) (lf 108203214782563847118798918) (lf 3408183) (lf 11363716799950764785700))) (node (node (lf 29139004465171) (lf 69823216672815) (lf 8855513644349823500462) (lf 688144)) (node (lf 11611218085) (lf 7315497029) (lf 7986798679) (lf 16107462768)) (node (lf 7315234853) (lf 9224371956933029675162) (lf 17249018097) (lf 1597547)) (node (lf 11437512780695877238806) (lf 62129454243881) (lf 3162443) (lf 11437512780695877238806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a3ecc2730521 0x7d23edc74d07fa 0x83a0f5c1eb098e 0x146c2ab41f5839e) (w 0x1f7e27e82810fbb 0x15262a684c10a91 0x18422a6c3af06bd 0x12ec0ff46118cc6)) (q (w 0x198c2ee47e187c6 0x1f8e32c86568bbb 0xf461e884c307ad 0x58c13f811103f5) (w 0x162c2da85c901fa 0x1c2c185890b0a 0x13441f943d789fa 0x1f9622f85548b6b))) (q (q (w 0x3223f3c4cb0ac5 0x71c0fe47e980da 0x150a3f6c09b0fd7 0x198c33047ef8a46) (w 0x14dc2ab86550fe3 0x1fce28d84fb0736 0x1fd61d382bd06c9 0x1fbe272856d0fdd)) (q (w 0x55a3fbc57b0ed9 0x19642d447f98206 0x198433186448b53 0x1e7411385168ff7) (w 0x10ac27285168ffb 0x16aa28bc57b0452 0x17ba2d5c5d50c96 0x194c30047ff8cb2)))) (q (q (q (w 0x18ae319862a9003 0x12fa401c5230a8d 0x143231fc59b0c7e 0x89c391480589ca) (w 0x15b428648078446 0x175632585d49013 0x13a405c3fd0925 0x17742e8404f8586)) (q (w 0x203e2158514901b 0x1c42408c6590c19 0xb041fa48138846 0x205e3ff85d2902b) (w 0x206e0ee8819851a 0x144240ec2c106c5 0x8a439e481f89ca 0x1512403c8070e1a))) (q (q (w 0xb0c1b248218a46 0x209613a85569047 0x17b2413c3a91045 0x15c440148298cc6) (w 0x20b619e82d89057 0x17b2417c4db06a5 0xa540fd88318bba 0x17c42ea81e49067)) (q (w 0x206e40d828d095e 0x27a41ac4250a29 0x6640fd45a38b46 0x71c0f14199833a) (w 0x79425781dc833b 0x13a4272873e83bb 0x20de223854883cb 0x18122cbc5970b59))))) (q (q (q (q (w 0x58c17085cb0c36 0x13b4272873c8b5b 0x20ee21585129073 0x173241ec2c30031) (w 0xd8a2e6c1630b26 0x1964323483f898a 0x1340ab48418ba6 0x21160eb820e9087)) (q (w 0x1692423c4fb0fa9 0x87439445a58c86 0x86438748498e1a 0xb62424c8490446) (w 0x5da425c2d7060a 0x19642e9484d8306 0x1c0c3c48018909f 0x1c7410e874e8f13))) (q (q (w 0x874114875490a3 0x2156226854890a7 0x215e307861d0bb1 0x5da42cc1d70031) (w 0x20a4330485b850a 0x183a414c2950cc3 0xa9441e460f8c3a 0x21761da8546907b)) (q (w 0x217e07780f102ad 0x17c4430c64b0c91 0xa54432c50710c7 0x21a61d1882290cf) (w 0x1272435c6630c3d 0x15f419e886d888e 0x21c6269821090df 0x7b2439c52506fd)))) (q (q (q (w 0xe4c1df487589a6 0x172e2e5816290ef 0x70a43cc3290905 0x2164108487b8306) (w 0x21ea42cc125058a 0x84c0ac8157050e 0x131e263854290f7 0x117c2cd861f07bd)) (q (w 0x113c0de84a68b37 0x13e433087e48c3f 0x1ad4360801890fb 0x1b1405380a30d83) (w 0x3cc10886de90ff 0x20c4148488181e2 0x17562ea865a9107 0x14da32dc64b0cb5))) (q (q (w 0x205c0f048858baa 0x13f40da8832910f 0x20c40fc483384ea 0xa42444c2730fb2) (w 0x220c0fd488b8bda 0xf32446c27509fa 0x1cc2447c3050612 0x89c3944891844e)) (q (w 0x8843a448938442 0x225e13a81fa912b 0x195a44cc4e70a25 0x2276148889b8ffe) (w 0x17c244fc2531119 0x1852450c5bf0c96 0x228e2f383590b32 0x18c2452c52d09a9)))))) (q (q (q (q (q (w 0x18c623482e11002 0xf3a453c0f70279 0x148c2b148a981ee 0x199c32585e09157) (w 0x22b62ab81fb0bc3 0xf341e9818d08b5 0x22c61328176915f 0x22c22dfc64b0b7d)) (q (w 0x195c29b48b184c6 0x71c0ef48b38b2a 0x22de32b8534916b 0x225a45cc1d102ed) (w 0x114c1e648bb89fa 0x76429384d4917b 0x23060e381fa917f 0x40c1e748c389fa))) (q (q (w 0x16462c98590918b 0x13522c9c1d300f5 0x187430948c783aa 0x16142fc82ac8c27) (w 0x17e617085ff055b 0x14ca464c1d502ed 0x9d446148cb8a36 0x233613a88ac9187)) (q (w 0x14da467c52509a9 0x195429b48d18a36 0x2356273850c91a7 0x78440bc8170521) (w 0x12940c3849c91af 0x1fb628187ec91b3 0x14d2295c52b02ed 0x110429a48db9136)))) (q (q (q (w 0x22de2ca88b691bb 0x1a46fc4890a69 0xf322c4c58b0b12 0xd1c452458b89ce) (w 0x238e018810c91c3 0x110a17fc2ff0a65 0xb842ff85850c52 0x4a4464820e8bff)) (q (w 0x73c0f648e581e2 0x170e2cc85c291cf 0x5da474c5990bcd 0x16642ed48eb8242) (w 0x17262e481628bb7 0xb82476c4bb03f5 0x226c29e46038c06 0x18e631d863891df))) (q (q (w 0x18f245fc349117d 0x16662fa84950b32 0x225a31ec18903dd 0x7d244bc4fd101a) (w 0x11541e748f18436 0x23d625c855691e7 0x16162c28583000d 0x160a2e0c63b0b81)) (q (w 0x14aa156c007055a 0x9cc100452b8876 0x148c2b245838a06 0x18363ff860c91ef) (w 0x7e610084b303f1 0x14da100c1c703fd 0x195c3ffc1e10972 0x235a2cac5950ba6))))) (q (q (q (q (w 0x71410745d384d6 0x19742ec87fe8caf 0x13f446645d989c2 0x23360d9868a8cbb) (w 0x221e2718089110d 0x77a47cc2731181 0x8f426a48fb902e 0x200430c423d847e)) (q (w 0x6cc14b480185c2 0x23fe12f869a91fb 0x240611384e90a25 0x7c20c4c18904d1) (w 0x20340f049038216 0xa5441881f8920b 0x24261f588d4920f 0x143e274821b0a1d))) (q (q (w 0xf4c01384570219 0xcdc15782db0b16 0x144c11481db09ce 0x22bc47183ce88af) (w 0x4bc0b2845708b6 0x3c428982210452 0x15fc2bd87cb009a 0xfb41f584e703b6)) (q (w 0x24043a043ed9212 0x22621f6c3eb07da 0x15d41f644578442 0x9e42ab43ed9212) (w 0xc2424f458b8736 0x13a42884309894a 0x13340c181ec91c7 0x154a484c1870a8a)))) (q (q (q (w 0x192c333490b88be 0x5940b4828a921b 0x24461e083f4921f 0x11ec0bb4913880e) (w 0xd1c1d1835e922b 0x2ac1a48362922f 0x12c02682109233 0x247619484809237)) (q (w 0x247e23284670b59 0x144a490c3c107e5 0x192c31b49238826 0x4c231bc6230922) (w 0x21c41078925834e 0x18dc1f0492789a6 0x83c48d89248c6f 0x249605483630422))) (q (q (w 0x80a3efc39b0fbd 0x199c2f1855d0972 0x188c312864b0c76 0x24ae25a83de9253) (w 0x80a496c38d0a6d 0xf842fb84bb0bce 0xe6c3ef89290cd6 0x188a101c2810136)) (q (w 0x18ec31245e7921a 0x22023efc3e30c4b 0x2496492890d8152 0x1eb43eb839b0da1) (w 0x24be42b83529253 0x1452498c4071131 0x622499c57f081a 0x6260f881ef0466))))))) (q (q (q (q (q (q (w 0x14dc324c65b0c91 0x9401381ea8cb7 0x136426d879e926b 0x82c024812e926f) (w 0x111c2a24939834e 0x1e6c22f87949277 0x21360d1884c927b 0x7b249fc04707e9)) (q (w 0x7c24a0c4c309a2 0x1a4a1c4c309a2 0xe8c1b245918b22 0x251e1d48364928b) (w 0x80a481c4ef1205 0x13ec2c5420388be 0x252e119828a9293 0x1fca4a6c41b094d))) (q (q (w 0xa1c42d47f384f2 0x253e0d4820c90b7 0x254629182870aca 0x73c0fa81a70421) (w 0xa4c330855a92a7 0x254c0bb495588be 0x254c4a549578a4e 0xb1416c494b83ea)) (q (w 0x18f631e81f092b3 0xd624adc3a906c1 0x84a334c6690c26 0x15aa4aec10f04d6) (w 0xa4a4afc26b08ba 0x6cc343460d8c1a 0x137c3f94961836a 0x240a4b1c259071a)))) (q (q (q (w 0x9643f94965811e 0x17dc2fa47f3871a 0xa4e33582930beb 0x7ba4b3c85b03e9) (w 0x22c24a5c1cf1296 0xb624b4c1cf12a2 0x80a4b5c33d081e 0x192c31142038a06)) (q (w 0x192e0fb890c8c47 0x243622482af0799 0x1da24b6c3c107e1 0x17dc2d9496f836e) (w 0x17de28d85548b67 0x25aa423c4f5108d 0x96447e496b858a 0x25ce347866f12e3))) (q (q (w 0x1b422c5c51b0b15 0x96434c497392e6 0x11d429549758eae 0x1a924bbc5690ace) (w 0x159a4bcc7b904b2 0x9e4414497b84d6 0x13241ea48298b16 0x24e24bfc54312fb)) (q (w 0x10ec297493981e2 0x120e21b84828a5f 0xb3223ec43708f9 0x10dc23f42cd854a) (w 0xd36153834c88ff 0x4ca097c0f1025d 0x3c4098413381e2 0x120621b84808263))))) (q (q (q (q (w 0x43222dc43508b5 0x10dc43c410d81de 0x2136077884c90f3 0x20d248ec4371239) (w 0x10b422249818afe 0x110e2168442888b 0xd1208ec0e90239 0xa7415c4345853e)) (q (w 0xaee14e82ba8573 0x11a2235c42f08d5 0x39c07e4469885e 0x67626e819c81fb) (w 0x1f92479c4eb11e5 0x13c42ab498389f2 0x209627e8824930b 0x25fa2c1c09b0b05))) (q (q (w 0x13ec2c5497f89d6 0x242613289088b17 0x22b242cc2a510b1 0x13e44aa48ad89fa) (w 0x20a627d882892ab 0x249248fc42f123d 0x39c1eb492583ee 0x163e2c7800687af)) (q (w 0x1a2c3c587000d 0x17140b140078b1a 0x58e2e381628b1b 0x8c20cfc5cf033d) (w 0x17ac11845c58bd2 0x171e30082e08463 0xb822e7c60505c1 0x182418f42e18c0e)))) (q (q (q (w 0xd163058344863f 0x16ba25fc641097d 0x198c2e245af8cc6 0xc7e331831e8b8b) (w 0x12fa118c6590461 0x18ec0cf44bf8cb2 0x16c630e85b0833f 0x16322f4c6510c5d)) (q (w 0x194c2c3458d8ca2 0x58e32981628b0f 0x16da2e3c6530b8d 0x18cc00345b78c86) (w 0x167e30d859e800f 0x173a2c7c61b0b1d 0x1e0400c45cf8c36 0xbae17580188bd7))) (q (q (w 0x62153c2a70031 0x1b9400c42a38546 0x18163bf80188c03 0x6214cc2990031) (w 0xaa400c42a5854a 0xb9617280188553 0x62178c2f10031 0x1dcc00c46078e2a)) (q (w 0x182e3ae80188c13 0x6230dc78d0031 0x1e1400c461d8f22 0x18ce3bb80188c5f) (w 0x6231dc7470031 0x1cbc00c46418ef6 0x194633e80188c87 0xbd200cc69f0031)))))) (q (q (q (q (q (w 0x1ba417a4017802e 0x3600682f48ca7 0x194a009c01305e9 0x1bec2f542f58df6) (w 0x180607286008bd7 0xa62302c6f90c09 0x3d415442998dce 0x181e36b86068553)) (q (w 0x182a304c6ed0c11 0x1c1c30d460b8dc6 0x1876385861c8c37 0x18ca317c6ff0c5d) (w 0x1b7c31d46338de2 0x190637a86408c77 0x1942321c6db0c85 0x1a4c00c46518ce6))) (q (q (w 0x194e27689088033 0xa5a32cc8e50425 0x20c4146466390ca 0x219a339c2730fda) (w 0x15c4b5467d84f2 0x94412986ae8d3f 0x4c00b87888dbf 0xb6a372c7c3001a)) (q (w 0x1ba620d833d0566 0x1bee05280a10545 0xe3414b85950bdd 0x1c5604484e304a2) (w 0x1cbe05280a10f11 0x1d1e139809b03f9 0x12723aec12507e9 0x1dde22487738676)))) (q (q (q (w 0x7823bdc2810fd9 0x1dfe0e385071082 0xa423c0c85b041d 0x944331478590c6) (w 0x1e163c285068f1b 0x10a416c479184f2 0x6ac1444841867a 0x239629188ab0ace)) (q (w 0x242639d845f0e69 0x1f624b5c1b910cd 0x4040f8486590ca 0x262627681cf130f) (w 0x262e12982590d2d 0x26364388123054d 0x21324c7c335077d 0x5640ab820d050a))) (q (q (w 0x49423684110b6a 0x19ce1288672850b 0x9cc0e389050fd9 0x264601681ec920b) (w 0xd8a4c9c5230acd 0x6d414b49958996 0x3a4073813c932f 0x173c31684449333)) (q (w 0x18b608b83e2888b 0x3400980170c15 0x267608a81fe9337 0x1f122d9c5b301bd) (w 0x1f1621684330a6a 0x9344cfc51f0a6d 0x6540cb8554849b 0x268e160835e9343))))) (q (q (q (q (w 0x264a4d2c56f1155 0x6a445849a78ade 0xf8a4d4c0f1086e 0x6540fd49ab8976) (w 0x267e123899e935b 0x26be01e803f07c5 0x12924d8c26b03f5 0x10bc2a949b388da)) (q (w 0xb041f849b58866 0x26e6236840f136f 0x4fa4ddc0310545 0x13b43cf49bd8046) (w 0x26ee07789ba937f 0x266a4e0c39706c9 0xadc4e0499b8ece 0x15524e1c0931383))) (q (q (w 0x11cc45549c58a42 0x2726312864c938f 0x13b4132844f1041 0x273600b82a49397) (w 0x18ca234c63508d1 0x1e9c00b800d0026 0xb0c05683628c6b 0x272c42d8566939f)) (q (w 0xa424e5c5230ade 0x12c42ac49d18bea 0xa5433085598ab6 0x274e2f385588ab7) (w 0x1fc40fe84b91049 0x1fc42ab49d58bba 0x276615b836493af 0x227446849db8126)))) (q (q (q (w 0x15124eec275113b 0x236c14849df8a4e 0x278627e855491b7 0x278e07980ef03d9) (w 0x273615e82c31399 0x18ba4f2c5010c59 0x279e3df80170026 0x27a62f685dd03f9)) (q (w 0xa5a4eac4fd13a9 0x23be12b844111de 0xbd24f5c2c106c9 0xaa415280f3119e) (w 0x275613a89d4919f 0xfd41f881a9025d 0xb6401482d293db 0x25be0d9896e93df))) (q (q (w 0x7dc1ae8881124d 0x26464c881ee86bb 0x11fa4f8c1170279 0x24c0fc49f38356) (w 0x146c43e829493eb 0x27de1b8852e90fb 0x27e616180ad06c9 0x154a4fdc349054d)) (q (w 0x15cc28645538a36 0x27fe192848093fb 0x7ea020c0410571 0xae628082710232) (w 0xd7a500c11b03fd 0xfb41f94a03875a 0x94c29a43ed87e2 0x281e25f8664940b)))))))) (q (q (q (q (q (q (q (w 0x144240fc57b103d 0xb0448c4a098aea 0x21761d8885c9417 0x111c506c57d0a85) (w 0x24fe022893e941f 0x2822508c449094d 0x2a41b04a1389ce 0x146c4598664942b)) (q (w 0x2a443883629167 0x286602b82a6942f 0x156250dc41f1131 0x107c4804a1d88be) (w 0x21d62628874943f 0x24d60478935017d 0xf3a510c2b707e1 0xf3a511c44b020e))) (q (q (w 0x6ac4a74a258782 0x289e0968912929f 0x129a485c4f91215 0x3ac0fd4a29867a) (w 0x17743224a2b81d2 0x139c1e084d4945b 0xdec05b8360945f 0x89c3964a3186f2)) (q (w 0x28d644e878e9467 0x159c51a4a378aea 0x8e41398259146e 0xde41be838d0192) (w 0x1d6c34e84df0d7e 0x1c43b8881f0f16 0xde41bd874506c2 0x74c4dd4a319462)))) (q (q (q (w 0x143251ac1eb03de 0x28e62728a37883e 0x1a7433d81b30ce5 0x1d6c39687130d7e) (w 0x1dd428882270452 0x155251dc7451462 0x199432a828f11be 0x94c25f863f0bde)) (q (w 0x146c150829f038e 0x1fcc34e48df84ea 0x1e3c3c584df0d7e 0x28ec2ba857b0eb6) (w 0x1fce51887710eea 0x1a7435f80891209 0x1394396878b04a6 0x1d6c3f984d709d2))) (q (q (w 0x28c43ba87450ee2 0x162c1cd866889af 0x140c14f829d0136 0xd642d986148cd3) (w 0x1fce19e83be8b67 0x283a518c4eb0a8d 0x19ea507c37306fa 0x20ac3c7827512d6)) (q (w 0x283c3c184f706e6 0x6e433d4a3b8f16 0x1e0c51d82430cc6 0x28ee27b878b141e) (w 0x1dc41b489a30ee9 0x1e0c51d83fd0ef2 0xdec1bc878b141e 0x28ee26d8770941f))))) (q (q (q (q (w 0x1d143c584eb141e 0x283e3ad84d70f0e 0x28f61fe86e90f05 0x146c13a863f1115) (w 0xa7c1df85770f1e 0x222e12981c70542 0x1a7412c8a3d10c9 0x1de435f84d909ee)) (q (w 0x1c4160829900ba 0xda43ba836106be 0x1d141bc837b0ee2 0x135c3c3875b141e) (w 0x283e1b4877089af 0xe3444e4a3d8eea 0x290634e8a3f84b2 0x11e4521c2bf07e1))) (q (q (w 0x88c08181ea948b 0x29262368562948f 0x71c129863f11a5 0x1e3a469c2a1053e) (w 0x292e1cb83a90fba 0x1e2c1b084eb10b9 0x9cc4ad878f1482 0x1e40388235047e)) (q (w 0x136c06580cd0d7e 0xa742d94a4d8ee2 0x13ac2a145b3853e 0x293451e4a4f888e) (w 0x29363a2875b09ae 0x294623983ab0ad1 0x294e00b800d0531 0x215c4174a55866a)))) (q (q (q (w 0x71c044825103c2 0x215e26d829b053e 0x1dd252bc2b305a9 0x2240f04a5986d2) (w 0xb041e089ec94b7 0x297e03080be94bb 0x18b6150829d0c59 0x152a52ac33b14a9)) (q (w 0x8a441d454b88a6 0x298e26b80ca94c3 0x7ba532c2bd06c5 0x10944fe4a67844e) (w 0x7842d580d494d3 0x71c12884e30112 0x1a743b88a670e5a 0x1b403b80c10702))) (q (q (w 0x15ec2a345ab89ca 0x16ae3ad84e50b56 0x22431f85d103c1 0xa7c0e3825109c6) (w 0x299c3964a6b8542 0x1a74272877114d6 0x1e3c036807709fa 0x16ac28c85230eb6)) (q (w 0x1de210871280db 0x7822d5c4130a19 0xa7c2718089125e 0x299e3b8892f8536) (w 0x298c03682350199 0x29343c384d70e8a 0x298e316871280db 0x298a535c9e90521)))))) (q (q (q (q (q (w 0xa52531c3fb084e 0x1df452a4a6d8366 0x8fc11c856694ab 0x29be28d8824847f) (w 0x1e0c1c08a551115 0x222e27088df11a6 0x146c27e82270e5a 0x146c27e888a91a7)) (q (w 0x222c480872c9117 0x235252ac3fb0f16 0x1d6c52a878f0aea 0x140c4514a5587f6) (w 0x1dd4139809b0fda 0xa7c14e83a90d7e 0x281c53747ed872e 0x1fb43c784fd0a36))) (q (q (w 0x71c150829f072e 0x14644bd47ed89c2 0x281e2738a3692f7 0x234c3c78a378aea) (w 0x234e113872d0fda 0x1e1c036878b1426 0x29c63a284d7149a 0x260c539c5e707bd)) (q (w 0x29d6150829d08be 0x29de53a89310ef1 0x1cb4471857f0f06 0x13f428d82751116) (w 0x234c52a8a710f1e 0x29343c3806d0f16 0x29da445c74509ae 0x1452471c78b0a36)))) (q (q (q (w 0x234c47183fb076a 0x13f426b8a4d0f0e 0x1b43c5888b04ea 0x298c3bc48e38e8a) (w 0x1e0c2bf89330a2a 0x2094333862311c6 0x1e2c46984fd0a36 0x135c526878700da)) (q (w 0x238e44583970e8a 0x13a4499c7ed0e59 0x222c471878f1412 0x1e2c26b874511a6) (w 0x1b6526878700da 0xa7422f8a731215 0x1d6a26bc51b0542 0x103446a406d80da))) (q (q (w 0xa041cd85b2881b 0x222e20387788b67 0xd82469c5750a19 0x208a471c35f0096) (w 0xb241b24823814e 0x293613982948593 0x29d252ac2290a25 0x9cc4414a6387fe)) (q (w 0x208c480893294e3 0x274c1ef49338eb6 0x1d6c3c7845f04ea 0x274e2bc856d0f06) (w 0x29ce3c183ff0e25 0x274e150829d13a5 0x15e44e9822914e5 0x1e2c272850d0a26))))) (q (q (q (q (w 0x1d1441183971266 0x4a499c41f00da 0xd8c1b28323068e 0x11402482d91096) (w 0x274e22383ce808b 0xb2c1e0804507e9 0x1df420f89330ef2 0x157c1b2493380da)) (q (w 0xf041fa83f10092 0xd8a2afc2cb0a1a 0x130c26283f50092 0x1e3c20382cb0abe) (w 0x24cc28084fd0ef2 0x322261c06d0e8a 0x15d4036800f047e 0x157e1bc80ca847f))) (q (q (w 0x8fe036823f001e 0xd32499c4e70b55 0x138446f4a7386f6 0x4ac4ff82d891bf) (w 0xf04489893f07e2 0x24c2095c413058a 0x237c3968a77844e 0x15fc3c587830eb6)) (q (w 0x24cc3c785030af6 0x130c3ba8745047e 0x29e61138514847f 0x135a53dc397077d) (w 0x27cc2b344d78736 0x16cc3c749f38ac6 0xcf4009837d13e6 0x157c1df83370662)))) (q (q (q (w 0x140c00780c10efa 0x3063ba86bf0136 0x3c06083730195 0x1e2c334875a8183) (w 0x3042ba857b0f1e 0x22ea060c7750d7e 0x12e41bec62711d2 0xa7422f8a6307ce)) (q (w 0x157e13a81170542 0x1b4261823f0181 0x13840f040c18e8a 0x9440f0423f838e) (w 0x16ce161884a8987 0xf7a334ca0f0f0d 0x12fa507c5071392 0x29c4344a7d838e))) (q (q (w 0x29fc334877494ff 0x29fc00780ca94ff 0x782036c06d0182 0xabc16a40c1838e) (w 0xb0c16c40cb866e 0x1ea53fc29900ae 0x28c04681d30692 0x1fd443480129503)) (q (w 0x294e0098a5290d3 0x294a4efc44713bd 0x19142834a538efa 0x2a160d184a29507) (w 0xe9c164c0a70591 0x2a2602e86e8950f 0xda43ba8a8114fe 0x1b419e841b0ee2))))))) (q (q (q (q (q (q (w 0xb0c065886894ff 0x2964065c057014e 0x116a434c7710efa 0x272428341918322) (w 0x1de4389862d1517 0x2a361fd84090846 0x2a3e27b819107a2 0xcc416a82bd14b1)) (q (w 0x136c27b8a8c9523 0xdfa549c7450ee2 0xf4c54784c90722 0xa64047810b0066) (w 0x1b454083470746 0x2a4452984db09de 0x1d1453f88690ee2 0x29fe3b88a591526))) (q (q (w 0x29fc19b8a8d05b5 0x1d143b884db09ee 0xa645408a5894ff 0x1b43b88a7f0566) (w 0x2a0451e4a5990d2 0x21a452c805d0532 0xf041e9486980da 0x21ce1d1887294b3)) (q (w 0x294a49dc4eb1275 0xa3a53fc3a3074e 0x213c0f04a8d84ea 0x1a7442b875a951f) (w 0x24be12f892e90af 0xe4c3c58a918d3a 0x17452b4a938702 0x2a5e1988a52952b)))) (q (q (q (w 0x1dee04d88a30ef5 0x235a451c05d05a9 0x1a741398a9984a2 0x215c1a8875b0d7e) (w 0x1cb40e384dd0ee2 0x1dc242bc74510d2 0x1e2c35f82731482 0x15d42bd875b0f1e)) (q (w 0x15c1664869877e 0x1cb40e38a929483 0x21a4549c771143e 0x1e2c26f877090d3) (w 0x2a4c1df857b10d2 0x1e2c0e3892e90d3 0x237e27e88de925f 0x1e3c3c587830eb6))) (q (q (w 0x2a4e2ba857b0afe 0x6cc3b888870519 0x139428882290e26 0x9cc12887ed0f16) (w 0x1d6c35f867b0d3a 0x287c39681c71526 0x95c46e47ed90d2 0x1e1c3f6874490d3)) (q (w 0x9d40fe47ed90ae 0xe045484887838e 0x1c4c2af875a91bb 0x215c46a87869523) (w 0x1d6c47c86be91ab 0x189c474872d0e8a 0x89c28081170c5a 0x23541fd84e71412))))) (q (q (q (q (w 0x1dc3a288570f0e 0x215c3c388d50f1e 0x215c210878680ef 0x140403b8a9111aa) (w 0x1e1c46a888b0e8a 0x1dec35f407790ae 0xa741d2862d8f1e 0x18b23bdc397053e)) (q (w 0xa743bd8a530756 0x29fc3ba8397053e 0x29e2316c5011466 0x944533477b8832) (w 0x71c1c0875b0d3a 0xefc3bd87450e5a 0x1e0c20687790c5a 0x215c3c387ed00ee))) (q (q (w 0x1dc3c188350e8a 0x144a03bc8570f0e 0x298c1fd8713044a 0x1e2c28d878314ea) (w 0x29dc3bc422589d2 0x1cb427e8275044a 0x15d43c7875b1526 0x1dc2bd87450afe)) (q (w 0x28ca03bc8570f0e 0xedc34e8511125e 0xd1c4d142258702 0x140428187790eea) (w 0x4ac16789ec876f 0x1d6c2af8779115e 0x107c28685750f1e 0x1df419e8783076e)))) (q (q (q (w 0x1dc42b87870e8a 0x1dc54b8531026a 0xdfc11287708257 0x1b409584c9099e) (w 0x1e1c03b8a970a62 0x2372095c74510ae 0xdfc3968771038e 0x4ac26084c509d2)) (q (w 0x1e1c0368745152e 0x28e2036c07710ae 0x1b43c5812b8af6 0x1de2036c8570f0e) (w 0x7f408b81c5145e 0xd6430a88e903f2 0x1e3c35f809b0502 0x140c1ba83a506ee))) (q (q (w 0x29fc191877514a6 0xa7c14e806d072e 0x1dc42b87870e8a 0x1c4c114880e80db) (w 0xef442b878700da 0x1b603b833700ee 0x27b203bc25303bd 0x2072022c913008a)) (q (w 0xb0402242258692 0xa7e1e080458826 0x1de21bac3330949 0x11dc24f43b787c6) (w 0x103602b82ea877b 0xb5a24fc12702ad 0x27345298919081a 0x1036036877d0dce)))))) (q (q (q (q (q (w 0x12961a38a7f06c1 0x103603680a9081a 0x10342afc33705b5 0x1afc33e878e881b) (w 0x10043ad81b312b6 0x207451d877909e6 0x1c4c33d82990692 0x2a4206806100ae)) (q (w 0xa6603684570f0e 0x294a206c34706c1 0xc8419b84a5894a 0xa6402e82db05ae) (w 0x1f9a14cc06d0152 0x884334461588da 0x18b614c877500da 0xa42334c33d05b5))) (q (q (w 0x4940ab467b84a2 0xa6614c8a3c8d3b 0x18b414c88990f0d 0x1e3a316c41f0533) (w 0x141c4ad86450b36 0x1b9c14e80cb124e 0x1b405482a10efa 0xfec26d877909e6)) (q (w 0x102420d87830846 0x18b43c382990ee2 0x166e3168787147a 0x141c32287f11495) (w 0x13c44ad878e8c5b 0x1e3c13c86be8dcf 0x1b9c316895b0e8b 0x1d12373c3fb06c2)))) (q (q (q (w 0xeda316c62d0752 0xa8414e810f07d6 0x106c3c143b787f6 0x854135828f036a) (w 0x21ac3168365076e 0x141c32786450bea 0x1de21dbc06d07f6 0xedc316c4f30812)) (q (w 0x137412986e709a6 0x15c41d488aa876f 0x117422f878f0dcf 0x10243c1877907be) (w 0x141c322886b0836 0x18b41fd82a1053a 0x13743ad83b70f16 0x87438982190e5a))) (q (q (w 0xa6403682210f0e 0x8843c38a3d0b36 0x28f214cc06d0b36 0x8843c382990152) (w 0x20da14cc06d0b36 0x15bc2a142a18afa 0xede2758523088e 0x8422cdc06105b5)) (q (w 0xbc05f462d824a 0xabc25240298052 0xa6403680a90fea 0x1e1a252ca3d0533) (w 0x1afa396c4a509ce 0x1e3c3bc84fb09ae 0x144c504892307f6 0x1e0c40f878b0e5a))))) (q (q (q (q (w 0x88414c87751302 0xa6603684a50f0e 0x7c2252c41f08ad 0x7c226bc1cf09de) (w 0x13ee2778103011a 0x271a35fc3a90ac5 0x62c086472d8756 0x85c08184d68317)) (q (w 0x3400b86088e8b 0x18223adc7990026 0x27ea3bac08d011e 0x1de61b283610596) (w 0x7b23bdc1a50901 0x29023bec10303a2 0x1e0e16982db0652 0x1e2e181836d05c1))) (q (q (w 0x1d723c7c0310219 0x12a40fe47ed8782 0xd1c43944a9895e 0xcdc00948358722) (w 0x8cc0bb48378662 0x215e2a38543031e 0x21ce3df800d13cd 0x14d401185910f15)) (q (w 0x1e2e0ef853703c2 0x96016802502a5 0x18f2016c3471405 0x2a41b2488b811e) (w 0x1fb620587ec9133 0x16dc04e899d01f9 0x2762e585c90b1e 0x1de07380eb00ed)))) (q (q (q (w 0x1b642708253102e 0x1b5441986dc8b6f 0x3ac07482290442 0x1b7447886d8902f) (w 0xa5445d825104d6 0x3a42fa88e9052e 0x6e4338483381d6 0x260c49886f291ab)) (q (w 0x1acc41982790cd6 0x146c40b88d50d22 0x15d437e87050e12 0x205e370857f0af6) (w 0x1b72419c5ed051d 0x1da46ac6ef0152 0x15ec382407789c2 0x7e42ef884f00ee))) (q (q (w 0x3a411086dd04e6 0x23c6128869091bb 0x17742f6892f8522 0x2676074827303f2) (w 0x6d414a88a11331 0xfec13c8a610daa 0x15e428987090dfa 0x1c22450c4e50ada)) (q (w 0x17443f8858b0aea 0x1bbc450870500ee 0x23744ce86dd0152 0x237637080930d66) (w 0x89c35988a10dc1 0x2352450c8dd0db2 0x9640dc88891052 0x1bf438486910ce2))))))))) (q (q (q (q (q (q (q (q (w 0x3ac074857f0aea 0x1c1435980930dc2 0x180240bc8171142 0x73c05280a112ca) (w 0x235605483629143 0x1bf448585e707c5 0xd8c2148397056e 0x3b4074892506c2)) (q (w 0x237637980a907f6 0x19941f189c10aad 0x237419f84bf0c42 0x3b407580e90de6) (w 0x9ac20480a907f6 0x13c40e780a903ea 0xcfe10c84a50e02 0x1bbc25fc3690dd5))) (q (q (w 0x1c0426c833f0c43 0xf8219fc51b094a 0x9643c248dd88be 0x11ac2f4859c92cb) (w 0xf8c0d9831b00a6 0x21ac4cc813f07c2 0x141c32786450b86 0x121420786f309e6)) (q (w 0x39c001800101d2 0x61fd816101da 0xe05482c1128d 0x13cc27a86f30dde) (w 0x26642e0864d0a0e 0xfec00086fd036a 0x1c0419f870909b2 0xea444c4001894a)))) (q (q (q (w 0x421186d480a7 0x25a449d40018dc2 0x148c37b80e50ade 0xc6e26d86ea82c3) (w 0x19c219fc3fb0a0e 0x193c2e189990366 0x58438484f1067e 0x1c141fd84a50e02)) (q (w 0x251a0b0c6e10002 0x844379870907d6 0x1bbc27984f10152 0xfec26d83690a0e) (w 0x129438081cf0dd6 0x6d44cc85c10c9a 0x1b841fd81610dfa 0x27241f041618432))) (q (q (w 0x23c4c4433f8a0e 0x29410843eb842e 0x73c04686010246 0x58436a83eb042e) (w 0x1b543a280010e0a 0x1543fc400182c2 0x23404786010246 0x63a282170002)) (q (w 0x586046808f0c01 0x12821f5c8a112a5 0x4a4490446b867a 0xfae10c83ea8b3b) (w 0x4c22f4c57d10d9 0x15c10886011416 0x73c10c80a900ba 0x582000c3eb0002))))) (q (q (q (q (w 0x86405480bf0196 0x1c0431080010dee 0x343004001894a 0x1c042bd851087d7) (w 0x1d1637b80ca8ce3 0x256c194834907d5 0xe4405b86f7128e 0x264c0d588570726)) (q (w 0x15c41d485231156 0x26621f5c6f701ca 0x1bca3fcc403036a 0xfec436c40114ba) (w 0x1774322831b0a0e 0x13dc1f587091176 0x89c11187010daa 0x436e80eb01d2))) (q (q (w 0xfae3a286e109da 0x21b61fd886d0da9 0x28d435982431111 0xcf405f82db0126) (w 0x1b7407580e900c2 0x21b4444c1610002 0xfac3a284ed07f6 0x264a436c0010dc2)) (q (w 0x28ac384826b0752 0x13dc07580e91176 0x24862ee8a829143 0x15f418d886d1142) (w 0x436e86e109ee 0x7bc0c688b88637 0x6ac458882103d6 0x15c41d488ab1326)))) (q (q (q (w 0x39627686f701ca 0x291c1fa89a907e1 0xff437982c10782 0x1fe428386d507f6) (w 0x178c2ee85c10c8a 0x3a407287091176 0x436e84f701d6 0xc6c37e86eb09b6)) (q (w 0xfac3a281610dc2 0x39627683eb0ce2 0x188218dc4d303e1 0xfae40f870101ca) (w 0x3400980170c01 0x19c625f87008c43 0x39437783eb044e 0xfae08388f281cb))) (q (q (w 0x26da3a2c3490c01 0xadc4a3486d8782 0x22ec1f180930e12 0x3a42ee886b03fe) (w 0x1552450c0ed01d6 0x13a441d48b98bc2 0x3a446e483b844e 0x287c33848dd81da)) (q (w 0x26261b487008ce3 0xea4384851b0cb9 0x1c1407580e9072e 0x1bbc00086dd01ca) (w 0x2284322465d8ce2 0x1c1426c84f70a0e 0x1b7450f870101ca 0x228633886ef0002)))))) (q (q (q (q (q (w 0x1bbc37b80cb1111 0x1bf427782230ce2 0xfec20083fd0daa 0x1bcc50f87011142) (w 0x180411189869113 0x134c267816113da 0xd7c05380a3098a 0x19c4377888906ca)) (q (w 0x191428383fb0cba 0x1acc1398a2b0bba 0x39438284d909ee 0x436e8a1f0e02) (w 0x19c437788890582 0x39619580128003 0x1b62000c0010dc1 0xdd20b0c00100ee))) (q (q (w 0x100c283437588e6 0x19c647c86b28cbb 0x1b8400086d901d2 0x1b6403b86e09113) (w 0x22242ef884f0002 0x22860ea820c9113 0x1b7425f84a50e01 0x87c28944bf9112)) (q (w 0x22262be8a4e843f 0x1a424c3c221103d 0x268e0f1899d8112 0x1b6427180e701d6) (w 0x177433849a98002 0x1b7437089a90ba2 0x436c80e9130e 0x1bac25f87051312)))) (q (q (q (w 0x19c613c8290897f 0x12fc27a84e70e01 0x13d420387009313 0x144c25f84ff0de6) (w 0x12fc27a87011312 0x1c0428186dd0442 0x16da25fc4bf09ea 0x106428645b78002)) (q (w 0x197c29b498989ce 0x15fc4c449a98a36 0xb5c15986009313 0xb0414f8a271232) (w 0xfec1ff80510de6 0x4d40da89990276 0x1bbc07386f701d2 0x17044c486fd097e))) (q (q (w 0x139c52a49998bae 0x10844cc86d5138f 0x266637089990daa 0x143427280770e09) (w 0x266420f86e1102e 0x23e203bc0010db2 0x3a427b8507145a 0x1b6403b870109ba)) (q (w 0x1bdc31048178002 0xacc02e82d68c43 0x89605182249333 0xd94425834701c9) (w 0x1804053893f103a 0xb041f88999044a 0x12fc37786f70782 0x1c2443588dc81cb))))) (q (q (q (q (w 0x4c283802d0c8a 0xd9416c884b0646 0x1bdc05382c300ae 0x1b6426e84bf0dde) (w 0x1bcc1fe84f30002 0xc8e03b870101ca 0x1b6426e8a8b11b9 0x1c041fe84f30002)) (q (w 0x137454546f780ee 0x436c80770e02 0x26643a2836291bb 0x3a446e83e3056e) (w 0x1c041fe84f301da 0x394379832300ee 0x1f7a1f1c4bf0dde 0x7fc4cc85e3056e))) (q (q (w 0x2a405186dd0c02 0xff419183e30126 0x3a407286f309e6 0x12fc37780ed01d6) (w 0x7fa191c0770e02 0x24c05486dd09ee 0x12fc37780eb01d2 0x1baa1f1c0770e02)) (q (w 0x137407381e3133a 0x436c80770e02 0xc8c37e460181d6 0x433d86d88647) (w 0x180442785ef0d22 0xea437746018dc2 0x9e43594691897e 0x180434887458e12)))) (q (q (q (w 0x269c3a246918dc2 0x1b84300826b0d22 0x1024191c3230c03 0xeb41d786208d23) (w 0x151c4108563061e 0x77c1f0824308ba 0x193c32285db10d6 0x3b407380eb01d2)) (q (w 0xfec00086d909ba 0x1dc38084f30646 0x141c29184bf0dde 0xfec00086d909ba) (w 0x1dc38084f30646 0x1a4437986f70e12 0x1c1430084eb0dfa 0x16dc4bd85368647))) (q (q (w 0x1bbc1d483bf0702 0x1b6412984dd097e 0x5842ed865f0002 0xcf419180770e02) (w 0x18fc1a786ea8c03 0x1804384851b11a2 0x137407680eb09e6 0x174400086d904a6)) (q (w 0x1c040b085db0cbe 0x110a300c32300ee 0xd3c1b783450c56 0x234429a863f0606) (w 0x1407584f10a36 0x137425f815f01da 0x436c8253090a 0x5842ed865f0ba2))))))) (q (q (q (q (q (q (w 0x1619180770e02 0x11b43f383e312b5 0x1bcc00287090752 0x177425f86ef0c02) (w 0x1b8419181610ba2 0x3b61fe8506800b 0x1bca0afc6f309e6 0x3940af434581ca)) (q (w 0x191c3fc86d50846 0x5842eb884f0b82 0x436c84dd0dc2 0x1c0419180050dfa) (w 0x584382400580ee 0x1bdc1a240e58dc2 0xfec382857d0dfa 0x1b74427881702c2))) (q (q (w 0xf8c05486b30bbe 0x57e00284bf0dde 0x3ac2e888f103bd 0x436c84dd01ce) (w 0xc8e37080770e02 0x22ec36e821d14bd 0x3a40af83230bba 0xc8e03e86e101d6)) (q (w 0x1bbc00283b506c1 0xd3e370815f097e 0x134c107826b125d 0x1b740af821d069e) (w 0x213c2ee85ef1176 0x1b8419181e30ba2 0x137407380eb01d2 0x436c80770e02)))) (q (q (q (w 0x16dc2b8870481d3 0x874107826b0dc2 0x3a438480050152 0x57e25f86ef09a6) (w 0x1bbc0af80a912b5 0x57e0748709097e 0x251c1fe82c10de5 0x177432383e30a0e)) (q (w 0x1b840b085d1109e 0x15c42bb87050dfa 0x1426e84bf0dde 0x436c80e90e12) (w 0x1c040af86dd09ee 0x15c407240e980ee 0x10041a240e5800a 0x1b5403b870107f6))) (q (q (w 0x176c4d1415f81d2 0x1bac0af85070c9e 0x1c0426e80e701d6 0x600086d900ee) (w 0x1b842eb85c10ff1 0x1c242bb80e50dfa 0x1b54002800109e2 0x603b870101d2)) (q (w 0x277a002c3110321 0x13bc3be407789d6 0x39e11184fa81cb 0x1dfa074c5030e8d) (w 0x10b422240eb89ee 0x58626e878c82bf 0x21920c8c4f10f21 0x13c433e41e389ee))))) (q (q (q (q (w 0xc8e0d888ee8623 0x3aa073c1d301cd 0x22044c640eb89ba 0xab21a2c91906c6) (w 0x15c445542ad8002 0xdbe47683e0869f 0x18720cac197032a 0x2421f1c0a70146)) (q (w 0xd9a222c00f0012 0x7340ff44bf868e 0x13dc3ac4097812e 0x13dc3a544fb89e2) (w 0x140c3d545b789ea 0x24522dbc5b70eaa 0x71c44f4601886e 0xd9e1d483668c43))) (q (q (w 0x64e0c9819b0925 0x13f40e389e9051d 0xf404f419b84ea 0xd92315c1fd03f6) (w 0xd9233ec049009a 0x141a023c043008e 0xb0448b46918ff6 0xa0404d81f88d67)) (q (w 0xaee2fe82ba8dab 0x201222ac4550a85 0x448f45798af2 0x161600085848bfb) (w 0x161a003c001000d 0x42c845878002 0x162600085888b23 0x172a2c7c0010b1d)))) (q (q (q (w 0x42e645cb8002 0x172600085c88b9b 0x58a2c6c0010b19 0x42d641638002) (w 0x1b66000878a8b5b 0x23d2000c0010139 0x16f408e409d8966 0x102443645bd8b1e)) (q (w 0x1b8620f85788dbb 0xf04092840b07e5 0x1bbe4e8866a8dd7 0x1bce0c681830941) (w 0x3f607e858f0b71 0xf822dcc44d0ee5 0x2ac1b046f78976 0x133426346fd8692))) (q (q (w 0x13c427987ba898f 0x1c0607888ea899b 0x13a382c21912a5 0x13e053867d008e) (w 0x77c0f0802301f9 0x42608483d081fb 0x1c260b2816f04cd 0xfd210bc21711cd)) (q (w 0x23223a2c1270596 0x1d1e1098781023e 0x213c1c680890ffd 0x86448147738fc6) (w 0x29c40fe477d811e 0x94452d477f84e6 0x10244db478b89c6 0xba421b83690c6a)))))) (q (q (q (q (q (w 0xba621c82f305de 0x10d421b833d0939 0x1e3620283f285e7 0x15123c8c0a90421) (w 0x1f7e21a843b09da 0x1e9c3fcc3690f31 0x1fe63fc87c28ff7 0x1f923ffc1171181)) (q (w 0xe642fe47e58a36 0x141a2fec5550fba 0xf9232dc51b0cb6 0x11042d6480593b2) (w 0x219608b8140902f 0xf3215dc5910575 0x5ac2c8c3cf0f1e 0x17aa3c7c439086a))) (q (q (w 0x24b2436c08d011e 0x105c0e0489f8a36 0xda43d389b7081e 0x10e40b8843702d6) (w 0x24c2464c7c30f32 0x10dc20a83f3028a 0x5ac0df88c90872 0x10d4462441582e2)) (q (w 0x2740fd48c58872 0x193c32288e90fe2 0x237643883609193 0x10dc21d83a90ad5) (w 0x231627788c491d7 0x23b63b382730d95 0x1d44054821d0425 0x6b4147826b11da)))) (q (q (q (w 0x94435448ed8ece 0xe3435448ef8ece 0x15f43e587c711a2 0xff43df82f30aee) (w 0x17c43f188610a0e 0x1e6447788ed0bde 0x231439c84dd0ff6 0x1fee20a87b309e6)) (q (w 0x10ee21b843b0d7d 0x1f0a35fc4e51011 0x7b23fdc7fb138e 0x26ac45d480984d2) (w 0x193c47484f9022e 0x168a462c64510d6 0x1fec0df45a38b0e 0x7023fdc17102d6))) (q (q (w 0x5c40b581350836 0x108c38f41c18ff6 0x1aa20e0c7fb0382 0x12ac45647fb84b2) (w 0xe5c4648507095e 0x5c40b581c29193 0x5c40b581be91db 0x210402682cc82d7)) (q (w 0x51c476841505de 0x17aa177c1c102d6 0x4cc05486fd0052 0x210417982c3076a) (w 0x51c0a282ef0cd2 0x5c4476816b0292 0x14d20a3c1c1082a 0x1a407e41498a36))))) (q (q (q (q (w 0x71c3ff81e103fa 0x94c46188690236 0x176c474851b09c2 0x1f9433287e30cd6) (w 0x29543c7406984ea 0x7720b5c90109ce 0x107c0b541c181ee 0x1a627c806882d7)) (q (w 0xa4e27c82930fc9 0x18a2177c0f707a9 0x4542c442f38b1a 0x6d414744158b92) (w 0x17ae2b8843a8b1b 0x1f72314c51b1215 0x1e3e26c84f10d22 0x123a2ddc1630b75))) (q (q (w 0x1f8c21f853305f2 0xbe632686390c8e 0x260a08ec5bb0239 0x5ac3fc448f9256) (w 0x2a414581f48b77 0x5d40b885bb0f4e 0x1a123fcc2190a9e 0x5ac3e1886992d6)) (q (w 0x23b42be87be91db 0x1b2c3ec82430fbe 0x136c283864f0bea 0x1fe43a882750f32) (w 0x1f1c0b587c309e2 0x1fec33847df8ece 0x193c2fa87670d96 0x13c43ef84d90a0e)))) (q (q (q (w 0x240a3efc16b0f86 0x6e418847f9838a 0x1ce426e86cb0d0a 0x1d9c0b587c30fbe) (w 0x15f419e84a28ff7 0x10dc3e387fb0f7e 0x1aa23fdc147086a 0x191c12987990ee6)) (q (w 0x1f7c39c84dd0a0e 0x1d9c0b587c309e2 0x9643ec47df8ff6 0x1a12354c6cb0d52) (w 0x17d435446858366 0x1f0c26e85070c9e 0x13140c446a982d6 0x2a448d836110da))) (q (q (w 0x17ac0298219039e 0x5c414488eb0752 0x1eca0b8c8eb02ea 0x218428384f305d2) (w 0x1364342828f0be2 0x5d6129816b0f86 0x18b43d984f310d1 0x2a41b084d3043a)) (q (w 0x5ac3e184d90752 0x5c439c81750e3e 0x1d9c2bb87bf0f32 0x1f1c21d88eb04d6) (w 0x13dc35441758bd6 0x5c439c81750ea2 0x17ac3e3816b0f86 0x1f2c2dd87a70ece)))))))) (q (q (q (q (q (q (q (w 0x11ac3df41718fbe 0x51c21a843707fa 0x5c41fd816b0f86 0x16ec4db87a6828f) (w 0x51c3d98439086e 0x5820a3c17107f6 0x12d41f0416b8366 0x5d622f890b02e3)) (q (w 0xa3c460813703bd 0x4de2fa88e90bb6 0x1e31580070b4d 0xba618e83170925) (w 0xb4a18bc5711325 0x253221ac40f067a 0x8641084437888e 0x10ee0a389568873))) (q (q (w 0x26f2235c12d07e9 0x8643ab401d803a 0x10e60e784388b4f 0xf5e0e380f907ad) (w 0x16ee202846d12d9 0x17ae1c483830c05 0x14ca067c0cf0519 0x7044bf462b8972)) (q (w 0x111c150857d0486 0xf54015818a8383 0x3cc078820c8057 0x3e412d81dc8317) (w 0x1aa623685648d0b 0x1b2e1e0846d0f19 0x1cea38fc11707c9 0xca424e47398afa)))) (q (q (q (w 0x1d9e26483cc8ea3 0xf323c6c57d0ea5 0x6d424a4799880a 0x34e0698290892b) (w 0x5da3ccc3c10f31 0x51c32c4177828e 0x1e9e0a388ae8cb3 0x216a3d9c1471099)) (q (w 0x51c45847bf828e 0x1f1e0a389688f87 0x1e023e5c14712cd 0x51c1424781828e) (w 0x360a3800c850b 0x5a009c1470025 0x51c4e54017828e 0x1fee0a389cc8fbf))) (q (q (w 0x215a065c1470195 0x51c022484d828e 0xa7e0a3829e808b 0x1c0241bc147106d) (w 0x51c3a34701828e 0x1d1e0068642828f 0x215e00680170c75 0x3400b80130c81)) (q (w 0x184214866890b7 0x5c009874690d3 0x3400b86068e8f 0x22be0e888e490db) (w 0x2962458c2530a79 0x93c2e548e58816 0x96434a48eb848a 0x23be030884091db))))) (q (q (q (q (w 0x23c607980ef03e1 0x85a47ac45d0ad1 0x6f40bb42178206 0x13bc10b49158376) (w 0xc9c1948562842f 0x1efc0a34327859a 0x245e0d287c2828f 0x3400b80130031)) (q (w 0x15c42bb87ce8033 0x24be0eb862c923f 0x215a436c01310d9 0x13443ae48578026) (w 0x17e2316c4170c5a 0x118c2aa45f98536 0x1fb448e86ea8ebb 0x25362be876c8fdb))) (q (q (w 0x12424a9c9a1051d 0x2164316495788c6 0x216648e83f28c5b 0x259e1e880050065) (w 0x29405089870c35 0xcdc15882d492d3 0x25fe39787ca92f7 0x6222f3c5e707c9)) (q (w 0x200a0c4c1ef0f86 0x3fc47948038ada 0x267623883f29333 0x5da495c45f1255) (w 0x10a442148f391e6 0x127a421c06111de 0x2504479449f882e 0x56c0d087c301ca)))) (q (q (q (w 0x18421180e582ae 0x15fc28a48f38206 0xf3c186845a9347 0x217c07249a787a6) (w 0x12e42aa40e58206 0x16602c849e9357 0xd3a24fc43f102d 0xabc1e8434f88f2)) (q (w 0xeac37248178892 0xe4c3a349b7874a 0x9dc4a949bd8722 0x7841a8853692a7) (w 0x255e0d78956938f 0xb5c16d83210599 0x41415983d09393 0x8a449849cb8846))) (q (q (w 0xacc34e89c8939b 0x87439780a5020a 0x1ab24e4c0610846 0x246c15249d18112) (w 0x4ce0d0813293b3 0x16b61c483830b59 0xb32179c2f30885 0xce4253437586ea)) (q (w 0x277e1d286e48887 0x3a24f3c84f0f15 0x279c2ef49e9838e 0x75430085b493cf) (w 0x6e414a45b5841a 0xe441c986e48c03 0x280e13c8a1c93f7 0x150a505c1b912a9)))))) (q (q (q (q (q (w 0x13ac22982af0ece 0x289e4c3874c8ecf 0x28ae1c8839310ad 0xf5a516c0890d61) (w 0xcac4c943d781f6 0x29f2517c5230aca 0x11bc1fb4a3389c6 0x28e60968788946b)) (q (w 0xf4a51dc0570f11 0x274a51ec2b30216 0x18442f49d389d6 0x290623d83f290bf) (w 0x291e39d84030e19 0x292e38d84030f69 0x2396159810511c9 0x10da529c4531041))) (q (q (w 0xafc51a4437867a 0x22f615788bc946b 0x295619c844d094d 0x290a51dc05d1475) (w 0x11dc24e4a4388de 0x2966330809c88ef 0x29762c88183079d 0x132449d8185037d)) (q (w 0xcf424e81a514ba 0x106c22384eb086e 0x28962028a2494c7 0x23da288c2210a21) (w 0x163c475447f88fe 0x57e17d815e91d7 0x11fa17dc4b3151d 0x8cc133447f945e)))) (q (q (q (w 0x29d60e3878a94cf 0xb5253cc47b0b39 0x1b9419b82db07d2 0x264c51788f7074a) (w 0x296446b43e98ae2 0x159c51789de94b3 0x150c3848453109a 0x148c27587031056)) (q (w 0x1e453949df8ae2 0x125631c849480f3 0x1fc4427809d03c1 0x29ce14785ed0bde) (w 0x75446380790481 0x90640c81e080f3 0x12fa40cc1c704ea 0x73c3be44bf875a))) (q (q (w 0x205e20d88168efb 0x1cb2463c40f1469 0x140c04b472d8ae2 0x154e2788552812f) (w 0x221a465c4d91195 0x13bc51e488789fa 0x10de2be8436946b 0x290a060c4dd0181)) (q (w 0x136432e4a3d881e 0xa6e14d82ac8cbb 0x1f92156c40110c9 0x14043ff47e589f2) (w 0xa7614e82ba8fff 0x281215dc5010e3d 0x1384458471f89c2 0x22c611188f290cb))))) (q (q (q (q (w 0x1dca1a2c1f70689 0x73c457477389c2 0x127e216849e915f 0x5d20cac1190329) (w 0x23c40c4417589f2 0x628180008313 0x1dca36cc4e10db1 0x14040ca477384be)) (q (w 0x13942bd85aa832b 0x10f4256863691e7 0x1cb451583b6895b 0x203640687fe8c6f) (w 0x150a286c57b0a19 0x12c0a34a058616 0x23bc142861f059a 0x1cb42b88061067a))) (q (q (w 0xa1601883e8828f 0xb62193c32705b1 0x13241f543e980ae 0x1f0c03b893b02ee) (w 0x111c20d849d034a 0x41c21d461f886e 0x73c276893b03da 0xcdc198800c8877)) (q (w 0x290e04d86ce9457 0x1cbc0f681070f95 0x29f610c877d0f8e 0x22c253fc3ff0279) (w 0xc3416d4a838e06 0x298e2be8a629517 0x9e453982510d59 0x1cf427183570d9e)))) (q (q (q (w 0x1f5453187cd036a 0x1272547c12b0e46 0x111c21b843b122e 0x290c3aa82190836) (w 0x4ac381857d067a 0x28e248bca8f0126 0x252c108808d011e 0x8642ad845f0f6e)) (q (w 0x9e404d8755039e 0x245c3e681b50d9e 0x24c1ab8a8f09da 0x245e09587d50e46) (w 0x298a51cc1b30d11 0x1c0c2be833d0c3e 0xe6c367461f8256 0x102451083589487))) (q (q (w 0x17b43db86110782 0x156c14a845d08be 0x1b3c3ea8279108e 0x6d4521812b0682) (w 0x1c8c48b861f0f9a 0x4ac3b5812b0faa 0xc0406385f88c3f 0x204406b80d506a6)) (q (w 0xa3407d85ef0b52 0xc54517826b1036 0x9444ef838113f6 0x1f041a0873d09c6) (w 0x6cc35685710d9e 0x1c8c30f876b0d12 0x2ec0f940c78256 0x29f20f6c0f703da))))))) (q (q (q (q (q (q (w 0xc562768703039e 0x178c2e081ed0279 0x1edc08b83ff0b06 0x1f3445789fb069e) (w 0x148c49d885d1056 0x1dac34481b30d9e 0x15c418a875509da 0xf042048a4083db)) (q (w 0x160c08781170f6e 0x17e614685ed0bba 0x9cc0f682430f86 0x6cc06383150eaa) (w 0x15c436786890ed6 0x4ac38187230c3e 0xc5652c8290818f 0xb3230fc8e50c59))) (q (q (w 0x210419e84470ea2 0x282c3e6857d0846 0x297c222861f0f6e 0x24143aa88531392) (w 0x1dac1cd827904a2 0x13ac36786ad0d12 0x1c0c1aa873d09c6 0x4ac3ea80c700c2)) (q (w 0x31c09587031162 0x51e21481468c3f 0x60c39787bf0509 0x49434e815910f6) (w 0xa160308703082e 0x297c1dc8445064d 0xa1421189c913be 0x24143aa8853028e)))) (q (q (q (w 0xd5439e84e304a2 0x148c06380610e06 0x1dac35685710d9e 0x31c541812b0c3e) (w 0x18f44bf40c78256 0x1c0c10c81cf0efa 0xa165168740828f 0x37a193c0890d49)) (q (w 0x17742d885ed019e 0x19414e40cf8bca 0x184434480e306b2 0x95414685ed0b5e) (w 0x4440e585890b92 0x1b540748115022e 0x1e1c3e08a39019e 0xa0404d839b0e46))) (q (q (w 0x31c4e8873c80cb 0x68c2b440cf8256 0xeac19a84730946 0xedc41089fb0f86) (w 0x37e22384eb0e06 0x8640d287c30875 0xcf43aa849d0e5e 0x19420d84371512)) (q (w 0x1f5435684470e06 0x2043b580df108e 0x31c1a086ad010e 0x19609580cf0d9e) (w 0x1f0c4b782730bf1 0x7b4344876b0486 0x13ac38181470eaa 0x62432c40818d9e))))) (q (q (q (q (w 0x8640e7872f0b3a 0xfac51a80e90eaa 0x1fc41e08409013a 0x117c2f687b70bba) (w 0x6d42ad829508ba 0x1dac1cd84eb04f2 0x1943e680810faa 0x31c03e86cf019e)) (q (w 0x260a032c12b0e46 0x1cbc4a5408182e2 0x3a451a87550432 0x1edc04e83c10812) (w 0x17b422f85dd0fe2 0xe6c13c82950ab6 0x1dac0da80cf0d9e 0x15c42be87d50f9a))) (q (q (w 0x4ac39184eb00ca 0x145c032c0c700fa 0x224458873c810f 0x19404387030d5a) (w 0x10043904065818e 0x11d424e408787fa 0x15bc49d833d0f86 0x19204ec4470a46)) (q (w 0xff439a406586d2 0x24c44340c78e76 0x37e2cf85ca819f 0x784071c26b0cad) (w 0xe441c9875a8313 0x9560d1817683db 0x96e124825b0b95 0x206214ec1c903c1)))) (q (q (q (w 0x21f5c24f0362 0x7dc03681c701f2 0x16142d0808a8003 0x6e433a408b8532) (w 0x284497443b836a 0xc940094517843a 0x17342344305860a 0x1fc042858e88d3)) (q (w 0x13ac512425b84b6 0x167e113872a8b0b 0x168622781850945 0x29222d8c4c91275) (w 0xccc16c45f9874a 0x24541de81768c23 0x111c26485271332 0xcc41df43bd883a))) (q (q (w 0xd3e1d5834e883b 0x1b6a30fc8d90f7d 0x108c072462d93c6 0xf9615b83e481cb) (w 0x195e3b483fd0ec5 0x196613b84670aa9 0x1a761cd809b13a9 0x1c3a3a8c4d113d9)) (q (w 0x2072415c72704ea 0xea41af481d8152 0xb0420b83f490a7 0x21ee110893090bb) (w 0x1ec2457c5751265 0x1f243d2874f0006 0x17d433d86a68007 0x222c3138737122f)))))) (q (q (q (q (q (w 0x9ac30284f307ce 0x1e0448d87c1021e 0x1be450488dd041e 0xadc37e8431085e) (w 0x134c26283a900a6 0x1be6054895b0eca 0x100427984db141d 0x1be411088510f82)) (q (w 0x10bc02982b70f2e 0x141a37cc74f0862 0x1be43d2488b8c92 0xb5a001c0030f92) (w 0x297c0308345005e 0xadc1fd84010e3a 0x10c421783e707c2 0xe5c2ac43e78152))) (q (q (w 0x1be610988dd04d6 0x10c42178401067d 0x19ac13c8916867f 0x13c41cb89b50d92) (w 0x1ec42008a0e922f 0x245c1b282b70582 0x214439b876509ba 0x2a4218842f0432)) (q (w 0x1d3c25287c109e2 0x2a0449a86048863 0x4b414582330472 0x199c31183e70f62) (w 0x844135810f0aaa 0x10cc0e7870503ea 0x13c4054854f085e 0x15521f3c4a50f82)))) (q (q (q (w 0x1a9c13c867b0cc2 0x1d9421784330d92 0x1cdc25287c109e2 0xf9e3a7843107ce) (w 0xd7a218c46f12d9 0xf9c0014605898a 0x120c37940038f4a 0xb8e0b282e30672)) (q (w 0x12bc0e5849f0a69 0xf041f9810f03f6 0xe741cc873508ba 0x13f44c185550eba) (w 0x1d0439d851b14de 0x1f8c13985750afe 0x17b42f785dd0fe2 0x224c35c82590fb2))) (q (q (w 0xa6434b872b0e7e 0x10521f3c2270a16 0x123418f44158222 0xfc1d08141090e) (w 0x162430c80370076 0xc7e2e48163093e 0xec0a08487033d 0x140c18f85a3006e)) (q (w 0x10540fd88c303f2 0x14dc1c380d10b8a 0x17742f982990e3e 0x17c42df87e30bda) (w 0x1fc0ef80fb01f2 0x213c0e384e103c2 0xde0da828f0bde 0x12c428f84151181))))) (q (q (q (q (w 0xa6403f80370077 0x3e40f085ed0bba 0x71c27081df01f6 0x6d414785ef109e) (w 0x146c21e871e806f 0x15d41e086b1079e 0x1f1407b80370d4a 0x142c28484e103be)) (q (w 0x17bc3f1884f038e 0xa3c2f685dd0ffe 0xf9c36886df036a 0x1abc3c5879e806f) (w 0xa3c2f7884f038e 0xe7436c41418dbe 0x221c5378099012a 0x172218fc1c70a36))) (q (q (w 0x171418e8415033e 0x3ec2c480f90db2 0x36c0e384e103be 0x25401d809901ba) (w 0x13840ef80f901f6 0x22a06dc5dd038e 0x162430185eb070e 0x17142e540dd8532)) (q (w 0x1ac2033c06701b2 0x34407040d98aea 0x10fc06d80dd00ce 0x163c01d871f0a6e) (w 0x17cc14c8099012a 0x1f8c2f685dd0b5e 0x77c07d80f903c2 0x17bc42781c709c2)))) (q (q (q (w 0x8c2033c1b5051e 0xec20a80c5818a 0x364033807f03f2 0x1f1407c80fb063e) (w 0x50427081df03c2 0x1fc442787e3006e 0xa3c2f685ef0bba 0x71c36f8299036a)) (q (w 0x15fc355403787ce 0x19e2bf87ce8077 0x22342e280f90829 0x34406985ed11f6) (w 0x2774042807f038e 0x1f4446b851b09c2 0x71c2ba857f0f7a 0xdc01d806709c2))) (q (q (w 0xde1f386df0532 0x197c2aa84890e3d 0x20642e885db0fe2 0x146c27081c703c2) (w 0xf04454403b89fa 0x138438f843d11f6 0xf42de40d18a36 0x1fc444388c30eba)) (q (w 0x34432f865511d2 0x1c6c01d807f010a 0x1c8428d806909fa 0x1a542ba857f0e4e) (w 0x8a414c80370e4a 0x71c36f850b0a12 0x3787ce 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421967749017621098016838501415330152333316),(1,7181353014),(2,138554573168781),(3,421969742839352174943318742096617521856516),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,119860593524764),(14,10920940888539839766533),(18,6789194545579406041221),(20,108314244595845),(21,73753182877616450571665549),(22,140202431144134),(27,77682782190751090492293175),(32,1468220762757849127),(34,9187519004480523124904),(35,122060220211335),(39,122060220252295),(41,140202162569399),(44,1040432680335081607),(50,16979255381),(51,1157563659410440304),(52,314474553079777614694311190581),(54,1491011),(59,1153060609002537147),(60,619043772456578825932416442551),(64,63477898215840277688793395428265017382),(67,1080956277666685031),(69,3099179116718851145732),(75,1396163716931960851),(78,9408979020804317946018),(96,11363739317949035880468),(98,1032478867289171909012273487901),(99,8855473082259047522356),(101,1761415),(103,11437661439067005837365),(110,2535563671855190644012429787316228),(111,1211526577771626540),(113,828762946816958515),(114,1139511872942579848),(115,12148088979),(116,11437373174605322534943),(117,4464580473187998277652),(118,13872496543863466238055),(126,51177630760659505729110241412768743430),(132,1062977068563013765),(134,810742502202318980),(142,262474118076930293647676858374),(149,2072825),(151,819750800968704134),(152,1035923583082487942),(153,1035927981732978822),(155,71946858883413538964472055771764768809),(163,77078171684472096365379704),(164,14020097521899197530172),(175,37480722203630075017445420),(176,36574359943354026920640541),(177,1769972931565568044),(181,299617156655956188533417549841),(184,108203399286036679835312166),(186,945894393560867997995703713830),(187,102266259734690),(196,6247437775173062303560509300318228),(197,104465954168995),(200,38387859407305049750601759),(201,13577312602188096593959),(202,108210298305266000844955695),(204,11437512780695877312527),(205,38385793119740276307787798),(206,11363739315200122454036),(207,128452426897000134244352014),(224,93096623248316213114609684),(238,1387141674136010772),(241,36574286156377732552253471),(242,136905640345652),(245,846777897163456660),(246,139103053660244),(250,855785096552554646),(252,1396149973036613654),(256,11437512780696078565398),(257,2576175538829575279709225532833823),(267,103366375415977),(271,1121530463204597929),(274,15503909011),(286,1099002567986733211),(287,11363757332347545362452),(288,287221736446443471758726397972),(294,14020088509750529450013),(298,860289795288826018),(301,262463237855265752723526688774),(322,1144013269855019029),(329,314474553079777614144354091056),(332,67),(333,342311506039324676),(334,11363716799951167463444),(335,1121523315238158504),(336,139104395952316),(337,887298196832829572),(338,896305396087570564),(339,950348591616016516),(340,124804368744580),(342,89464975227449398050234376),(348,11437445232199360462895),(349,108202919607636518030991401),(356,122060220784775),(358,1035945575865442438),(368,15053020595190753755202),(369,76775681921134051743604901),(370,923326993851793540),(372,13577312602189103489072),(373,932334193106534532),(375,1099008066618687525),(376,986377388634980484),(377,33853944816841031409844268),(378,119860593524899),(380,933444573054567718107344601165),(381,15385120549605124513812),(383,114852565098911131373248581),(386,1076480171736342663),(388,9445818464106941358256),(392,38387859407305049750503455),(394,314471832295536067992506245140),(395,140204712902846),(397,9002961468658854166676),(401,4612208498112744398893),(403,1035883995092918293),(415,36574359997420315548655654),(418,64987068543702455215636612),(422,119861130453138),(423,140204712976591),(430,569517405619501529370367164550),(435,1148536116573946006),(439,7261870196599025378302320429162534),(442,5192928280801204129447879286063238),(446,13245334237813953413158),(475,140204713058524),(478,77380587638373575728373922),(488,129757942939812),(491,421971238626495623837783361260723659489286),(497,1144032512986611838),(498,108206203191135883687157798),(499,1157563659410939956),(500,127557309087879),(501,314471832996512338944708681748),(502,9187550532977523703934),(518,122060489285782),(526,140752388325583),(536,1085495069048955078),(538,132506654916804),(539,16980517040),(540,100617462005910),(541,92366560567345),(545,9445818463007429730480),(546,12080816263),(554,9445872513900345000109),(555,16712007863),(557,1135039063399170220),(564,277332120402588641210264829996),(565,8560329705973257527431),(571,77380144848956864553672879),(574,1144046262788341966),(575,77380661434356521609183406),(576,1144046262788145326),(577,1144045712428351662),(583,63477898215840277688793395428265082942),(586,128452537784660947901095977),(591,309519165997544756919495245870),(594,2039991),(596,1396180210076278806),(598,4807223265279966923562076994928678),(607,1148538315932745878),(609,93091568047714663261249556),(611,1153060608667254963),(614,139653412757623),(619,828762948898160788),(637,139650191532151),(646,139104933019880),(647,1153058409375260853),(648,140754200461495),(651,127005875314835),(661,1148555905367113890),(663,1144052860663316666),(676,1153060608667254972),(677,9335178535359059959996),(678,1148536116574019782),(681,14093884498194371297374),(684,1720444884026638398),(685,4685968442362645954608),(687,127557107744904),(700,139104932995304),(705,11437373174605322436639),(706,1139543212715466916),(707,1769950938648330244),(708,1787965337157812228),(709,14093884498192089227295),(710,11806425149670295044137),(712,73753182904654541010337960),(713,7748447747163028619411),(714,126035128903311657187844116),(715,3514653),(716,11843318661460032880688),(717,127557309071529),(718,1071984270166646959),(719,136901613322292),(720,77380587593335930254500013),(722,3252503),(723,1135008823070654518),(724,3416349),(725,140754200461543),(726,2535563671855448907461402672087084),(728,1153060609002856636),(729,1044953324808372359),(730,5172588922931881048809895034667170),(731,136353804632183),(732,9445872508952140120269),(733,140203907670214),(735,3449129),(736,3481897),(737,3547433),(739,14499618272979467206722),(740,1783483730447679532),(741,1819512527466643500),(742,1842030525603495980),(743,14942340130748496445506),(745,57730487823990608393289748),(746,3121461),(748,15790975927630359339028),(749,3547445),(750,3383607),(752,3137847),(755,115759001155155279460483110),(756,1139543212849692880),(762,3547457),(763,14093884498194169970750),(764,9445881521099398504667),(766,4259615217133407037068699517697311712884391967),(767,277331515939624790701357154348),(768,1441214007528112145),(770,134705074331846),(771,756685010740740136),(772,80273342496852),(773,80273342496832),(774,1535763211222482992),(775,3514709),(776,1085495067438268552),(777,3514711),(778,9445881516150925017299),(781,1134987379439861884),(782,1143994578694602878),(783,5192928280801425499380663983726754),(784,4686035980413466746918),(785,3449191),(786,3481959),(788,14093884498193834369118),(789,14020088509751603462195),(790,1098981675520778292),(791,1080944183911415920),(792,2271904730338006202848682145497134),(793,963850593599782998),(794,981902380337037398),(795,1148557009375117366),(796,3481969),(797,819735405523927094),(798,9002839869819446468756),(799,124826092412252981700476978),(800,1035908187637710950),(801,810728206269186100),(804,3121529),(805,118209849516195),(808,80273342496784),(809,9445872477612233072813),(811,1080990362527146048),(812,115457101795695841048535087),(813,314474553374993101358482817084),(814,13872514559911377379369),(816,3137857),(817,36574359997418663731232816),(820,132506722009224),(824,1441221704109490207),(825,26296534901074886576562205),(829,1441187619047645213),(830,122060220457095),(834,11363433064927097757716),(840,1724945185656176744),(846,15237582609869884022815),(847,16175128711),(852,9445881521099398504638),(857,15503941847),(863,140204713124072),(864,80273342496798),(869,140203907670182),(874,11437553330685045162015),(878,15973802199),(879,138542827675701),(880,16980582641),(882,1117012568181407864),(883,140204713033943),(884,16174350469),(885,130857387352233),(887,210560839303228),(891,108203214782563847118413862),(892,945851176566060885467527635054),(893,887309742778802308),(894,122060220588179),(896,1040433780048076967),(898,100617462079638),(900,12685050031),(906,4612068860133399461917),(911,14020088513050138124341),(918,140204713058511),(919,1116993323036344440),(924,1157564204535644212),(930,8560329705974398263431),(931,981897982156111924),(936,70126220825223339737153670),(941,119860593524820),(942,115457101795695841719599151),(947,1153060608398819533),(953,1878069769794920477),(954,99515802632276),(955,1153054011731804365),(956,8523395679379461947524),(957,1144046262788145329),(958,12282404997),(959,35665710025607360463233046),(960,77075810226508334890238102),(961,8818588628804915822788),(962,36574359997418663731249212),(964,1116972980930379896),(965,11363577191111095369757),(966,1157564204669861942),(967,4686036011203080994878),(968,968375087236792486),(972,1099010816069132484),(979,76171329727821077353693380),(985,105015844151461),(991,1148522920622260386),(993,1139514621721690274),(994,1711506404651393084),(995,633902378470018916152197423266),(997,77075810226509984157679766),(1004,1441187618913443871),(1005,8855473083358559150134),(1006,14093884498194169839678),(1007,77078356138423475190014114),(1008,7261870196598804012851693875413014),(1009,3416445),(1010,14093884498193834369086),(1011,1153061708313116883),(1012,12483518613),(1013,11437512784544503603222),(1014,9372026980360896495785),(1015,1148557009912430812),(1016,3383679),(1017,140753663410396),(1018,14430101654),(1019,141303955292224),(1020,828761847171686451),(1021,8043748802220791185540),(1022,9445831971603865337940),(1023,11437445230550093045801),(1024,12950091770787864870978),(1025,9408979025203170083004),(1026,7261652348470038079608838326902822),(1027,101712879058984),(1028,623995531137845708197954158756),(1029,111225640025578959729721392),(1030,11400551742402673942569),(1031,140754199969961),(1032,3416405),(1033,15636889640),(1034,1044962122311327910),(1035,16174915748),(1036,314471831225602389870454898708),(1037,19647332235247981995261972),(1038,127008023134391),(1039,16980582584),(1040,9445881522748867313852),(1041,14899929223),(1042,14093884496543291547703),(1043,140202162176135),(1044,4686035992508765700127),(1045,9371765736939972976680),(1046,132506722025608),(1047,102763159193687218027266068),(1048,2629943),(1049,1855518784765788208),(1050,139102919516314),(1051,14631444615),(1052,139104663568436),(1053,16711590057),(1054,968383332164452484),(1055,134704604430486),(1056,132504440086664),(1057,1085468676608786567),(1058,855785096552300691),(1059,139654620700759),(1060,101708449873960),(1061,127557107761288),(1062,633901773896676362166604251298),(1063,3416373),(1065,140202162667718),(1066,9445872508950931939516),(1067,981897982156128310),(1068,628946084066479763372562038950),(1069,1035947774888738918),(1070,1040455773166313638),(1071,127555698237603),(1072,3449209),(1073,3088705),(1074,14020088505352482988085),(1075,36574359997418663731249200),(1076,16174842025),(1077,3383655),(1078,981897982156013608),(1079,139104396099816),(1080,950360688727212182),(1081,1080983771162443888),(1082,950362887817699492),(1083,1153060607727632589),(1084,1144045712428294318),(1085,16711999671),(1086,38388006967746290789105712),(1087,83021986971678),(1088,101166009729078),(1089,170978420703292),(1090,11400650854583918886972),(1091,11437553318590417379350),(1092,139105000104156),(1093,1715937986401435752),(1094,4685765761687045423142),(1095,1099005867595538637),(1096,136901613486132),(1097,136901613240372),(1098,136901613486134),(1099,11400659830442998251558),(1100,122060220711095),(1101,3121473),(1102,38388006981251042357264444),(1103,114852638899398224623665181),(1104,855786745887121574),(1105,114362498449541),(1106,9003029041896664555698),(1107,10921215642752396894246),(1109,1153061709319880926),(1110,38387896201690914952200230),(1111,17114800359),(1112,139100369002658),(1113,14130777986341454708796),(1114,11363716799950899028004),(1115,15385147574505182167100),(1116,11474446838078146199614),(1117,11437553318590417354790),(1118,1139544861714432205),(1119,9335151503865355395219),(1120,11437512784544503603238),(1121,11437553318590417379366),(1122,933445176853336168330711982121),(1123,132506654990502),(1124,552159645380695914853813379110),(1125,14020097521899533074524),(1126,1134975280180764713),(1127,5132053807939250390002940544860292),(1128,14020097521899197399100),(1129,140204444647656),(1130,118211594469559),(1131,35061247124809994111172628),(1132,9445818464106941382829),(1133,37783433390988081605623868),(1134,8191322743814277611670),(1135,38388006967726499579748405),(1136,9003029041897000100018),(1137,122060220809351),(1138,134155922120837),(1139,9002857885867559002276),(1140,3547447),(1141,2150098845719558045365482201071620),(1142,756673461237555240),(1143,16174858409),(1144,1098979476296196244),(1145,16980582631),(1146,1153061707239112815),(1147,1153061709319880894),(1148,93696104744499372399837215),(1149,35061247124809994111172644),(1150,1441187618913329169),(1151,68723772203061),(1152,16712007861),(1153,828761849185075333),(1154,287228385649131817761157406740),(1155,2398355982998929981462),(1156,8855473082259450224692),(1157,14093884496544566927454),(1158,1099010815800656077),(1159,17047216301),(1160,127558852591782),(1161,136904701427878),(1162,1085469776657326242),(1164,118210789040275),(1166,1144046262788087982),(1167,141304357945456),(1168,1400686012485501032),(1169,136905574113464),(1170,69521167673649961752740008),(1171,569516195697485668369336287366),(1172,1144052858179518559),(1173,886403456061535570322036416582),(1174,114852565098911130903347229),(1176,16711999672),(1177,17181909223),(1179,16912425077),(1180,105014636109975),(1181,1153060609606951100),(1182,1080990362929848404),(1183,1044962122310688903),(1184,1022420481855627428),(1185,1022418282630906004),(1186,120410953269398),(1187,140202162569366),(1188,14093884496542821785631),(1189,76775792385399871753076884),(1190,141303418421312),(1191,1076461478293684399),(1192,77380661434325732129390767),(1193,945882908765622199109221318703),(1194,314470925933343356385992605744),(1195,111225861386506744799698991),(1196,1044962121102721159),(1197,140202162667670),(1198,828762946816958503),(1199,1148555358832025663),(1200,131945757810729),(1201,38388006850642804872568861),(1202,309521584181342487388512305181),(1203,623994323909180582197724250245),(1204,1121496922663714940),(1205,299617157098894247123717963793),(1208,11806479192864413949969),(1209,1441290423586070558),(1210,1135007166018068534),(1211,77380661380303427791585442),(1212,1135033556780195901),(1213,112713230516357),(1214,1130537662727880868),(1216,16712081592),(1217,14093884496544566927422),(1218,14093884496545103724606),(1219,16980582583),(1220,2040049),(1221,98964435640381),(1222,522466313918402277334697787524),(1223,1153054010657964239),(1224,9002857885867424759941),(1225,1153061709319749822),(1226,138003139313814),(1227,1441214007528095785),(1228,1139538264241578153),(1229,119860593524800),(1230,8892375605650314879142),(1231,14020088509750529499195),(1232,14093884496544902029359),(1233,136905372795064),(1234,1148557009375576286),(1235,76171329727821077353431204),(1236,15938558905564990767164),(1237,14093884494345342009395),(1238,93696104699460627078701094),(1239,108203214755541699262603271),(1240,11437841578103627202598),(1241,77380661380308928101482672),(1243,1148554259388268664),(1244,1148550411634622679),(1245,108312969494662),(1246,1139532215585505332),(1247,134702322122836),(1248,118207567093831),(1249,118203875909655),(1250,14093884494345342009403),(1251,7708078258235267946324730235494450),(1253,15839076485),(1254,16711999657),(1255,118211594346631),(1257,1139543212446990500),(1258,15237582613718174720022),(1259,15237582629114894598206),(1260,60150848751903525773131908),(1261,122060219670551),(1262,38388006981251042357248055),(1264,14093884496544365264951),(1266,108202698242201285109932073),(1267,11474257655553352679453),(1268,11437373174605322559519),(1269,127008492937366),(1271,127557309087877),(1272,89464348038150891925479460),(1273,77380661420845722727334094),(1274,1396198901773951014),(1275,1144052860663341242),(1276,122060220588167),(1278,1148554810553671912),(1279,1144046262788169902),(1280,93696104915636158038458375),(1281,115457101755155197461012511),(1282,77380587633871627314897093),(1283,2097401),(1286,9335178535360469500124),(1288,9445818460806795862192),(1289,17114800312),(1290,122060220809399),(1291,968382783885336742),(1292,950348591616041092),(1293,2039992),(1294,14093884491596093440062),(1295,2039989),(1297,9003096603038974386349),(1299,1139547610358267958),(1300,1153054011597586608),(1301,14631444613),(1302,1143983580289343509),(1303,1153061709319626942),(1304,1153060609606779068),(1305,1032478869355378396349382189109),(1306,127558516908165),(1307,2089209),(1308,1116958682648027177),(1309,136349240860792),(1310,132506655146191),(1311,38388006981247194066567197),(1314,1148545463832297679),(1315,8855247895680609230900),(1316,9445881521099398504670),(1317,8855473075661977755750),(1318,1441187618577842207),(1319,1153060609606951132),(1320,1153061708514320574),(1321,9445881522748867059900),(1322,9445872508951737245872),(1323,114362497958021),(1325,93091568137790504300855325),(1326,73753182904654541010378920),(1327,101166412382356),(1328,16712106153),(1330,118211594543254),(1331,105016045502636),(1332,140204444647665),(1333,35665710034617308832743446),(1334,1441187619047546897),(1335,14093884498192558989367),(1336,1400655222267109407),(1337,2576153250165031468994611160416276),(1338,11363577191111229612061),(1339,16711999669),(1340,1148545463831945391),(1341,140752254009439),(1343,89464680079540369936924708),(1346,77380144857966262831538351),(1347,14430101639),(1348,1974405),(1349,1067480668995952776),(1350,11806488200064943972400),(1354,13960265861),(1356,35061247124806145618976788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613037,get4 s2613037 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613037 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee284850b11a5 0xec13a82730da5 0x1c543a44037806e 0x15fc3a981b50077) (w 0xdc38786990eae 0xde1f382210452 0x852068c08911ad 0x13409740d38152)) (q (w 0x14ea06cc3f307e2 0x2241c681e10baa 0x32206dc25f09c2 0xd845188071046a) (w 0xe442928347106a 0xb3405e82d680e3 0xf0c1e383c51286 0x115426a82670782))) (q (q (w 0x149417685470a86 0x1fa406481d3001e 0x151c22a823504ce 0xe44275837b0a4a) (w 0x1e8c3f68718801f 0xc443a583fd0806 0x1ccc3d780891032 0x5bc11982631326)) (q (w 0x90c03287a909b6 0xa5c20185988193 0x32413388b10e32 0x150c22a8243087a) (w 0x3c1bf84c50a8e 0x1a8c36287a90372 0xcbc29280710de2 0xe441df833d00ca)))) (q (q (q (w 0x3c0388760801f 0x1c4340400f80ca 0x1eaa007c065001e 0x3c0328a0700e2) (w 0x71c4f38886801f 0x9440c840718eaa 0x107c3fe82668193 0xe4422a85470f3a)) (q (w 0x100c24a40e18a4a 0x22c414b87170be6 0x1d7c13381b90283 0x38412186ed0cfe) (w 0x1e6c197837f046a 0xefc19e8455001e 0xe442a1843d0a8e 0x1bac3ca40e18a4a))) (q (q (w 0xff43a489ff0e2e 0x58433989930806 0x1e6c398870914ce 0x6e40a086a109ea) (w 0x281c3c9879d0ebe 0x90c21e80e1068e 0x14942a3854308aa 0x1bb4361867f065e)) (q (w 0xe441df833d0f36 0x18a007c4eb001e 0x13410a406381be 0x3861d1800e81bf) (w 0x50639880650e65 0x1072118c2bd06bd 0x5c42aa4235874e 0xc7e27887ae84cf))))) (q (q (q (q (w 0xa9a118c3a70461 0x8c44fc86fd13de 0xdee1d38331057a 0x216c15187fb0869) (w 0x4c00b800d10e6 0x18d4032875a86ff 0xd7c26783f88743 0xf16267835e8787)) (q (w 0xf1e26d84dd0e61 0xfe64ca883f0a85 0x14f220ac4af0c55 0xfc220ec5390956) (w 0xa8a22ac479058e 0x3f2243c0ad0156 0x20c425440fd8882 0x123613a889d0522))) (q (q (w 0x8440d181d50515 0xea418b44958426 0x16ec02686ca862f 0x75c055807a8a13) (w 0x134c1af450b8692 0xa94153835e8a3f 0x14ee1cb878e8a73 0x18ec30581e30d81)) (q (w 0x1d2c03287488a7b 0x16661b487608b1f 0x177443084a90a0d 0x1a82254c5ed0be2) (w 0x275c2f645a384b2 0x16f620383d28b5f 0x14422e2c253051d 0x6d4149451189ce)))) (q (q (q (w 0xbbe17781dc8527 0x17ae07880f507e9 0x1d1a2f9c6f10582 0x18ea301c3af075a) (w 0x2404321864b0c42 0x1c1c00a800b0022 0x2232310c4250af2 0x1884110863b038e)) (q (w 0x15e4321870704a6 0x117c31784251202 0x1886008800b002a 0x27f426082890ac9) (w 0x5cc0b684250ae6 0x1afc27389a6884b 0x15ce07a80ef02ce 0x10961108425083e))) (q (q (w 0x3cc0b384e91011 0x286a315c17301de 0x45c3104425884a 0x181c022863b0c82) (w 0x2c00a82290442 0x1c2c50d80f50022 0x54305845d084a 0x1ffa212c0110016)) (q (w 0x190427e82751172 0x181c02286430c76 0x286c11482270442 0x5430580f50a36) (w 0x188621280110016 0x1bfc4c183ff02e1 0x1894335841f0af2 0x45c3ff85e311d2)))))) (q (q (q (q (q (w 0x11427e82750c82 0x89c11086430c76 0x1394530860701ea 0x286c00a80110016) (w 0x182c38586210e0e 0x1094008800b002a 0x107c4fe8572808b 0x116022842589ce)) (q (w 0x3bc0b381c302a9 0x556210816d01e2 0x14c42738407134d 0x59e07a80ef02ce) (w 0x18ec110828b0315 0x5b4008800b002a 0x1943ba418b82e6 0x13a411381f10c56))) (q (q (w 0x1bc4077801101e6 0x125c2d541c3808a 0x10641e780f107e6 0x13a607a84e701de) (w 0x1c2c0e381171119 0x29844fe863b0c0e 0x440058015094a 0xf3c223870704a6)) (q (w 0x3d427380ef0832 0x190c30584e90c82 0x2c00887030386 0x8a40aa4419802a) (w 0x2020aac4190e06 0x178c47486250cd6 0x181c08b87ff07fe 0x117c0c5827502aa)))) (q (q (q (w 0x70c321860b0a9e 0x1bfc00a800b0022 0x11437884ff0832 0x109430e40458e06) (w 0x2c00a8703008a 0x1afc42c40458022 0x59c38384071226 0x1c0c20c80450dea)) (q (w 0x1160b680f501e2 0x192a040c4470b09 0x87432541558432 0x62e348855482cf) (w 0x70e26c851b09e2 0x4400580150c11 0x1096400839e8833 0x17cc274c3690c11))) (q (q (w 0x4400580150812 0xda437645738dea 0xaf44674579808a 0x1616008800b002a) (w 0x442b984010a79 0x90c26d800b002a 0x7c411186070a7b 0x106407780f303e6)) (q (w 0x4400586db008a 0x2ec31645ab802a 0x1ad229ec4190a7a 0x106426d863b03c6) (w 0x4400580150c16 0x1b5c111862d0486 0x217a29ec6db0a7a 0xfec20086d70446))))) (q (q (q (q (w 0x1884277853c8c43 0x16aa29ec5730db6 0x11436d853d09de 0x15e431986db02aa) (w 0x55600880150016 0x9ac27982530f09 0x100407980f101a6 0x4400581670c0e)) (q (w 0x114c1ea4167802a 0x3d407782af0a7b 0xd1c17a40ef89d6 0x3bc27582bd0b0a) (w 0xbd41d7828a81eb 0x3d41b18365068e 0x1c1c0b9816d01de 0x182c20c84db02ce))) (q (q (w 0x3c406980a90ae6 0x54005863301e6 0x94434940ef8022 0x3d63c5869281e7) (w 0x18ec30587d90d69 0x2c022857901de 0x59e0aa80150022 0x59c2f7884f01e9)) (q (w 0x18ec0e384190c16 0x2c022857901de 0x3cc0aa80150022 0x2c00a860b02aa) (w 0x9ec4e2400b8022 0xf8402083de8023 0xfcc469891c8083 0x11627384071226)))) (q (q (q (w 0x3be00583a90a71 0x3ce0e3825314d5 0x17b414a81b90ca1 0x24c054863b13aa) (w 0x187415382a506c6 0x14e41cb800b01de 0x21fc1b140f58016 0x3bc30e80f504f2)) (q (w 0xd5400582a7054a 0xfc40d4848081df 0x3bc4cd40f587ea 0x2c17282f105d6) (w 0x554274863482ab 0x2c17882e505d6 0x107c27387a682cf 0xaa424281670dca))) (q (q (w 0xb9417582a305e2 0x186a0b3c5310016 0xbac0aa81670742 0x59e00582f105ca) (w 0x5b603284df0fa5 0x154a0b9c571001d 0x18ca13dc2e908c2 0x18ca145c08d011e)) (q (w 0x18ca172c0a1014a 0x59a174c05500b6 0x5c20cc873001a 0x265a230c337106e) (w 0x10c2274c41d1136 0x45c1004431858e 0x154e0da8a7e8403 0x15ce270825311f5))))))) (q (q (q (q (q (q (w 0xd922bcc1b50b89 0x297a195c3290656 0x110420e45858446 0x6d4331426184c2) (w 0x110612c8296883b 0xefa2d5c3a30819 0x16f22e2c3350afe 0x10d22dec4e70782)) (q (w 0xf041f644358582 0x29bc18e855487db 0x1fc01e87f101ba 0x29ac1c785ed0046) (w 0x2774148857311ae 0x13f428d81c7111a 0x37612c84e104ea 0x1ee2305c9310f71))) (q (q (w 0x22453946219246 0x18ae27186af0dbe 0xd8a316c5771365 0xaf400646418146) (w 0x22fc380464b8ff6 0x1d144cc885d0c86 0x31c27583c111ca 0x1432328c3fb148e)) (q (w 0x504328873d1072 0xd92286c3fb090a 0xe9c1df80b70642 0xffc37b88ba8d27) (w 0x1a9e22f84f9022e 0x108428288070a25 0x199c31186a70e1a 0x9d43f2866b11d2)))) (q (q (q (w 0x1d04395857b0e7e 0x281c2bf873b0aea 0x129439446b589ce 0xf9c49846b58d6a) (w 0x281c2bd86b50e6a 0x1ad6330882487cf 0x2272360c0b70fe9 0x28c32146c984f2)) (q (w 0x4ac39f46d9814e 0x23a4311836e8ddb 0xcd419d87468c47 0x2b405586428de7) (w 0x1bde4f786428deb 0x29a237fc27910f9 0x188c333470189ce 0x188e27e85550cd6))) (q (q (w 0x1c0e20d83391421 0xd82383c4490f31 0x222c46546038c06 0x1cde19e80c68e17) (w 0x1cc43a7c3690e65 0xcc435987468eeb 0x13644c581e28f33 0xc843f3854c8f7b)) (q (w 0x9d44f04321864a 0x21ac3f8848e8fd3 0x13c432d448f88be 0x1074424465b89b2) (w 0x10742118926883b 0x192c19b82b105b6 0x2a40b3834700ba 0x1ef439486fd142a))))) (q (q (q (q (w 0x13cc12c84d90db6 0x1ccc1d482c30e6a 0x1d0220ec6b906d2 0x96420e87ed8cb6) (w 0x22cc314441d871a 0x226402983970e82 0x107435c87bd0e52 0x1ccc1c6825909b2)) (q (w 0x1fb220ec73506d2 0x1ae43de872900a6 0xda4399841d0582 0x166a20ec259071a) (w 0x26bc500459b8852 0x50421b86508c53 0x1fb629886ed0e7a 0x297420083c10e69))) (q (q (w 0x3823fdc3fb0e1a 0x23ba39cc1410e72 0x22241c986db0c96 0x2454293850d0e72) (w 0x1b6c27584470ff6 0x1bb439e81410ca2 0x26f2286c7ed0a62 0x19460a088890fea)) (q (w 0x272c48a86d90a4e 0x1ce622381410db6 0x5043288a890db1 0x13ac39c8a5d0992) (w 0x194621b841b088e 0x1ce622e86dd1211 0x8243a888e502cd 0x12fc26a804900e6)))) (q (q (q (w 0x11e445e8747068e 0x1b741e0840907ea 0x194439d84eb0582 0xf7a039c5230282) (w 0x25ac33b4209856e 0xf1c279831704d6 0x1cf40a080730e6a 0x1cec28685310dda)) (q (w 0xfd2039c72b0ca2 0xb041e084090352 0x1ae223ec47d0902 0x1cc3a0850d0622) (w 0x14c4376873d078e 0x194439d86770372 0xc3450240738e56 0xd6e262835b05aa))) (q (q (w 0x269225fc05d1431 0x10c2286c473075e 0x1bcc1df4431880a 0x5044de83a902e6) (w 0x2ac108456f8ade 0xe9c3a3465183ae 0x25740ba47478746 0x13640a44175943a)) (q (w 0x1d4629489f28293 0x159c42681ab1155 0x6ac24047ed8a46 0x1fee11487248903) (w 0x5441fa82d10b79 0x52e1e0841f0296 0x54605280a10c11 0x956119818504a9)))))) (q (q (q (q (q (w 0xc7a015c02b0625 0xb1423542d1908e 0xc7e1a588a48627 0x8143df848107e5) (w 0x16f60e7807903de 0x73c0f782070b25 0x16740d58214840f 0x24342de459d8252)) (q (w 0x8541948233002e 0x13bc0e783c107ea 0xd242658169002a 0x16f61a5807500de) (w 0x73c119820503dd 0x116c51e8016840b 0x1ff61e983cf061a 0x1e40fa826303ce))) (q (q (w 0x132c0b484ef0782 0x1e61a580750692 0x1e410285bd07e5 0x1e627783c100de) (w 0xca448e890d002d 0x14ac29683f507e6 0xf040e7807909aa 0x5a40b7801509de)) (q (w 0x7d40f487fc82df 0x8ec0b7820700d6 0x8f429382370a5a 0xf040b4807909aa) (w 0x1d7a03cc4ef039e 0x2340f9416f8b46 0x5dc08383cf031e 0x13bc0e783c10252)))) (q (q (q (w 0x12020f3c079002a 0x7a42b083cf0896 0x85410884d502ee 0x73c035806f0b3a) (w 0xca403c801509de 0xf040f383f307ea 0xf3c0c781f280d7 0x5a037c4ef020e)) (q (w 0xefa0c7c8bd0a4a 0xb9c1bb87a7059e 0x63c2c0852f13ee 0x167410d807509aa) (w 0x5dc53c899d129e 0xfcc194806b00de 0x5403c81e707ea 0x5627781cf0782))) (q (q (w 0x18ca035c3c10625 0x54035860900ca 0x1e61b4878880eb 0x1d61e08a3500e9) (w 0x4b40c7ca350549 0xf041f983f101e2 0xc4c4dd40f1802a 0xb9c22d87a7079e)) (q (w 0xf0429584d5069a 0x1d400a84ef039e 0xa8a03ac0f108da 0x1bc1e9802f0626) (w 0x13bc0e783c1020e 0x143c03c406f802a 0xa8c07a83cd092e 0xa9417586090c66))))) (q (q (q (q (w 0x5427783c100d6 0x28d4037807501e2 0x12c0c7406b8782 0x1ac094859d07ea) (w 0x2c00a81cf0782 0x1d62778a2280d7 0x11aa03cc1670c5d 0x11bc22d40f18596)) (q (w 0x7cc1e7800d04c6 0xa8c01789bb056a 0xb4a017c4ef0782 0x42c0aa862f0932) (w 0x238401783d3079a 0x17ac094806f02ee 0x13bc0e783f507e2 0xf0403580f1002a))) (q (q (w 0x14f200ac06b0582 0x13bc085800d056a 0x41c13281f2805f 0xe6c2ad406b89de) (w 0x18f43c0894a80df 0x102400a40f1839e 0x1c5c0328718802b 0x1cc43a7873c8253)) (q (w 0x1e7403287aa82ab 0xc741b6863082cf 0x26142aa81970912 0x193c2fa84f1051e) (w 0x14c43e286450fe2 0x234428d871f0606 0x191c3f184d904a6 0x65e0ea87b2831f)))) (q (q (q (w 0xa8c03c840f05ad 0xce416d41e7854a 0x12ac49088ba83d3 0xfb2102c4f10972) (w 0x68c2954207880e 0x190a0d1c62d1492 0x5f429a421b8692 0x23420bec257051e)) (q (w 0x9d412c828f1136 0x5b626d816c846f 0x292a11dc50505a1 0x2a41724087810e) (w 0x5ce1d28172847b 0x1902132c4eb1179 0x13f400842cf8692 0xb461d783208023))) (q (q (w 0xef2034c8df00d1 0xcdc3cc42e58016 0xbae217846885cf 0x2720a3c4ef028d) (w 0x13cc19f409d8836 0xc8627b84a88627 0xdfa022c3c10089 0x13e424742f585ea)) (q (w 0x3c647880f0867f 0xd6a1a6c5010c51 0x138407e435b8996 0xdde15782da81fb) (w 0x18b21bfc8e503cd 0x1641bf43bd867a 0x1c9420187ce86ff 0x1f3c1fe87b887db)))))))) (q (q (q (q (q (q (q (w 0x11a62258a2887eb 0x17e2235c2af0e0d 0x25da237c5770a52 0x1efc45044818f7e) (w 0x125e00587be891f 0x132429581a107e5 0x1acc15782f48343 0x12141ec84350862)) (q (w 0xa9c46a863a85eb 0xdb429b4431854a 0x16643af44358a3a 0x4f2254c76b0933) (w 0xacc1e944d5935a 0x102440a450f8812 0x1943ca451d8782 0xcdc1df45258f46))) (q (q (w 0x1be13c806e8a57 0x1f5c12881b90335 0x66e2ba87f700ce 0x1db435786df01a1) (w 0x203c39240d1838e 0x1cfc27180d08a5b 0x1d5c3cf82751076 0x1fdc3eb842b043e)) (q (w 0x139c392852d0aea 0x10ae0e388d6843f 0x188210fc7fb043d 0x177411380670d4e) (w 0x9e453685ed10d6 0x281c3fb85750fae 0x1df44b4452d843e 0x1b44345852d0eae)))) (q (q (q (w 0x24a2296c6ed03ca 0x9e43ab862b0152 0x1abc368868b0336 0x19c0da85750fae) (w 0x24c10f8a070fee 0x9d4068419b8a5a 0x1fdc2ba87d709c6 0x12943ab40d1940e)) (q (w 0x1bc3d640d181a2 0x1ee4368867d08be 0x23c30d812d076a 0x73c0788211011a) (w 0x19c0da85750fae 0x66c10f8a070fee 0x344376822703ca 0x21ac353860a825b))) (q (q (w 0x6d414a85ed0bba 0x1bb4113821f00ce 0x4b43ab827501a2 0x281c2ba87d70fee) (w 0x1fdc49940678f3e 0x23a443587e081a3 0x240a096c64f0c8a 0x54c0c2826903a2)) (q (w 0x66e047810103d6 0x43c1218a7103f1 0x23c080819b03d6 0x66e3b6875704e6) (w 0x17b42ee87f903f9 0x13dc0f58243051a 0x1c940d9810b04e6 0x1eb405487570336))))) (q (q (q (q (w 0x1b44345809306d2 0x29b20cdc08f0eda 0x1f4a0e8c50710c6 0x186a0f2c06706d2) (w 0x67210fc08f011a 0x67626e88b504b6 0xb4a113c1e50f3d 0x1eb212dc2af0672)) (q (w 0x10043dc822705ea 0x186a134c72507da 0x276219cc0a70146 0xfb60e7808f011a) (w 0xb0c081887506c5 0x23c04683390c36 0x88c3cf81e50f5a 0x7ac080833886c7))) (q (q (w 0x7943d683630b0a 0xce2080c2230f3e 0x1eb411185850336 0x7ae030879f03ca) (w 0x1d5c26d81e30ed9 0x23430d82c3068a 0x90c04783390446 0x1eb441d87d30202)) (q (w 0xfd4368879f03ca 0x164420883b0fa6 0x186c16180610446 0x7943d6808f011a) (w 0x1f4c0f581030f3e 0x131418d40599076 0x7ae013861a8203 0xc6e051834912b5)))) (q (q (q (w 0x11c1a481eb0201 0x287c3e9404786c2 0x1f5c46683108203 0x87a1a2c76d03d7) (w 0x1e7c0f287ad0586 0x87c02380be843f 0x7943d683a9128e 0x2d40cd40478f3e)) (q (w 0x1e7c0f287ad0672 0x1c941a280470202 0x164134879f09b6 0x136c0f540478202) (w 0x11c368419b8da2 0x7cc2e188a6808f 0x45c15d82330c4e 0x1ee422e84750512))) (q (q (w 0x247c52487e70ace 0xadc0d9896b0f9e 0x251c34584cb09a6 0x66c26d83a912b6) (w 0x1eb402c872504d2 0x40427b879f03ca 0x2ec3b686d104e6 0x11c10c85a7016e)) (q (w 0x13dc0e8404789de 0x543d1405984e6 0x1cf41d487748203 0x23640d1419b87ce) (w 0x11b423785690de6 0x180a0d1c5770db6 0xb0c18d86d9054e 0x166c4778733055e)))))) (q (q (q (q (q (w 0x2a24398870d06d2 0x68c39a87370802 0xf9c39e86db07f6 0x74613587848347) (w 0x1ca450a84cb0ace 0x1cc39f898b0f7a 0xf9c39e83c70d72 0x11020f5c5770752)) (q (w 0x72c535421f8372 0xe3411b4233848e 0xe344ee424789be 0xacc02f82da84d3) (w 0xb9c48c86f680bf 0xb1c1d388988513 0xce620e8696858f 0xbd439d8a470e56))) (q (q (w 0x4d41f3873d0e62 0x1cf43ba80730e7e 0x9405f434587ce 0x1254165864300b6) (w 0x7dc42480a9142e 0xd1438681250a2e 0x552012c3e702aa 0x102414442cb87ce)) (q (w 0xa2616580090582 0xa2437a86db0ef1 0xb2c01283a90596 0x13cc0d181ea804b) (w 0xf9c39e80250e6a 0x17d4536867683d7 0x1c3420085070c9e 0xf9c39e84db09e6)))) (q (q (q (w 0xa4434428984f2 0x1b6c144821d131a 0x7ac3a080250e6a 0x7ae05483610dfa) (w 0x432144c0730e7d 0xabc54482e310d2 0x1d1c1a2c41b102e 0x55401281eb0752)) (q (w 0xce439d41eb87ce 0x1cf401281eb018e 0x13ac3f6402587ce 0x1ae4012828883d7) (w 0x1472012c72b0e62 0x14342b74339821e 0x68c3de873f0282 0xf9c39e819b0d72))) (q (q (w 0x9a20cdc0250e52 0x1cc41e382891316 0x66c3a080250e52 0x1a5c1f3873d0e56) (w 0x23144ed81f88337 0x23a413a81170802 0x1b9c0a041a38c9e 0xd8e3c187768283)) (q (w 0xf1e27b827312d5 0x241a176c2ed0ea1 0x1ef413980c70672 0x1cec01287290372) (w 0x1ae41f3873d0336 0xa2433b82cb0e56 0xca44de81ea8673 0xea436d85710282))))) (q (q (q (q (w 0x31a0a0c7410596 0x50439f841d0582 0x1cec1f3873d0e56 0x1a5c16587310336) (w 0xea419c809306ca 0x1ce20a0c7410596 0x1cf43ba81410336 0x86c11841eb87ce)) (q (w 0x1d1417380f500be 0xf0439883690e66 0xf9c39e83fb148e 0x17e0a0854f0336) (w 0x3d60e182810d71 0x7ac144814100be 0xf9c39e80250e52 0x242406380f480bf))) (q (q (w 0x66c012872900be 0x50414483e70e7a 0x17c160815480bf 0x3d439f405f87ce) (w 0x2424012872900e6 0x66c02f80c70282 0x7d2012c3e70e7a 0x40202fc77d047a)) (q (w 0x1ce3d585b709e6 0x44447485c309a9 0x15a412a84a2818f 0x18d41d58473066a) (w 0x111c49d83910726 0x3d629186f11112 0x306044825f0181 0x902080c31907bd)))) (q (q (q (w 0x50604481c704a2 0x5561c883930c69 0x18d20cdc2fd05fd 0x188a0f5c3a50756) (w 0x81613a8117040a 0x1d61e0840500e9 0x3c210dc57d10ed 0x22a118c4c50432)) (q (w 0x29ac01180950132 0x5600a80248117 0x1eb2120c92b1215 0xeb41764227844e) (w 0xb2e032879a8513 0x119c08c8195033d 0x103208cc27f0332 0xe344424195875a))) (q (q (w 0x30626e80c104be 0x66605680ab00f1 0x5220cfc3a90901 0xb044f7427f9116) (w 0x13cc3d142e7881e 0xda43d042fd89ea 0x1a8218cc7af05ff 0x1d6a19cc6a306d2)) (q (w 0xb4a1efc63506d2 0x2b40558487054a 0x5c15182d2815b 0x2b42d5864b0026) (w 0xe8c3f940ad86f6 0xf9e20785f286f7 0xfd63d183690f29 0x5240bfc17f03b9))))))) (q (q (q (q (q (q (w 0xfa4097414984ba 0x364022891d13fe 0x15d42bf84070782 0xdc3a140459266) (w 0x163a06cc9311266 0x36606c89cd053e 0x36218fc31f002d 0x15ec07040d990f6)) (q (w 0xad615a800c87d3 0x1e220ec4b90e3d 0x110600586fb108a 0x1a8a20ec41d03c1) (w 0x27fa243c6a100ca 0x1dba24ac2d90936 0x3640e381e104a6 0x1dbc4f486d28937))) (q (q (w 0x137c24d85d10bba 0x943d7806503ca 0x29dc14280d914ee 0x52c0908494850b) (w 0x281c50d829f0a3a 0xa1420982c1040e 0x52e3d080d903ee 0x8ca103c253047d)) (q (w 0xc1416c423384da 0x1e211fc2d707ee 0x5742ff4285814e 0x71c09b415d8c62) (w 0xc0c18e815c826f 0x576537855506da 0xe8214fc9010049 0x34009801701de)))) (q (q (q (w 0x57438f40ef8726 0x197c33588d10f8a 0x1b427e851b026e 0x576270825303ee) (w 0x1de20a5c8af0295 0xdc4994285850a 0x1a6a182c8f31262 0x5942c8843d01b6)) (q (w 0x71c0ed81f7008a 0x101c1e084e701b2 0x1164e683050ebe 0x116022851b0295) (w 0xc14022859f1261 0x1d7a022c30501a2 0x3663b080d180ca 0x36e14280a30ef1))) (q (q (w 0x25620a5c27502b9 0x14c40a5415d927e 0xa162b687ec8297 0xb5a182ca2b13dd) (w 0x1c921b6c2c5127e 0x12411f43a191da 0x127c31840438086 0x236c21a87e90606)) (q (w 0x1fc44ea87e30f8a 0x29ac2f685ef095e 0x1b4148848d0466 0x9d428d84fd03ee) (w 0x8fe1d087108467 0xe863b082590d45 0x101e00b80130831 0xc7a122c24511ad))))) (q (q (q (q (w 0x9cc07941d983b2 0xc7e1c6875e81e7 0x235a209c1a510f1 0x154a20cc1c704ea) (w 0x234c3934435822e 0x4260c38108891b 0xbb224ac57b0e49 0x22aa176c045074a)) (q (w 0x126e1d7854d0652 0x1c5a26ac9910049 0xc1228bc71906d2 0xda438c452d8d66) (w 0xef620783bc8a5f 0x1c4434a823f04d1 0x14f639184db0a62 0x1c9421b84130bd1))) (q (q (w 0x104e19e854f0a7a 0x104c12d894510d9 0x2a2430380a30fea 0x21c1b487190196) (w 0x1c5c26d850707f6 0x78a12dc4fd0e46 0x1c9426c8711047e 0x14f61d385c48827)) (q (w 0x159210dc33b0435 0xd722a6c475150a 0x285446e8365009a 0x13842ca435d8152) (w 0x74e0e980248aa7 0x124a2adc4c112f9 0x92231c4631342 0x7d401241f183e2)))) (q (q (q (w 0x7be0f7802483eb 0x920f9c1f30049 0x76c048449389de 0x23604680248123) (w 0x92047c08f0049 0x88c01244ed89da 0x86610c80248447 0x920e7c1cf0049)) (q (w 0x40c012426384c6 0x41e08380248207 0x8aa085c10b0049 0x76c086422b83b6) (w 0x13be4738024821b 0x922b0c6530049 0x1f1c012456f8f86 0x16163e580248b03))) (q (q (w 0x922c8c9410049 0x1f7c0124595937e 0x164e2c980248b33 0x9226bc4d70049) (w 0x76c22240e781ce 0x166e3828024888b 0x1c222cec77d0049 0x10e4012459f83b6)) (q (w 0x85e10b80248873 0x920a3c1470049 0x76c533409d813a 0x39607280248b4f) (w 0x92078c0f10049 0x76c015402f805e 0x1ae03580248057 0x920edc1db0689)))))) (q (q (q (q (q (w 0xfb40124047808e 0x17e02f8024868b 0x92039c0730049 0x8c4012428b8516) (w 0x9603a80248463 0x1d63ce80450f29 0x296a079c09b01e5 0xf0428743ed838e)) (q (w 0x1f7418e84248a1f 0x9ea18ec51b0aaa 0x193431c86450fe2 0x32626e80c884f7) (w 0x1b12212c25909d1 0x17ba274c6c300ca 0x11822dec9970aa6 0xdcc06644618662))) (q (q (w 0x17ae1c6879c86e7 0x15aa0b8c4b102e1 0x11e420b83c31272 0x133c2658365148a) (w 0x14da1afc2c106be 0x7d21e1c25909be 0x1f8c20e44178432 0x10c220ec4e1109e)) (q (w 0x154c32344318016 0x146c2fe44798a0e 0x161e2c386168aa7 0x322f9c6911439) (w 0x1ba401388170b56 0xe441c9864a8bf3 0x180e370879c8bfb 0x21ac0fd84bb13c9)))) (q (q (q (w 0x1826327864511d2 0x792305c6b51519 0xa0c35e41e580ca 0x2dc0f8427784ee) (w 0x147e302851f06ca 0x8c650a80a90461 0x181626f825f1259 0x1b8c32586111335)) (q (w 0x8640e789248c23 0x45c28086088c37 0x9ac47a82ba8c13 0x1886322860910d6) (w 0x7fa313c3390d59 0xf3204cc1150132 0x45615784490836 0x29aa1e6c4e51005))) (q (q (w 0x1a8a224c1c704a2 0x258437f462984a2 0x18ae36287a90f5e 0xdf625c837d02e1) (w 0x5c2317c2750c46 0x178e2f186230c4a 0x189613a88c308be 0x18c63ec883111f1)) (q (w 0x188e08b82750c45 0x15d42bf862b0f59 0x1c643b08a070af6 0x29843d580450f46) (w 0x1b12315c7ab09ce 0x167411e463b84e6 0x45c2f187fe8c7b 0x6d421b87a88bc7))))) (q (q (q (q (w 0x1ebc3d68311035a 0x41c20085850742 0x5411e84ef0f46 0x136c24986f10b3a) (w 0x1906121862b0f26 0x7ba321c1b30d01 0x1a7c145863303a6 0x10043d487a31512)) (q (w 0x17c443085070806 0x124c2828073052a 0x7be315879309b6 0x19040f782730e95) (w 0xe843d641ef8486 0x39607382e901ca 0x39438c864303dd 0x210c3d440e58d8a))) (q (q (w 0x2fc3d1828b07fa 0x1cc378866306fe 0x1e4c26d84930a0a 0xba408180e50c56) (w 0x7d43a541ef81ce 0xfec3c2826b04e6 0x1cc0f781ad02b6 0x18ac3c984db0a0a)) (q (w 0x39c174810301ca 0x135c05741ef8d8a 0xc8414741f58516 0x1d2c0d683fb04e6) (w 0x124052815302ae 0x1b140f7809303ea 0x18ac08180e705d2 0x1a7c3d1404981ca)))) (q (q (q (w 0xc8420184010f52 0x21fc13982910c56 0x2bc004c0930012 0x39402487190e96) (w 0x2414581f103a6 0x1c6407284930e96 0x1f6443f40098092 0x1d2c07280090216)) (q (w 0x8cc3d640af8c7a 0x1fa41ce845d0bd2 0x1b2c19e87af0c16 0xfec20181390f52) (w 0x2bc2f683210fe2 0x43c08881170f46 0x1cc0fe81f90972 0x1c64072862b0a0a))) (q (q (w 0x21fc13980930092 0x18f43a580090216 0x42c43f82731106 0x39431e874b0012) (w 0x39432182968013 0x3a057c0490e32 0x164c3d683790afa 0x18d43d7834b048e)) (q (w 0x4ec08788c70d96 0x6cc02881f101ee 0x1a0435180bf03a6 0x2a24235828b0c66) (w 0x10043d487a30d3e 0x21842df85070806 0x141403980af0be2 0x18ac3c984db0926))))))))) (q (q (q (q (q (q (q (q (w 0x2600480490e32 0x141c32785f511f9 0x1a04315879309b6 0x1d2c00a87a30802) (w 0x39402487190012 0x1d84315850500e6 0xfc0e6809e8013 0x100430488bb03f2)) (q (w 0x172417585a5022e 0x3e13a864f11d2 0xa92024c4b90a69 0x1ce16d82d300ae) (w 0x14ca025c04b01bd 0x1efc2b2409f89b2 0x14fc23b856e815f 0x3962bb8a5081bf))) (q (q (w 0xefa073c4dd0985 0x26c224413988c2 0x9e4377413b84e6 0xe3434a41ef8b16) (w 0x3b627c80ec83eb 0x19143f88a030d6d 0x3b638b84db01da 0x6c42488181051d)) (q (w 0x17d430086748363 0x8844158a1d0cd6 0x1c4407687231436 0x262439040ed8a9e) (w 0x2b2145c0ed0467 0xd24387861b03b6 0x2a24430860704b6 0xfec333833d0196)))) (q (q (q (w 0x153c36b878f0fba 0x1c8c38b83690e32 0x2b413c86b6815b 0x9e42d78670815b) (w 0x90c28c86b705d3 0x13ac22382a1141a 0xf6414580ad0e4a 0x1c44076872109f2)) (q (w 0x15c41d487ec815b 0x1b5c09480ed89d6 0xa2e1c683c28253 0x1fca175c3a90a55) (w 0x8d4436434b8752 0xf64175834b0512 0x1a5410f8674846b 0x17d4144c7250e22))) (q (q (w 0x1c9426f85070c9e 0x1c8404384f30e2e 0x8d42ba87230aee 0xf6405687270252) (w 0x8d651b87228253 0x1c9c094871906d2 0x22d2056c717015a 0x14bc391412982f6)) (q (w 0x181a0bdc717008a 0x32c11286b3060a 0x5ec175c2c10812 0x5c2056c0ad0e36) (w 0x117c27c84630326 0x18e432287f110d6 0x7d438b417b8c9a 0xa0e14186b68327))))) (q (q (q (q (w 0xb861cc839d05c1 0x8b414185cd0d6e 0x1c7422f82f90fca 0x60432287f10e26) (w 0x1f8c465851b0a6e 0x1c5c26d85070c8e 0x6b4188422d89f2 0x70c19e845d0942)) (q (w 0x1c4438b84db04f2 0xb7c30c839e8387 0x1c74179816305ba 0x1f8c388899f06aa) (w 0x196438b84db0c8e 0x1c8420d87110386 0x232c0c0843d045a 0x2b428d81930a6e))) (q (q (w 0x19143f886470fc6 0x13e438b84db0a0e 0x1020c0c2eb0e36 0x15540b184b50bf6) (w 0x1fca020c4f9138a 0x57c4ab41638afa 0x9e40d8804102f6 0x1fc4435864f0bea)) (q (w 0x117c32686390c8a 0xe740b187210e22 0x60439286b70732 0xe5c389871d0a0e) (w 0x1c6c27c8355015a 0x57e38b84db05d6 0x1c9411f81f51139 0x2b41cb827902c6)))) (q (q (q (w 0xbac043871709b6 0x57e35b815f0e22 0x1c4403484a50e1d 0xbac38d8495100e) (w 0x281c4c487211436 0x12320afc15f0e46 0x223c3254163883e 0xf4c01382d705b6)) (q (w 0xacc1a384cf098a 0x202c4af8294804f 0x5ee390832f0876 0xa24229802b005d) (w 0xacc26782bd0c96 0x193431c817b0e42 0xfec283864f0bea 0x106c279871709b6))) (q (q (w 0x58c39186d7004e 0x1c442658347098a 0xbac38d815f0e4e 0x5ec45180ad072e) (w 0x193c32685f50c72 0x9c1fd841b0a0e 0x2b41cb86d70566 0x136c26587110e4e)) (q (w 0x58c39184f30e2e 0xbac38d815f098a 0x9c41182a6804f 0x2b41cb86d70692) (w 0x141c3748086804f 0x181c02e871709b6 0xbac38d84f30146 0xe5c01388e306c2)))))) (q (q (q (q (q (w 0x7140f9402b815a 0x23a414881fd0486 0x23c015864f0bea 0x1a5422484930216) (w 0x285435b870f04e6 0x1c6c27980a30c0e 0x24c471871105d6 0x2b41cb802706c2)) (q (w 0x1c8c2738162804f 0x145c013c15f004e 0xe6c35b402b846a 0x1c640158727005f) (w 0x792013c0ad004e 0xf43f5402b92c6 0x107c14f403d9182 0x1f8c11f88d0815b))) (q (q (w 0x9c1c0890b0cca 0x11438d84df00ca 0x139c20f848d0a36 0x1c5c0f283690e46) (w 0x139c20f848d005e 0x8cc38b83690e46 0xbe38b83690e46 0x4ac50380370e21)) (q (w 0x192412d415f9436 0xbac013838111a2 0x1c8c26d802f0e32 0xeec01341638e2e) (w 0x17e40c1810c82f7 0xfec04383d11452 0x191c187830b0a0e 0x8642d58773072a)))) (q (q (q (w 0x136c34a80270152 0x57c39184f30e2e 0x1b0439282eb0e36 0x104a0c0c02f0e32) (w 0x181c54486b7010e 0xbac0b187270636 0x1c8c01787190196 0x21e11f872502be)) (q (w 0x5ec04381810e1d 0x9c1d8835c82bf 0x58e017871905d6 0x57c0b180870e1d) (w 0x28c54a8606810f 0x17f443683310fea 0x9c36b83930722 0x21c01787190196))) (q (q (w 0x1e2c2ea8604804f 0x183c1a984bd096e 0x5cc09c402f8bb2 0x3ba043c3a90ae2) (w 0xe4c42a40ef8722 0x1ebc03287a08273 0x1b94022885a82bf 0x5ee1d186e482c7)) (q (w 0x4ea0c0c63b0529 0x167c2a3413b8a06 0x9a0c9c52308fe 0x85c01341b18dd6) (w 0x7d626c89648387 0x1d2a0c7c275031d 0x214a10bc74906d2 0xbec2f7422d8582))))) (q (q (q (q (w 0x19fc03286808467 0x150406f8154846b 0x40c01340df8de2 0x8fe282862a8207) (w 0x96e29185710a85 0x1492017c089005d 0x26ac46b4283947a 0x37c3f8845d0112)) (q (w 0x19c41fd85ed0bd2 0x136c362819104f2 0x1d841dc86a30f26 0x15f407a823b0f5e) (w 0x37e121823f0f56 0x136c0c883fb10dd 0x1fc42aa845d0f26 0x9e412186710bda))) (q (q (w 0x293c28c87af0ec2 0x15f407a823b01be 0x37e362823f0f56 0xa2600482190e95) (w 0x128c1fd845d0315 0x1004141418b894e 0x9e40c581ad0622 0xb9426d80270d8a)) (q (w 0x1e4c2648519066a 0x37c150893b02aa 0x3d422387af0476 0x8fc3d587610afa) (w 0x5560ad802681bf 0x56e04681d303e1 0x28c28f89bb05a9 0xf9c03c418b814e)))) (q (q (q (w 0x2a42cd41e783ce 0x12bc25c88b683e3 0xa0e1488a6b0bde 0x80e1ff81170405) (w 0x181202ac055004d 0x1084013429f8a36 0x55e0ab80268543 0x79e1aa822503cd)) (q (w 0xb564dc82c10789 0xb7605482190b09 0x1a0434483690cfd 0xcf420d85e885bf) (w 0x4e62be813885cb 0xbae1d683af080d 0xa8a17cc493079d 0x10a401342a38016))) (q (q (w 0xc2e19e846085f7 0xbb20f5c3a903d5 0x11451342ed8aea 0xcbe27b87ea861f) (w 0xa12198c3af06bd 0x8641a2428589ca 0x17e10c805e868b 0x3d20cfc577033d)) (q (w 0x138c1f640f58ae2 0x36e00580da8697 0xbca01ec4f70079 0x10b42ff42f3885a) (w 0x4b6280812c86bb 0x9fa1afc4f10e15 0x94c20e427f89e2 0x816200820486f3))))))) (q (q (q (q (q (q (w 0x9021bfc51b12a5 0x140c079424189f2 0xe7e27885f281e7 0x462000c0fb0001) (w 0x97c01740fb89f2 0x7dc4408780805f 0x8a40134119839e 0x9a1d7c5150453)) (q (w 0x6f401343b1884e 0xee62058026837b 0x9a1ddc423004d 0x50c01343c38822) (w 0x6ee0dd80268287 0x9a0a2c145004d 0x16c013406180c2 0x87610e802680b7))) (q (q (w 0x9a0a6c14d004d 0x484013411f823e 0x49e09380268243 0x9a092c125004d) (w 0x41401340ff81fe 0x53e0a78026820b 0x9a091c123004d 0x54c01342238446)) (q (w 0x9e0ac802682a7 0x4c2097c135025d 0x4d40864131826a 0x56609a81be821b) (w 0x154a09ac1350455 0x106c03c41bf89f2 0xb4e18582d28457 0xf1627382290a25)))) (q (q (q (w 0xbc415282a305a5 0x18416b422b8456 0xb4e0d3812e8547 0x268a16bc00b0455) (w 0xfc2178c2290762 0x1e4236800b054a 0x1e41e1861d0552 0xaa60308026854b)) (q (w 0xec610e806102ad 0xb5a1e7c21d0f21 0xfbc44c43e78246 0x1143b143ed8ad6) (w 0x6f40dd817687e3 0x41415989668817 0x18417d82d88823 0x5ee1d3817a8827))) (q (q (w 0x1eba106c1230419 0xb5a13fc7ad04fe 0x8241b2441d80aa 0x15540498397096a) (w 0x23a4140832f073e 0x19143f8886b0c9e 0x117c27884dd0a0e 0x5744f782d68413)) (q (w 0x10241e0847d064a 0x4c20aec2c10dba 0x75c328820f050e 0x18402b82d7044a) (w 0xa1e05480bf00ba 0xc9632583330825 0xf12210c2730855 0x16c20e43c58542))))) (q (q (q (q (w 0x61368000883b 0x10d2211c4dd08f1 0x7ec04b82b90002 0x17442eb85dd0b82) (w 0x608b81c70a02 0x944044838d0845 0x281c35f8036812f 0x15aa15cc41f1436)) (q (w 0x279422e84bb1362 0x14042ee886b0576 0x49c1fb42bb822e 0xbec52a42c5858a) (w 0x576112815c87ef 0x1be41cb810f1009 0x117c43587f102ea 0xb8e171810c82eb))) (q (q (w 0x2a440e812510e1 0x7140734423843a 0xabc20d81e8884f 0x28744e0833e83d3) (w 0x254475433f8fe2 0xebe15083ae8853 0x17b2215c2a108ad 0x69c098442d867e)) (q (w 0x75c0558651041e 0x55409981568157 0x8440cb80268267 0x47c0bb41978426) (w 0x1e043df81d50426 0x75608184d6834f 0x2442109c24b0539 0x55a125c1250772)))) (q (q (q (w 0x48c02a8197832e 0xffc08b8624853b 0x15bc183854c886b 0x148c2268a530a86) (w 0xd1c50a430789da 0x11b4162443b875a 0x4844ce42c585f6 0xbec22141218786)) (q (w 0x23a408b836e8887 0xdbe322886b0c9e 0x13c25f8a5705ad 0x5c16b404f8692) (w 0xe44006c00d0026 0x14341db80178726 0xe4e1d3898e8723 0x120a118c3450461))) (q (q (w 0xbec221849d0376 0x16840ac84a2868b 0xb4402741598906 0x1b9c00b832d0936) (w 0x2c04385fd0752 0x21e2d889d2809f 0xbec22581bd094d 0x2a2406582d685a3)) (q (w 0x103405b8132865b 0x26ec15883950876 0x184161883d0cd2 0xcf41d482fb0826) (w 0xc6c19640b78636 0x103620287768587 0x18b40d0c8d90341 0x1f9c1b3443b88da)))))) (q (q (q (q (q (w 0x7e415b845d0126 0xea408b862106de 0x128a1b3c64f11d2 0x1ffa221c33b08a2) (w 0x97c1a544478502 0x114620d84688893 0x61e0c3818d02a9 0x3c20c6c1d70839)) (q (w 0xf9a050c0a1011a 0x2840788439011e 0x124c0ea80b10446 0xc1c00640b1843a) (w 0x26111800881e3 0x134c0eac1d1041d 0x137410e80a9142a 0x113400643078752))) (q (q (w 0x10e606f822687cf 0x143422780170a91 0x8e441a444f8aee 0x113c23a800d02ee) (w 0xc5c373850d0272 0x159c29483de8473 0x1d5a227c57701ca 0x5c3f644578c6e)) (q (w 0x192c167822a88c3 0x3fc1e882af0566 0x13e2b8804e859f 0x143400b44638d5e) (w 0x11d636f830688d3 0x11d43ab8a7508c5 0x13cc283864f0bb6 0x118e02784dd0f72)))) (q (q (q (w 0x1d3434c84f3012d 0x1f42e9820e88eb 0xc1c14384d30966 0x137410e80a9142a) (w 0xd3407e43078752 0x219425a83270d56 0x176c3f1886b0a6e 0x193c323864511d2)) (q (w 0x141c04b808306a2 0x11d427b81c701d6 0x13742318253060e 0x2cc0c340838532) (w 0xc2c19b845b0b56 0xacc08282db07a2 0xfec065822b0822 0x18418d804f0106))) (q (q (w 0x11a405b40838016 0x2ce1d485770fe6 0xb6a041c00b0106 0x1dcc34d40b79026) (w 0x1db4283864701d7 0x13cc0598657009e 0x2c26e80830ec6 0x39c07182908107)) (q (w 0xa1c350807d04a2 0x176c2fa821d0152 0x9443ec86c28167 0x1374283864f0bea) (w 0x193c05987490d42 0xff43af84dd0a0e 0x20c3ca84f30f36 0x1d7c12886a08167))))) (q (q (q (q (w 0xa7422582ce81c7 0x8740548195034e 0xbcc1bc40fd85f6 0x3f43a442138426) (w 0xc9400640fd8016 0x9cc5358093032a 0x38c03081e90d86 0x2c05980fd038e)) (q (w 0x20c3ca84f30ebe 0x9ac4a8847e8107 0x189c3c5867b038a 0x176c2fa8505043a) (w 0x29d419c40b38ae2 0x193c2ed80b3042e 0x2ce17e84dd0a0e 0x38e11380970671))) (q (q (w 0x38a059c2fd0166 0xbf4059836901be 0x189c1c0802e8167 0x7a415581eb077e) (w 0x137428280610cd2 0x3d41138577067a 0xfec1fe87a906d2 0x20c1fa83690166)) (q (w 0x1e6a059c0830932 0xf7c11a81b907ee 0x198c13581ad145e 0x5cc31382510cf6) (w 0x193c2fa85050ae2 0x19fa071c4dd0a0e 0x141c32785f5043e 0xf2c0aa40f589ba)))) (q (q (q (w 0x19a40b081ad094e 0x1e6c19e82fb0aee 0x141410e862701ea 0xbf4071879f00c2) (w 0x1d244f486c281c7 0x141c32788e901c6 0x20c3c982fd09ba 0x7b2071c0b30ebe)) (q (w 0x3d61db85e908e6 0x102c0a78143091d 0xe941ef8703102e 0xb4424b848101ca) (w 0x1b0a07ec33d0aee 0x1e7c07e874901e6 0xff43cd833d01ea 0x1e543c980e307f6))) (q (q (w 0x2c04180b30ebe 0x2ce1b480088107 0x4ca071c23100a5 0xeec05881030196) (w 0x38a07ac22300c2 0x3d2071c00b0752 0x20c05980f58106 0x14941fe87a881fb)) (q (w 0x6ec0aa414380ca 0x5cc49b83c6829f 0xb6418586c305be 0x40c0ab8133009a) (w 0x3d43af85050776 0x88c030879507fa 0x1e6c07e87490106 0x3d604180b101fa)))))))) (q (q (q (q (q (q (q (w 0x1360ab804d0265 0xbec19e84130206 0x20c111806101ea 0x1d32041c0830162) (w 0x1b32058c4f309ee 0x87446e40f584e6 0xacc0f340fd8152 0xb041dc80610546)) (q (w 0x101a093c51d024e 0x18401683311096 0x16d20ddc2c10772 0xec40138183092e) (w 0x4941dc8061043a 0xd2402182a6838b 0xb041168947060a 0x9941ef40438d66))) (q (q (w 0x1e2c19c41ed82e6 0x136c21086c4843f 0x94c0e2821706d2 0xf0452281ed044e) (w 0x20c00583b90086 0x7b4044833883db 0x2c04183b90086 0x14141dc80430952)) (q (w 0x320f6c0830016 0x10ec22a822b8676 0x15dc1d48a490992 0x6f4221422d88de) (w 0x13242b180af03d6 0xf0c236812507e6 0xee402140af8aee 0x5dc0ec82a48463)))) (q (q (q (w 0x11ac2878121148a 0xf0401281030926 0x48616283c30a9e 0x7661d4857108c1) (w 0x15c4276834f08c1 0x2c11842658752 0x2ca143c0830463 0x3c2059c28703da)) (q (w 0x482078c5770e5a 0x6ec04141218016 0x20c00581c48377 0x5cc3b3800c838b) (w 0x15c43af834f01de 0x20c1dc80b30f36 0x714079874883db 0x7b43cf82870f26))) (q (q (w 0x1d7c05986c30166 0x4ec35040f38166 0x1d7c36181c50e92 0x3cc1e1822d0f26) (w 0x3ce05980830016 0x150c1858a8b07bd 0x13b41a780ef02e6 0x1e6c07985710a46)) (q (w 0x2cc03080830772 0x40c17c41ed8376 0x5bc141843d0782 0x26c13981ed0f3e) (w 0x6ec3c983b90d86 0x1d2427b80f30106 0x2cc3af80b3038a 0x2ce04180f30242))))) (q (q (q (q (w 0xd9426582b70575 0x6a409840f386c2 0x12e025856b042a 0x486100809301e5) (w 0x9ac2c682510d49 0x132c269804b0ec6 0xea40298a150152 0x1d8c53a86a48353)) (q (w 0x6ee3da81a90e9a 0x71613586290b19 0x15220f6c5711326 0x1174248843d0b3e) (w 0x15c40da847f11ee 0x10040f683ab01de 0x1d843d480b307ea 0x2cc3b087a9038a))) (q (q (w 0x7b60278756838b 0x1db2100c1b50529 0x12c1358201009e 0x14c05484cb09a6) (w 0xea405981ed142a 0x1a6c12989968403 0x191c05982010ee6 0x13cc283864f0bea)) (q (w 0x806059840309b6 0x1ee42f787730d49 0x8043a6804f0352 0x4840dd41a98166) (w 0x19142fa88e90bb6 0x6a427b85070c9e 0xea405984db0806 0x191c3b986aa8353)))) (q (q (q (w 0x100402785070f9e 0x136c0d487b509e6 0x1dcc19c41a98166 0x17d41b481c5044e) (w 0x193431c86470c9e 0xbf41fa84010a0e 0x6a626d80b30352 0x4441978429026d)) (q (w 0x23a404c88f904e6 0x34a088c4f7038e 0x102402140d387da 0x10a0ddc1a90016) (w 0x96a021c00b07f6 0x5cc1ef84eb08a6 0xd3c1b4876101de 0xda410f876081df))) (q (q (w 0x17bc4cb41c58376 0x94c25981c5109e 0xda40778761044e 0x198c0d481bb0166) (w 0x94c0da840309b6 0xda40778761044e 0x3be0d481bb0166 0x3bc0d4c3690f51)) (q (w 0x38c0f640ef8376 0x7164ba89968377 0x198c3f184b10515 0x25d434c81c50bde) (w 0x14c40da840309b6 0x2cc07187430376 0x27d407941bb81de 0x9cc0fa86a5022e)))))) (q (q (q (q (q (w 0xe415641c589ee 0x17241f085890912 0x12ec0e684150036 0x4b40ff807904fa) (w 0x98404980a703f2 0x45c079838d049a 0x7143b187650d36 0x193c2e188e90532)) (q (w 0x191443586470fc6 0x136c20184f70a0e 0x174185818a8073 0x23c16086b313d6) (w 0x13c023803901b6 0xc6c07783a90166 0x9ac18b40398376 0x19bc35e8a6d12e6))) (q (q (w 0x141c32785f50072 0x100c26d81bb09ee 0x132c02540398166 0x12e1d4895b128e) (w 0x7e203cc0ef01c5 0xea4079809301ea 0x193c32288e9022e 0x136c3da84010a0e)) (q (w 0x25c434340f389ee 0x2c13287cf0d56 0x10c283864f0bea 0x1d4c27b80ef01e6) (w 0x136c059803900f2 0xa2201cc0390ed2 0x10e01c836901de 0x1e60e683430c7d)))) (q (q (q (w 0xda43b081b50301 0x141c32785f50072 0x2cc201804309ee 0xe601c81a909b6) (w 0x10e373832b03b1 0x15e413580d30095 0x131426980430f3e 0x2a450a875f0996)) (q (w 0xea43cd800b01c6 0x1de415a83d48097 0x1e5421e80f7058e 0x12c4279853503be) (w 0x1e7c32e82530966 0x10c42787e310c2 0x131426785ef0be2 0x285402584dd032a))) (q (q (w 0x1e6c00580e30152 0xea405980390e92 0x672021c0390ebe 0x193c2ed81c7018e) (w 0x12e27b84dd0a0e 0xf041b6847b025d 0xabc36e851d0812 0x6c08886c2818f)) (q (w 0x4843ca80db0ebe 0x19141d487710f2e 0x1374283864f11d2 0x2cc01c879b0806) (w 0x208200dc04309ee 0x15bc08b8507095a 0x9ac0d5879506de 0xc5c13281b508ba))))) (q (q (q (q (w 0x16542b8875f0dce 0x1e6c201800b0f3e 0x2cc02184f70072 0x16433f401b8036) (w 0x1364201875f0d86 0xe43cd80430036 0xf2c039401b8166 0x13bc26a85450792)) (q (w 0x73c10c80a10b02 0x5cc18585230ae2 0x26c19082948087 0x1654021874904e6) (w 0x6d436186a102c2 0x100c005879f0ebe 0x6c3c984f50f36 0x265a021c0b30072))) (q (q (w 0x197432785f502de 0x1e6c059875f09ea 0xe400d87930086 0x193c2fa82948037) (w 0x105a021c65d0073 0x130408a40598152 0x159c294800d0992 0x1ce07285770752)) (q (w 0x3be13580d38036 0x15a4157846d0f05 0x106c19e8577089e 0x60c08640f38036) (w 0x7ac40b870301eb 0x2cc544805f01e6 0x6c2bb836904d6 0xef420781a080bf)))) (q (q (q (w 0xcf42bb846d0d52 0x3bc02f874a81e7 0xe041df405f86d2 0xbdc24282f3013e) (w 0x1b4432387e30676 0x159c28c8529001a 0x3942bb83170752 0x1b1427b85070036)) (q (w 0x9ac139826d04e2 0x1ce0398760813f 0xda426d805f013e 0xfd202fc26b0036) (w 0x2c20080d301e6 0x25da04fc01b0166 0xa5a069c5770752 0x17d406f822704ae))) (q (q (w 0x17c0bc80d30ec2 0x6c1358369013e 0x3cc17e40ef8016 0x43600d800b0a0e) (w 0x34c08680ef0c9d 0x9ac04f805f02f2 0x17e26d801b0016 0x34e365850905a5)) (q (w 0x90c11c8a6d0d15 0xe4435740ef851e 0x218428384b30f16 0x3bc2f785f1109e) (w 0x17c26d801b0016 0x38c22b40ef8166 0xda421c801b01de 0x12c44e340ef8036))))))) (q (q (q (w 0x1f8c43085070966 0xa3c2f785f1109e 0x2c2088c4db04a6 0xe428380e305aa) (w 0x44426d801b0752 0x2362058c05f01de 0x1efc19e846d081e 0x2184283810d05fa)) (q (w 0x2c410b82950be2 0x15dc02f84db0016 0x13dc43340b18036 0x2c602f84db0162) (w 0x6c077c3910ed9 0x4460718742821b 0x43208ac4050459 0x13cc3b1410d81d6))) (w 0x434323850705aa 0x1d841d484db0222 0x4361b4801b0162 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6267544374017579297857590547357737),(1,7181353014),(2,138554573168781),(3,421969742839352174943318742096617521856516),(4,117653515960360),(5,163),(6,14631420108),(7,2311098319362081328184796555477713460535403047150168645662),(8,1720444884026351671),(9,119860593524871),(10,15503646772),(11,16980353230),(12,119860593524764),(13,17114726521),(14,10920940888539839766533),(18,132506654711860),(19,8560118009300832550952),(20,108314244595845),(21,4685864854623413854237),(22,140202431144134),(23,309520072064697645889489379357),(27,1157563659410939969),(28,207262304419888),(29,55010736771247720987230237),(30,11437526295343385714695),(32,4259929638372505564529667108835480893705797676),(33,309521584181328955148952010793),(34,2040039),(35,16912449588),(36,14020088509751603200051),(37,20106723629176317131498320186482860038),(38,574473698805677192465142054952),(39,140204713050327),(41,140202162569399),(42,9195020328),(44,118210252169268),(45,9195003944),(47,1148484431137726512),(48,1122344),(49,262466260059102798556430442500),(50,16979255381),(51,16913473660),(52,38388006967746290789048373),(53,1139508573870653492),(54,1491011),(55,4685968438514355142687),(56,5030488230267736517742854200860694),(57,1148550408882012224),(58,8053899348),(59,1153060609002537147),(60,1022575349041176426090508771347),(64,139104396042404),(65,140203168571432),(67,9445872508951737106596),(69,160627235399148843309524930660456449933333),(70,10000425012),(71,10000310324),(72,81923415244853),(75,309521584181288433747623321629),(76,93696104699460626541699079),(78,1148557009374953524),(79,140200484216937),(80,1098979476430282804),(85,69521167556555819269013545),(86,2039860),(87,77077913371508268000264232),(88,9408384470327092584496),(89,17113751592),(91,936856483759915048),(96,37783433413493434687594525),(98,1032478867289171909012273487901),(99,9408879927317052702761),(100,38387859353240412939870237),(101,1761415),(103,11437661439067005837365),(104,16979255360),(105,9408924972108479905833),(108,16980295744),(109,1080990919061856388),(110,38388006936200202005422109),(111,139104395903062),(112,140754468692183),(113,140202162446388),(114,140203907473598),(115,93091752515155400356765716),(116,11437373174605322534943),(117,1878069769795010613),(118,1148557007966101666),(119,1148550410560045120),(120,9408979020803378266164),(121,1148550411634327714),(122,797227852612673577),(125,8620910540316525224013882622099503),(126,999917327058518056),(127,11611185192),(128,886400735498763035597200941135),(129,11073388584),(130,11074052136),(131,11611185204),(132,1044942877569163397),(133,11074052148),(134,9408384470327092494384),(138,1148550411634532514),(140,9408668240540165390388),(142,262474118076930293647676858374),(143,100617059360808),(145,100616522227752),(146,127005875298344),(147,15503908904),(148,93091568025197764837515309),(149,2072825),(152,1035923583015108649),(153,574473698252265853157117050920),(154,1116994424627699753),(155,8782575547291691768124030245576745),(156,139104395829436),(157,3210026233041367851037),(160,287227781186231017645824933917),(161,76473413563726246045360213),(162,101716705206312),(163,9408956470914706243636),(164,940927521831035346569444827156),(165,314474553042879622396837797929),(166,128105521143848),(167,72846340749790158718566440),(168,100615448461396),(169,6789194543930004275240),(170,8560118009300698333224),(171,8560118003803140194344),(172,348491351847953545823378260834463079841833),(173,1098979475155214388),(174,139654084747479),(175,139654957023358),(177,981897982155620454),(179,139104865665144),(181,299617156655956188533417549841),(182,136347294294101),(183,8389296189),(184,13208422760010325221414),(186,68625756456078315395662742737931534439),(187,102266259734690),(189,1117015317564457080),(190,940931148534693700615275003949),(191,11363685274753373151252),(195,8744801627218558124072),(196,6247437775173062303560509300318228),(198,100617327550504),(199,7646782895130054670844387771473973),(200,38387859407305049750601759),(201,5192928284428424355194329615548469),(203,70124486763717618589302824),(204,1080982120351064196),(205,14020088513050675093573),(206,51177732271744540592822693277680771078),(207,9408924963311849930914),(209,7647018130938571280943393435738153),(211,77075810226505035684167720),(216,130857387352104),(222,132503030833192),(223,63473212974265539158703144723340951583),(224,93096623248316213114609684),(225,103366374359080),(226,37728467976235937890182885855769391041883717050399),(231,12282388532),(232,57730672530152915487694908),(233,12013690932),(234,30575956024762526500949625563968446524),(237,1144046811939971125),(238,1387141674136010772),(241,36574286156377732552253471),(242,8322211925),(243,1040449720550473860),(244,16174915720),(247,4686035992508765798431),(248,118209782341684),(249,9002857882567748780084),(250,37783396506504934418006045),(252,1396149973036613654),(257,314474553079777626238512078879),(258,38387859380282902230523945),(259,11363757335096324431892),(260,4361032538129263103672664084357151),(262,7010591510958326210600),(265,567642165837551512716315800057129845751828),(267,117659958976566),(268,12416639028),(269,139104395968717),(270,12416639016),(273,12415565864),(274,15503909011),(275,16913186940),(276,16711622696),(277,132505782591694),(278,9408924972660920344738),(280,140203236450344),(281,11843345687452890603540),(282,16980295696),(283,314474553190408538990240464925),(285,139652339015799),(286,100615448461398),(287,16711860310),(288,945894393560867997995703713862),(290,35061247124809444355358740),(291,38388006841624609830600733),(293,127006882062376),(298,105016045478050),(305,139100906020916),(307,7748766872050815134043690043424806),(308,314474553190377013793184473117),(315,8523341871),(317,933445177628180507861923258416),(319,5152356025789320103266586926432316),(322,9408979025201693687970),(324,117653515976756),(325,14020088513048594620445),(329,314474553079777614144354091049),(332,67),(333,342311506039324676),(334,8560118013148049498152),(335,14020097521897116704797),(336,16712015912),(340,1044936280432230440),(346,119860593467525),(348,17114800193),(349,8377266591294229977744454587965481),(353,17114734807),(355,127008023109815),(356,122060220784775),(357,139104327958615),(358,1035945575865442438),(363,9798992004),(366,9408807852128613974068),(367,16644751376),(368,123315119551120690450546719),(369,5152328796552643804226143910273065),(370,16980517102),(371,1085494518219407493),(372,38387896309794898866307103),(373,1148549861341847756),(374,140204444614875),(375,762644817382671865780378181652),(376,16712081448),(378,16175128791),(381,16175145000),(383,139646433435735),(388,9445818464106941358256),(389,1786065),(391,139104931856438),(392,38387859407305049750503455),(393,4464634542225271103526),(394,314471832295536067992506245140),(396,139652339056761),(397,17114521747),(398,519972560685220444057103921903401056059422),(399,68725718384669),(401,4612208498112744398893),(403,1035883995092918293),(406,16174997650),(408,140203236450511),(412,14362288156),(415,1022603457747123634779745738814),(418,5192925804921273132636621099343912),(421,11363577188362450542621),(429,633901772900421572850433499272),(430,33853944744784538091667500),(431,38388007003782237519675484),(433,633898146455071677933359308996),(435,62645062229637099490468697114445013033),(441,14832582811),(442,5192928280801204129447879286063238),(443,127557309145224),(445,1153054010523738327),(446,314473948506191866878059012134),(447,945882908765635709908103430191),(456,140204713058519),(457,1153054010523705551),(463,314473344264683521396938883134),(464,117656133484605),(471,17181909032),(476,15638257704),(477,1908776),(481,132506789404712),(482,2039848),(486,1148557009912299708),(487,968374537145335848),(488,129757942939812),(491,421971238626495623837783361260723659489286),(497,1144032512986611838),(498,108206203191135883687157798),(499,1139543212782469326),(500,139104932815063),(501,314471832996512338944708681748),(504,16710942784),(506,126458199482470),(508,77380587570808036982833302),(518,1153054011731796173),(521,132505111412776),(524,38387674710156541732233236),(526,9799016488),(528,35061247115800046077206548),(529,127008022913064),(530,37783101313557161721536541),(531,93093892589676127068594196),(533,16711606312),(534,794822490518613664198306881598),(536,968354193227153462),(538,38387564200831634094071849),(539,16980517040),(540,132505513459798),(541,633902378396466153429482995874),(544,72542818049827888597876868),(546,10000326709),(547,93696436957029485011869727),(548,11363757346091440709661),(552,140753663033517),(557,1135039063399170220),(567,140203907670235),(576,77380661380303427321823394),(577,1144045712428351662),(579,16980295708),(585,2007092),(591,309519165997544756919495245870),(594,2039991),(596,16644751424),(607,116009349562505),(611,1153060608667254963),(614,139653412757623),(628,16980295710),(631,9002857885867558862900),(637,139650191532151),(645,968374535534575763),(646,1148557009375387855),(648,17181909175),(658,139103657705574),(662,1044962121572991109),(668,8191322731717166416004),(669,8227819882754733834302),(670,1121528813132112079),(676,1153060608667254972),(677,9335178535359059959996),(684,1720444884026638398),(685,138004548583588),(687,127557107744904),(688,9445872477611964604468),(695,1139514621251829812),(697,4611978786491584626724),(705,11437373174605322436639),(707,1553778156534546436),(708,1787965337157812228),(711,139102583701558),(712,1022420481855488052),(715,3514653),(716,77078356138423475189858356),(718,12282011700),(719,12685008949),(721,68725114413117),(723,105016045436981),(724,3416349),(725,14698602646),(726,2535563671855448907461402672087084),(727,11843381719552337100862),(729,1044953324808372359),(731,136353804632183),(732,9445872508952140120269),(733,140203907670214),(734,309519165370242858526209024020),(735,3449129),(737,3547433),(738,1121528813266370767),(739,14499618272979467206722),(740,1783483730447679532),(741,1819512527466643500),(742,1842030525603495980),(743,14942340130748496445506),(746,3121461),(748,15790975927630359339028),(749,3547445),(750,3383607),(752,3137847),(753,314470019275912664308439752745),(755,115759001155155279460483110),(757,1116961435118444573),(762,3547457),(763,14093884498194169970750),(769,139104395133012),(770,14020088513048594522141),(772,113945095885355379990126633),(774,1535763211222482992),(776,72846340902934538966073408),(777,3514711),(778,9445881516150925017299),(783,5192928280801425499380663983726754),(785,314473646274736963220765335593),(787,16644751388),(789,14362280022),(791,38387453524891682856165414),(792,35665710025607360664616991),(805,981902929958592674),(808,968375087236694163),(811,1080990362527146048),(813,4686036011203080978492),(816,3137857),(817,36574359997418663731232816),(820,132506722009224),(824,1441221704109490207),(825,26296534901074886576562205),(829,1441187619047645213),(834,11363433064927097757716),(841,1153042465316004025),(846,15237582609869884022815),(847,16175128711),(868,38388006981251042357248031),(874,11437553330685045162015),(879,138542827675701),(894,122060220588179),(896,17114800369),(906,4612068860133399461917),(919,1116993323036344440),(942,115457101795695841719599151),(953,1878069769794920477),(957,1144046262788145329),(959,35665710025607360463233046),(962,36574359997418663731249212),(964,1116972980930379896),(966,1157564204669861942),(1004,1441187618913443871),(1005,8855473083358559150134),(1009,3416445),(1012,14093884496544365289527),(1015,1148557009912430812),(1016,3383679),(1018,14430101654),(1019,141303955292224),(1030,11400551742402673942569),(1032,3416405),(1035,16174915748),(1036,314471831225602389870454898708),(1037,19647332235247981995261972),(1039,16980582584),(1043,140202162176135),(1044,4686035992508765700127),(1046,132506722025608),(1047,102763159193687218027266068),(1049,1855518784765788208),(1058,855785096552300691),(1063,3416373),(1065,140202162667718),(1067,981897982156128310),(1077,3383655),(1091,11437553318590417379350),(1092,139105000104156),(1096,136901613486132),(1097,136901613240372),(1098,136901613486134),(1099,11400659830442998251558),(1100,122060220711095),(1103,114852638899398224623665181),(1110,38387896201690914952200230),(1117,11437553318590417354790),(1121,11437553318590417379366),(1122,933445176853336168330711982121),(1124,552159645380695914853813379110),(1128,14020097521899197399100),(1129,140204444647656),(1131,35061247124809994111172628),(1133,37783433390988081605623868),(1140,3547447),(1148,93696104744499372399837215),(1149,35061247124809994111172644),(1150,1441187618913329169),(1151,68723772203061),(1154,287228385649131817761157406740),(1155,2398355982998929981462),(1159,17047216301),(1164,118210789040275),(1179,16912425077),(1182,1080990362929848404),(1188,14093884496542821785631),(1190,141303418421312),(1194,314470925933343356385992605744),(1197,140202162667670),(1208,11806479192864413949969),(1210,1135007166018068534),(1212,1135033556780195901),(1213,112713230516357),(1216,16712081592),(1217,14093884496544566927422),(1218,14093884496545103724606),(1219,16980582583),(1220,2040049),(1236,15938558905564990767164),(1243,1148554259388268664),(1249,118203875909655),(1255,118211594346631),(1257,1139543212446990500),(1260,60150848751903525773131908),(1262,38388006981251042357248055),(1272,89464348038150891925479460),(1276,122060220588167),(1283,2097401),(1289,17114800312),(1290,122060220809399),(1293,2039992),(1294,14093884491596093440062),(1302,1143983580289343509),(1305,1032478869355378396349382189109),(1307,2089209),(1308,1116958682648027177),(1309,136349240860792),(1311,38388006981247194066567197),(1316,9445881521099398504670),(1318,1441187618577842207),(1330,118211594543254),(1334,1441187619047546897),(1337,2576153250165031468994611160416276),(1338,11363577191111229612061),(1341,140752254009439),(1347,14430101639),(1348,1974405),(1350,11806488200064943972400),(1356,35061247124806145618976788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613037 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1ce00d836900e5 0x1cc3b181f701a5 0x13dc26d850706ce 0x1d8402f810d0166) (w 0x6c2bb83690162 0xea437e832c80bf 0x2cc20083f50e9a 0x187a039c05f0036)) (q (w 0x11b423780d30616 0x2cc1fd800b00e6 0x17c04f801b0aee 0x100416183f480e7) (w 0x34c02f80b30036 0x17c04f807303ee 0x1a2a02fc01b0166 0x2cc0d9801b0722))) (q (q (w 0x6c1b4843900be 0x1cc077876080e7 0x67a039c3690036 0x6b4005867908a2) (w 0x2cc0d9801b0aee 0x714337409f80be 0xea402f81b300e6 0x141c32788e90c8a)) (q (w 0x136c059809f09ee 0x1ce00d800b022a 0xfec200822d0d05 0x6cc00d800b00e6) (w 0x141416f805f0166 0x17e02f80b30366 0x6c02f82c30ec1 0xe942cc405f86d2)))) (q (q (q (w 0x1034006407381e2 0x160c1b38792813f 0x45c32788e904e6 0x3be12981368163) (w 0x1cc350816b0cfd 0x6c02f80b30016 0x19fc4b886a080e7 0x141c32785f50f3e)) (q (w 0x13cc0598073126e 0x3ca039c05f0f2a 0x11b419e840f0c3e 0x6c2bb800b00e6) (w 0x137404e893680e7 0x2c36180b10a0e 0x13dc00d85770166 0x27602f80730e92))) (q (q (w 0x2743ca80d301e5 0x6c059800b00e6 0x11bc04f407380be 0xafc04ec46d0aee) (w 0x1cc20087950b76 0x1d7c02f801b0166 0x9440f1401b80be 0x17e26e86cd0d56)) (q (w 0x16c1dd810502a9 0x66442282d680e7 0x2c612988fe813f 0x10cc21787e90005) (w 0x2ce0e482448007 0x1fbc14283ad07cd 0x169a069c00b0a1a 0x15b4175819308b2))))) (q (q (q (q (w 0x1143f78285079a 0x34e069800b09ca 0x9cc280808b0ae5 0x138412981c70842) (w 0x51424183088117 0x854107811f029a 0x3ce252874881e3 0xdea086c79b086a)) (q (w 0x45611581118afe 0xea408fc30b077d 0xcfa090c57505da 0x33e13a85dd019e) (w 0x1aea096c5af0521 0x167c0ac412f84f2 0x34226833b0272 0x15ec06980450a7a))) (q (q (w 0x171408a40d387d2 0x15d41d48121077e 0x1aac21a8698822b 0x1e6c21a80748243) (w 0x4de40f80d3112a 0x1e520a2c2790d85 0xe5c0a2812d09f2 0x444006833b077e)) (q (w 0x434022853d0afe 0x19c36f87950a36 0x4543d08045026e 0x4de178879a821b) (w 0x12943a480690f41 0x207c033813700ea 0x43608a810d0452 0xe5c34784f905d1)))) (q (q (q (w 0xe3428d83bf0d4a 0x3403386df0676 0x14f42bf811101a6 0x2032069c0450702) (w 0x29ca088ca7504ea 0x6d408f8397025e 0x22412881110ea6 0x15ec1f489870242)) (q (w 0x9e4347411f89c6 0x1b7c1c686ab0526 0x34c1c0811f00ce 0x20641878066823f) (w 0xc9c0da838d04a2 0x34c08f87b50d4a 0x1b4a069c4e3008a 0x29d42e885dd11f2))) (q (q (w 0x261c3ac8501022e 0x1ac43dd838d00ce 0xe0408a804501a6 0x34e1c0810d078a) (w 0x169a086c7f10bed 0xe4c006411f921e 0x4be2be821b01c2 0x20209bc5eb0fa5)) (q (w 0x6cc0ac881b01ee 0x6b40a041458d12 0x3c424187550946 0xf3c3aa40f189c6) (w 0x12740d683ef0282 0xfe407883c3094e 0x3c6271844d098e 0x1c604980a900e1)))))) (q (q (q (q (q (w 0x1c407880890289 0x9e42cf811f0f3a 0xecc367844d0272 0x4bc2be83a702f6) (w 0x3c62a786ad04a2 0x9443ce84e30629 0x47e3678279072e 0x3f2097c0890f39)) (q (w 0x172c3db80f9024a 0x173c3ae898303ba 0x12e41ce87f1109e 0x2cc2f685ef0966) (w 0x9e433d88d7062a 0x1d543c387c10d9e 0x2ce3e682510832 0x1e7427183850716))) (q (q (w 0xe04078812f023e 0x1ab409b80d30d5a 0x2c07640f181a6 0x1ab407887d5026e) (w 0x1dac069c38101a6 0x1af42ee844681db 0x1524121834b0ba2 0x1d0c3af800d08a6)) (q (w 0x207c1f489870d26 0xfc418f80670fee 0xf141c081150ede 0x34e06980ed0d36) (w 0x3b63fa85ab0019 0x1cc1e8810908b5 0x2c0bb40738776 0x3e6005856e81e3)))) (q (q (q (w 0x14e207ec00b0c95 0x2c25f41098016 0x4be0058254822b 0x276209bc00b0901) (w 0x2c16e41458016 0x566005843a829b 0x69a057c00b015d 0xc04031400b8016)) (q (w 0x35406b822f0042 0x6bc2f785970522 0xbc3b985d90372 0x1f043e683230e2a) (w 0x863e9825109c6 0xf42017c2c10a59 0xbba031c18701fe 0x17bc4278453056a))) (q (q (w 0x36c26284cf052e 0x6d4128811f142a 0x16ac163800d0f9a 0x843ce80890152) (w 0x86069879d0112 0x213c2f787d90d9d 0x1dac128879d14ea 0xe644aa40db8d5a)) (q (w 0x6e405986cf04f2 0x9443e6811f0d12 0x2ce04484e305ee 0x256c08a83bb05b5) (w 0xc6c16b82b1066e 0x16f405480ed104e 0x2cc3ea804f0fa6 0x2243e680d30f6e))))) (q (q (q (q (w 0x3b43b582510f3a 0x14c3ea40b38152 0x2cc16084230042 0x1ab43b580db0eaa) (w 0x1fc04280068043 0x4141e94007838e 0xb5c26284cf0052 0xe9c1648a650dfa)) (q (w 0xb8a029c21d0152 0x106c0f4881700ba 0x1c40ed80ec80ff 0x1ab401087d50ed6) (w 0x1c601082c30f3a 0x89434f82e70f11 0x86010833d00e2 0x1c619982bd0825))) (q (q (w 0x26a2042c575075d 0x9d427e825301de 0x34e21682948167 0x1122059c4e10165) (w 0x1af206dc29f0baa 0x12943a185e30502 0x1da43b7845f07fe 0x3be51b83c507e2)) (q (w 0xda07fc12b00cd 0x286c50380ff0a62 0x1ee201bc02101de 0x262401b40ef8296) (w 0x6340cb40218042 0x8741e181250422 0x1ab409d86ce806f 0x843b587550f56)))) (q (q (q (w 0x456135860c81ff 0xaac014844106a6 0x47c1dd8062823f 0x2fc34484450372) (w 0xd0427187cd0016 0x79412f838d0112 0x184367802b0faa 0x1eac07f86ad043a)) (q (w 0x18e3ce876b0042 0xacc082855f00e5 0x59c031872f0776 0x3fc10e802100c2) (w 0x1f54015879c80c7 0x1b3c35680210f56 0x6f41ba40738ed6 0x1cc2bb800b053a))) (q (q (w 0x3fc10e8021006e 0x18c19e841305f6 0x1f5407282cc8017 0x55c01581250416) (w 0x1cbc05280310f3a 0x1ab4367876b0016 0x18417d86690826 0x3fc10e8063067a)) (q (w 0x17da005c0210f56 0x1daa018c28f0cc2 0x1c543ce40638ce6 0x1eac0318754814b) (w 0x2943e940638042 0x2c3e681b702ce 0x1ab4344876b0042 0xd4c08a8566814b))))))) (q (q (q (q (q (q (w 0xd0404482ab06e2 0x7a43ce8669072a 0x94401087ab0836 0xe043e984e10d5a) (w 0xcf40398577077e 0x1dac0d98167014a 0x4c2072c0210016 0x75c108807b0c2a)) (q (w 0x28ec05e80b50172 0x5a41b980e500ae 0xcf409b83bf02ca 0x1dac0d980630aee) (w 0x1ab405286cf0016 0x2741b1400b80e6 0x26dc1d5841b055e 0x15dc19e80210016))) (q (q (w 0x2e3448073014a 0x2a031c0210c55 0x34411f40738856 0x1ee005802100ce) (w 0x296005857b075d 0x149421a82b902bd 0x11401080a50b1e 0x144403d800b00ce)) (q (w 0x1e6c00580670af6 0x84033823f00ca 0x28dc3b7407b8016 0x2c3af874301b6) (w 0x29603d800b094a 0x8a450980db0f75 0x2d6022874d0f2a 0x234c034813b0da5)))) (q (q (q (w 0x1aea068c2a109ce 0x3443ac87490056 0x2d415084e711a6 0x29403d800b00c6) (w 0x15d446887d0816b 0x29d42ed83af0cbe 0x2d43a9879b071a 0x29403d825f09c2)) (q (w 0x1eea039c0730016 0x2d63d8874d01ba 0x1e843e4800114e9 0x6d405a803b00d2) (w 0x2c0228063146e 0x44415c87d08003 0x43da87530f36 0x29403d800b008a))) (q (q (w 0x600584a500e6 0x1a9403480850d61 0x1a6c2158699008a 0x4355807b0016) (w 0x1ac425281208077 0xec273841f11a6 0x11400086a50d36 0x225c10340018016)) (q (w 0x1eea01dc1c7022e 0x1214005804501de 0x29ec45640638002 0x9d4059851b0702) (w 0xbc40004069838e 0xf742ae40738016 0x28cc309866b06b2 0x1b542ef85e511d2))))) (q (q (q (q (w 0x1af41cd809b0502 0x26041108743022e 0x1d7c0f283410a36 0x13fc000876f00e6) (w 0x2c010862b07e2 0x1ee000800b0e02 0x2c000860300cd 0x1e8419e806880cf)) (q (w 0x15fc0398063022e 0x19c29880010016 0x19e00580f300f6 0x79405983510075) (w 0x18ac033806500c6 0xee039807b0042 0xec3698a2d1209 0x1ec0f2825309c6))) (q (q (w 0xee010862b00ce 0x1aec031c02b0d31 0x19c03d89810442 0x400580210c56) (w 0x8844c040218076 0x2c01d80210eb2 0x2c00087010002 0x2e01e811c8003)) (q (w 0x782010c5250f71 0xee00084dd0092 0x1eea024c01b0eb1 0x6c3eb40658036) (w 0x1a600d876e80cf 0xea039c2fb010d 0x1e1201dc25d02fe 0x427884dd04ea)))) (q (q (q (w 0x13740948a8c80f7 0x1ca042c24f0002 0x1ea039c0f70486 0x9240f0407b84a6) (w 0x21e00084dd0392 0x413a800b1185 0x29600d87d08017 0x1eba059c24b0e91)) (q (w 0x9dc13340b58036 0x100427984670226 0x156425a810081a3 0x9d400187e90082) (w 0x10600d87a08007 0xea06dc01b0d61 0x191c3f1864f0bb6 0x37617a87628077))) (q (q (w 0xec10940e58802 0x176c323800109ba 0x5241ae403b8c9e 0xd441ce884f0fc6) (w 0x4b42f783030706 0x137433888db0d92 0x9e4000851b09e2 0xdc544823c81df)) (q (w 0x32079c4230f52 0x2a402985ab03b6 0x1943d187b50a9e 0x14e1fd800101e6) (w 0x18400d877b004d 0x4940d8824b0652 0xdda013c21d0002 0x16ac079c0ed0616)))))) (q (q (q (q (q (w 0x9c3d180a900c2 0x14e1fd8053090a 0x1ebc28d80c10d45 0x1e4c3d4874b0872) (w 0x3fe00081270036 0x3fa080c1591491 0x28c07640ff80a6 0x416030832d03d2)) (q (w 0x3fe07f87a30f6a 0x6bc24580110015 0xfac40c85dd0fe2 0x29d404482510ba2) (w 0x1a8c005c00109ba 0x6c3c987610632 0x402987a50e96 0x1a92008c12701fe))) (q (q (w 0x1d3403287b10016 0x407f879500a6 0x121400886570022 0x1b12005c00101fe) (w 0x1a8c3d780118192 0x14e3b08001015e 0x16dc283818f0169 0x14143b080530e96)) (q (w 0x1e8c14c800109ba 0x32400380e680a7 0xf40e385db0532 0x141c32788e904ea) (w 0x1b1a003c00109ba 0x9443c240af84f2 0x133426e80af0d4a 0x19400580010036)))) (q (q (q (w 0xeac08040af8002 0x14c21c40e7866a 0x1d8a029c00b0f52 0x14c09380af815e) (w 0x9e1dc802680a7 0x427880070d45 0x1e8c013874b0016 0x1d8405a8053090a)) (q (w 0x2e05781270002 0x9e2bb80e70139 0xde01b8a8902a1 0xca401b877b0551) (w 0x2cc10e81250362 0x400d83b9042e 0xce409d86c2806f 0x14e000836906aa))) (q (q (w 0xd540008369006e 0x2c1b4875f0016 0xd5400083f50002 0xbfa01bc3d90016) (w 0x27600080370106 0x141410b80530951 0x7bc36140538002 0xda42548253015f)) (q (w 0x2ce04e80010a0a 0x1f45448151017d 0xe6c1fe83150596 0x13a412880c904f2) (w 0x79406c80610672 0x137405982270042 0x14c10e80370002 0x13740c84053813a))))) (q (q (q (q (w 0x2ce129809d8002 0xce4362838d0d91 0x1ebc3c984dd04a6 0x14c00080370106) (w 0xce206cc0530ec2 0x1ebc06f81430022 0x1e4c00080370106 0x1d8406c822700a6)) (q (w 0x16e400c401180a6 0x17c2be82fb01c2 0x1fd4001845d0d5e 0x17d404280070fe2) (w 0x21ac0e380fb0bb6 0x23a444380930c9a 0x141c32280cf0c9e 0xdc00d84cd09ba))) (q (q (w 0x441aa800b0002 0x406486988007 0xd12001c0030d76 0x1c416d8611061a) (w 0x1e030833d05f6 0x1a6c1a580730339 0x82401e8769129a 0x1d942ed82990502)) (q (w 0x2c0e380fb0eda 0x23a4322886b06aa 0x1374283864d0c9e 0xdc008801b099a) (w 0x1d7c3a186bd0002 0x29d406d40038006 0x663d0804900d2 0x141c32785db0006)))) (q (q (q (w 0xdc00d84cd09ba 0x25c34740038002 0x133403d87490166 0xf600080370036) (w 0xc01e80eb0ebd 0x133426e85070c8e 0x6400080370036 0x1374283864f0bb6)) (q (w 0x401b801b099a 0x38407e84128007 0x662be833d03d2 0xff403086af0d56) (w 0xd5400080030016 0x161c1b5403d8022 0x25420c80890046 0x18c43bf88fb0236))) (q (q (w 0xa6426e803d04a2 0x71c01b801b099a 0x441aa800b04ea 0x22420c40238002) (w 0x94400084dd0d86 0x382011c0230d1e 0x7a403888570f1a 0x1d5c3ed83fd00c2)) (q (w 0xdc00080230e9a 0x62011c0030022 0x8c3b6865700c2 0xc0008011006e) (w 0xa64077808a8033 0x400583fd04a6 0x432011c01106aa 0x19ec31885ed07b6)))))))) (q (q (q (q (q (q (q (w 0xdc00d84cd0046 0x2c13a82530002 0x1b0a011c01106aa 0x428d868f0182) (w 0x8e00c80030046 0xcb41d180a306c1 0x7a40388857068e 0x4401187db00c2)) (q (w 0x8e0018001006e 0x1d0c3af80c10d35 0x400c851b0046 0xe8c1f183608033) (w 0x1c400683471512 0xff403080a503d2 0xdc00180190f76 0xe00080110036))) (q (q (w 0x6e412181390d55 0x19b407683110322 0x426e869b0d5e 0x6600880030152) (w 0x1a011c0c90001 0x179c50e40078afa 0x194413582b7021e 0x1334218809f1232)) (q (w 0x7dc00080370036 0x87403080bf088a 0xc005845f0152 0x2da01ec01106aa) (w 0x18401e80298052 0x8743b485ab0616 0xf600180110152 0xe5c37e80290211)))) (q (q (q (w 0x16ac003830b007a 0xdc00c80230eda 0x2fc22280010036 0xc054821d00c2) (w 0x76c3b440078022 0x1814076865502ea 0x2c404e875f0d36 0x6c26680070a36)) (q (w 0x2a410e8001006e 0x441aa80030016 0x83c2ed8426800f 0x1e14283826b0c9e) (w 0x1c34786bd04a2 0x137403080bf00fa 0x401b801b099a 0x4400180a9043a))) (q (q (w 0x1f40c48784800f 0x6c26684dd017e 0xc054821d006e 0x75c20e80010022) (w 0x141c32785db0006 0xdc00d84cd09ba 0x9440ea82510002 0x1374003806901b6)) (q (w 0x401b801b099a 0x4400180a9043a 0xfec03080f2800f 0x4400180a90b56) (w 0x8cc3314003800e 0xc26e81b311fa 0x29b433640078002 0x193c2fa802304f2))))) (q (q (q (q (w 0xc26e84f10a0e 0x5ac000400b8002 0x1a3c33780118006 0x2e00084f10016) (w 0x400d8a2d0f41 0x64003868c8033 0x6c00580db04a2 0x92406240078002)) (q (w 0x12c04a83d70a42 0x71c140809903fa 0x193c47486470532 0xc26e84f10a0e) (w 0x22243b4400b8002 0x191c3b9875e8033 0x6c3b784f10a0e 0x1c34d800109ba))) (q (q (w 0x273c1da835a8047 0x4c02b830b13f2 0x1db405485ab150e 0x1da2009c0070046) (w 0x173417082410382 0xadc160876301a2 0x21ac14c82b112f6 0x1a1404386450fe2)) (q (w 0x13c4283864f0bb6 0x1fd400b800309ba 0x3b417b80230eda 0x1a6c00587430152) (w 0x1d94000801b0ede 0x149c00c4029800e 0xadc1cb80cd0482 0x246437e850b0ec6)))) (q (q (q (w 0x5c01482d703ce 0x19143f8886b0fea 0x16ac26e84f10a0e 0x1d7c00980890152) (w 0x2c3a180230eda 0x6c3b7869b0d7a 0x6600387650002 0x17416b82250155)) (q (w 0x4c00c80bd0006 0x1a6c35e800b0e86 0x1d94000801b0ede 0x662228013800e) (w 0xa404881e70155 0x1af400587430006 0x400d876f0d36 0x6403e80070eca))) (q (q (w 0x4c05c80130176 0x15c22280be8017 0xcb43da4013814e 0x100420183fb005e) (w 0x28c16b80030002 0x141409a8013017e 0x6600580030002 0x9e40d981410d49)) (q (w 0x1eec3a686830f2a 0x17416b82250d8e 0x4200801b09ba 0x4d400c80130006) (w 0x2c00180010a0a 0x17411282d68033 0xa601781e68047 0x1a9413c81c71531)))))) (q (q (q (q (q (w 0x137436387bb0e9a 0xbe00180010802 0xbc011c0230051 0x4d400983fb0036) (w 0x2c00180010a0a 0x16ca009c01900fa 0x1ed200cc3fb00ae 0x3b400c802300fe)) (q (w 0x100420183fb0036 0x2c05480030002 0x3943b440138026 0x4001800b0806) (w 0x10e43d4400b8026 0x121c3d640138016 0x2c11a40198016 0x8ec3b080190022))) (q (q (w 0x2c00087ad0036 0xdfc1a8803a8023 0x196c1c4864f0bea 0x19143f8879304a6) (w 0x4426e823b0a0e 0x400d83190ec2 0x9ec24f40198016 0xc741378019036a)) (q (w 0x17d43f8837f0166 0xe0c1c4864f0c8a 0x8ec13f865b0a0e 0x94c00d87930632) (w 0xc14c84dd0ec2 0x14c400587a50002 0x1c3af40118022 0x1e000801106d2)))) (q (q (q (w 0x2a2404080f5086d 0x89c01080130596 0x1c20084030016 0xb7a003c0030002) (w 0xce43b985ef12e2 0xc25480070f26 0xe00085050016 0x94c0018369015d)) (q (w 0x141400383190952 0x600580010036 0xe000826300ed 0x188a003c0010011) (w 0x4144400988be 0x4600082228017 0x4e16b805b0265 0x68a00cc40113e1))) (q (q (w 0x9d420081171192 0x261ff80088043 0x31c160802d02c5 0xdf2011c7b70662) (w 0x117c004811707fe 0x1f342a7815d0f6e 0x5c42a881fa8053 0x53c07c402d8972)) (q (w 0x274c009859100aa 0x124c0ad82fb0102 0x2b2017c0010206 0x79411f40378002) (w 0x185c1ab836a8077 0xe3c2e38907025a 0xc411b8465070e 0x5540ab81ad021e))))) (q (q (q (q (w 0x24dc02a851b02de 0xbc0ad8013008e 0x124c08182fb0446 0x14041ec879700da) (w 0x1a843af804104ea 0x14040fa402f8002 0x11a018c40104ea 0x81422e803105ca)) (q (w 0x1d7c02086a1005e 0x22444c0402f8002 0x11c417240318002 0x11c2be800301e2) (w 0x1e4a012c001004a 0x940b782f5015e 0x1e74020802f0f2a 0x963cd875f0062))) (q (q (w 0x232017c00103e5 0x404740318002 0x12e00081d2807b 0x73a029c0010925) (w 0x408340578002 0x176000810a80b7 0x224a02fc00109dd 0x42b040718002)) (q (w 0x1de00080f880e7 0x51a03dc0010b39 0x4035407f8002 0x56000801480d7) (w 0x862023c001008d 0x408140818002 0x21600081188107 0x7c2043c0010299)))) (q (q (q (w 0x40ad40898002 0x23600081c28117 0x38a047c0010141 0x402c40918002) (w 0xeec06580128003 0x20c02980110116 0x24e1ec800700b3 0x3c204ac02503ca)) (q (w 0x694025803100d6 0x10dc172832d0006 0x141a04bc57d00d7 0x140426d84010042) (w 0x79404b84388043 0x27602380250133 0x1da4010812b0f99 0x11c04a809d0f52))) (q (q (w 0x11a04ac02503ca 0x28dc3e640998132 0x25404e80a50fa2 0x154026882c812b) (w 0x14c008808b0026 0x4e17d808307b2 0x9644b881e30cdd 0x193c2fa80210d62)) (q (w 0x100426f85010a0e 0xb6422e83e4809b 0x4fc0d680510942 0x90c01780f70032) (w 0xe341af8537087a 0x134034851b0d36 0x19142e187e310d6 0x1004283864f0c8e))))))) (q (q (q (q (q (q (w 0xcf408b84df0a02 0x277200cc0310096 0x1ab4018c38d04b2 0xcb400c876b0faa) (w 0x137c02982c30836 0x7441740199312 0x17240df85890336 0x72c01f800f0b5a)) (q (w 0x7e40be8079097a 0x1f8c3f883dd1176 0x17d447485c31022 0x1914462846708ca) (w 0x9d4102864f0c8e 0xc6425485070a36 0x6c200831306d2 0x45c26f85010a0a))) (q (q (w 0x96451c828c801f 0x160c2ee85ed0c4e 0x45c4c486cf04e6 0x64036800f0c56) (w 0x7601280950026 0x6400e89890951 0x4e0098095004a 0xf143e683690125)) (q (w 0x1f4200cc013004a 0x1da400d800f0042 0x3c01b87cc801f 0x1b404a80130032) (w 0x25c023400f804a 0x1a944bc82688027 0x26426f853105ea 0x19200cc025001e)))) (q (q (q (w 0x374007801905ea 0xe841344019801e 0xc6404c84df0672 0x6428284a90036) (w 0xc200cc02506d2 0x1f54356801d89be 0x1edc3b58405004e 0x3c01280991312)) (q (w 0x14642a540198032 0xe5c1d18985001a 0x1ea2006c01700a6 0x1f3400d836902ba) (w 0x3c00c87b5008a 0x694078400f804a 0xc172843700e6 0x6b448340038afa))) (q (q (w 0x7e44e18608802f 0x45c01687f10aae 0x1914435864f11d2 0x1d8c02284a88033) (w 0x3c0828752804b 0x1d4c3c6806a804f 0x25d444f402d801e 0x1f8c34c802d008e)) (q (w 0x1d3420085070c8e 0x136c2a784fb05ea 0x1d243a989890eaa 0x3c3a1800f004e) (w 0x85c4c48754804f 0x9e0078753004e 0x1d6400d87010ea9 0x3e0078753004e))))) (q (q (q (q (w 0x1214013c15d00b1 0x812016c54f001e 0xc42018c795127a 0x12140da803109b6) (w 0x64283403f8806 0xfc3af876309b6 0x3c20184fd0502 0x843634019805a)) (q (w 0xb400784850062 0x6600c86bd0032 0x3c242812b0051 0x1daa010c047005a) (w 0x6402380210256 0x3c242854f02ba 0x9d427e80428043 0x3c010802d036a))) (q (q (w 0xa401b87b68053 0x3c010851b0012 0x3c242815d005a 0x57400c40218a9e) (w 0x6600784850a9e 0x8400c80370ed5 0x43c04d89068033 0x5540ab86c3035a)) (q (w 0x1d7c008806104ea 0x861dd87930106 0x640108369000d 0xa61e2879c8043) (w 0xf143b5801d0c4d 0xa400c862b03ca 0xec0b3401d8042 0x17840744021844e)))) (q (q (q (w 0x1b0c25584af1292 0x1e4c27e86450a0e 0xa434e86c28053 0x7400784030ebe) (w 0xe2014c0190f26 0x1d842838275036a 0x100c014836909b6 0x7400c84fd001e)) (q (w 0xffc317875e8053 0xb603a811708be 0x840da82470c4d 0x6400e8029005a) (w 0x1143524031801e 0x240da82470062 0x7401680210a36 0x2600c8029001e))) (q (q (w 0x1d8401282030d79 0xa400e802d0042 0x26004800f0032 0x9a00cc0410f39) (w 0x7600784850036 0x8c402c4021800e 0x1e00380210faa 0x17bc25c87e30515)) (q (w 0x1e00480068043 0x5a012c0b50f55 0x55c0aa8273021e 0x44030809b0952) (w 0x20c1dd83550d9e 0x1c004801906d2 0x29343694007878a 0x136c283864f0bea)))))) (q (q (q (q (q (w 0x6400d84fb0806 0x1c00781b50012 0x9cc15d88328023 0x214c12186cf056e) (w 0xf5426884cf005e 0xacc01980050ab6 0x28ec16b803d00ba 0xc6c02780cb07fe)) (q (w 0x443ea80230752 0x6d4004848500a6 0x1daa002c007001e 0x14012400780d2) (w 0x1dfa002c009000e 0x140c04d87d90042 0x189c36781e504b2 0xd54254801906d2))) (q (q (w 0x1601b8009000a 0x141e2801d0ea9 0x100c0da83108013 0x1d5402484db0d76) (w 0x1d0c3a4800f006e 0x1d62004c0050012 0x1d0c0388a1300c6 0x85c3aa87490e96)) (q (w 0x1600286bb0012 0x14c03d808b05ad 0x26002821d0106 0x48c106812f02a5) (w 0x20c02b800900aa 0x26002808d043a 0x3e3cf80970f35 0x8f4000826b01a5)))) (q (q (q (w 0x6d4002835500f6 0x64008c00907fe 0x1400a8795001e 0x742007c005094a) (w 0x6c26680010b46 0x10040078531126e 0x1400a87950012 0x3e00284a50f3a)) (q (w 0x5e03b805b00bd 0x1f343e983910fa9 0x2264543800c803b 0x51413582d700ee) (w 0x204000808f0112 0x1402b805300f6 0x100428386450fe2 0x136c00987b50f9e))) (q (q (w 0x3c0028015099a 0x1f4a006c54f0012 0x3600687cd012e 0x34052809700cd) (w 0x2006c00d003a 0x193c2fa829504d6 0x133426d84030a0e 0x3c00280150027)) (q (w 0x762a78009036a 0x5400e80110f6d 0x4a008c00d000a 0x3c00280150036) (w 0x36004800d036a 0x2040448017010d 0x443ea800500a6 0x2262006c00d0fa6))))) (q (q (q (q (w 0x15c03d8081028a 0x2040474011800a 0x14c20087b5065a 0x4e0028009002a) (w 0x23c135853b0021 0x1402980810002 0x5a009c013002f 0x4e00480130806)) (q (w 0x9ac3c2825901b5 0x133400784df0002 0x4c03284010036 0x340048005002a) (w 0x9ac51f86ac8027 0x3400784df0002 0x12006c0050026 0x4c00687d50122))) (q (q (w 0xa006c005094a 0x89c0f2879b0102 0x140fb800d0016 0x642d181ee8007) (w 0x140fb800d0016 0x3c0158626801f 0x140fb800d0016 0x17c0c284508027)) (q (w 0x1f542bb808500b6 0x1ec040872f0026 0xc00783690f9a 0x7dc006800b00a6) (w 0x24f2001c037000a 0x54414806f03ca 0x140fb800d0016 0x2400181b5090a)))) (q (q (q (w 0x30c00f829a801f 0x35406b8353027a 0x17c42d488110b7e 0x109414a843f0bde) (w 0x43c01a8259071a 0x84416b86ad04d6 0x23c1ff807d041e 0x1fc03d80810e5e)) (q (w 0x7941a0816d0f6e 0x14c00c83690faa 0x34005801500ae 0xc0da800503ee) (w 0x14252800f0012 0x7dc006800a8007 0xda4367400d800a 0x4e00186c2801f))) (q (q (w 0x340098003001d 0x1d7c001c005094a 0x100400b876c801b 0x1da43b1876b012e) (w 0x240018005002a 0x136c1cb839e8013 0x1dac32b826b0022 0x204000808f0ec6)) (q (w 0x14001801500a6 0x7dc0058009090a 0x12a2000c00d000a 0x1a004c00306aa) (w 0x129400480010006 0xa 0x0 0x0)))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h44 h64 h76 h80 h100 h106 h112 h114 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u112 (R u80 (R u76 Z810 76) 80) 112)
  have u78 := (R u112 (R u80 (R u76 Z816 76) 80) 112)
  have u72 := (R u112 (R u80 (R u76 Z821 76) 80) 112)
  have u96 := (R u112 (R u80 (R u76 Z822 76) 80) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613037 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1366 u28 28),Z2656,Z3663⟩,⟨Z466,Z1572,Z2856,(R Z3908 u72 72)⟩,⟨Z923,(R u37 Z1912 37),(R u57 Z3014 57),Z4011⟩,⟨(R u21 Z1085 21),Z2329,(R Z3312 u96 96),Z4094⟩⟩,⟨⟨(R u1 Z42 1),(R u76 Z1430 76),(R u114 Z2688 114),Z3786⟩,⟨(R u76 Z541 76),(R u37 (R u1 Z1678 1) 37),Z2908,(R (R Z3950 u78 78) u106 106)⟩,⟨Z969,(R u101 Z1985 101),(R u57 Z3118 57),Z4030⟩,⟨(R u85 Z1156 85),(R Z2405 u48 48),Z3412,(R Z4123 u106 106)⟩⟩,⟨⟨(R u1 Z104 1),Z1496,Z2768,Z3835⟩,⟨Z618,(R u100 Z1799 100),(R u121 Z2931 121),(R Z3968 u79 79)⟩,⟨(R Z1014 u28 28),(R u57 Z2067 57),Z3204,Z4049⟩,⟨(R Z1230 u96 96),(R u121 (R u114 Z2516 114) 121),Z3512,Z4156⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1520,Z2814,Z3880⟩,⟨(R Z748 u16 16),(R u37 (R Z1888 u5 5) 37),(R u57 Z2953 57),(R Z3987 u96 96)⟩,⟨(R u21 Z1049 21),(R (R Z2219 u108 108) u123 123),Z3252,(R Z4069 u96 96)⟩,⟨(R Z1311 u28 28),Z2616,Z3575,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1381,(R u114 (R u100 Z2676 100) 114),Z3680⟩,⟨Z478,(R (R Z1600 u79 79) u96 96),Z2863,(R Z3915 u72 72)⟩,⟨(R u114 Z928 114),(R u101 Z1934 101),Z3091,Z4015⟩,⟨(R u85 Z1107 85),Z2346,Z3321,Z4098⟩⟩,⟨⟨(R u65 Z65 65),(R u76 Z1440 76),(R u100 Z2692 100),Z3810⟩,⟨(R u76 Z548 76),(R u101 (R u65 Z1704 65) 101),(R u57 Z2914 57),(R Z3956 u78 78)⟩,⟨Z980,(R u101 Z1996 101),(R u121 Z3143 121),Z4034⟩,⟨(R u85 Z1168 85),(R u112 Z2414 112),Z3452,Z4129⟩⟩,⟨⟨(R u65 Z128 65),Z1506,(R u114 Z2791 114),Z3860⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1809,(R u121 Z2939 121),(R Z3975 u79 79)⟩,⟨Z1022,(R u121 Z2106 121),Z3208,(R Z4054 u106 106)⟩,⟨(R u57 Z1242 57),(R u114 Z2580 114),Z3521,Z4160⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1550 u78 78) u96 96),Z2829,Z3885⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),(R u121 Z2976 121),Z3992⟩,⟨(R u85 Z1062 85),(R u44 Z2226 44),(R Z3262 u123 123),(R Z4075 u96 96)⟩,⟨Z1328,Z2626,Z3589,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1391 u123 123),Z2680,Z3716⟩,⟨(R (R Z510 u78 78) u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2881 u64 64),(R Z3941 u78 78)⟩,⟨Z941,(R u101 Z1941 101),(R (R Z3101 u108 108) u123 123),(R Z4019 u96 96)⟩,⟨(R u85 Z1112 85),(R u112 Z2358 112),Z3327,Z4102⟩⟩,⟨⟨(R u65 Z71 65),Z1470,(R u37 (R u21 Z2719 21) 37),Z3820⟩,⟨(R u80 (R u76 Z592 76) 80),(R u100 Z1751 100),(R u57 Z2919 57),(R Z3960 u78 78)⟩,⟨Z985,(R u112 (R u100 Z2042 100) 112),Z3158,(R Z4039 u106 106)⟩,⟨Z1197,(R u112 (R u80 Z2465 80) 112),Z3465,Z4148⟩⟩,⟨⟨Z141,Z1512,Z2795,Z3866⟩,⟨Z678,(R u100 Z1848 100),(R u121 Z2943 121),(R Z3979 u79 79)⟩,⟨Z1029,(R u44 Z2130 44),Z3226,Z4060⟩,⟨(R u121 Z1268 121),(R u114 Z2590 114),Z3563,Z4164⟩⟩,⟨⟨(R u65 Z443 65),Z1558,Z2839,(R Z3898 u72 72)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1898 101),(R u57 Z3000 57),Z3998⟩,⟨(R u85 Z1068 85),(R u101 Z2310 101),(R u112 Z3293 112),(R Z4081 u106 106)⟩,⟨Z1338,(R Z2641 u123 123),Z3616,Z1338⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u76 Z1423 76),(R u114 Z2684 114),Z3752⟩,⟨Z529,Z1659,Z2888,(R Z3945 u78 78)⟩,⟨Z954,(R u37 Z1969 37),Z3105,Z4024⟩,⟨(R u21 Z1141 21),Z2398,Z3339,(R Z4119 u106 106)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1487 85),(R u101 (R u85 Z2745 85) 101),Z3829⟩,⟨(R u80 (R u76 Z602 76) 80),(R Z1787 u36 36),(R u57 Z2925 57),(R Z3964 u79 79)⟩,⟨Z996,(R u100 Z2049 100),(R Z3182 u64 64),Z4045⟩,⟨Z1202,(R u112 (R u80 Z2476 80) 112),Z3495,Z4152⟩⟩,⟨⟨(R u100 Z177 100),Z1516,Z2799,Z3875⟩,⟨Z735,(R (R u100 Z1869 100) u108 108),(R u57 Z2947 57),Z3983⟩,⟨Z1040,Z2196,(R Z3235 u64 64),Z4064⟩,⟨(R u121 Z1280 121),Z2594,Z3569,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z450 65),Z1563,Z2849,(R Z3902 u72 72)⟩,⟨Z894,(R u37 Z1907 37),(R u57 Z3010 57),Z4007⟩,⟨Z1076,(R u101 Z2317 101),Z3301,Z4089⟩,⟨(R Z1362 u28 28),(R Z2646 u123 123),Z3632,(R Z1362 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1367,Z2665,Z3665⟩,⟨Z469,Z1573,Z2858,(R Z3911 u72 72)⟩,⟨(R u114 Z924 114),(R u37 Z1913 37),(R u57 Z3015 57),Z4012⟩,⟨(R u85 Z1103 85),Z2335,Z3317,Z4095⟩⟩,⟨⟨(R u1 Z43 1),(R u76 Z1434 76),(R u114 (R u100 Z2689 100) 114),Z3787⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1692 65) 101),Z2909,(R Z3951 u78 78)⟩,⟨Z970,(R u101 Z1986 101),(R u121 Z3132 121),Z4031⟩,⟨(R u85 Z1157 85),(R u112 Z2409 112),Z3424,Z4126⟩⟩,⟨⟨(R u65 Z116 65),Z1500,(R Z2776 u50 50),Z3854⟩,⟨Z619,(R u100 Z1800 100),(R u121 Z2932 121),(R (R Z3970 u79 79) u106 106)⟩,⟨Z1016,(R u57 Z2074 57),Z3205,(R Z4050 u96 96)⟩,⟨(R (R Z1232 u72 72) u96 96),(R u114 Z2568 114),Z3515,Z4157⟩⟩,⟨⟨(R Z270 u5 5),Z1533,Z2815,Z3881⟩,⟨(R Z749 u16 16),(R u101 Z1889 101),(R u57 Z2956 57),(R Z3988 u96 96)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2220 u108 108) u123 123),(R Z3258 u123 123),(R Z4072 u96 96)⟩,⟨(R Z1312 u28 28),Z2618,Z3577,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1384,(R u114 Z2677 114),Z3703⟩,⟨(R Z481 u12 12),(R (R Z1603 u79 79) u96 96),Z2866,(R Z3916 u72 72)⟩,⟨(R u114 Z929 114),(R u101 Z1936 101),Z3096,Z4016⟩,⟨(R u85 Z1108 85),Z2347,Z3322,Z4099⟩⟩,⟨⟨(R u65 Z67 65),(R Z1442 u96 96),(R u100 Z2693 100),Z3814⟩,⟨Z554,Z1712,(R u57 Z2915 57),(R Z3957 u78 78)⟩,⟨Z981,(R u101 Z1998 101),(R u121 Z3144 121),(R Z4035 u96 96)⟩,⟨(R u85 Z1170 85),(R u112 Z2416 112),Z3454,Z4130⟩⟩,⟨⟨(R u65 Z129 65),Z1507,(R u114 Z2792 114),Z3861⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1811,(R u121 Z2940 121),(R Z3976 u79 79)⟩,⟨Z1023,(R u121 Z2109 121),Z3209,Z4055⟩,⟨(R u57 Z1248 57),(R u114 Z2586 114),Z3524,Z4161⟩⟩,⟨⟨(R u65 Z434 65),Z1553,Z2830,Z3886⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),(R u121 (R u114 Z2977 114) 121),(R Z3995 u106 106)⟩,⟨(R u85 Z1064 85),(R (R u44 (R (R Z2245 u12 12) u36 36) 44) u48 48),(R Z3263 u123 123),(R Z4076 u96 96)⟩,⟨Z1335,Z2630,Z3591,Z1335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1392 u123 123),(R u100 Z2681 100),Z3722⟩,⟨Z512,(R (R Z1630 u16 16) u64 64),(R Z2884 u64 64),(R Z3942 u78 78)⟩,⟨Z943,Z1957,(R (R Z3102 u108 108) u123 123),Z4020⟩,⟨(R u21 Z1130 21),(R u112 Z2369 112),Z3328,(R Z4114 u106 106)⟩⟩,⟨⟨Z87,(R u85 Z1475 85),(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨(R u76 Z594 76),(R u114 (R u100 Z1754 100) 114),(R u57 Z2922 57),(R Z3961 u79 79)⟩,⟨Z988,(R u100 Z2043 100),(R Z3179 u64 64),Z4040⟩,⟨Z1199,(R u112 (R u80 Z2470 80) 112),Z3467,Z4149⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1513,(R u114 Z2796 114),Z3868⟩,⟨Z690,(R (R u100 Z1865 100) u108 108),(R u121 Z2944 121),(R Z3980 u79 79)⟩,⟨Z1036,Z2142,(R Z3232 u64 64),Z4061⟩,⟨(R u121 Z1271 121),(R u114 Z2591 114),Z3564,Z4165⟩⟩,⟨⟨(R u65 Z446 65),Z1559,Z2840,(R Z3899 u72 72)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1901 101),(R u57 Z3001 57),Z4003⟩,⟨(R u85 Z1069 85),(R u101 Z2311 101),Z3295,(R Z4082 u106 106)⟩,⟨Z1339,(R Z2642 u123 123),Z3617,Z1339⟩⟩⟩,⟨⟨⟨Z35,Z1424,(R u114 (R u100 Z2685 100) 114),Z3756⟩,⟨Z531,(R u37 (R u1 Z1666 1) 37),Z2893,(R (R Z3946 u78 78) u96 96)⟩,⟨Z956,(R u37 Z1970 37),(R u57 Z3106 57),Z4027⟩,⟨(R u21 Z1142 21),Z2401,Z3341,(R Z4120 u106 106)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1488 85),(R u101 (R u85 Z2746 85) 101),Z3830⟩,⟨(R u80 (R u76 Z603 76) 80),(R Z1788 u36 36),(R u57 Z2927 57),(R Z3965 u79 79)⟩,⟨(R Z1010 u28 28),(R u112 Z2051 112),Z3183,Z4046⟩,⟨Z1215,(R u112 (R u80 Z2477 80) 112),Z3500,Z4153⟩⟩,⟨⟨(R u76 Z181 76),Z1517,Z2803,Z3876⟩,⟨Z737,(R (R u100 Z1870 100) u108 108),(R u57 Z2949 57),Z3984⟩,⟨Z1041,Z2207,(R Z3236 u64 64),(R Z4065 u96 96)⟩,⟨Z1288,Z2601,Z3570,Z1288⟩⟩,⟨⟨Z455,Z1566,Z2850,(R Z3904 u72 72)⟩,⟨Z897,(R u37 Z1908 37),(R u57 Z3011 57),Z4008⟩,⟨(R u21 Z1077 21),(R u101 Z2320 101),(R u112 Z3302 112),Z4090⟩,⟨(R Z1363 u28 28),Z2647,Z3644,(R Z1363 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1372,(R u114 Z2674 114),Z3668⟩,⟨Z476,Z1592,Z2859,(R Z3913 u72 72)⟩,⟨(R u114 Z925 114),(R u101 Z1932 101),Z3052,Z4013⟩,⟨(R u85 Z1104 85),Z2336,Z3318,Z4096⟩⟩,⟨⟨(R u65 Z63 65),Z1435,(R u100 Z2690 100),Z3789⟩,⟨(R u76 Z546 76),(R u101 (R u65 Z1698 65) 101),Z2910,(R Z3954 u78 78)⟩,⟨Z971,(R u101 Z1987 101),(R u121 Z3137 121),Z4032⟩,⟨(R u85 Z1159 85),(R u112 Z2411 112),Z3425,Z4127⟩⟩,⟨⟨(R u65 Z117 65),Z1501,(R Z2778 u50 50),Z3858⟩,⟨Z621,(R u100 Z1801 100),(R u121 Z2933 121),(R Z3971 u79 79)⟩,⟨Z1020,Z2086,Z3206,Z4051⟩,⟨Z1235,(R u114 Z2573 114),Z3517,Z4158⟩⟩,⟨⟨Z309,Z1544,Z2823,Z3882⟩,⟨Z830,(R u101 Z1890 101),(R u121 Z2973 121),Z3990⟩,⟨(R u85 Z1060 85),(R (R Z2221 u108 108) u123 123),(R Z3259 u123 123),(R Z4073 u96 96)⟩,⟨(R Z1314 u28 28),Z2619,Z3578,(R Z1314 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1389 u123 123),Z2678,Z3708⟩,⟨(R u76 Z488 76),(R (R Z1627 u16 16) u28 28),Z2871,(R Z3917 u72 72)⟩,⟨Z930,(R u101 Z1937 101),(R (R Z3099 u108 108) u123 123),Z4017⟩,⟨(R u85 Z1109 85),Z2348,Z3323,Z4100⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1449 21),(R u37 (R u21 Z2710 21) 37),Z3816⟩,⟨Z558,(R (R Z1735 u36 36) u50 50),(R u57 Z2916 57),(R Z3958 u78 78)⟩,⟨Z982,(R u101 Z2000 101),(R u121 Z3150 121),Z4036⟩,⟨Z1182,Z2420,Z3456,Z4131⟩⟩,⟨⟨(R u65 Z130 65),Z1510,Z2793,Z3862⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1817,(R u121 Z2941 121),(R Z3977 u79 79)⟩,⟨Z1024,(R Z2112 u106 106),Z3210,Z4058⟩,⟨(R u57 Z1251 57),(R u114 Z2588 114),Z3525,Z4162⟩⟩,⟨⟨(R u65 Z437 65),Z1554,Z2837,(R (R Z3896 u72 72) u78 78)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R u121 Z2979 121),(R Z3996 u106 106)⟩,⟨(R u85 Z1065 85),(R u37 Z2278 37),Z3291,(R Z4077 u96 96)⟩,⟨Z1336,Z2636,Z3614,Z1336⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1393 u123 123),Z2682,Z3724⟩,⟨Z524,(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2885 u64 64),(R Z3943 u78 78)⟩,⟨Z944,Z1958,(R (R Z3103 u108 108) u123 123),Z4021⟩,⟨(R u21 Z1131 21),(R (R Z2380 u78 78) u106 106),Z3331,(R Z4117 u106 106)⟩⟩,⟨⟨Z88,(R u85 Z1481 85),(R u101 (R u85 Z2736 85) 101),Z3825⟩,⟨(R u80 (R u76 Z596 76) 80),(R u114 Z1757 114),(R u57 Z2923 57),(R Z3962 u79 79)⟩,⟨Z989,(R u112 Z2045 112),(R Z3180 u64 64),Z4043⟩,⟨Z1200,(R u112 (R u80 Z2471 80) 112),Z3488,Z4150⟩⟩,⟨⟨(R u76 Z175 76),Z1514,(R u114 Z2797 114),Z3873⟩,⟨(R Z694 u16 16),(R (R u100 Z1866 100) u108 108),(R (R u121 Z2945 121) u123 123),Z3981⟩,⟨Z1037,Z2170,(R Z3233 u64 64),Z4062⟩,⟨(R u121 Z1274 121),(R u114 Z2592 114),Z3566,Z4166⟩⟩,⟨⟨(R u65 Z447 65),Z1560,Z2841,(R Z3900 u72 72)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z3002 57),Z4004⟩,⟨(R u85 Z1073 85),(R u101 Z2313 101),(R u112 Z3296 112),Z4083⟩,⟨Z1340,(R Z2644 u123 123),Z3619,Z1340⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u76 Z1428 76),(R u114 Z2686 114),Z3763⟩,⟨Z532,(R u37 (R u1 Z1672 1) 37),Z2906,(R Z3947 u78 78)⟩,⟨Z959,(R u37 Z1972 37),(R u57 Z3111 57),Z4028⟩,⟨(R u21 Z1143 21),Z2402,Z3351,(R Z4121 u106 106)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1490 85),Z2753,Z3832⟩,⟨(R u80 (R u76 Z608 76) 80),(R u100 Z1796 100),(R u57 Z2928 57),(R (R Z3966 u79 79) u96 96)⟩,⟨(R Z1011 u28 28),(R u112 (R u100 Z2054 100) 112),(R Z3184 u64 64),Z4047⟩,⟨Z1221,(R u112 (R u80 Z2481 80) 112),Z3505,Z4154⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1518,Z2806,Z3878⟩,⟨Z742,(R u37 Z1873 37),(R u57 Z2950 57),Z3985⟩,⟨(R u21 Z1044 21),Z2211,Z3237,(R Z4066 u96 96)⟩,⟨(R Z1309 u28 28),Z2606,Z3572,(R Z1309 u28 28)⟩⟩,⟨⟨Z459,Z1570,Z2853,(R Z3905 u72 72)⟩,⟨(R Z906 u50 50),(R u37 Z1910 37),(R u57 Z3012 57),Z4009⟩,⟨(R u21 Z1080 21),(R u101 Z2322 101),(R u112 Z3304 112),Z4092⟩,⟨(R Z1364 u28 28),Z2652,Z3651,(R Z1364 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1375,(R u114 Z2675 114),Z3670⟩,⟨Z477,Z1597,Z2860,(R Z3914 u72 72)⟩,⟨(R u114 Z927 114),(R u101 Z1933 101),(R (R Z3074 u28 28) u64 64),Z4014⟩,⟨(R u85 Z1106 85),Z2339,Z3319,Z4097⟩⟩,⟨⟨(R u65 Z64 65),(R u76 Z1436 76),Z2691,Z3792⟩,⟨(R u76 Z547 76),(R u101 (R u65 Z1703 65) 101),Z2911,(R Z3955 u78 78)⟩,⟨Z972,(R u101 Z1995 101),(R u121 Z3138 121),Z4033⟩,⟨(R u85 Z1166 85),(R u112 Z2413 112),Z3427,Z4128⟩⟩,⟨⟨(R u65 Z118 65),Z1504,(R u114 Z2790 114),Z3859⟩,⟨Z622,Z1808,(R u121 Z2934 121),(R Z3974 u79 79)⟩,⟨Z1021,(R u121 Z2102 121),Z3207,Z4052⟩,⟨(R u57 Z1239 57),(R u114 Z2574 114),Z3519,Z4159⟩⟩,⟨⟨Z320,(R (R Z1547 u78 78) u96 96),Z2824,Z3883⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R u121 (R u114 Z2974 114) 121),Z3991⟩,⟨(R u85 Z1061 85),(R Z2222 u123 123),(R Z3260 u123 123),(R Z4074 u96 96)⟩,⟨Z1325,Z2620,Z3579,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1390 u123 123),(R u100 Z2679 100),Z3713⟩,⟨(R u76 Z499 76),(R (R Z1628 u28 28) u64 64),(R Z2880 u64 64),(R (R Z3940 u78 78) u79 79)⟩,⟨Z936,(R u101 Z1939 101),(R Z3100 u123 123),Z4018⟩,⟨(R u85 Z1111 85),Z2349,Z3325,Z4101⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1461 21),(R u37 (R u21 Z2716 21) 37),Z3818⟩,⟨(R Z564 u79 79),(R u114 (R u100 Z1750 100) 114),(R u57 Z2918 57),(R Z3959 u78 78)⟩,⟨Z983,Z2011,Z3155,Z4037⟩,⟨Z1191,Z2425,Z3460,Z4132⟩⟩,⟨⟨Z139,Z1511,Z2794,Z3864⟩,⟨Z677,(R u100 Z1845 100),(R u121 Z2942 121),(R Z3978 u79 79)⟩,⟨Z1026,(R u44 Z2118 44),Z3211,Z4059⟩,⟨(R u121 Z1265 121),(R u114 Z2589 114),Z3540,Z4163⟩⟩,⟨⟨(R u65 Z441 65),Z1557,Z2838,(R (R Z3897 u72 72) u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1896 101),(R u121 (R u114 Z2981 114) 121),Z3997⟩,⟨(R u85 Z1066 85),(R u37 Z2281 37),Z3292,(R Z4078 u96 96)⟩,⟨Z1337,Z2639,Z3615,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1422,(R u100 Z2683 100),Z3726⟩,⟨Z528,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2887,(R Z3944 u78 78)⟩,⟨Z945,(R u37 Z1960 37),(R Z3104 u108 108),(R Z4023 u106 106)⟩,⟨(R u21 Z1133 21),Z2382,Z3337,(R Z4118 u106 106)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1482 85),(R u101 (R u85 Z2742 85) 101),Z3828⟩,⟨(R u80 (R u76 Z597 76) 80),Z1765,(R u57 Z2924 57),(R Z3963 u79 79)⟩,⟨Z990,(R u112 (R u100 Z2048 100) 112),(R Z3181 u64 64),Z4044⟩,⟨Z1201,(R u112 Z2475 112),Z3491,Z4151⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1515,(R u114 Z2798 114),Z3874⟩,⟨(R Z697 u16 16),(R (R u100 Z1868 100) u108 108),Z2946,Z3982⟩,⟨Z1039,(R u44 Z2177 44),(R Z3234 u64 64),Z4063⟩,⟨(R u121 Z1277 121),(R u114 Z2593 114),Z3568,Z4167⟩⟩,⟨⟨(R u65 Z449 65),Z1562,Z2842,(R Z3901 u72 72)⟩,⟨Z883,Z1905,(R u57 Z3003 57),Z4006⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2316 101),(R u112 Z3298 112),Z4084⟩,⟨Z1341,(R Z2645 u123 123),Z3620,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1429,(R u114 (R u100 Z2687 100) 114),Z3784⟩,⟨(R Z534 u12 12),(R u37 (R u1 Z1677 1) 37),Z2907,(R Z3948 u78 78)⟩,⟨Z967,Z1983,(R u57 Z3112 57),Z4029⟩,⟨Z1154,(R Z2404 u48 48),Z3378,(R Z4122 u106 106)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1493 85),Z2767,Z3833⟩,⟨(R (R u76 Z615 76) u108 108),(R u100 Z1797 100),(R u57 Z2929 57),(R Z3967 u79 79)⟩,⟨(R Z1013 u28 28),Z2064,Z3200,Z4048⟩,⟨(R (R Z1229 u72 72) u96 96),(R u112 (R Z2482 u108 108) 112),Z3510,Z4155⟩⟩,⟨⟨(R u100 Z183 100),Z1519,Z2811,Z3879⟩,⟨(R Z747 u16 16),(R u37 Z1875 37),(R u57 Z2952 57),Z3986⟩,⟨(R u21 Z1045 21),(R (R Z2217 u108 108) u123 123),Z3245,(R (R Z4068 u96 96) u106 106)⟩,⟨(R Z1310 u28 28),Z2615,Z3574,(R Z1310 u28 28)⟩⟩,⟨⟨Z465,Z1571,Z2855,(R (R Z3907 u72 72) u106 106)⟩,⟨(R u114 Z922 114),(R u37 Z1911 37),(R u57 Z3013 57),Z4010⟩,⟨(R u21 Z1083 21),Z2325,(R u112 Z3307 112),Z4093⟩,⟨(R Z1365 u28 28),Z2654,Z3661,(R Z1365 u28 28)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
